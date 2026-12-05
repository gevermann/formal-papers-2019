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
public import Papers.arxiv_1906_10798.ConvexRoofEntanglement
public import Papers.arxiv_1906_10798.CorrelationMeasuresI
public import Papers.arxiv_1906_10798.CorrelationMeasuresII
public import Papers.arxiv_1906_10798.LevelIStates
public import Papers.arxiv_1906_10798.LocalOperations
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.PosetCoarsening
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.QuantumDataProcessing
public import Papers.arxiv_1906_10798.RelEntDistance
public import Papers.arxiv_1906_10798.StrictCorrelationClasses
public import Papers.arxiv_1906_10798.YoungStretchability

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Topology.Order.Compact

/-!
# Permutation-Invariant Partial Correlation and Entanglement Hierarchy

This module formalizes Section 3 (Levels I–III for integer partitions,
ideals, and filters) and the permutation-invariant state-space / operational characterization from
Section 4 of Szilárd Szalay, *"k-stretchability of entanglement, and the
duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019); `arXiv:1906.10798`):

1. **Level I permutation-invariant states and measures** (Eqs. (19a)–(22b)):
   `IntPartUncorrStateSet α p`, `IntPartSepStateSet α p`,
   equality with `XiIdealUncorrStateSet α (embedItoII p)` and
   `XiIdealSepStateSet α (embedItoII p)`, preparation from `⊥`-uncorrelated states, `LO`/`LOCC`
   closure, order embeddings Eq. (20), `intPartCorrelation`, `intPartEntanglement`,
   faithfulness, `LO`/strong-`LOCC` monotonicity, convexity, and biconditional Eq. (22).
2. **Level II permutation-invariant states and measures** (Eqs. (25a)–(28b)):
   `IntIdealUncorrStateSet α pI`, `IntIdealSepStateSet α pI`, all four identities of Eq. (25a)
   and Eq. (25b), preparation from `⊥`-uncorrelated states, `LO`/`LOCC` closure, order embeddings
   Eq. (26), `intIdealCorrelation`, `intIdealEntanglement`, minimum over
   `ξ ∈ embedII pI`, faithfulness, `LO`/strong-`LOCC` monotonicity, convexity, and biconditional
   Eq. (28).
3. **Level III permutation-invariant strict classes** (Eqs. (31a)–(31b)):
   `IntFilterUncorrClass α pF`, `IntFilterSepClass α pF`, equality with the coarsened `P_II_pinv`
   strict classes via `typeIII_pinvOrderIso`, pairwise disjointness, partition of
   `FullStateSpace α`, and `LO`/`LOCC` conversion order hierarchy.
4. **Subsystem-permutation unitary channels (`sitePermChannel`)** (Section 4): unitary swap
   channels on homogeneous systems `H_L (fun _ : L => A)` mapping `XiUncorrStateSet` and
   `XiSepStateSet` covariantly by `permSetPart σ`, proving that `P_II_pinv` characterizes exactly
   the ideals whose Level II state classes, correlation measures, and entanglement measures are
   invariant under arbitrary subsystem permutations.

## Main declarations

- `IntPartUncorrStateSet`, `IntPartSepStateSet`, `intPartCorrelation`, `intPartEntanglement`,
  `intPartUncorrStateSet_subset_iff`, `intPartSepStateSet_subset_iff`,
  `intPartCorrelation_anti_iff`, `intPartEntanglement_anti_iff`: Level I permutation-invariant
  classes and measures.
- `IntIdealUncorrStateSet`, `IntIdealSepStateSet`, `intIdealCorrelation`, `intIdealEntanglement`,
  `intIdealUncorrStateSet_subset_iff`, `intIdealSepStateSet_subset_iff`,
  `intIdealCorrelation_anti_iff`, `intIdealEntanglement_anti_iff`: Level II permutation-invariant
  classes and measures.
- `IntFilterUncorrClass`, `IntFilterSepClass`, `intFilterUncorrClass_eq_coarseClass`,
  `intFilterSepClass_eq_coarseClass`, `le_of_lo_intFilterUncorrClass`,
  `le_of_locc_intFilterSepClass`: Level III permutation-invariant classes.
- `sitePermChannel`, `sitePermChannel_mem_xiUncorrStateSet_iff`,
  `mem_P_II_pinv_iff_sitePermChannel`: unitary subsystem permutation channels and invariance
  characterization of `P_II_pinv L`.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  Sections 3.1–3.4 and 4.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator
open scoped Papers.arxiv_1906_10798

section PermutationInvariant

/-! ### Auxiliary Ideals (`lowerClosureSet (setPartType ⁻¹' {p})`) -/

/-- Downward closure `\downarrow s^{-1}(p)` in `SetPartIdeal L`, shown equal to `embedItoII p`
via `labelsPpIpr`. -/
def setPartTypeFiberLower {L : Type*} [Fintype L] [DecidableEq L]
    (p : IntPart (Fintype.card L)) : SetPartIdeal L :=
  lowerClosureSet (setPartType ⁻¹' {p})
    (Set.preimage_singleton_nonempty.mpr (setPartType_surjective_general p))

theorem embedItoII_eq_setPartTypeFiberLower {L : Type*} [Fintype L] [DecidableEq L]
    (p : IntPart (Fintype.card L)) :
    embedItoII (L := L) p = setPartTypeFiberLower p := by
  rw [embedItoII_apply, embedII_eq_sSup_preimage]
  exact labelsPpIpr p

/-! ### Section 3.2: Level I Permutation-Invariant State Classes and Measures -/

/-- The set `\mathcal{D}_{\hat{\xi}\text{-unc}} := \bigcup_{\xi : s(\xi) = \hat{\xi}}
\mathcal{D}_{\xi\text{-unc}}` (Eq. (19a)). -/
def IntPartUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) : Set (H_L α) :=
  ⋃ (ξ : SetPart L) (_ : setPartType ξ = p), XiUncorrStateSet α ξ

/-- The set `\mathcal{D}_{\hat{\xi}\text{-sep}} :=
\mathrm{Conv}(\mathcal{D}_{\hat{\xi}\text{-unc}})` (Eq. (19b)). -/
def IntPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) : Set (H_L α) :=
  convexHull ℝ (IntPartUncorrStateSet α p)

theorem intPartUncorrStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntPartUncorrStateSet α p = ⋃ (ξ : SetPart L) (_ : setPartType ξ = p), XiUncorrStateSet α ξ :=
  rfl

theorem intPartSepStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntPartSepStateSet α p = convexHull ℝ (IntPartUncorrStateSet α p) := rfl

theorem mem_intPartUncorrStateSet_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) {ρ : H_L α} :
    ρ ∈ IntPartUncorrStateSet α p ↔
      ∃ ξ : SetPart L, setPartType ξ = p ∧ ρ ∈ XiUncorrStateSet α ξ := by
  simp [IntPartUncorrStateSet]

/-- `\mathcal{D}_{\hat{\xi}\text{-unc}} = \mathcal{D}_{\downarrow s^{-1}(\hat{\xi})\text{-unc}}
= \mathcal{D}_{\mathrm{embedItoII}(\hat{\xi})\text{-unc}}` (Eq. (19a)). -/
@[simp]
theorem intPartUncorrStateSet_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntPartUncorrStateSet α p = XiIdealUncorrStateSet α (embedItoII p) := by
  apply Set.Subset.antisymm
  · intro ρ hρ
    obtain ⟨ξ, rfl, hρ_ξ⟩ := (mem_intPartUncorrStateSet_iff α p).mp hρ
    exact (mem_xiIdealUncorrStateSet_iff α (embedItoII (setPartType ξ))).mpr
      ⟨ξ, (mem_embedItoII_iff (setPartType ξ)).mpr le_rfl, hρ_ξ⟩
  · intro ρ hρ
    obtain ⟨ξ, hξ, hρ_ξ⟩ := (mem_xiIdealUncorrStateSet_iff α (embedItoII p)).mp hρ
    rw [mem_embedItoII_iff] at hξ
    obtain ⟨υ, hυ_type, hξυ⟩ := setPartType_densU_general p (setPartType ξ)
      ((setPartType_le_iff_coarsenRel _ _).mp hξ) ξ rfl
    exact (mem_intPartUncorrStateSet_iff α p).mpr
      ⟨υ, hυ_type, xiUncorrStateSet_mono α hξυ hρ_ξ⟩

theorem intPartUncorrStateSet_eq_fiberLower {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntPartUncorrStateSet α p = XiIdealUncorrStateSet α (setPartTypeFiberLower p) := by
  rw [← embedItoII_eq_setPartTypeFiberLower, intPartUncorrStateSet_eq_xiIdeal]

/-- `\mathcal{D}_{\hat{\xi}\text{-sep}} = \mathcal{D}_{\downarrow s^{-1}(\hat{\xi})\text{-sep}}
= \mathcal{D}_{\mathrm{embedItoII}(\hat{\xi})\text{-sep}}` (Eq. (19b)). -/
@[simp]
theorem intPartSepStateSet_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntPartSepStateSet α p = XiIdealSepStateSet α (embedItoII p) := by
  rw [intPartSepStateSet_def, intPartUncorrStateSet_eq_xiIdeal, xiIdealSepStateSet_def]

theorem intPartSepStateSet_eq_fiberLower {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntPartSepStateSet α p = XiIdealSepStateSet α (setPartTypeFiberLower p) := by
  rw [← embedItoII_eq_setPartTypeFiberLower, intPartSepStateSet_eq_xiIdeal]

theorem intPartUncorrStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntPartUncorrStateSet α p ⊆ FullStateSpace α := by
  rw [intPartUncorrStateSet_eq_xiIdeal]
  exact xiIdealUncorrStateSet_subset_fullStateSpace α (embedItoII p)

theorem intPartSepStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntPartSepStateSet α p ⊆ FullStateSpace α := by
  rw [intPartSepStateSet_eq_xiIdeal]
  exact xiIdealSepStateSet_subset_fullStateSpace α (embedItoII p)

theorem isCompact_intPartUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IsCompact (IntPartUncorrStateSet α p) := by
  rw [intPartUncorrStateSet_eq_xiIdeal]
  exact isCompact_xiIdealUncorrStateSet α (embedItoII p)

theorem isCompact_intPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IsCompact (IntPartSepStateSet α p) := by
  rw [intPartSepStateSet_eq_xiIdeal]
  exact isCompact_xiIdealSepStateSet α (embedItoII p)

theorem convex_intPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    Convex ℝ (IntPartSepStateSet α p) :=
  convex_convexHull ℝ (IntPartUncorrStateSet α p)

/-- Exact preparation of `IntPartUncorrStateSet α p` from `⊥`-uncorrelated states via `ξ`-LO
with `setPartType ξ = p`. -/
theorem mem_intPartUncorrStateSet_iff_prepare {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (p : IntPart (Fintype.card L)) {ρ : H_L α} :
    ρ ∈ IntPartUncorrStateSet α p ↔
      ∃ (ξ : SetPart L) (_ : setPartType ξ = p) (ω : H_L α) (_ : ω ∈ XiUncorrStateSet α ⊥)
        (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)),
        IsXiLOChannel α ξ Φ ∧ Φ ω = ρ := by
  constructor
  · intro hρ
    obtain ⟨ξ, hξ, σs, hσs, rfl⟩ := (mem_intPartUncorrStateSet_iff α p).mp hρ
    obtain ⟨⟨τs, hτs, hω₀_eq⟩, _⟩ := maximallyMixed_mem_xiUncorrStateSet α ⊥
    obtain ⟨Φ, hΦ_lo, hΦ_app⟩ := exists_isXiLOChannel_prepare α ξ hτs hσs
    exact ⟨ξ, hξ, (Fintype.card (∀ i : L, α i) : ℝ)⁻¹ • (1 : H_L α),
      ⟨τs, hτs, hω₀_eq⟩, Φ, hΦ_lo, hω₀_eq.symm ▸ hΦ_app⟩
  · rintro ⟨ξ, hξ, ω, hω, Φ, hΦ, rfl⟩
    exact (mem_intPartUncorrStateSet_iff α p).mpr
      ⟨ξ, hξ, hΦ.mapsTo_xiUncorrStateSet α ξ (xiUncorrStateSet_mono α bot_le hω)⟩

/-- Exact preparation of `IntPartSepStateSet α p` via mixtures of `ξ`-LO channels on
`⊥`-uncorrelated states with `setPartType ξ = p`. -/
theorem mem_intPartSepStateSet_iff_prepare_mixture {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (p : IntPart (Fintype.card L)) {ρ : H_L α} :
    ρ ∈ IntPartSepStateSet α p ↔
      ∃ (N : ℕ) (w : Fin N → ℝ) (ξ : Fin N → SetPart L) (ω : Fin N → H_L α)
        (Φ : Fin N → QuantumChannel (∀ i : L, α i) (∀ i : L, α i)),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, setPartType (ξ j) = p) ∧
          (∀ j, ω j ∈ XiUncorrStateSet α ⊥) ∧ (∀ j, IsXiLOChannel α (ξ j) (Φ j)) ∧
          ρ = ∑ j : Fin N, w j • Φ j (ω j) := by
  classical
  constructor
  · intro hρ
    rw [intPartSepStateSet_def, convexHull_eq] at hρ
    obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hρ
    have hρ_eq : ρ = ∑ k ∈ s, w k • z k := by
      simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    have hprep (j : Fin (Fintype.card s)) :
        ∃ (ξj : SetPart L) (_ : setPartType ξj = p) (ωj : H_L α)
          (_ : ωj ∈ XiUncorrStateSet α ⊥)
          (Φj : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)),
          IsXiLOChannel α ξj Φj ∧ Φj ωj = z (e j).1 :=
      (mem_intPartUncorrStateSet_iff_prepare α p).mp (hz_mem (e j).1 (e j).2)
    choose ξ hξ ω hω Φ hΦ_lo hΦ_eq using hprep
    refine ⟨Fintype.card s, fun j => w (e j).1, ξ, ω, Φ,
      fun j => hw_nn (e j).1 (e j).2, ?_, hξ, hω, hΦ_lo, ?_⟩
    · calc ∑ j : Fin (Fintype.card s), w (e j).1
          = ∑ x : s, w x.1 := Equiv.sum_comp e fun x : s => w x.1
        _ = ∑ k ∈ s, w k := Finset.sum_attach s w
        _ = 1 := hsum_w
    · rw [hρ_eq, ← Finset.sum_attach s (fun k => w k • z k)]
      change ∑ x : s, w x.1 • z x.1 = _
      rw [← Equiv.sum_comp e (fun x : s => w x.1 • z x.1)]
      exact Finset.sum_congr rfl fun j _ => by rw [hΦ_eq j]
  · rintro ⟨N, w, ξ, ω, Φ, hw_nn, hw_sum, hξ, hω, hΦ, rfl⟩
    refine (convex_intPartSepStateSet α p).sum_mem (fun j _ => hw_nn j) hw_sum fun j _ => ?_
    exact subset_convexHull ℝ _
      ((mem_intPartUncorrStateSet_iff_prepare α p).mpr
        ⟨ξ j, hξ j, ω j, hω j, Φ j, hΦ j, rfl⟩)

theorem IsLOChannel.mapsTo_intPartUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOChannel α Φ) :
    Set.MapsTo Φ (IntPartUncorrStateSet α p) (IntPartUncorrStateSet α p) := by
  rw [intPartUncorrStateSet_eq_xiIdeal]
  exact hΦ.mapsTo_xiIdealUncorrStateSet α (embedItoII p)

theorem IsLOCCInstrument.postState_mem_intPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    (ω : Ω) {ρ : H_L α} (hρ : ρ ∈ IntPartSepStateSet α p) :
    ℰ.postState ω ρ ∈ IntPartSepStateSet α p := by
  rw [intPartSepStateSet_eq_xiIdeal] at hρ ⊢
  exact hℰ.postState_mem_xiIdealSepStateSet α (embedItoII p) ω hρ

theorem IsLOCCChannel.mapsTo_intPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOCCChannel α Φ) :
    Set.MapsTo Φ (IntPartSepStateSet α p) (IntPartSepStateSet α p) := by
  rw [intPartSepStateSet_eq_xiIdeal]
  exact hΦ.mapsTo_xiIdealSepStateSet α (embedItoII p)

/-- Level I permutation-invariant order-embedding characterization (Eq. (20a)):
`q ≤ p ↔ IntPartUncorrStateSet α q ⊆ IntPartUncorrStateSet α p`. -/
theorem intPartUncorrStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (q p : IntPart (Fintype.card L)) :
    IntPartUncorrStateSet α q ⊆ IntPartUncorrStateSet α p ↔ q ≤ p := by
  rw [intPartUncorrStateSet_eq_xiIdeal, intPartUncorrStateSet_eq_xiIdeal,
    xiIdealUncorrStateSet_subset_iff]
  exact (embedItoII (L := L)).le_iff_le

/-- Level I permutation-invariant order-embedding characterization (Eq. (20b)):
`q ≤ p ↔ IntPartSepStateSet α q ⊆ IntPartSepStateSet α p`. -/
theorem intPartSepStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (q p : IntPart (Fintype.card L)) :
    IntPartSepStateSet α q ⊆ IntPartSepStateSet α p ↔ q ≤ p := by
  rw [intPartSepStateSet_eq_xiIdeal, intPartSepStateSet_eq_xiIdeal,
    xiIdealSepStateSet_subset_iff]
  exact (embedItoII (L := L)).le_iff_le

/-- Order embedding `IntPart (Fintype.card L) ↪o Set (H_L α)` sending `p` to
`IntPartUncorrStateSet α p` (Eq. (20a)). -/
def intPartUncorrOrderEmbedding {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] :
    IntPart (Fintype.card L) ↪o Set (H_L α) where
  toFun := IntPartUncorrStateSet α
  inj' q p h := le_antisymm
    ((intPartUncorrStateSet_subset_iff α q p).mp h.subset)
    ((intPartUncorrStateSet_subset_iff α p q).mp h.symm.subset)
  map_rel_iff' := intPartUncorrStateSet_subset_iff α _ _

/-- Order embedding `IntPart (Fintype.card L) ↪o Set (H_L α)` sending `p` to
`IntPartSepStateSet α p` (Eq. (20b)). -/
def intPartSepOrderEmbedding {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] :
    IntPart (Fintype.card L) ↪o Set (H_L α) where
  toFun := IntPartSepStateSet α
  inj' q p h := le_antisymm
    ((intPartSepStateSet_subset_iff α q p).mp h.subset)
    ((intPartSepStateSet_subset_iff α p q).mp h.symm.subset)
  map_rel_iff' := intPartSepStateSet_subset_iff α _ _

/-- Level I permutation-invariant `\hat{\xi}`-correlation (Eq. (21a)):
`C_{\hat{\xi}}(\rho) := \min_{\sigma \in \mathcal{D}_{\hat{\xi}\text{-unc}}} D(\rho \Vert \sigma)
= C_{\downarrow s^{-1}(\hat{\xi})}(\rho)`. -/
def intPartCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) : ℝ :=
  relEntInf (IntPartUncorrStateSet α p) ρ

theorem intPartCorrelation_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) :
    intPartCorrelation α p ρ = relEntInf (IntPartUncorrStateSet α p) ρ := rfl

@[simp]
theorem intPartCorrelation_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) :
    intPartCorrelation α p ρ = xiIdealCorrelation α (embedItoII p) ρ := by
  rw [intPartCorrelation_def, intPartUncorrStateSet_eq_xiIdeal, xiIdealCorrelation_def]

theorem intPartCorrelation_eq_fiberLower {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) :
    intPartCorrelation α p ρ = xiIdealCorrelation α (setPartTypeFiberLower p) ρ := by
  rw [intPartCorrelation_eq_xiIdeal, embedItoII_eq_setPartTypeFiberLower]

/-- Level I permutation-invariant `\hat{\xi}`-entanglement of formation (Eq. (21c)):
`E_{\hat{\xi}}(\rho) := \mathrm{conv}(C_{\hat{\xi}}|_{\mathrm{pure}})(\rho)
= E_{\downarrow s^{-1}(\hat{\xi})}(\rho)`. -/
def intPartEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) : ℝ :=
  convexRoof (intPartCorrelation α p) ρ

theorem intPartEntanglement_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) :
    intPartEntanglement α p ρ = convexRoof (intPartCorrelation α p) ρ := rfl

@[simp]
theorem intPartEntanglement_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) :
    intPartEntanglement α p ρ = xiIdealEntanglement α (embedItoII p) ρ := by
  rw [intPartEntanglement_def, xiIdealEntanglement_def]
  congr 1; funext σ; exact intPartCorrelation_eq_xiIdeal α p σ

theorem intPartEntanglement_eq_fiberLower {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) :
    intPartEntanglement α p ρ = xiIdealEntanglement α (setPartTypeFiberLower p) ρ := by
  rw [intPartEntanglement_eq_xiIdeal, embedItoII_eq_setPartTypeFiberLower]

theorem intPartCorrelation_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (p : IntPart (Fintype.card L)) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    intPartCorrelation α p ρ = 0 ↔ ρ ∈ IntPartUncorrStateSet α p := by
  rw [intPartCorrelation_eq_xiIdeal, intPartUncorrStateSet_eq_xiIdeal]
  exact xiIdealCorrelation_eq_zero_iff α (embedItoII p) hρ

theorem intPartEntanglement_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (p : IntPart (Fintype.card L)) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    intPartEntanglement α p ρ = 0 ↔ ρ ∈ IntPartSepStateSet α p := by
  rw [intPartEntanglement_eq_xiIdeal, intPartSepStateSet_eq_xiIdeal]
  exact xiIdealEntanglement_eq_zero_iff α (embedItoII p) hρ

theorem intPartCorrelation_lo_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (p : IntPart (Fintype.card L)) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOChannel α Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    intPartCorrelation α p (Φ ρ) ≤ intPartCorrelation α p ρ := by
  rw [intPartCorrelation_eq_xiIdeal, intPartCorrelation_eq_xiIdeal]
  exact xiIdealCorrelation_lo_le α (embedItoII p) hΦ hρ

theorem convexOn_intPartEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (p : IntPart (Fintype.card L)) :
    ConvexOn ℝ (FullStateSpace α) (intPartEntanglement α p) := by
  have heq : intPartEntanglement α p = xiIdealEntanglement α (embedItoII p) :=
    funext fun ρ => intPartEntanglement_eq_xiIdeal α p ρ
  rw [heq]
  exact convexOn_xiIdealEntanglement α (embedItoII p)

theorem intPartEntanglement_strong_monotonicity {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (p : IntPart (Fintype.card L)) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Ω, ℰ.prob ω ρ * intPartEntanglement α p (ℰ.postState ω ρ) ≤
      intPartEntanglement α p ρ := by
  simp_rw [intPartEntanglement_eq_xiIdeal]
  exact xiIdealEntanglement_strong_monotonicity α (embedItoII p) hℰ hρ

theorem intPartEntanglement_locc_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (p : IntPart (Fintype.card L)) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOCCChannel α Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    intPartEntanglement α p (Φ ρ) ≤ intPartEntanglement α p ρ := by
  rw [intPartEntanglement_eq_xiIdeal, intPartEntanglement_eq_xiIdeal]
  exact xiIdealEntanglement_locc_le α (embedItoII p) hΦ hρ

theorem intPartCorrelation_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (q p : IntPart (Fintype.card L)) :
    q ≤ p ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → intPartCorrelation α p ρ ≤ intPartCorrelation α q ρ := by
  simp_rw [intPartCorrelation_eq_xiIdeal]
  rw [← xiIdealCorrelation_anti_iff α (embedItoII q) (embedItoII p)]
  exact ((embedItoII (L := L)).le_iff_le).symm

theorem intPartEntanglement_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (q p : IntPart (Fintype.card L)) :
    q ≤ p ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix →
        intPartEntanglement α p ρ ≤ intPartEntanglement α q ρ := by
  simp_rw [intPartEntanglement_eq_xiIdeal]
  rw [← xiIdealEntanglement_anti_iff α (embedItoII q) (embedItoII p)]
  exact ((embedItoII (L := L)).le_iff_le).symm

/-! ### Section 3.3: Level II Permutation-Invariant State Classes and Measures -/

/-- Level II permutation-invariant uncorrelated state class (Eq. (25a)):
`\mathcal{D}_{\hat{\boldsymbol{\xi}}\text{-unc}} :=
\bigcup_{\xi : s(\xi) \in \hat{\boldsymbol{\xi}}} \mathcal{D}_{\xi\text{-unc}}`. -/
def IntIdealUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) : Set (H_L α) :=
  ⋃ (ξ : SetPart L) (_ : setPartType ξ ∈ pI), XiUncorrStateSet α ξ

/-- Level II permutation-invariant separable state class (Eq. (25b)):
`\mathcal{D}_{\hat{\boldsymbol{\xi}}\text{-sep}} :=
\mathrm{Conv}(\mathcal{D}_{\hat{\boldsymbol{\xi}}\text{-unc}})`. -/
def IntIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) : Set (H_L α) :=
  convexHull ℝ (IntIdealUncorrStateSet α pI)

theorem intIdealUncorrStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    IntIdealUncorrStateSet α pI =
      ⋃ (ξ : SetPart L) (_ : setPartType ξ ∈ pI), XiUncorrStateSet α ξ := rfl

theorem intIdealSepStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    IntIdealSepStateSet α pI = convexHull ℝ (IntIdealUncorrStateSet α pI) := rfl

theorem mem_intIdealUncorrStateSet_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) {ρ : H_L α} :
    ρ ∈ IntIdealUncorrStateSet α pI ↔
      ∃ ξ : SetPart L, setPartType ξ ∈ pI ∧ ρ ∈ XiUncorrStateSet α ξ := by
  simp [IntIdealUncorrStateSet]

/-- `\mathcal{D}_{\hat{\boldsymbol{\xi}}\text{-unc}} =
\mathcal{D}_{\mathrm{embedII}(\hat{\boldsymbol{\xi}})\text{-unc}}` (Eq. (25a)). -/
@[simp]
theorem intIdealUncorrStateSet_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    IntIdealUncorrStateSet α pI = XiIdealUncorrStateSet α (embedII pI) := by
  ext ρ
  simp only [mem_intIdealUncorrStateSet_iff, mem_xiIdealUncorrStateSet_iff, mem_embedII_iff]

/-- Equivalence of all four expressions in Eq. (25a):
`(⋃_{ξI : typeII ξI = pI} D_{ξI-unc})`, `D_{(embedII pI)-unc}`, `(⋃_{p ∈ pI} D_{p-unc})`, and
`(⋃_{s(ξ) ∈ pI} D_{ξ-unc})`. -/
theorem intIdealUncorrStateSet_characterizations {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    (⋃ (ξI : SetPartIdeal L) (_ : typeII ξI = pI), XiIdealUncorrStateSet α ξI) =
        IntIdealUncorrStateSet α pI ∧
      IntIdealUncorrStateSet α pI = XiIdealUncorrStateSet α (embedII pI) ∧
      IntIdealUncorrStateSet α pI = ⋃ p ∈ (pI : Set (IntPart (Fintype.card L))),
        IntPartUncorrStateSet α p := by
  refine ⟨?_, intIdealUncorrStateSet_eq_xiIdeal α pI, ?_⟩
  · apply Set.Subset.antisymm
    · intro ρ hρ
      rw [Set.mem_iUnion₂] at hρ
      obtain ⟨ξI, hξI, hρ_ξI⟩ := hρ
      obtain ⟨ξ, hξ, hρ_ξ⟩ := (mem_xiIdealUncorrStateSet_iff α ξI).mp hρ_ξI
      exact (mem_intIdealUncorrStateSet_iff α pI).mpr ⟨ξ, hξI ▸ ⟨ξ, hξ, rfl⟩, hρ_ξ⟩
    · intro ρ hρ
      refine Set.mem_iUnion₂.mpr ⟨embedII pI, typeII_embedII pI, ?_⟩
      rwa [← intIdealUncorrStateSet_eq_xiIdeal]
  · ext ρ
    simp only [mem_intIdealUncorrStateSet_iff, Set.mem_iUnion, SetLike.mem_coe,
      mem_intPartUncorrStateSet_iff]
    exact ⟨fun ⟨ξ, hξ, hρ_ξ⟩ => ⟨setPartType ξ, hξ, ξ, rfl, hρ_ξ⟩,
      fun ⟨p, hp, ξ, hξp, hρ_ξ⟩ => ⟨ξ, hξp.symm ▸ hp, hρ_ξ⟩⟩

/-- `\mathcal{D}_{\hat{\boldsymbol{\xi}}\text{-sep}} =
\mathcal{D}_{\mathrm{embedII}(\hat{\boldsymbol{\xi}})\text{-sep}}` (Eq. (25b)). -/
@[simp]
theorem intIdealSepStateSet_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    IntIdealSepStateSet α pI = XiIdealSepStateSet α (embedII pI) := by
  rw [intIdealSepStateSet_def, intIdealUncorrStateSet_eq_xiIdeal, xiIdealSepStateSet_def]

theorem intIdealUncorrStateSet_principal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntIdealUncorrStateSet α (principalLower p) = IntPartUncorrStateSet α p := by
  rw [intIdealUncorrStateSet_eq_xiIdeal, intPartUncorrStateSet_eq_xiIdeal, embedItoII_apply]

theorem intIdealSepStateSet_principal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (p : IntPart (Fintype.card L)) :
    IntIdealSepStateSet α (principalLower p) = IntPartSepStateSet α p := by
  rw [intIdealSepStateSet_eq_xiIdeal, intPartSepStateSet_eq_xiIdeal, embedItoII_apply]

theorem intIdealUncorrStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    IntIdealUncorrStateSet α pI ⊆ FullStateSpace α := by
  rw [intIdealUncorrStateSet_eq_xiIdeal]
  exact xiIdealUncorrStateSet_subset_fullStateSpace α (embedII pI)

theorem intIdealSepStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    IntIdealSepStateSet α pI ⊆ FullStateSpace α := by
  rw [intIdealSepStateSet_eq_xiIdeal]
  exact xiIdealSepStateSet_subset_fullStateSpace α (embedII pI)

theorem isCompact_intIdealUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    IsCompact (IntIdealUncorrStateSet α pI) := by
  rw [intIdealUncorrStateSet_eq_xiIdeal]
  exact isCompact_xiIdealUncorrStateSet α (embedII pI)

theorem isCompact_intIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    IsCompact (IntIdealSepStateSet α pI) := by
  rw [intIdealSepStateSet_eq_xiIdeal]
  exact isCompact_xiIdealSepStateSet α (embedII pI)

theorem convex_intIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pI : IntPartIdeal (Fintype.card L)) :
    Convex ℝ (IntIdealSepStateSet α pI) :=
  convex_convexHull ℝ (IntIdealUncorrStateSet α pI)

theorem mem_intIdealUncorrStateSet_iff_prepare {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {ρ : H_L α} :
    ρ ∈ IntIdealUncorrStateSet α pI ↔
      ∃ (ξ : SetPart L) (_ : setPartType ξ ∈ pI) (ω : H_L α) (_ : ω ∈ XiUncorrStateSet α ⊥)
        (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)),
        IsXiLOChannel α ξ Φ ∧ Φ ω = ρ := by
  rw [intIdealUncorrStateSet_eq_xiIdeal, mem_xiIdealUncorrStateSet_iff_prepare]
  simp only [mem_embedII_iff]

theorem mem_intIdealSepStateSet_iff_prepare_mixture {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {ρ : H_L α} :
    ρ ∈ IntIdealSepStateSet α pI ↔
      ∃ (N : ℕ) (w : Fin N → ℝ) (ξ : Fin N → SetPart L) (ω : Fin N → H_L α)
        (Φ : Fin N → QuantumChannel (∀ i : L, α i) (∀ i : L, α i)),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, setPartType (ξ j) ∈ pI) ∧
          (∀ j, ω j ∈ XiUncorrStateSet α ⊥) ∧ (∀ j, IsXiLOChannel α (ξ j) (Φ j)) ∧
          ρ = ∑ j : Fin N, w j • Φ j (ω j) := by
  rw [intIdealSepStateSet_eq_xiIdeal, mem_xiIdealSepStateSet_iff_prepare_mixture]
  simp only [mem_embedII_iff]

theorem IsLOChannel.mapsTo_intIdealUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOChannel α Φ) :
    Set.MapsTo Φ (IntIdealUncorrStateSet α pI) (IntIdealUncorrStateSet α pI) := by
  rw [intIdealUncorrStateSet_eq_xiIdeal]
  exact hΦ.mapsTo_xiIdealUncorrStateSet α (embedII pI)

theorem IsLOCCInstrument.postState_mem_intIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    (ω : Ω) {ρ : H_L α} (hρ : ρ ∈ IntIdealSepStateSet α pI) :
    ℰ.postState ω ρ ∈ IntIdealSepStateSet α pI := by
  rw [intIdealSepStateSet_eq_xiIdeal] at hρ ⊢
  exact hℰ.postState_mem_xiIdealSepStateSet α (embedII pI) ω hρ

theorem IsLOCCChannel.mapsTo_intIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOCCChannel α Φ) :
    Set.MapsTo Φ (IntIdealSepStateSet α pI) (IntIdealSepStateSet α pI) := by
  rw [intIdealSepStateSet_eq_xiIdeal]
  exact hΦ.mapsTo_xiIdealSepStateSet α (embedII pI)

/-- Level II permutation-invariant order-embedding characterization (Eq. (26a)):
`qI ≤ pI ↔ IntIdealUncorrStateSet α qI ⊆ IntIdealUncorrStateSet α pI`. -/
theorem intIdealUncorrStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (qI pI : IntPartIdeal (Fintype.card L)) :
    IntIdealUncorrStateSet α qI ⊆ IntIdealUncorrStateSet α pI ↔ qI ≤ pI := by
  rw [intIdealUncorrStateSet_eq_xiIdeal, intIdealUncorrStateSet_eq_xiIdeal,
    xiIdealUncorrStateSet_subset_iff]
  exact (embedII (L := L)).le_iff_le

/-- Level II permutation-invariant order-embedding characterization (Eq. (26b)):
`qI ≤ pI ↔ IntIdealSepStateSet α qI ⊆ IntIdealSepStateSet α pI`. -/
theorem intIdealSepStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (qI pI : IntPartIdeal (Fintype.card L)) :
    IntIdealSepStateSet α qI ⊆ IntIdealSepStateSet α pI ↔ qI ≤ pI := by
  rw [intIdealSepStateSet_eq_xiIdeal, intIdealSepStateSet_eq_xiIdeal,
    xiIdealSepStateSet_subset_iff]
  exact (embedII (L := L)).le_iff_le

/-- Order embedding `IntPartIdeal (Fintype.card L) ↪o Set (H_L α)` sending `pI` to
`IntIdealUncorrStateSet α pI` (Eq. (26a)). -/
def intIdealUncorrOrderEmbedding {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] :
    IntPartIdeal (Fintype.card L) ↪o Set (H_L α) where
  toFun := IntIdealUncorrStateSet α
  inj' qI pI h := le_antisymm
    ((intIdealUncorrStateSet_subset_iff α qI pI).mp h.subset)
    ((intIdealUncorrStateSet_subset_iff α pI qI).mp h.symm.subset)
  map_rel_iff' := intIdealUncorrStateSet_subset_iff α _ _

/-- Order embedding `IntPartIdeal (Fintype.card L) ↪o Set (H_L α)` sending `pI` to
`IntIdealSepStateSet α pI` (Eq. (26b)). -/
def intIdealSepOrderEmbedding {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] :
    IntPartIdeal (Fintype.card L) ↪o Set (H_L α) where
  toFun := IntIdealSepStateSet α
  inj' qI pI h := le_antisymm
    ((intIdealSepStateSet_subset_iff α qI pI).mp h.subset)
    ((intIdealSepStateSet_subset_iff α pI qI).mp h.symm.subset)
  map_rel_iff' := intIdealSepStateSet_subset_iff α _ _

/-- Level II permutation-invariant `\hat{\boldsymbol{\xi}}`-correlation (Eq. (27a)):
`C_{\hat{\boldsymbol{\xi}}}(\rho) :=
\min_{\sigma \in \mathcal{D}_{\hat{\boldsymbol{\xi}}\text{-unc}}} D(\rho \Vert \sigma) =
C_{\bigvee s^{-1}(\hat{\boldsymbol{\xi}})}(\rho)`. -/
def intIdealCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) (ρ : H_L α) : ℝ :=
  relEntInf (IntIdealUncorrStateSet α pI) ρ

theorem intIdealCorrelation_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) (ρ : H_L α) :
    intIdealCorrelation α pI ρ = relEntInf (IntIdealUncorrStateSet α pI) ρ := rfl

@[simp]
theorem intIdealCorrelation_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) (ρ : H_L α) :
    intIdealCorrelation α pI ρ = xiIdealCorrelation α (embedII pI) ρ := by
  rw [intIdealCorrelation_def, intIdealUncorrStateSet_eq_xiIdeal, xiIdealCorrelation_def]

/-- Minimum characterization `C_{\hat{\boldsymbol{\xi}}}(\rho) =
\min_{\xi : s(\xi) \in \hat{\boldsymbol{\xi}}} C_\xi(\rho)` (Eq. (27a)). -/
theorem isLeast_intIdealCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    IsLeast ((fun ξ => xiCorrelation α ξ ρ) '' {ξ : SetPart L | setPartType ξ ∈ pI})
      (intIdealCorrelation α pI ρ) := by
  rw [intIdealCorrelation_eq_xiIdeal]
  convert isLeast_xiIdealCorrelation α (embedII pI) hρ using 2
  ext ξ; simp

/-- Level II permutation-invariant `\hat{\boldsymbol{\xi}}`-entanglement of formation
(Eq. (27c)):
`E_{\hat{\boldsymbol{\xi}}}(\rho) :=
\mathrm{conv}(C_{\hat{\boldsymbol{\xi}}}|_{\mathrm{pure}})(\rho) =
E_{\bigvee s^{-1}(\hat{\boldsymbol{\xi}})}(\rho)`. -/
def intIdealEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) (ρ : H_L α) : ℝ :=
  convexRoof (intIdealCorrelation α pI) ρ

theorem intIdealEntanglement_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) (ρ : H_L α) :
    intIdealEntanglement α pI ρ = convexRoof (intIdealCorrelation α pI) ρ := rfl

@[simp]
theorem intIdealEntanglement_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (pI : IntPartIdeal (Fintype.card L)) (ρ : H_L α) :
    intIdealEntanglement α pI ρ = xiIdealEntanglement α (embedII pI) ρ := by
  rw [intIdealEntanglement_def, xiIdealEntanglement_def]
  congr 1; funext σ; exact intIdealCorrelation_eq_xiIdeal α pI σ

theorem intIdealCorrelation_principal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) :
    intIdealCorrelation α (principalLower p) ρ = intPartCorrelation α p ρ := by
  rw [intIdealCorrelation_eq_xiIdeal, intPartCorrelation_eq_xiIdeal, embedItoII_apply]

theorem intIdealEntanglement_principal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : IntPart (Fintype.card L)) (ρ : H_L α) :
    intIdealEntanglement α (principalLower p) ρ = intPartEntanglement α p ρ := by
  rw [intIdealEntanglement_eq_xiIdeal, intPartEntanglement_eq_xiIdeal, embedItoII_apply]

theorem intIdealCorrelation_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ intIdealCorrelation α pI ρ := by
  rw [intIdealCorrelation_eq_xiIdeal]
  exact xiIdealCorrelation_nonneg α (embedII pI) hρ

theorem intIdealEntanglement_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ intIdealEntanglement α pI ρ := by
  rw [intIdealEntanglement_eq_xiIdeal]
  exact xiIdealEntanglement_nonneg α (embedII pI) hρ

theorem intIdealCorrelation_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    intIdealCorrelation α pI ρ = 0 ↔ ρ ∈ IntIdealUncorrStateSet α pI := by
  rw [intIdealCorrelation_eq_xiIdeal, intIdealUncorrStateSet_eq_xiIdeal]
  exact xiIdealCorrelation_eq_zero_iff α (embedII pI) hρ

theorem intIdealEntanglement_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    intIdealEntanglement α pI ρ = 0 ↔ ρ ∈ IntIdealSepStateSet α pI := by
  rw [intIdealEntanglement_eq_xiIdeal, intIdealSepStateSet_eq_xiIdeal]
  exact xiIdealEntanglement_eq_zero_iff α (embedII pI) hρ

theorem intIdealCorrelation_lo_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOChannel α Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    intIdealCorrelation α pI (Φ ρ) ≤ intIdealCorrelation α pI ρ := by
  rw [intIdealCorrelation_eq_xiIdeal, intIdealCorrelation_eq_xiIdeal]
  exact xiIdealCorrelation_lo_le α (embedII pI) hΦ hρ

theorem convexOn_intIdealEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) :
    ConvexOn ℝ (FullStateSpace α) (intIdealEntanglement α pI) := by
  have heq : intIdealEntanglement α pI = xiIdealEntanglement α (embedII pI) :=
    funext fun ρ => intIdealEntanglement_eq_xiIdeal α pI ρ
  rw [heq]
  exact convexOn_xiIdealEntanglement α (embedII pI)

theorem intIdealEntanglement_strong_monotonicity {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Ω, ℰ.prob ω ρ * intIdealEntanglement α pI (ℰ.postState ω ρ) ≤
      intIdealEntanglement α pI ρ := by
  simp_rw [intIdealEntanglement_eq_xiIdeal]
  exact xiIdealEntanglement_strong_monotonicity α (embedII pI) hℰ hρ

theorem intIdealEntanglement_locc_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (pI : IntPartIdeal (Fintype.card L)) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOCCChannel α Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    intIdealEntanglement α pI (Φ ρ) ≤ intIdealEntanglement α pI ρ := by
  rw [intIdealEntanglement_eq_xiIdeal, intIdealEntanglement_eq_xiIdeal]
  exact xiIdealEntanglement_locc_le α (embedII pI) hΦ hρ

theorem intIdealCorrelation_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (qI pI : IntPartIdeal (Fintype.card L)) :
    qI ≤ pI ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → intIdealCorrelation α pI ρ ≤ intIdealCorrelation α qI ρ := by
  simp_rw [intIdealCorrelation_eq_xiIdeal]
  rw [← xiIdealCorrelation_anti_iff α (embedII qI) (embedII pI)]
  exact ((embedII (L := L)).le_iff_le).symm

theorem intIdealEntanglement_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (qI pI : IntPartIdeal (Fintype.card L)) :
    qI ≤ pI ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix →
        intIdealEntanglement α pI ρ ≤ intIdealEntanglement α qI ρ := by
  simp_rw [intIdealEntanglement_eq_xiIdeal]
  rw [← xiIdealEntanglement_anti_iff α (embedII qI) (embedII pI)]
  exact ((embedII (L := L)).le_iff_le).symm

/-! ### Section 3.4: Level III Permutation-Invariant Strict Classes
(Eq. (31a)–Eq. (31b)) -/

/-- Level III permutation-invariant strict correlation class
`\mathcal{C}_{\hat{\underline{\boldsymbol{\xi}}}\text{-unc}}` (Eq. (31a)). -/
def IntFilterUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pF : IntPartFilter (Fintype.card L)) : Set (H_L α) :=
  (⋂ (pI : IntPartIdeal (Fintype.card L)) (_ : pI ∈ pF), IntIdealUncorrStateSet α pI) \
    (⋃ (qI : IntPartIdeal (Fintype.card L)) (_ : qI ∉ pF), IntIdealUncorrStateSet α qI)

/-- Level III permutation-invariant strict separability/entanglement class
`\mathcal{C}_{\hat{\underline{\boldsymbol{\xi}}}\text{-sep}}` (Eq. (31b)). -/
def IntFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pF : IntPartFilter (Fintype.card L)) : Set (H_L α) :=
  (⋂ (pI : IntPartIdeal (Fintype.card L)) (_ : pI ∈ pF), IntIdealSepStateSet α pI) \
    (⋃ (qI : IntPartIdeal (Fintype.card L)) (_ : qI ∉ pF), IntIdealSepStateSet α qI)

theorem intFilterUncorrClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pF : IntPartFilter (Fintype.card L)) :
    IntFilterUncorrClass α pF =
      (⋂ (pI : IntPartIdeal (Fintype.card L)) (_ : pI ∈ pF), IntIdealUncorrStateSet α pI) \
        (⋃ (qI : IntPartIdeal (Fintype.card L)) (_ : qI ∉ pF), IntIdealUncorrStateSet α qI) :=
  rfl

theorem intFilterSepClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pF : IntPartFilter (Fintype.card L)) :
    IntFilterSepClass α pF =
      (⋂ (pI : IntPartIdeal (Fintype.card L)) (_ : pI ∈ pF), IntIdealSepStateSet α pI) \
        (⋃ (qI : IntPartIdeal (Fintype.card L)) (_ : qI ∉ pF), IntIdealSepStateSet α qI) := rfl

@[simp, grind =]
theorem mem_intFilterUncorrClass_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pF : IntPartFilter (Fintype.card L)) {ρ : H_L α} :
    ρ ∈ IntFilterUncorrClass α pF ↔
      (∀ pI ∈ pF, ρ ∈ IntIdealUncorrStateSet α pI) ∧
        (∀ qI ∉ pF, ρ ∉ IntIdealUncorrStateSet α qI) := by
  simp [IntFilterUncorrClass]

@[simp, grind =]
theorem mem_intFilterSepClass_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pF : IntPartFilter (Fintype.card L)) {ρ : H_L α} :
    ρ ∈ IntFilterSepClass α pF ↔
      (∀ pI ∈ pF, ρ ∈ IntIdealSepStateSet α pI) ∧
        (∀ qI ∉ pF, ρ ∉ IntIdealSepStateSet α qI) := by
  simp [IntFilterSepClass]

/-- Equivalence with the coarsened `P_II_pinv L` strict correlation classes of Section 4
(`\hat{P}_{\mathrm{III}} \cong P_{\mathrm{III}*}`). -/
theorem intFilterUncorrClass_eq_coarseClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pF : IntPartFilter (Fintype.card L)) :
    IntFilterUncorrClass α pF =
      CoarseClassUncorrStateSet α (P_II_pinv L) (typeIII_pinvOrderIso L pF) := by
  rw [coarseClassUncorrStateSet_eq_sdiff]
  ext ρ
  simp only [mem_intFilterUncorrClass_iff, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion,
    not_exists, intIdealUncorrStateSet_eq_xiIdeal]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases x with ⟨ξI, pI, rfl⟩
      exact h1 pI (by simpa [mem_typeIII_pinvOrderIso_iff] using hx)
    · rcases x with ⟨ξI, qI, rfl⟩
      exact h2 qI (by simpa [mem_typeIII_pinvOrderIso_iff] using hx)
  · rintro ⟨h1, h2⟩
    refine ⟨fun pI hpI => ?_, fun qI hqI => ?_⟩
    · exact h1 ⟨embedII pI, pI, rfl⟩ (by simpa [mem_typeIII_pinvOrderIso_iff] using hpI)
    · exact h2 ⟨embedII qI, qI, rfl⟩ (by simpa [mem_typeIII_pinvOrderIso_iff] using hqI)

/-- Equivalence with the coarsened `P_II_pinv L` strict separability classes of Section 4
(`\hat{P}_{\mathrm{III}} \cong P_{\mathrm{III}*}`). -/
theorem intFilterSepClass_eq_coarseClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (pF : IntPartFilter (Fintype.card L)) :
    IntFilterSepClass α pF =
      CoarseClassSepStateSet α (P_II_pinv L) (typeIII_pinvOrderIso L pF) := by
  rw [coarseClassSepStateSet_eq_sdiff]
  ext ρ
  simp only [mem_intFilterSepClass_iff, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion,
    not_exists, intIdealSepStateSet_eq_xiIdeal]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases x with ⟨ξI, pI, rfl⟩
      exact h1 pI (by simpa [mem_typeIII_pinvOrderIso_iff] using hx)
    · rcases x with ⟨ξI, qI, rfl⟩
      exact h2 qI (by simpa [mem_typeIII_pinvOrderIso_iff] using hx)
  · rintro ⟨h1, h2⟩
    refine ⟨fun pI hpI => ?_, fun qI hqI => ?_⟩
    · exact h1 ⟨embedII pI, pI, rfl⟩ (by simpa [mem_typeIII_pinvOrderIso_iff] using hpI)
    · exact h2 ⟨embedII qI, qI, rfl⟩ (by simpa [mem_typeIII_pinvOrderIso_iff] using hqI)

theorem disjoint_intFilterUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {pF₁ pF₂ : IntPartFilter (Fintype.card L)}
    (hne : pF₁ ≠ pF₂) :
    Disjoint (IntFilterUncorrClass α pF₁) (IntFilterUncorrClass α pF₂) := by
  rw [intFilterUncorrClass_eq_coarseClass, intFilterUncorrClass_eq_coarseClass]
  exact disjoint_coarseClassUncorrStateSet α (P_II_pinv L)
    (fun heq => hne ((typeIII_pinvOrderIso L).injective heq))

theorem disjoint_intFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {pF₁ pF₂ : IntPartFilter (Fintype.card L)}
    (hne : pF₁ ≠ pF₂) :
    Disjoint (IntFilterSepClass α pF₁) (IntFilterSepClass α pF₂) := by
  rw [intFilterSepClass_eq_coarseClass, intFilterSepClass_eq_coarseClass]
  exact disjoint_coarseClassSepStateSet α (P_II_pinv L)
    (fun heq => hne ((typeIII_pinvOrderIso L).injective heq))

theorem iUnion_intFilterUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] :
    (⋃ pF : IntPartFilter (Fintype.card L), IntFilterUncorrClass α pF) = FullStateSpace α := by
  simp_rw [intFilterUncorrClass_eq_coarseClass]
  have himg :
      (⋃ pF : IntPartFilter (Fintype.card L),
          CoarseClassUncorrStateSet α (P_II_pinv L) (typeIII_pinvOrderIso L pF)) =
        ⋃ u : NonemptyUpperSet (P_II_pinv L), CoarseClassUncorrStateSet α (P_II_pinv L) u := by
    ext ρ
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨pF, hp⟩ => ⟨typeIII_pinvOrderIso L pF, hp⟩,
      fun ⟨u, hu⟩ => ⟨(typeIII_pinvOrderIso L).symm u, by simpa using hu⟩⟩
  rw [himg]
  exact iUnion_coarseClassUncorrStateSet α (top_mem_P_II_pinv L)

theorem iUnion_intFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] :
    (⋃ pF : IntPartFilter (Fintype.card L), IntFilterSepClass α pF) = FullStateSpace α := by
  simp_rw [intFilterSepClass_eq_coarseClass]
  have himg :
      (⋃ pF : IntPartFilter (Fintype.card L),
          CoarseClassSepStateSet α (P_II_pinv L) (typeIII_pinvOrderIso L pF)) =
        ⋃ u : NonemptyUpperSet (P_II_pinv L), CoarseClassSepStateSet α (P_II_pinv L) u := by
    ext ρ
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨pF, hp⟩ => ⟨typeIII_pinvOrderIso L pF, hp⟩,
      fun ⟨u, hu⟩ => ⟨(typeIII_pinvOrderIso L).symm u, by simpa using hu⟩⟩
  rw [himg]
  exact iUnion_coarseClassSepStateSet α (top_mem_P_II_pinv L)

theorem le_of_lo_intFilterUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {qF pF : IntPartFilter (Fintype.card L)} {ρ : H_L α}
    (hρ : ρ ∈ IntFilterUncorrClass α qF)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    (hΦρ : Φ ρ ∈ IntFilterUncorrClass α pF) :
    qF ≤ pF := by
  rw [intFilterUncorrClass_eq_coarseClass] at hρ hΦρ
  exact (typeIII_pinvOrderIso L).map_rel_iff.mp
    (le_of_lo_coarseClassUncorrStateSet α (P_II_pinv L) hρ hΦ hΦρ)

theorem le_of_locc_intFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {qF pF : IntPartFilter (Fintype.card L)} {ρ : H_L α}
    (hρ : ρ ∈ IntFilterSepClass α qF)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    (hΦρ : Φ ρ ∈ IntFilterSepClass α pF) :
    qF ≤ pF := by
  rw [intFilterSepClass_eq_coarseClass] at hρ hΦρ
  exact (typeIII_pinvOrderIso L).map_rel_iff.mp
    (le_of_locc_coarseClassSepStateSet α (P_II_pinv L) hρ hΦ hΦρ)

theorem le_of_locc_postState_intFilterSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {qF pF : IntPartFilter (Fintype.card L)} {ρ : H_L α}
    (hρ : ρ ∈ IntFilterSepClass α qF) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ) (ω : Ω)
    (hpost : ℰ.postState ω ρ ∈ IntFilterSepClass α pF) :
    qF ≤ pF := by
  rw [intFilterSepClass_eq_coarseClass] at hρ hpost
  exact (typeIII_pinvOrderIso L).map_rel_iff.mp
    (le_of_locc_postState_coarseClassSepStateSet α (P_II_pinv L) hρ hℰ ω hpost)

/-! ### Section 4: Unitary Subsystem-Permutation Channels and Invariance of `P_II_pinv` -/

/-- Index-type bijection `(L → A) ≃ (L → A)` permuting elementary subsystems by `σ : Equiv.Perm L`
so that `(sitePermEquiv L A σ f) (σ i) = f i`, i.e., `sitePermEquiv L A σ f j = f (σ⁻¹ j)`. -/
def sitePermEquiv (L A : Type*) (σ : Equiv.Perm L) : (L → A) ≃ (L → A) where
  toFun f j := f (σ⁻¹ j)
  invFun f i := f (σ i)
  left_inv f := funext fun i => by simp
  right_inv f := funext fun j => by simp

/-- Global unitary swap quantum channel `sitePermChannel L A σ` permuting elementary subsystems
according to `σ : Equiv.Perm L` on a homogeneous multipartite system `∀ _ : L, A`. -/
def sitePermChannel (L A : Type*) [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm L) : QuantumChannel (L → A) (L → A) :=
  QuantumChannel.ofKraus (κ := Unit)
    (fun _ => Matrix.of fun p q => if p = sitePermEquiv L A σ q then (1 : ℂ) else 0) (by
      ext a b
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (sitePermEquiv L A σ a)]
      · by_cases hab : a = b
        · subst hab; simp
        · simp [hab, (sitePermEquiv L A σ).injective.ne hab]
      · intro r _ hr
        simp [hr]
      · simp)

@[simp]
theorem sitePermChannel_apply (L A : Type*) [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ =
      ρ.submatrix (sitePermEquiv L A σ).symm (sitePermEquiv L A σ).symm := by
  dsimp only [sitePermChannel]
  rw [QuantumChannel.ofKraus_apply]
  ext p q
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.mul_apply,
    conjTranspose_apply, Matrix.of_apply, submatrix_apply]
  rw [Finset.sum_eq_single ((sitePermEquiv L A σ).symm q)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single ((sitePermEquiv L A σ).symm p)]
    · simp
    · intro r _ hr
      have hne : p ≠ sitePermEquiv L A σ r := fun h =>
        hr (((sitePermEquiv L A σ).symm_apply_eq.mpr h).symm)
      simp [hne]
    · simp
  · intro s _ hs
    have hne : q ≠ sitePermEquiv L A σ s := fun h =>
      hs (((sitePermEquiv L A σ).symm_apply_eq.mpr h).symm)
    simp [hne]
  · simp

@[simp]
theorem sitePermChannel_one (L A : Type*) [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] :
    sitePermChannel L A (1 : Equiv.Perm L) = QuantumChannel.id (L → A) := by
  ext ρ p q
  rw [sitePermChannel_apply, QuantumChannel.id_apply, submatrix_apply]
  rfl

theorem sitePermChannel_mul (L A : Type*) [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ τ : Equiv.Perm L) (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A (σ * τ) ρ = sitePermChannel L A σ (sitePermChannel L A τ ρ) := by
  ext p q
  simp only [sitePermChannel_apply, submatrix_apply, sitePermEquiv, Equiv.coe_fn_symm_mk,
    Equiv.Perm.mul_apply]

/-- Index-type bijection between functions on `X.map σ` and functions on `X`. -/
def permBlockEquiv {L A : Type*} [Fintype L] [DecidableEq L]
    (σ : Equiv.Perm L) (ξ : SetPart L) (X : ξ.parts) :
    (∀ _ : (X.1.map σ.toEmbedding), A) ≃ (∀ _ : X.1, A) where
  toFun f i := f ⟨σ i.1, Finset.mem_map_of_mem _ i.2⟩
  invFun g j :=
    g ⟨σ⁻¹ j.1, by
      obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp j.2
      rw [← hkj]; simp [hk]⟩
  left_inv f := funext fun ⟨j, hj⟩ => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    simp
  right_inv g := funext fun ⟨k, hk⟩ => by simp

/-- Action of `sitePermChannel` on a `ξ`-tensor product yields a `(permSetPart σ ξ)`-tensor product.
-/
theorem sitePermChannel_partitionTensor {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (ξ : SetPart L)
    (ρs : ∀ X : ξ.parts, H_X (fun _ : L => A) X.1) :
    sitePermChannel L A σ (partitionTensor (fun _ : L => A) ξ ρs) =
      partitionTensor (fun _ : L => A) (permSetPart σ ξ) fun Y : (permSetPart σ ξ).parts =>
        let X₀ : ξ.parts :=
          ⟨Classical.choose ((mem_parts_permSetPart_iff σ ξ).mp Y.2),
            (Classical.choose_spec ((mem_parts_permSetPart_iff σ ξ).mp Y.2)).1⟩
        let hXY : X₀.1.map σ.toEmbedding = Y.1 :=
          (Classical.choose_spec ((mem_parts_permSetPart_iff σ ξ).mp Y.2)).2
        (ρs X₀).submatrix
          (fun u => permBlockEquiv σ ξ X₀ (fun i => u ⟨i.1, hXY ▸ i.2⟩))
          (fun u => permBlockEquiv σ ξ X₀ (fun i => u ⟨i.1, hXY ▸ i.2⟩)) := by
  classical
  let e : ξ.parts ≃ (permSetPart σ ξ).parts :=
    { toFun := fun X => ⟨X.1.map σ.toEmbedding,
        (mem_parts_permSetPart_iff σ ξ).mpr ⟨X.1, X.2, rfl⟩⟩
      invFun := fun Y => ⟨Classical.choose ((mem_parts_permSetPart_iff σ ξ).mp Y.2),
        (Classical.choose_spec ((mem_parts_permSetPart_iff σ ξ).mp Y.2)).1⟩
      left_inv := fun X => Subtype.ext <| by
        have hspec := Classical.choose_spec
          ((mem_parts_permSetPart_iff σ ξ).mp
            (mem_parts_permSetPart_iff σ ξ |>.mpr ⟨X.1, X.2, rfl⟩))
        exact Finset.map_injective σ.toEmbedding hspec.2
      right_inv := fun Y => Subtype.ext
        (Classical.choose_spec ((mem_parts_permSetPart_iff σ ξ).mp Y.2)).2 }
  ext p q
  rw [sitePermChannel_apply, submatrix_apply, partitionTensor_apply, partitionTensor_apply]
  refine Finset.prod_bij (fun X _ => e X) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => e.injective h)
    (fun Y _ => ⟨e.symm Y, Finset.mem_univ _, e.apply_symm_apply Y⟩) ?_
  intro X _
  have hspec := Classical.choose_spec ((mem_parts_permSetPart_iff σ ξ).mp (e X).2)
  have hXeq :
      (⟨Classical.choose ((mem_parts_permSetPart_iff σ ξ).mp (e X).2), hspec.1⟩ : ξ.parts) = X :=
    Subtype.ext (Finset.map_injective σ.toEmbedding hspec.2)
  dsimp only [submatrix_apply, permBlockEquiv, Equiv.coe_fn_mk]
  have hterm :
      ∀ (Y : ξ.parts) (hY : X = Y) (hXY : Y.1.map σ.toEmbedding = (e X).1),
        ρs X (fun i => (sitePermEquiv L A σ).symm p i.1)
            (fun i => (sitePermEquiv L A σ).symm q i.1) =
          ρs Y
            (fun i => (fun j : (e X).1 => p j.1) ⟨σ i.1, hXY ▸ Finset.mem_map_of_mem _ i.2⟩)
            (fun i => (fun j : (e X).1 => q j.1) ⟨σ i.1, hXY ▸ Finset.mem_map_of_mem _ i.2⟩) := by
    intro Y hY _
    subst hY
    rfl
  exact hterm ⟨Classical.choose ((mem_parts_permSetPart_iff σ ξ).mp (e X).2), hspec.1⟩
    hXeq.symm hspec.2

/-- Subsystem permutation covariance of `XiUncorrStateSet`:
`sitePermChannel L A σ ρ ∈ XiUncorrStateSet _ (permSetPart σ ξ) ↔ ρ ∈ XiUncorrStateSet _ ξ`. -/
theorem sitePermChannel_mem_xiUncorrStateSet_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (ξ : SetPart L)
    (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ ∈ XiUncorrStateSet (fun _ : L => A) (permSetPart σ ξ) ↔
      ρ ∈ XiUncorrStateSet (fun _ : L => A) ξ := by
  classical
  let permBlock (ξ₀ : SetPart L) (τ : Equiv.Perm L) (Y : (permSetPart τ ξ₀).parts) :
      (∀ _ : Y.1, A) ≃
        (∀ _ : (⟨Classical.choose ((mem_parts_permSetPart_iff τ ξ₀).mp Y.2),
          (Classical.choose_spec ((mem_parts_permSetPart_iff τ ξ₀).mp Y.2)).1⟩ :
            ξ₀.parts).1, A) :=
    let X₀ : ξ₀.parts :=
      ⟨Classical.choose ((mem_parts_permSetPart_iff τ ξ₀).mp Y.2),
        (Classical.choose_spec ((mem_parts_permSetPart_iff τ ξ₀).mp Y.2)).1⟩
    let hXY : X₀.1.map τ.toEmbedding = Y.1 :=
      (Classical.choose_spec ((mem_parts_permSetPart_iff τ ξ₀).mp Y.2)).2
    { toFun := fun u => permBlockEquiv τ ξ₀ X₀ (fun i => u ⟨i.1, hXY ▸ i.2⟩)
      invFun := fun v j =>
        (permBlockEquiv τ ξ₀ X₀).symm v ⟨j.1, hXY.symm ▸ j.2⟩
      left_inv := fun u => funext fun ⟨j, hj⟩ => by
        have h := congrFun ((permBlockEquiv τ ξ₀ X₀).left_inv (fun i => u ⟨i.1, hXY ▸ i.2⟩))
          ⟨j, hXY.symm ▸ hj⟩
        exact h
      right_inv := fun v => funext fun ⟨j, hj⟩ =>
        congrFun ((permBlockEquiv τ ξ₀ X₀).right_inv v) ⟨j, hj⟩ }
  constructor
  · intro h
    have hinv : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) ∈
        XiUncorrStateSet (fun _ : L => A) (permSetPart σ⁻¹ (permSetPart σ ξ)) := by
      rcases h with ⟨τs, hτs, hpt⟩
      rw [hpt, sitePermChannel_partitionTensor]
      refine ⟨_, fun Y => ?_, rfl⟩
      exact (isDensityMatrix_submatrix_equiv (permBlock (permSetPart σ ξ) σ⁻¹ Y)).mpr (hτs _)
    have h1 : permSetPart σ⁻¹ (permSetPart σ ξ) = ξ := by
      rw [← permSetPart_mul, inv_mul_cancel, permSetPart_one]
    have h2 : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) = ρ := by
      rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
    rwa [h1, h2] at hinv
  · rintro ⟨σs, hσs, rfl⟩
    rw [sitePermChannel_partitionTensor]
    refine ⟨_, fun Y => ?_, rfl⟩
    exact (isDensityMatrix_submatrix_equiv (permBlock ξ σ Y)).mpr (hσs _)

/-- Subsystem permutation covariance of `XiSepStateSet`:
`sitePermChannel L A σ ρ ∈ XiSepStateSet _ (permSetPart σ ξ) ↔ ρ ∈ XiSepStateSet _ ξ`. -/
theorem sitePermChannel_mem_xiSepStateSet_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (ξ : SetPart L)
    (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ ∈ XiSepStateSet (fun _ : L => A) (permSetPart σ ξ) ↔
      ρ ∈ XiSepStateSet (fun _ : L => A) ξ := by
  have himg_conv (τ : Equiv.Perm L) (ξ' : SetPart L) :
      Set.MapsTo (sitePermChannel L A τ)
        (XiSepStateSet (fun _ : L => A) ξ')
        (XiSepStateSet (fun _ : L => A) (permSetPart τ ξ')) := by
    let Lmap : H_L (fun _ : L => A) →ₗ[ℝ] H_L (fun _ : L => A) :=
      (sitePermChannel L A τ).toLinearMap.restrictScalars ℝ
    have himg :
        Lmap '' XiUncorrStateSet (fun _ : L => A) ξ' ⊆
          XiUncorrStateSet (fun _ : L => A) (permSetPart τ ξ') := by
      rintro _ ⟨ω, hω, rfl⟩
      exact (sitePermChannel_mem_xiUncorrStateSet_iff τ ξ' ω).mpr hω
    intro ω hω
    have hmem : Lmap ω ∈ Lmap '' convexHull ℝ (XiUncorrStateSet (fun _ : L => A) ξ') :=
      ⟨ω, hω, rfl⟩
    change sitePermChannel L A τ ω ∈ convexHull ℝ (XiUncorrStateSet _ (permSetPart τ ξ'))
    rw [Lmap.image_convexHull] at hmem
    exact convexHull_mono himg hmem
  constructor
  · intro h
    have hinv : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) ∈
        XiSepStateSet (fun _ : L => A) (permSetPart σ⁻¹ (permSetPart σ ξ)) :=
      himg_conv σ⁻¹ (permSetPart σ ξ) h
    have h1 : permSetPart σ⁻¹ (permSetPart σ ξ) = ξ := by
      rw [← permSetPart_mul, inv_mul_cancel, permSetPart_one]
    have h2 : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) = ρ := by
      rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
    rwa [h1, h2] at hinv
  · intro h
    exact himg_conv σ ξ h

/-- Subsystem permutation invariance characterization of `P_II_pinv L` (Section 4):
assuming `Nontrivial A`, a set-partition ideal `ξI : SetPartIdeal L` belongs to
`P_II_pinv L` if and only if `XiIdealUncorrStateSet (fun _ : L => A) ξI` is invariant under all
subsystem permutation channels `sitePermChannel L A σ`. -/
theorem mem_P_II_pinv_iff_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nontrivial A] (ξI : SetPartIdeal L) :
    ξI ∈ P_II_pinv L ↔
      ∀ (σ : Equiv.Perm L) (ρ : H_L (fun _ : L => A)),
        ρ ∈ XiIdealUncorrStateSet (fun _ : L => A) ξI →
          sitePermChannel L A σ ρ ∈ XiIdealUncorrStateSet (fun _ : L => A) ξI := by
  classical
  rw [mem_range_embedII_iff_permInvariant]
  constructor
  · intro hperm σ ρ hρ
    obtain ⟨ξ, hξ, hρ_ξ⟩ := (mem_xiIdealUncorrStateSet_iff (fun _ : L => A) ξI).mp hρ
    exact (mem_xiIdealUncorrStateSet_iff (fun _ : L => A) ξI).mpr
      ⟨permSetPart σ ξ, hperm σ ξ hξ,
        (sitePermChannel_mem_xiUncorrStateSet_iff σ ξ ρ).mpr hρ_ξ⟩
  · intro hinv σ ξ hξ
    let pair := exists_pair_ne A
    let a₀ : L → A := fun _ => Classical.choose pair
    let a₁ : L → A := fun _ => Classical.choose (Classical.choose_spec pair)
    have ha : ∀ i : L, a₀ i ≠ a₁ i := fun _ =>
      Classical.choose_spec (Classical.choose_spec pair)
    let π := blockGHZProductState (fun _ : L => A) a₀ a₁ ξ
    have hπ_mem : π ∈ XiIdealUncorrStateSet (fun _ : L => A) ξI :=
      (mem_xiIdealUncorrStateSet_iff _ ξI).mpr
        ⟨ξ, hξ, (isPureState_and_mem_blockGHZProductState (fun _ : L => A) ha ξ).2⟩
    have hperm_mem := hinv σ π hπ_mem
    obtain ⟨υ, hυ, hperm_υ⟩ := (mem_xiIdealUncorrStateSet_iff _ ξI).mp hperm_mem
    have hπ_υ : π ∈ XiUncorrStateSet (fun _ : L => A) (permSetPart σ⁻¹ υ) := by
      have h1 : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ π) = π := by
        rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
      rw [← h1]
      exact (sitePermChannel_mem_xiUncorrStateSet_iff σ⁻¹ υ _).mpr hperm_υ
    have hle : ξ ≤ permSetPart σ⁻¹ υ :=
      le_of_blockGHZProductState_mem_xiUncorrStateSet (fun _ : L => A) ha hπ_υ
    have hle' : permSetPart σ ξ ≤ υ := by
      have := (permSetPart_le_iff σ ξ (permSetPart σ⁻¹ υ)).mpr hle
      simpa [← permSetPart_mul] using this
    exact ξI.lower hle' hυ

/-- Subsystem permutation invariance characterization of `P_II_pinv L` via separable state sets
`XiIdealSepStateSet (fun _ : L => A) ξI` (Section 4). -/
theorem mem_P_II_pinv_iff_sitePermChannel_sep {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nontrivial A] (ξI : SetPartIdeal L) :
    ξI ∈ P_II_pinv L ↔
      ∀ (σ : Equiv.Perm L) (ρ : H_L (fun _ : L => A)),
        ρ ∈ XiIdealSepStateSet (fun _ : L => A) ξI →
          sitePermChannel L A σ ρ ∈ XiIdealSepStateSet (fun _ : L => A) ξI := by
  classical
  constructor
  · intro hmem σ ρ hρ
    rw [mem_range_embedII_iff_permInvariant] at hmem
    let Lmap : H_L (fun _ : L => A) →ₗ[ℝ] H_L (fun _ : L => A) :=
      (sitePermChannel L A σ).toLinearMap.restrictScalars ℝ
    have himg :
        Lmap '' XiIdealUncorrStateSet (fun _ : L => A) ξI ⊆
          XiIdealUncorrStateSet (fun _ : L => A) ξI := by
      rintro _ ⟨ω, hω, rfl⟩
      obtain ⟨ξ, hξ, hω_ξ⟩ := (mem_xiIdealUncorrStateSet_iff (fun _ : L => A) ξI).mp hω
      exact (mem_xiIdealUncorrStateSet_iff (fun _ : L => A) ξI).mpr
        ⟨permSetPart σ ξ, hmem σ ξ hξ,
          (sitePermChannel_mem_xiUncorrStateSet_iff σ ξ ω).mpr hω_ξ⟩
    have hmem_img : Lmap ρ ∈ Lmap '' convexHull ℝ (XiIdealUncorrStateSet (fun _ : L => A) ξI) :=
      ⟨ρ, hρ, rfl⟩
    change sitePermChannel L A σ ρ ∈ convexHull ℝ (XiIdealUncorrStateSet _ ξI)
    rw [Lmap.image_convexHull] at hmem_img
    exact convexHull_mono himg hmem_img
  · intro hinv
    rw [mem_range_embedII_iff_permInvariant]
    intro σ ξ hξ
    let pair := exists_pair_ne A
    let a₀ : L → A := fun _ => Classical.choose pair
    let a₁ : L → A := fun _ => Classical.choose (Classical.choose_spec pair)
    have ha : ∀ i : L, a₀ i ≠ a₁ i := fun _ =>
      Classical.choose_spec (Classical.choose_spec pair)
    let π := blockGHZProductState (fun _ : L => A) a₀ a₁ ξ
    have hπ_mem : π ∈ XiIdealSepStateSet (fun _ : L => A) ξI :=
      xiIdealUncorrStateSet_subset_xiIdealSepStateSet (fun _ : L => A) ξI
        ((mem_xiIdealUncorrStateSet_iff _ ξI).mpr
          ⟨ξ, hξ, (isPureState_and_mem_blockGHZProductState (fun _ : L => A) ha ξ).2⟩)
    have hperm_mem := hinv σ π hπ_mem
    have hperm_pure : IsPureState (sitePermChannel L A σ π) := by
      have hpure_inv : IsPureState π :=
        (isPureState_and_mem_blockGHZProductState (fun _ : L => A) ha ξ).1
      refine ⟨(sitePermChannel L A σ).isDensityMatrix_map hpure_inv.isDensityMatrix, ?_⟩
      ext a b
      simp only [sitePermChannel_apply, Matrix.mul_apply, submatrix_apply]
      calc (∑ i : L → A,
              π ((sitePermEquiv L A σ).symm a) ((sitePermEquiv L A σ).symm i) *
                π ((sitePermEquiv L A σ).symm i) ((sitePermEquiv L A σ).symm b))
          = ∑ j : L → A,
              π ((sitePermEquiv L A σ).symm a) j * π j ((sitePermEquiv L A σ).symm b) :=
            Equiv.sum_comp (sitePermEquiv L A σ).symm fun j =>
              π ((sitePermEquiv L A σ).symm a) j * π j ((sitePermEquiv L A σ).symm b)
        _ = π ((sitePermEquiv L A σ).symm a) ((sitePermEquiv L A σ).symm b) :=
            congr_fun₂ hpure_inv.mul_self
              ((sitePermEquiv L A σ).symm a) ((sitePermEquiv L A σ).symm b)
    rw [xiIdealSepStateSet_def,
      isPureState_mem_convexHull_iff (xiIdealUncorrStateSet_subset_fullStateSpace _ ξI)
        hperm_pure,
      mem_xiIdealUncorrStateSet_iff] at hperm_mem
    obtain ⟨υ, hυ, hperm_υ⟩ := hperm_mem
    have hπ_υ : π ∈ XiUncorrStateSet (fun _ : L => A) (permSetPart σ⁻¹ υ) := by
      have h1 : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ π) = π := by
        rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
      rw [← h1]
      exact (sitePermChannel_mem_xiUncorrStateSet_iff σ⁻¹ υ _).mpr hperm_υ
    have hle : ξ ≤ permSetPart σ⁻¹ υ :=
      le_of_blockGHZProductState_mem_xiUncorrStateSet (fun _ : L => A) ha hπ_υ
    have hle' : permSetPart σ ξ ≤ υ := by
      have := (permSetPart_le_iff σ ξ (permSetPart σ⁻¹ υ)).mpr hle
      simpa [← permSetPart_mul] using this
    exact ξI.lower hle' hυ

/-- Subsystem permutation invariance of `intPartCorrelation`, `intPartEntanglement`,
`intIdealCorrelation`, and `intIdealEntanglement` on homogeneous systems `H_L (fun _ => A)`. -/
theorem intPartCorrelation_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm L) (p : IntPart (Fintype.card L)) (ρ : H_L (fun _ : L => A)) :
    intPartCorrelation (fun _ : L => A) p (sitePermChannel L A σ ρ) =
      intPartCorrelation (fun _ : L => A) p ρ := by
  classical
  have hset :
      (fun M : H_L (fun _ : L => A) => sitePermChannel L A σ M) ''
          IntPartUncorrStateSet (fun _ : L => A) p =
        IntPartUncorrStateSet (fun _ : L => A) p := by
    ext τ
    simp only [Set.mem_image, mem_intPartUncorrStateSet_iff]
    constructor
    · rintro ⟨ω, ⟨ξ, hξ, hω⟩, rfl⟩
      exact ⟨permSetPart σ ξ, (setPartType_permSetPart σ ξ).trans hξ,
        (sitePermChannel_mem_xiUncorrStateSet_iff σ ξ ω).mpr hω⟩
    · rintro ⟨ξ, hξ, hτ⟩
      refine ⟨sitePermChannel L A σ⁻¹ τ, ⟨permSetPart σ⁻¹ ξ,
        (setPartType_permSetPart σ⁻¹ ξ).trans hξ,
        (sitePermChannel_mem_xiUncorrStateSet_iff σ⁻¹ ξ τ).mpr hτ⟩, ?_⟩
      rw [← sitePermChannel_mul, mul_inv_cancel, sitePermChannel_one, QuantumChannel.id_apply]
  have hrel (ω : H_L (fun _ : L => A)) :
      Matrix.relativeEntropy (sitePermChannel L A σ ρ) (sitePermChannel L A σ ω) =
        Matrix.relativeEntropy ρ ω := by
    simp only [sitePermChannel_apply]
    exact relativeEntropy_submatrix_equiv (sitePermEquiv L A σ).symm ρ ω
  rw [intPartCorrelation_def, intPartCorrelation_def, relEntInf_def, relEntInf_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω, hω, hd⟩
    have hω' : ω ∈ (fun M => sitePermChannel L A σ M) '' IntPartUncorrStateSet (fun _ => A) p :=
      hset.symm ▸ hω
    obtain ⟨ω₀, hω₀, rfl⟩ := hω'
    exact ⟨ω₀, hω₀, (hrel ω₀).symm.trans hd⟩
  · rintro ⟨ω₀, hω₀, hd⟩
    exact ⟨sitePermChannel L A σ ω₀,
      hset ▸ ⟨ω₀, hω₀, rfl⟩, (hrel ω₀).trans hd⟩

private lemma isPureState_sitePermChannel_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (π : H_L (fun _ : L => A)) :
    IsPureState (sitePermChannel L A σ π) ↔ IsPureState π := by
  simp only [sitePermChannel_apply, isPureState_def, isDensityMatrix_submatrix_equiv]
  constructor
  · rintro ⟨hdm, hidem⟩
    refine ⟨hdm, ?_⟩
    have h1 := congrArg (fun M => M.submatrix (sitePermEquiv L A σ) (sitePermEquiv L A σ)) hidem
    have heq :
        (π.submatrix (sitePermEquiv L A σ).symm (sitePermEquiv L A σ).symm *
          π.submatrix (sitePermEquiv L A σ).symm (sitePermEquiv L A σ).symm).submatrix
            (sitePermEquiv L A σ) (sitePermEquiv L A σ) = π * π := by
      ext a b
      simp only [submatrix_apply, Matrix.mul_apply]
      refine Equiv.sum_comp (sitePermEquiv L A σ) _ |>.symm.trans ?_
      simp
    have heq2 :
        (π.submatrix (sitePermEquiv L A σ).symm (sitePermEquiv L A σ).symm).submatrix
            (sitePermEquiv L A σ) (sitePermEquiv L A σ) = π := by
      ext a b; simp
    rwa [heq, heq2] at h1
  · rintro ⟨hdm, hidem⟩
    refine ⟨hdm, ?_⟩
    ext a b
    simp only [submatrix_apply, Matrix.mul_apply]
    calc (∑ i : L → A,
            π ((sitePermEquiv L A σ).symm a) ((sitePermEquiv L A σ).symm i) *
              π ((sitePermEquiv L A σ).symm i) ((sitePermEquiv L A σ).symm b))
        = ∑ j : L → A,
            π ((sitePermEquiv L A σ).symm a) j * π j ((sitePermEquiv L A σ).symm b) :=
          Equiv.sum_comp (sitePermEquiv L A σ).symm fun j =>
            π ((sitePermEquiv L A σ).symm a) j * π j ((sitePermEquiv L A σ).symm b)
      _ = π ((sitePermEquiv L A σ).symm a) ((sitePermEquiv L A σ).symm b) :=
          congr_fun₂ hidem ((sitePermEquiv L A σ).symm a) ((sitePermEquiv L A σ).symm b)

private lemma convexRoof_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L)
    (f : H_L (fun _ : L => A) → ℝ)
    (hf : ∀ (τ : Equiv.Perm L) (π : H_L (fun _ : L => A)),
      f (sitePermChannel L A τ π) = f π)
    (ρ : H_L (fun _ : L => A)) :
    convexRoof f (sitePermChannel L A σ ρ) = convexRoof f ρ := by
  classical
  have hval :
      pureDecompositionValues f (sitePermChannel L A σ ρ) = pureDecompositionValues f ρ := by
    ext v
    constructor
    · rintro ⟨N, w, π, hw_nn, hw_sum, hπ, hcomb, rfl⟩
      refine ⟨N, w, fun j => sitePermChannel L A σ⁻¹ (π j), hw_nn, hw_sum,
        fun j => (isPureState_sitePermChannel_iff σ _).mp ?_, ?_, ?_⟩
      · have h1 : sitePermChannel L A σ (sitePermChannel L A σ⁻¹ (π j)) = π j := by
          rw [← sitePermChannel_mul, mul_inv_cancel, sitePermChannel_one, QuantumChannel.id_apply]
        rw [h1]
        exact hπ j
      · have hlin :
            ∑ j : Fin N, w j • sitePermChannel L A σ⁻¹ (π j) =
              sitePermChannel L A σ⁻¹ (∑ j : Fin N, w j • π j) := by
          ext a b
          simp only [sitePermChannel_apply, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
            Complex.real_smul]
        rw [hlin, hcomb, ← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one,
          QuantumChannel.id_apply]
      · exact Finset.sum_congr rfl fun j _ => by rw [hf]
    · rintro ⟨N, w, π, hw_nn, hw_sum, hπ, hcomb, rfl⟩
      refine ⟨N, w, fun j => sitePermChannel L A σ (π j), hw_nn, hw_sum,
        fun j => (isPureState_sitePermChannel_iff σ _).mpr (hπ j), ?_, ?_⟩
      · have hlin :
            ∑ j : Fin N, w j • sitePermChannel L A σ (π j) =
              sitePermChannel L A σ (∑ j : Fin N, w j • π j) := by
          ext a b
          simp only [sitePermChannel_apply, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
            Complex.real_smul]
        rw [hlin, hcomb]
      · exact Finset.sum_congr rfl fun j _ => by rw [hf]
  rw [convexRoof_def, convexRoof_def, hval]

theorem intPartEntanglement_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm L) (p : IntPart (Fintype.card L)) (ρ : H_L (fun _ : L => A)) :
    intPartEntanglement (fun _ : L => A) p (sitePermChannel L A σ ρ) =
      intPartEntanglement (fun _ : L => A) p ρ :=
  convexRoof_sitePermChannel σ (intPartCorrelation (fun _ : L => A) p)
    (fun τ π => intPartCorrelation_sitePermChannel τ p π) ρ

theorem intIdealCorrelation_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm L) (pI : IntPartIdeal (Fintype.card L)) (ρ : H_L (fun _ : L => A)) :
    intIdealCorrelation (fun _ : L => A) pI (sitePermChannel L A σ ρ) =
      intIdealCorrelation (fun _ : L => A) pI ρ := by
  classical
  have hset :
      (fun M : H_L (fun _ : L => A) => sitePermChannel L A σ M) ''
          IntIdealUncorrStateSet (fun _ : L => A) pI =
        IntIdealUncorrStateSet (fun _ : L => A) pI := by
    ext τ
    simp only [Set.mem_image, mem_intIdealUncorrStateSet_iff]
    constructor
    · rintro ⟨ω, ⟨ξ, hξ, hω⟩, rfl⟩
      exact ⟨permSetPart σ ξ, by simpa using hξ,
        (sitePermChannel_mem_xiUncorrStateSet_iff σ ξ ω).mpr hω⟩
    · rintro ⟨ξ, hξ, hτ⟩
      refine ⟨sitePermChannel L A σ⁻¹ τ, ⟨permSetPart σ⁻¹ ξ, by simpa using hξ,
        (sitePermChannel_mem_xiUncorrStateSet_iff σ⁻¹ ξ τ).mpr hτ⟩, ?_⟩
      rw [← sitePermChannel_mul, mul_inv_cancel, sitePermChannel_one, QuantumChannel.id_apply]
  have hrel (ω : H_L (fun _ : L => A)) :
      Matrix.relativeEntropy (sitePermChannel L A σ ρ) (sitePermChannel L A σ ω) =
        Matrix.relativeEntropy ρ ω := by
    simp only [sitePermChannel_apply]
    exact relativeEntropy_submatrix_equiv (sitePermEquiv L A σ).symm ρ ω
  rw [intIdealCorrelation_def, intIdealCorrelation_def, relEntInf_def, relEntInf_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω, hω, hd⟩
    have hω' : ω ∈ (fun M => sitePermChannel L A σ M) '' IntIdealUncorrStateSet (fun _ => A) pI :=
      hset.symm ▸ hω
    obtain ⟨ω₀, hω₀, rfl⟩ := hω'
    exact ⟨ω₀, hω₀, (hrel ω₀).symm.trans hd⟩
  · rintro ⟨ω₀, hω₀, hd⟩
    exact ⟨sitePermChannel L A σ ω₀,
      hset ▸ ⟨ω₀, hω₀, rfl⟩, (hrel ω₀).trans hd⟩

theorem intIdealEntanglement_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm L) (pI : IntPartIdeal (Fintype.card L)) (ρ : H_L (fun _ : L => A)) :
    intIdealEntanglement (fun _ : L => A) pI (sitePermChannel L A σ ρ) =
      intIdealEntanglement (fun _ : L => A) pI ρ :=
  convexRoof_sitePermChannel σ (intIdealCorrelation (fun _ : L => A) pI)
    (fun τ π => intIdealCorrelation_sitePermChannel τ pI π) ρ

end PermutationInvariant

end Papers.arxiv_1906_10798
