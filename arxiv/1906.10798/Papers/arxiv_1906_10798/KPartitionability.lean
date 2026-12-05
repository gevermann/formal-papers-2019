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

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_1906_10798.CorrelationMeasuresI
public import Papers.arxiv_1906_10798.CorrelationMeasuresII
public import Papers.arxiv_1906_10798.LevelIStates
public import Papers.arxiv_1906_10798.LocalOperations
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.PermutationInvariantStates
public import Papers.arxiv_1906_10798.PosetCoarsening
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.QuantumDataProcessing
public import Papers.arxiv_1906_10798.RelEntDistance
public import Papers.arxiv_1906_10798.SetPartitionIdeals
public import Papers.arxiv_1906_10798.StrictCorrelationClasses

import Mathlib.Analysis.Convex.Caratheodory

/-!
# `k`-Partitionability of Correlation, Entanglement, and Strict Classes

This module formalizes the `k`-partitionability (`k`-separability) portion of Section 5.1
of Szilárd Szalay, *"k-stretchability of entanglement, and the
duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019); `arXiv:1906.10798`):

- State sets `KPartUncorrStateSet α k` (Eq. (40a)) and `KPartSepStateSet α k`
  (Eq. (40c)), mixture characterization, compactness, convexity, `LO`/`LOCC` closure,
  `sitePermChannel` invariance, boundary identities (`k = 1`, `k > |L|`), and order embeddings
  Eq. (41a), Eq. (41c).
- Measures `kPartCorrelation α k` (Eq. (42a)) and `kPartEntanglement α k`
  (Eq. (42c)), minimum over `|ξ| ≥ k`, nonnegativity, pure-state coincidence,
  faithfulness, `LO`/strong-`LOCC` monotonicity, convexity, `sitePermChannel` invariance, and
  chain monotonicity Eq. (43a), Eq. (43c).
- Strict classes `KPartStrictUncorrClass` and `KPartStrictSepClass` over `kPartIdealSubposet L`,
  set-difference forms `\mathcal{D}_{k\text{-part}} \setminus \mathcal{D}_{(k+1)\text{-part}}`,
  disjointness, exact state-space partitions, and `LO`/selective-`LOCC` conversion hierarchies.

## Main declarations

- `KPartUncorrStateSet`, `KPartSepStateSet`, `mem_kPartUncorrStateSet_iff`,
  `mem_kPartSepStateSet_iff_mixture`, `kPartUncorrStateSet_subset_iff`,
  `kPartSepStateSet_subset_iff`: `k`-partitionably uncorrelated and separable states.
- `kPartCorrelation`, `kPartEntanglement`, `isLeast_kPartCorrelation`,
  `kPartCorrelation_eq_zero_iff`, `kPartEntanglement_eq_zero_iff`, `kPartCorrelation_lo_le`,
  `kPartEntanglement_strong_monotonicity`, `kPartCorrelation_anti_iff`,
  `kPartEntanglement_anti_iff`: `k`-partitionability measures and properties.
- `kPartIdealSubposet`, `kPartChainFilter`, `KPartStrictUncorrClass`, `KPartStrictSepClass`,
  `kPartStrictUncorrClass_eq_sdiff`, `kPartStrictSepClass_eq_sdiff`,
  `disjoint_kPartStrictUncorrClass`, `disjoint_kPartStrictSepClass`,
  `iUnion_kPartStrictUncorrClass`, `iUnion_kPartStrictSepClass`,
  `le_of_lo_kPartStrictUncorrClass`, `le_of_locc_kPartStrictSepClass`: strict
  `k`-partitionability classes.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`): Section 5.1
  (Eq. (40a), Eq. (40c),
  Eq. (41a), Eq. (41c), Eq. (42a),
  Eq. (42c), Eq. (43a), Eq. (43c), Eq. (45a), Eq. (45c)).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator
open scoped Papers.arxiv_1906_10798

section KPartitionability

/-! ### `k`-Partitionably Uncorrelated and Separable State Sets (Eq. (40a),
Eq. (40c)) -/

/-- The set `\mathcal{D}_{k\text{-part unc}} :=
\mathcal{D}_{\boldsymbol{\xi}_{k\text{-part}}\text{-unc}}` of `k`-partitionably uncorrelated
states (Eq. (40a)). -/
def KPartUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) : Set (H_L α) :=
  XiIdealUncorrStateSet α (kPartSetIdeal L k)

theorem kPartUncorrStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KPartUncorrStateSet α k = XiIdealUncorrStateSet α (kPartSetIdeal L k) := rfl

@[simp]
theorem kPartUncorrStateSet_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KPartUncorrStateSet α k =
      IntIdealUncorrStateSet α (kPartNonemptyIntIdeal (Fintype.card L) k) := by
  rw [kPartUncorrStateSet_def, intIdealUncorrStateSet_eq_xiIdeal, embedII_kPartNonemptyIntIdeal]

theorem mem_kPartUncorrStateSet_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk : k ≤ Fintype.card L) {ρ : H_L α} :
    ρ ∈ KPartUncorrStateSet α k ↔
      ∃ ξ : SetPart L, k ≤ ξ.parts.card ∧ ρ ∈ XiUncorrStateSet α ξ := by
  rw [kPartUncorrStateSet_def, mem_xiIdealUncorrStateSet_iff]
  refine exists_congr fun ξ => and_congr_left fun _ => ?_
  rw [mem_kPartSetIdeal_iff hk, setPartHeight_eq_card_parts]

/-- The set `\mathcal{D}_{k\text{-part sep}} := \mathrm{Conv}(\mathcal{D}_{k\text{-part unc}})`
of `k`-partitionably separable (`k`-separable) states (Eq. (40c)). -/
def KPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) : Set (H_L α) :=
  convexHull ℝ (KPartUncorrStateSet α k)

theorem kPartSepStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KPartSepStateSet α k = convexHull ℝ (KPartUncorrStateSet α k) := rfl

@[simp]
theorem kPartSepStateSet_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KPartSepStateSet α k = XiIdealSepStateSet α (kPartSetIdeal L k) := rfl

@[simp]
theorem kPartSepStateSet_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KPartSepStateSet α k = IntIdealSepStateSet α (kPartNonemptyIntIdeal (Fintype.card L) k) := by
  rw [kPartSepStateSet_eq_xiIdeal, intIdealSepStateSet_eq_xiIdeal, embedII_kPartNonemptyIntIdeal]

theorem kPartUncorrStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KPartUncorrStateSet α k ⊆ FullStateSpace α :=
  xiIdealUncorrStateSet_subset_fullStateSpace α (kPartSetIdeal L k)

theorem kPartSepStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KPartSepStateSet α k ⊆ FullStateSpace α :=
  xiIdealSepStateSet_subset_fullStateSpace α (kPartSetIdeal L k)

theorem isCompact_kPartUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    IsCompact (KPartUncorrStateSet α k) :=
  isCompact_xiIdealUncorrStateSet α (kPartSetIdeal L k)

theorem isCompact_kPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    IsCompact (KPartSepStateSet α k) :=
  isCompact_xiIdealSepStateSet α (kPartSetIdeal L k)

theorem convex_kPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    Convex ℝ (KPartSepStateSet α k) :=
  convex_xiIdealSepStateSet α (kPartSetIdeal L k)

/-- Explicit mixture formula Eq. (40c) for `KPartSepStateSet α k`:
convex combinations of `ξ`-tensor products with `k ≤ ξ.parts.card`. -/
theorem mem_kPartSepStateSet_iff_mixture {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk : k ≤ Fintype.card L) {ρ : H_L α} :
    ρ ∈ KPartSepStateSet α k ↔
      ∃ (N : ℕ) (p : Fin N → ℝ) (ξ : Fin N → SetPart L)
        (σs : ∀ j : Fin N, ∀ X : (ξ j).parts, H_X α X.1),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, k ≤ (ξ j).parts.card) ∧
          (∀ j X, (σs j X).IsDensityMatrix) ∧
          ρ = ∑ j : Fin N, p j • partitionTensor α (ξ j) (σs j) := by
  classical
  constructor
  · intro hρ
    rw [kPartSepStateSet_def, convexHull_eq] at hρ
    obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hρ
    have hρ_eq : ρ = ∑ m ∈ s, w m • z m := by
      simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    have hpart (j : Fin (Fintype.card s)) :
        ∃ (ξj : SetPart L) (σj : ∀ X : ξj.parts, H_X α X.1),
          k ≤ ξj.parts.card ∧ (∀ X, (σj X).IsDensityMatrix) ∧
            z (e j).1 = partitionTensor α ξj σj := by
      obtain ⟨ξj, hξj, σj, hσj, hzj⟩ :=
        (mem_kPartUncorrStateSet_iff α hk).mp (hz_mem (e j).1 (e j).2)
      exact ⟨ξj, σj, hξj, hσj, hzj⟩
    choose ξ σs hkξ hdm hzeq using hpart
    refine ⟨Fintype.card s, fun j => w (e j).1, ξ, σs, fun j => hw_nn (e j).1 (e j).2,
      ?_, hkξ, hdm, ?_⟩
    · calc ∑ j : Fin (Fintype.card s), w (e j).1
          = ∑ x : s, w x.1 := Equiv.sum_comp e fun x : s => w x.1
        _ = ∑ m ∈ s, w m := Finset.sum_attach s w
        _ = 1 := hsum_w
    · rw [hρ_eq, ← Finset.sum_attach s fun m => w m • z m]
      change ∑ x : s, w x.1 • z x.1 = _
      rw [← Equiv.sum_comp e fun x : s => w x.1 • z x.1]
      exact Finset.sum_congr rfl fun j _ => by rw [hzeq j]
  · rintro ⟨N, p, ξ, σs, hp_nn, hp_sum, hkξ, hdm, rfl⟩
    refine (convex_kPartSepStateSet α k).sum_mem (fun j _ => hp_nn j) hp_sum fun j _ => ?_
    exact subset_convexHull ℝ _ ((mem_kPartUncorrStateSet_iff α hk).mpr
      ⟨ξ j, hkξ j, σs j, hdm j, rfl⟩)

theorem IsLOChannel.mapsTo_kPartUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ) :
    Set.MapsTo Φ (KPartUncorrStateSet α k) (KPartUncorrStateSet α k) :=
  hΦ.mapsTo_xiIdealUncorrStateSet α (kPartSetIdeal L k)

theorem IsLOCCInstrument.postState_mem_kPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    (ω : Ω) {ρ : H_L α} (hρ : ρ ∈ KPartSepStateSet α k) :
    ℰ.postState ω ρ ∈ KPartSepStateSet α k :=
  hℰ.postState_mem_xiIdealSepStateSet α (kPartSetIdeal L k) ω hρ

theorem IsLOCCChannel.mapsTo_kPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ) :
    Set.MapsTo Φ (KPartSepStateSet α k) (KPartSepStateSet α k) :=
  hΦ.mapsTo_xiIdealSepStateSet α (kPartSetIdeal L k)

theorem sitePermChannel_mem_kPartUncorrStateSet_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nontrivial A] (σ : Equiv.Perm L) (k : ℕ)
    (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ ∈ KPartUncorrStateSet (fun _ : L => A) k ↔
      ρ ∈ KPartUncorrStateSet (fun _ : L => A) k := by
  have hmem : kPartSetIdeal L k ∈ P_II_pinv L := ⟨kPartNonemptyIntIdeal (Fintype.card L) k,
    embedII_kPartNonemptyIntIdeal L k⟩
  constructor
  · intro h
    have h1 := (mem_P_II_pinv_iff_sitePermChannel (A := A) (kPartSetIdeal L k)).mp hmem σ⁻¹ _ h
    have hid : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) = ρ := by
      rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
    rwa [hid] at h1
  · exact (mem_P_II_pinv_iff_sitePermChannel (A := A) (kPartSetIdeal L k)).mp hmem σ ρ

theorem sitePermChannel_mem_kPartSepStateSet_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nontrivial A] (σ : Equiv.Perm L) (k : ℕ)
    (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ ∈ KPartSepStateSet (fun _ : L => A) k ↔
      ρ ∈ KPartSepStateSet (fun _ : L => A) k := by
  have hmem : kPartSetIdeal L k ∈ P_II_pinv L := ⟨kPartNonemptyIntIdeal (Fintype.card L) k,
    embedII_kPartNonemptyIntIdeal L k⟩
  constructor
  · intro h
    have h1 := (mem_P_II_pinv_iff_sitePermChannel_sep (A := A) (kPartSetIdeal L k)).mp hmem σ⁻¹ _ h
    have hid : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) = ρ := by
      rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
    rwa [hid] at h1
  · exact (mem_P_II_pinv_iff_sitePermChannel_sep (A := A) (kPartSetIdeal L k)).mp hmem σ ρ

/-- Boundary identity for `k > |L|`: `KPartUncorrStateSet α k = XiUncorrStateSet α ⊥`. -/
theorem kPartUncorrStateSet_eq_bot_of_lt {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk : Fintype.card L < k) :
    KPartUncorrStateSet α k = XiUncorrStateSet α ⊥ := by
  rw [kPartUncorrStateSet_def, kPartSetIdeal_eq_bot_of_lt hk]
  exact xiIdealUncorrStateSet_principal α ⊥

/-- Boundary identity for `k > |L|` (separable):
`KPartSepStateSet α k = XiSepStateSet α ⊥`. -/
theorem kPartSepStateSet_eq_bot_of_lt {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk : Fintype.card L < k) :
    KPartSepStateSet α k = XiSepStateSet α ⊥ := by
  rw [kPartSepStateSet_def, kPartUncorrStateSet_eq_bot_of_lt α hk, xiSepStateSet_def]

/-- Boundary identity for `k = 1`: `KPartUncorrStateSet α 1 = FullStateSpace α`. -/
theorem kPartUncorrStateSet_one {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    KPartUncorrStateSet α 1 = FullStateSpace α := by
  have htop : (principalLower (⊤ : SetPart L) : SetPartIdeal L) = ⊤ := by
    apply NonemptyLowerSet.ext_set
    ext ξ
    exact ⟨fun _ => Set.mem_univ ξ, fun _ => NonemptyLowerSet.mem_principalLower_iff.mpr le_top⟩
  rw [kPartUncorrStateSet_def, kPartSetIdeal_eq_top_of_le_one hn le_rfl, ← htop,
    xiIdealUncorrStateSet_principal α ⊤, xiUncorrStateSet_top α]

theorem kPartUncorrStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    KPartUncorrStateSet α l ⊆ KPartUncorrStateSet α k ↔ k ≤ l := by
  rw [kPartUncorrStateSet_def, kPartUncorrStateSet_def, xiIdealUncorrStateSet_subset_iff]
  exact kPartSetIdeal_le_iff hk1 hkn hl1 hln

theorem kPartSepStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    KPartSepStateSet α l ⊆ KPartSepStateSet α k ↔ k ≤ l := by
  rw [kPartSepStateSet_eq_xiIdeal, kPartSepStateSet_eq_xiIdeal, xiIdealSepStateSet_subset_iff]
  exact kPartSetIdeal_le_iff hk1 hkn hl1 hln

/-! ### `k`-Partitionability Correlation & Entanglement Measures (Eq. (42a),
Eq. (42c), Eq. (43a), Eq. (43c)) -/

/-- `k`-partitionability correlation
`C_{k\text{-part}}(\rho) := C_{\boldsymbol{\xi}_{k\text{-part}}}(\rho)` (Eq. (42a)). -/
def kPartCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) : ℝ :=
  xiIdealCorrelation α (kPartSetIdeal L k) ρ

/-- `k`-partitionability entanglement
`E_{k\text{-part}}(\rho) := E_{\boldsymbol{\xi}_{k\text{-part}}}(\rho)` (Eq. (42c)). -/
def kPartEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) : ℝ :=
  xiIdealEntanglement α (kPartSetIdeal L k) ρ

theorem kPartCorrelation_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) :
    kPartCorrelation α k ρ = xiIdealCorrelation α (kPartSetIdeal L k) ρ := rfl

theorem kPartEntanglement_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) :
    kPartEntanglement α k ρ = xiIdealEntanglement α (kPartSetIdeal L k) ρ := rfl

@[simp]
theorem kPartCorrelation_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) :
    kPartCorrelation α k ρ =
      intIdealCorrelation α (kPartNonemptyIntIdeal (Fintype.card L) k) ρ := by
  rw [kPartCorrelation_def, intIdealCorrelation_eq_xiIdeal, embedII_kPartNonemptyIntIdeal]

@[simp]
theorem kPartEntanglement_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) :
    kPartEntanglement α k ρ =
      intIdealEntanglement α (kPartNonemptyIntIdeal (Fintype.card L) k) ρ := by
  rw [kPartEntanglement_def, intIdealEntanglement_eq_xiIdeal, embedII_kPartNonemptyIntIdeal]

/-- Minimum-over-partitions formula Eq. (42a):
`C_{k\text{-part}}(\rho) = \min_{\xi : |\xi| \ge k} C_\xi(\rho)`. -/
theorem isLeast_kPartCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    IsLeast ((fun ξ => xiCorrelation α ξ ρ) '' {ξ : SetPart L | k ≤ ξ.parts.card})
      (kPartCorrelation α k ρ) := by
  have heq : {ξ : SetPart L | k ≤ ξ.parts.card} = (kPartSetIdeal L k : Set (SetPart L)) := by
    ext ξ
    simp [mem_kPartSetIdeal_iff hk, setPartHeight_eq_card_parts]
  rw [heq, kPartCorrelation_def]
  exact isLeast_xiIdealCorrelation α (kPartSetIdeal L k) hρ

theorem kPartCorrelation_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ kPartCorrelation α k ρ :=
  xiIdealCorrelation_nonneg α (kPartSetIdeal L k) hρ

theorem kPartEntanglement_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ kPartEntanglement α k ρ :=
  xiIdealEntanglement_nonneg α (kPartSetIdeal L k) hρ

theorem kPartEntanglement_eq_kPartCorrelation_of_isPureState {L : Type*} [Fintype L]
    [DecidableEq L] (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) {π : H_L α} (hπ : IsPureState π) :
    kPartEntanglement α k π = kPartCorrelation α k π :=
  xiIdealEntanglement_eq_xiIdealCorrelation_of_isPureState α (kPartSetIdeal L k) hπ

theorem kPartCorrelation_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartCorrelation α k ρ = 0 ↔ ρ ∈ KPartUncorrStateSet α k :=
  xiIdealCorrelation_eq_zero_iff α (kPartSetIdeal L k) hρ

theorem kPartEntanglement_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartEntanglement α k ρ = 0 ↔ ρ ∈ KPartSepStateSet α k :=
  xiIdealEntanglement_eq_zero_iff α (kPartSetIdeal L k) hρ

theorem kPartCorrelation_lo_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartCorrelation α k (Φ ρ) ≤ kPartCorrelation α k ρ :=
  xiIdealCorrelation_lo_le α (kPartSetIdeal L k) hΦ hρ

theorem convexOn_kPartEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) :
    ConvexOn ℝ (FullStateSpace α) (kPartEntanglement α k) :=
  convexOn_xiIdealEntanglement α (kPartSetIdeal L k)

theorem kPartEntanglement_strong_monotonicity {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Ω, ℰ.prob ω ρ * kPartEntanglement α k (ℰ.postState ω ρ) ≤
      kPartEntanglement α k ρ :=
  xiIdealEntanglement_strong_monotonicity α (kPartSetIdeal L k) hℰ hρ

theorem kPartEntanglement_locc_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartEntanglement α k (Φ ρ) ≤ kPartEntanglement α k ρ :=
  xiIdealEntanglement_locc_le α (kPartSetIdeal L k) hΦ hρ

theorem kPartCorrelation_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (k : ℕ) (ρ : H_L (fun _ : L => A)) :
    kPartCorrelation (fun _ : L => A) k (sitePermChannel L A σ ρ) =
      kPartCorrelation (fun _ : L => A) k ρ := by
  simp only [kPartCorrelation_eq_intIdeal]
  exact intIdealCorrelation_sitePermChannel σ (kPartNonemptyIntIdeal (Fintype.card L) k) ρ

theorem kPartEntanglement_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (k : ℕ) (ρ : H_L (fun _ : L => A)) :
    kPartEntanglement (fun _ : L => A) k (sitePermChannel L A σ ρ) =
      kPartEntanglement (fun _ : L => A) k ρ := by
  simp only [kPartEntanglement_eq_intIdeal]
  exact intIdealEntanglement_sitePermChannel σ (kPartNonemptyIntIdeal (Fintype.card L) k) ρ

/-- Chain monotonicity Eq. (43a) for `kPartCorrelation`:
`k ≤ l ↔ ∀ ρ, ρ.IsDensityMatrix → C_{k-part}(ρ) ≤ C_{l-part}(ρ)`. -/
theorem kPartCorrelation_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L)
    (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    k ≤ l ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → kPartCorrelation α k ρ ≤ kPartCorrelation α l ρ := by
  rw [← kPartSetIdeal_le_iff hk1 hkn hl1 hln]
  exact xiIdealCorrelation_anti_iff α (kPartSetIdeal L l) (kPartSetIdeal L k)

/-- Chain monotonicity Eq. (43c) for `kPartEntanglement`:
`k ≤ l ↔ ∀ ρ, ρ.IsDensityMatrix → E_{k-part}(ρ) ≤ E_{l-part}(ρ)`. -/
theorem kPartEntanglement_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L)
    (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    k ≤ l ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → kPartEntanglement α k ρ ≤ kPartEntanglement α l ρ := by
  rw [← kPartSetIdeal_le_iff hk1 hkn hl1 hln]
  exact xiIdealEntanglement_anti_iff α (kPartSetIdeal L l) (kPartSetIdeal L k)

/-! ### Strict `k`-Partitionability Classes -/

/-- Set of `k`-partitionability ideals `{kPartSetIdeal L k | 1 ≤ k ≤ |L|}` in `SetPartIdeal L`. -/
def kPartIdealSubposet (L : Type*) [Fintype L] [DecidableEq L] : Set (SetPartIdeal L) :=
  {ξI : SetPartIdeal L | ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card L ∧ ξI = kPartSetIdeal L k}

theorem kPartIdealSubposet_def (L : Type*) [Fintype L] [DecidableEq L] :
    kPartIdealSubposet L =
      {ξI : SetPartIdeal L | ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card L ∧ ξI = kPartSetIdeal L k} :=
  rfl

theorem top_mem_kPartIdealSubposet (L : Type*) [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) : (⊤ : SetPartIdeal L) ∈ kPartIdealSubposet L :=
  ⟨1, le_rfl, hn, (kPartSetIdeal_eq_top_of_le_one hn le_rfl).symm⟩

/-- Upward filter `\uparrow\{\boldsymbol{\xi}_{k\text{-part}}\} =
\{\boldsymbol{\xi}_{l\text{-part}} \mid l \le k\}` inside `kPartIdealSubposet L`. -/
def kPartChainFilter (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    NonemptyUpperSet (kPartIdealSubposet L) where
  toUpperSet :=
    { carrier := {x : kPartIdealSubposet L | kPartSetIdeal L k ≤ x.1}
      upper' := fun _ _ hxy hx => Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hx).trans hxy) }
  nonempty' := ⟨⟨kPartSetIdeal L k, ⟨k, hk1, hkn, rfl⟩⟩, (le_rfl : kPartSetIdeal L k ≤ _)⟩

@[simp, grind =]
theorem mem_kPartChainFilter_iff (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (x : kPartIdealSubposet L) :
    x ∈ kPartChainFilter L hk1 hkn ↔ kPartSetIdeal L k ≤ x.1 := Iff.rfl

/-- Strict `k`-partitionably uncorrelated states `\mathcal{C}_{k\text{-part unc}}` (Section 5.1)
as the coarsened Level III class on `kPartIdealSubposet L`. -/
def KPartStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    Set (H_L α) :=
  CoarseClassUncorrStateSet α (kPartIdealSubposet L) (kPartChainFilter L hk1 hkn)

/-- Strict `k`-partitionably separable states `\mathcal{C}_{k\text{-part sep}}` (Section 5.1)
as the coarsened Level III class on `kPartIdealSubposet L`. -/
def KPartStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    Set (H_L α) :=
  CoarseClassSepStateSet α (kPartIdealSubposet L) (kPartChainFilter L hk1 hkn)

theorem kPartStrictUncorrClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    KPartStrictUncorrClass α hk1 hkn =
      CoarseClassUncorrStateSet α (kPartIdealSubposet L) (kPartChainFilter L hk1 hkn) := rfl

theorem kPartStrictSepClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    KPartStrictSepClass α hk1 hkn =
      CoarseClassSepStateSet α (kPartIdealSubposet L) (kPartChainFilter L hk1 hkn) := rfl

private lemma kPartChainFilter_eq_iff (L : Type*) [Fintype L] [DecidableEq L]
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hkn₁ : k₁ ≤ Fintype.card L)
    (hk₂ : 1 ≤ k₂) (hkn₂ : k₂ ≤ Fintype.card L) :
    kPartChainFilter L hk₁ hkn₁ = kPartChainFilter L hk₂ hkn₂ ↔ k₁ = k₂ := by
  constructor
  · intro heq
    have h1 : kPartSetIdeal L k₂ ≤ kPartSetIdeal L k₁ := by
      have hm : (⟨kPartSetIdeal L k₁, ⟨k₁, hk₁, hkn₁, rfl⟩⟩ : kPartIdealSubposet L) ∈
          kPartChainFilter L hk₂ hkn₂ :=
        heq ▸ (mem_kPartChainFilter_iff L hk₁ hkn₁ _).mpr le_rfl
      exact (mem_kPartChainFilter_iff L hk₂ hkn₂ _).mp hm
    have h2 : kPartSetIdeal L k₁ ≤ kPartSetIdeal L k₂ := by
      have hm : (⟨kPartSetIdeal L k₂, ⟨k₂, hk₂, hkn₂, rfl⟩⟩ : kPartIdealSubposet L) ∈
          kPartChainFilter L hk₁ hkn₁ :=
        heq.symm ▸ (mem_kPartChainFilter_iff L hk₂ hkn₂ _).mpr le_rfl
      exact (mem_kPartChainFilter_iff L hk₁ hkn₁ _).mp hm
    rw [kPartSetIdeal_le_iff hk₁ hkn₁ hk₂ hkn₂] at h1
    rw [kPartSetIdeal_le_iff hk₂ hkn₂ hk₁ hkn₁] at h2
    omega
  · rintro rfl; rfl

private lemma kPartSetIdeal_mono_nat {L : Type*} [Fintype L] [DecidableEq L]
    {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (hkn : k ≤ Fintype.card L) :
    kPartSetIdeal L k ≤ kPartSetIdeal L l :=
  (kPartSetIdeal_le_iff hl1 (hlk.trans hkn) (hl1.trans hlk) hkn).mpr hlk

private lemma mem_kPartStrictClass_iff_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    {α : L → Type*} [∀ i, Fintype (α i)]
    (D : ℕ → Set (H_L α)) (F : SetPartIdeal L → Set (H_L α))
    (hF_def : ∀ m : ℕ, D m = F (kPartSetIdeal L m))
    (hF_mono : ∀ ⦃υI ξI : SetPartIdeal L⦄, υI ≤ ξI → F υI ⊆ F ξI)
    (hF_sub : ∀ m : ℕ, D m ⊆ FullStateSpace α)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (ρ : H_L α) :
    (ρ.IsDensityMatrix ∧
      (∀ x : kPartIdealSubposet L, x ∈ kPartChainFilter L hk1 hkn → ρ ∈ F x.1) ∧
      (∀ x : kPartIdealSubposet L, x ∉ kPartChainFilter L hk1 hkn → ρ ∉ F x.1)) ↔
      ρ ∈ D k \ (if k = Fintype.card L then ∅ else D (k + 1)) := by
  simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨_, h_in, h_out⟩
    refine ⟨?_, ?_⟩
    · rw [hF_def]
      exact h_in ⟨kPartSetIdeal L k, ⟨k, hk1, hkn, rfl⟩⟩
        ((mem_kPartChainFilter_iff L hk1 hkn _).mpr le_rfl)
    · split_ifs with hkn_eq
      · simp
      · have hk1_le : k + 1 ≤ Fintype.card L := by omega
        have hnot_mem : (⟨kPartSetIdeal L (k + 1), ⟨k + 1, by omega, hk1_le, rfl⟩⟩ :
            kPartIdealSubposet L) ∉ kPartChainFilter L hk1 hkn := by
          rw [mem_kPartChainFilter_iff, kPartSetIdeal_le_iff (by omega) hk1_le hk1 hkn]
          omega
        rw [hF_def]
        exact h_out _ hnot_mem
  · rintro ⟨hmem, hnotmem⟩
    refine ⟨hF_sub k hmem, ?_, ?_⟩
    · rintro ⟨ξI, l, hl1, hln, rfl⟩ hle
      rw [mem_kPartChainFilter_iff] at hle
      rw [hF_def] at hmem
      exact hF_mono hle hmem
    · rintro ⟨ξI, l, hl1, hln, rfl⟩ hnot_le hρl
      rw [mem_kPartChainFilter_iff] at hnot_le
      have hkl : k < l := by
        by_contra hle
        push Not at hle
        exact hnot_le (kPartSetIdeal_mono_nat hl1 hle hkn)
      have hne_kn : k ≠ Fintype.card L := by omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne_kn, hF_def] at hnotmem
      have hk1_le : k + 1 ≤ l := hkl
      exact hnotmem (hF_mono (kPartSetIdeal_mono_nat (by omega) hk1_le hln) hρl)

/-- Set-difference characterization of strict `k`-partitionably uncorrelated states:
`\mathcal{C}_{k\text{-part unc}} = \mathcal{D}_{k\text{-part unc}} \setminus
\mathcal{D}_{(k+1)\text{-part unc}}` (with `\emptyset` when `k = |L|`). -/
theorem kPartStrictUncorrClass_eq_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    KPartStrictUncorrClass α hk1 hkn =
      KPartUncorrStateSet α k \
        (if k = Fintype.card L then ∅ else KPartUncorrStateSet α (k + 1)) := by
  ext ρ
  rw [kPartStrictUncorrClass_def, mem_coarseClassUncorrStateSet_iff]
  exact mem_kPartStrictClass_iff_sdiff (KPartUncorrStateSet α) (XiIdealUncorrStateSet α)
    (fun _ => rfl) (fun _ _ h => xiIdealUncorrStateSet_mono α h)
    (kPartUncorrStateSet_subset_fullStateSpace α) hk1 hkn ρ

/-- Set-difference characterization of strict `k`-partitionably separable states:
`\mathcal{C}_{k\text{-part sep}} = \mathcal{D}_{k\text{-part sep}} \setminus
\mathcal{D}_{(k+1)\text{-part sep}}` (with `\emptyset` when `k = |L|`). -/
theorem kPartStrictSepClass_eq_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    KPartStrictSepClass α hk1 hkn =
      KPartSepStateSet α k \
        (if k = Fintype.card L then ∅ else KPartSepStateSet α (k + 1)) := by
  ext ρ
  rw [kPartStrictSepClass_def, mem_coarseClassSepStateSet_iff]
  exact mem_kPartStrictClass_iff_sdiff (KPartSepStateSet α) (XiIdealSepStateSet α)
    (fun _ => rfl) (fun _ _ h => xiIdealSepStateSet_mono α h)
    (kPartSepStateSet_subset_fullStateSpace α) hk1 hkn ρ

theorem disjoint_kPartStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    (hne : k ≠ l) :
    Disjoint (KPartStrictUncorrClass α hk1 hkn) (KPartStrictUncorrClass α hl1 hln) :=
  disjoint_coarseClassUncorrStateSet α (kPartIdealSubposet L)
    (mt (kPartChainFilter_eq_iff L hk1 hkn hl1 hln).mp hne)

theorem disjoint_kPartStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    (hne : k ≠ l) :
    Disjoint (KPartStrictSepClass α hk1 hkn) (KPartStrictSepClass α hl1 hln) :=
  disjoint_coarseClassSepStateSet α (kPartIdealSubposet L)
    (mt (kPartChainFilter_eq_iff L hk1 hkn hl1 hln).mp hne)

/-- Every nonempty upper set in `kPartIdealSubposet L` is a principal chain filter
`kPartChainFilter L hk1 hkn`. -/
private lemma kPart_nonemptyUpperSet_eq_chainFilter {L : Type*} [Fintype L] [DecidableEq L]
    (u : NonemptyUpperSet (kPartIdealSubposet L)) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L), u = kPartChainFilter L hk1 hkn := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 (Fintype.card L)).filter fun k =>
    ∃ h : k ∈ Set.Icc 1 (Fintype.card L),
      (⟨kPartSetIdeal L k, ⟨k, h.1, h.2, rfl⟩⟩ : kPartIdealSubposet L) ∈ u
  have hS_ne : S.Nonempty := by
    obtain ⟨⟨ξI, k, hk1, hkn, rfl⟩, hu⟩ := u.nonempty
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ⟨hk1, hkn⟩, hu⟩⟩
  let k_max : ℕ := S.max' hS_ne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  obtain ⟨⟨hk1, hkn⟩, hu_max⟩ := hk_mem.2
  refine ⟨k_max, hk1, hkn, NonemptyUpperSet.ext_set ?_⟩
  ext x
  rcases x with ⟨ξI, l, hl1, hln, rfl⟩
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_kPartChainFilter_iff,
    kPartSetIdeal_le_iff hl1 hln hk1 hkn]
  constructor
  · intro hl_u
    exact Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hln⟩,
      ⟨hl1, hln⟩, hl_u⟩)
  · intro hle
    exact u.upper (kPartSetIdeal_mono_nat hl1 hle hkn) hu_max

/-- Strict `k`-partitionably uncorrelated classes cover `FullStateSpace α`. -/
theorem iUnion_kPartStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    (⋃ k : ℕ, ⋃ hk : 1 ≤ k ∧ k ≤ Fintype.card L, KPartStrictUncorrClass α hk.1 hk.2) =
      FullStateSpace α := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun k hk ρ hρ => ?_
    exact (kPartStrictUncorrClass_def α hk.1 hk.2 ▸ hρ).1
  · intro ρ hρ
    have hcov : ρ ∈ ⋃ u : NonemptyUpperSet (kPartIdealSubposet L),
        CoarseClassUncorrStateSet α (kPartIdealSubposet L) u :=
      (iUnion_coarseClassUncorrStateSet α (top_mem_kPartIdealSubposet L hn)).symm ▸ hρ
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcov
    obtain ⟨k, hk1, hkn, rfl⟩ := kPart_nonemptyUpperSet_eq_chainFilter u
    exact Set.mem_iUnion₂.mpr ⟨k, ⟨hk1, hkn⟩, hu⟩

/-- Strict `k`-partitionably separable classes cover `FullStateSpace α`. -/
theorem iUnion_kPartStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    (⋃ k : ℕ, ⋃ hk : 1 ≤ k ∧ k ≤ Fintype.card L, KPartStrictSepClass α hk.1 hk.2) =
      FullStateSpace α := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun k hk ρ hρ => ?_
    exact (kPartStrictSepClass_def α hk.1 hk.2 ▸ hρ).1
  · intro ρ hρ
    have hcov : ρ ∈ ⋃ u : NonemptyUpperSet (kPartIdealSubposet L),
        CoarseClassSepStateSet α (kPartIdealSubposet L) u :=
      (iUnion_coarseClassSepStateSet α (top_mem_kPartIdealSubposet L hn)).symm ▸ hρ
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcov
    obtain ⟨k, hk1, hkn, rfl⟩ := kPart_nonemptyUpperSet_eq_chainFilter u
    exact Set.mem_iUnion₂.mpr ⟨k, ⟨hk1, hkn⟩, hu⟩

private lemma le_of_kPartChainFilter_le {L : Type*} [Fintype L] [DecidableEq L] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    (hle : kPartChainFilter L hk1 hkn ≤ kPartChainFilter L hl1 hln) : k ≤ l := by
  let x : kPartIdealSubposet L := ⟨kPartSetIdeal L k, ⟨k, hk1, hkn, rfl⟩⟩
  have hmem : kPartSetIdeal L l ≤ kPartSetIdeal L k :=
    (mem_kPartChainFilter_iff L hl1 hln x).mp
      (hle ((mem_kPartChainFilter_iff L hk1 hkn x).mpr le_rfl))
  exact (kPartSetIdeal_le_iff hk1 hkn hl1 hln).mp hmem

theorem le_of_lo_kPartStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    {ρ : H_L α} (hρ : ρ ∈ KPartStrictUncorrClass α hk1 hkn)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    (hΦρ : Φ ρ ∈ KPartStrictUncorrClass α hl1 hln) :
    k ≤ l :=
  le_of_kPartChainFilter_le hk1 hkn hl1 hln
    (le_of_lo_coarseClassUncorrStateSet α (kPartIdealSubposet L) hρ hΦ hΦρ)

theorem le_of_locc_kPartStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    {ρ : H_L α} (hρ : ρ ∈ KPartStrictSepClass α hk1 hkn)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    (hΦρ : Φ ρ ∈ KPartStrictSepClass α hl1 hln) :
    k ≤ l :=
  le_of_kPartChainFilter_le hk1 hkn hl1 hln
    (le_of_locc_coarseClassSepStateSet α (kPartIdealSubposet L) hρ hΦ hΦρ)

theorem le_of_locc_postState_kPartStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    {ρ : H_L α} (hρ : ρ ∈ KPartStrictSepClass α hk1 hkn) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ) (ω : Ω)
    (hpost : ℰ.postState ω ρ ∈ KPartStrictSepClass α hl1 hln) :
    k ≤ l :=
  le_of_kPartChainFilter_le hk1 hkn hl1 hln
    (le_of_locc_postState_coarseClassSepStateSet α (kPartIdealSubposet L) hρ hℰ ω hpost)

end KPartitionability

end Papers.arxiv_1906_10798
