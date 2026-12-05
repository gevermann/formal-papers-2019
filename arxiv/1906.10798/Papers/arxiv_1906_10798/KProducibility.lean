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
# `k`-Producibility of Correlation, Entanglement, and Strict Classes

This module formalizes the `k`-producibility portion of Section 5.1
of Szilárd Szalay, *"k-stretchability of entanglement, and the duality of k-separability and
k-producibility"* (*Quantum* 3, 204 (2019); `arXiv:1906.10798`):

- State sets `KProdUncorrStateSet α k` (Eq. (40b)) and `KProdSepStateSet α k`
  (Eq. (40d)), mixture characterization, compactness, convexity, `LO`/`LOCC` closure,
  `sitePermChannel` invariance, boundary identities (`k = 0`, `|L| ≤ k`), and order embeddings
  Eq. (41b), Eq. (41d).
- Measures `kProdCorrelation α k` (Eq. (42b)) and `kProdEntanglement α k`
  (Eq. (42d)), minimum over `∀ X ∈ ξ, |X| ≤ k`, nonnegativity, pure-state coincidence,
  faithfulness, `LO`/strong-`LOCC` monotonicity, convexity, `sitePermChannel` invariance, and
  chain monotonicity Eq. (43b), Eq. (43d).
- Strict classes `KProdStrictUncorrClass` and `KProdStrictSepClass` over `kProdIdealSubposet L`,
  set-difference forms `\mathcal{D}_{k\text{-prod}} \setminus \mathcal{D}_{(k-1)\text{-prod}}`,
  disjointness, exact state-space partitions, and `LO`/selective-`LOCC` conversion hierarchies.

## Main declarations

- `KProdUncorrStateSet`, `KProdSepStateSet`, `mem_kProdUncorrStateSet_iff`,
  `mem_kProdSepStateSet_iff_mixture`, `kProdUncorrStateSet_subset_iff`,
  `kProdSepStateSet_subset_iff`: `k`-producibly uncorrelated and separable states.
- `kProdCorrelation`, `kProdEntanglement`, `isLeast_kProdCorrelation`,
  `kProdCorrelation_eq_zero_iff`, `kProdEntanglement_eq_zero_iff`, `kProdCorrelation_lo_le`,
  `kProdEntanglement_strong_monotonicity`, `kProdCorrelation_anti_iff`,
  `kProdEntanglement_anti_iff`: `k`-producibility measures and properties.
- `kProdIdealSubposet`, `kProdChainFilter`, `KProdStrictUncorrClass`, `KProdStrictSepClass`,
  `kProdStrictUncorrClass_eq_sdiff`, `kProdStrictSepClass_eq_sdiff`,
  `disjoint_kProdStrictUncorrClass`, `disjoint_kProdStrictSepClass`,
  `iUnion_kProdStrictUncorrClass`, `iUnion_kProdStrictSepClass`,
  `le_of_lo_kProdStrictUncorrClass`, `le_of_locc_kProdStrictSepClass`: strict
  `k`-producibility classes.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`): Section 5.1
  (Eq. (40b), Eq. (40d),
  Eq. (41b), Eq. (41d), Eq. (42b),
  Eq. (42d), Eq. (43b), Eq. (43d), Eq. (45b), Eq. (45d)).

## Formalization notes

- The typo in Eq. (45d) (`dualPP.tex` line 1855) is documented and witnessed in
  `SetPartitionIdeals`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator
open scoped Papers.arxiv_1906_10798

section KProducibility

/-! ### `k`-Producibly Uncorrelated and Separable State Sets (Eq. (40b),
Eq. (40d)) -/

/-- The set `\mathcal{D}_{k\text{-prod unc}} :=
\mathcal{D}_{\boldsymbol{\xi}_{k\text{-prod}}\text{-unc}}` of `k`-producibly uncorrelated
states (Eq. (40b)). -/
def KProdUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) : Set (H_L α) :=
  XiIdealUncorrStateSet α (kProdSetIdeal L k)

theorem kProdUncorrStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KProdUncorrStateSet α k = XiIdealUncorrStateSet α (kProdSetIdeal L k) := rfl

@[simp]
theorem kProdUncorrStateSet_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KProdUncorrStateSet α k =
      IntIdealUncorrStateSet α (kProdNonemptyIntIdeal (Fintype.card L) k) := by
  rw [kProdUncorrStateSet_def, intIdealUncorrStateSet_eq_xiIdeal, embedII_kProdNonemptyIntIdeal]

private lemma setPartWidth_le_iff_card {L : Type*} [Fintype L] [DecidableEq L]
    (ξ : SetPart L) (k : ℕ) :
    setPartWidth ξ ≤ k ↔ ∀ X ∈ ξ.parts, X.card ≤ k :=
  ⟨fun hk _X hX => (le_setPartWidth hX).trans hk, fun hm => setPartWidth_le hm⟩

theorem mem_kProdUncorrStateSet_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk : 1 ≤ k) {ρ : H_L α} :
    ρ ∈ KProdUncorrStateSet α k ↔
      ∃ ξ : SetPart L, (∀ X ∈ ξ.parts, X.card ≤ k) ∧ ρ ∈ XiUncorrStateSet α ξ := by
  rw [kProdUncorrStateSet_def, mem_xiIdealUncorrStateSet_iff]
  refine exists_congr fun ξ => and_congr_left fun _ => ?_
  rw [mem_kProdSetIdeal_iff hk, setPartWidth_le_iff_card]

/-- The set `\mathcal{D}_{k\text{-prod sep}} := \mathrm{Conv}(\mathcal{D}_{k\text{-prod unc}})`
of `k`-producibly separable (`k`-producible) states (Eq. (40d)). -/
def KProdSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) : Set (H_L α) :=
  convexHull ℝ (KProdUncorrStateSet α k)

theorem kProdSepStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KProdSepStateSet α k = convexHull ℝ (KProdUncorrStateSet α k) := rfl

@[simp]
theorem kProdSepStateSet_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KProdSepStateSet α k = XiIdealSepStateSet α (kProdSetIdeal L k) := rfl

@[simp]
theorem kProdSepStateSet_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KProdSepStateSet α k =
      IntIdealSepStateSet α (kProdNonemptyIntIdeal (Fintype.card L) k) := by
  rw [kProdSepStateSet_eq_xiIdeal, intIdealSepStateSet_eq_xiIdeal, embedII_kProdNonemptyIntIdeal]

theorem kProdUncorrStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KProdUncorrStateSet α k ⊆ FullStateSpace α :=
  xiIdealUncorrStateSet_subset_fullStateSpace α (kProdSetIdeal L k)

theorem kProdSepStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    KProdSepStateSet α k ⊆ FullStateSpace α :=
  xiIdealSepStateSet_subset_fullStateSpace α (kProdSetIdeal L k)

theorem isCompact_kProdUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    IsCompact (KProdUncorrStateSet α k) :=
  isCompact_xiIdealUncorrStateSet α (kProdSetIdeal L k)

theorem isCompact_kProdSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    IsCompact (KProdSepStateSet α k) :=
  isCompact_xiIdealSepStateSet α (kProdSetIdeal L k)

theorem convex_kProdSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    Convex ℝ (KProdSepStateSet α k) :=
  convex_xiIdealSepStateSet α (kProdSetIdeal L k)

/-- Explicit mixture formula Eq. (40d) for `KProdSepStateSet α k`:
convex combinations of `ξ`-tensor products with `∀ X ∈ ξ.parts, X.card ≤ k`. -/
theorem mem_kProdSepStateSet_iff_mixture {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk : 1 ≤ k) {ρ : H_L α} :
    ρ ∈ KProdSepStateSet α k ↔
      ∃ (N : ℕ) (p : Fin N → ℝ) (ξ : Fin N → SetPart L)
        (σs : ∀ j : Fin N, ∀ X : (ξ j).parts, H_X α X.1),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, ∀ X ∈ (ξ j).parts, X.card ≤ k) ∧
          (∀ j X, (σs j X).IsDensityMatrix) ∧
          ρ = ∑ j : Fin N, p j • partitionTensor α (ξ j) (σs j) := by
  classical
  constructor
  · intro hρ
    rw [kProdSepStateSet_def, convexHull_eq] at hρ
    obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hρ
    have hρ_eq : ρ = ∑ m ∈ s, w m • z m := by
      simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    have hpart (j : Fin (Fintype.card s)) :
        ∃ (ξj : SetPart L) (σj : ∀ X : ξj.parts, H_X α X.1),
          (∀ X ∈ ξj.parts, X.card ≤ k) ∧ (∀ X, (σj X).IsDensityMatrix) ∧
            z (e j).1 = partitionTensor α ξj σj := by
      obtain ⟨ξj, hξj, σj, hσj, hzj⟩ :=
        (mem_kProdUncorrStateSet_iff α hk).mp (hz_mem (e j).1 (e j).2)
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
    refine (convex_kProdSepStateSet α k).sum_mem (fun j _ => hp_nn j) hp_sum fun j _ => ?_
    exact subset_convexHull ℝ _ ((mem_kProdUncorrStateSet_iff α hk).mpr
      ⟨ξ j, hkξ j, σs j, hdm j, rfl⟩)

theorem IsLOChannel.mapsTo_kProdUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ) :
    Set.MapsTo Φ (KProdUncorrStateSet α k) (KProdUncorrStateSet α k) :=
  hΦ.mapsTo_xiIdealUncorrStateSet α (kProdSetIdeal L k)

theorem IsLOCCInstrument.postState_mem_kProdSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    (ω : Ω) {ρ : H_L α} (hρ : ρ ∈ KProdSepStateSet α k) :
    ℰ.postState ω ρ ∈ KProdSepStateSet α k :=
  hℰ.postState_mem_xiIdealSepStateSet α (kProdSetIdeal L k) ω hρ

theorem IsLOCCChannel.mapsTo_kProdSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ) :
    Set.MapsTo Φ (KProdSepStateSet α k) (KProdSepStateSet α k) :=
  hΦ.mapsTo_xiIdealSepStateSet α (kProdSetIdeal L k)

theorem sitePermChannel_mem_kProdUncorrStateSet_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nontrivial A] (σ : Equiv.Perm L) (k : ℕ)
    (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ ∈ KProdUncorrStateSet (fun _ : L => A) k ↔
      ρ ∈ KProdUncorrStateSet (fun _ : L => A) k := by
  have hmem : kProdSetIdeal L k ∈ P_II_pinv L := ⟨kProdNonemptyIntIdeal (Fintype.card L) k,
    embedII_kProdNonemptyIntIdeal L k⟩
  constructor
  · intro h
    have h1 := (mem_P_II_pinv_iff_sitePermChannel (A := A) (kProdSetIdeal L k)).mp hmem σ⁻¹ _ h
    have hid : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) = ρ := by
      rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
    rwa [hid] at h1
  · exact (mem_P_II_pinv_iff_sitePermChannel (A := A) (kProdSetIdeal L k)).mp hmem σ ρ

theorem sitePermChannel_mem_kProdSepStateSet_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nontrivial A] (σ : Equiv.Perm L) (k : ℕ)
    (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ ∈ KProdSepStateSet (fun _ : L => A) k ↔
      ρ ∈ KProdSepStateSet (fun _ : L => A) k := by
  have hmem : kProdSetIdeal L k ∈ P_II_pinv L := ⟨kProdNonemptyIntIdeal (Fintype.card L) k,
    embedII_kProdNonemptyIntIdeal L k⟩
  constructor
  · intro h
    have h1 := (mem_P_II_pinv_iff_sitePermChannel_sep (A := A) (kProdSetIdeal L k)).mp hmem σ⁻¹ _ h
    have hid : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) = ρ := by
      rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
    rwa [hid] at h1
  · exact (mem_P_II_pinv_iff_sitePermChannel_sep (A := A) (kProdSetIdeal L k)).mp hmem σ ρ

/-- Boundary identity for `k = 0` (`|L| > 0`): `KProdUncorrStateSet α 0 = XiUncorrStateSet α ⊥`. -/
theorem kProdUncorrStateSet_zero {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    KProdUncorrStateSet α 0 = XiUncorrStateSet α ⊥ := by
  rw [kProdUncorrStateSet_def, kProdSetIdeal_zero hn]
  exact xiIdealUncorrStateSet_principal α ⊥

/-- Boundary identity for `k = 0` (`|L| > 0`, separable):
`KProdSepStateSet α 0 = XiSepStateSet α ⊥`. -/
theorem kProdSepStateSet_zero {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    KProdSepStateSet α 0 = XiSepStateSet α ⊥ := by
  rw [kProdSepStateSet_def, kProdUncorrStateSet_zero α hn, xiSepStateSet_def]

/-- Boundary identity for `k ≥ |L|`: `KProdUncorrStateSet α k = FullStateSpace α`. -/
theorem kProdUncorrStateSet_eq_top_of_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk : Fintype.card L ≤ k) :
    KProdUncorrStateSet α k = FullStateSpace α := by
  have htop : (principalLower (⊤ : SetPart L) : SetPartIdeal L) = ⊤ := by
    apply NonemptyLowerSet.ext_set
    ext ξ
    exact ⟨fun _ => Set.mem_univ ξ, fun _ => NonemptyLowerSet.mem_principalLower_iff.mpr le_top⟩
  rw [kProdUncorrStateSet_def, kProdSetIdeal_eq_top_of_le hk, ← htop,
    xiIdealUncorrStateSet_principal α ⊤, xiUncorrStateSet_top α]

theorem kProdUncorrStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    KProdUncorrStateSet α l ⊆ KProdUncorrStateSet α k ↔ l ≤ k := by
  rw [kProdUncorrStateSet_def, kProdUncorrStateSet_def, xiIdealUncorrStateSet_subset_iff]
  exact kProdSetIdeal_le_iff hk1 hkn hl1 hln

theorem kProdSepStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    KProdSepStateSet α l ⊆ KProdSepStateSet α k ↔ l ≤ k := by
  rw [kProdSepStateSet_eq_xiIdeal, kProdSepStateSet_eq_xiIdeal, xiIdealSepStateSet_subset_iff]
  exact kProdSetIdeal_le_iff hk1 hkn hl1 hln

/-! ### `k`-Producibility Correlation & Entanglement Measures (Eq. (42b),
Eq. (42d), Eq. (43b), Eq. (43d)) -/

/-- `k`-producibility correlation
`C_{k\text{-prod}}(\rho) := C_{\boldsymbol{\xi}_{k\text{-prod}}}(\rho)` (Eq. (42b)). -/
def kProdCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) : ℝ :=
  xiIdealCorrelation α (kProdSetIdeal L k) ρ

/-- `k`-producibility entanglement
`E_{k\text{-prod}}(\rho) := E_{\boldsymbol{\xi}_{k\text{-prod}}}(\rho)` (Eq. (42d)). -/
def kProdEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) : ℝ :=
  xiIdealEntanglement α (kProdSetIdeal L k) ρ

theorem kProdCorrelation_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) :
    kProdCorrelation α k ρ = xiIdealCorrelation α (kProdSetIdeal L k) ρ := rfl

theorem kProdEntanglement_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) :
    kProdEntanglement α k ρ = xiIdealEntanglement α (kProdSetIdeal L k) ρ := rfl

@[simp]
theorem kProdCorrelation_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) :
    kProdCorrelation α k ρ =
      intIdealCorrelation α (kProdNonemptyIntIdeal (Fintype.card L) k) ρ := by
  rw [kProdCorrelation_def, intIdealCorrelation_eq_xiIdeal, embedII_kProdNonemptyIntIdeal]

@[simp]
theorem kProdEntanglement_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : H_L α) :
    kProdEntanglement α k ρ =
      intIdealEntanglement α (kProdNonemptyIntIdeal (Fintype.card L) k) ρ := by
  rw [kProdEntanglement_def, intIdealEntanglement_eq_xiIdeal, embedII_kProdNonemptyIntIdeal]

/-- Minimum-over-partitions formula Eq. (42b):
`C_{k\text{-prod}}(\rho) = \min_{\xi : \forall X \in \xi,\, |X| \le k} C_\xi(\rho)`. -/
theorem isLeast_kProdCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : 1 ≤ k) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    IsLeast
      ((fun ξ => xiCorrelation α ξ ρ) '' {ξ : SetPart L | ∀ X ∈ ξ.parts, X.card ≤ k})
      (kProdCorrelation α k ρ) := by
  have heq :
      {ξ : SetPart L | ∀ X ∈ ξ.parts, X.card ≤ k} = (kProdSetIdeal L k : Set (SetPart L)) := by
    ext ξ
    simp [mem_kProdSetIdeal_iff hk, setPartWidth_le_iff_card]
  rw [heq, kProdCorrelation_def]
  exact isLeast_xiIdealCorrelation α (kProdSetIdeal L k) hρ

theorem kProdCorrelation_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ kProdCorrelation α k ρ :=
  xiIdealCorrelation_nonneg α (kProdSetIdeal L k) hρ

theorem kProdEntanglement_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ kProdEntanglement α k ρ :=
  xiIdealEntanglement_nonneg α (kProdSetIdeal L k) hρ

theorem kProdEntanglement_eq_kProdCorrelation_of_isPureState {L : Type*} [Fintype L]
    [DecidableEq L] (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) {π : H_L α} (hπ : IsPureState π) :
    kProdEntanglement α k π = kProdCorrelation α k π :=
  xiIdealEntanglement_eq_xiIdealCorrelation_of_isPureState α (kProdSetIdeal L k) hπ

theorem kProdCorrelation_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kProdCorrelation α k ρ = 0 ↔ ρ ∈ KProdUncorrStateSet α k :=
  xiIdealCorrelation_eq_zero_iff α (kProdSetIdeal L k) hρ

theorem kProdEntanglement_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kProdEntanglement α k ρ = 0 ↔ ρ ∈ KProdSepStateSet α k :=
  xiIdealEntanglement_eq_zero_iff α (kProdSetIdeal L k) hρ

theorem kProdCorrelation_lo_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kProdCorrelation α k (Φ ρ) ≤ kProdCorrelation α k ρ :=
  xiIdealCorrelation_lo_le α (kProdSetIdeal L k) hΦ hρ

theorem convexOn_kProdEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) :
    ConvexOn ℝ (FullStateSpace α) (kProdEntanglement α k) :=
  convexOn_xiIdealEntanglement α (kProdSetIdeal L k)

theorem kProdEntanglement_strong_monotonicity {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Ω, ℰ.prob ω ρ * kProdEntanglement α k (ℰ.postState ω ρ) ≤
      kProdEntanglement α k ρ :=
  xiIdealEntanglement_strong_monotonicity α (kProdSetIdeal L k) hℰ hρ

theorem kProdEntanglement_locc_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℕ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kProdEntanglement α k (Φ ρ) ≤ kProdEntanglement α k ρ :=
  xiIdealEntanglement_locc_le α (kProdSetIdeal L k) hΦ hρ

theorem kProdCorrelation_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (k : ℕ) (ρ : H_L (fun _ : L => A)) :
    kProdCorrelation (fun _ : L => A) k (sitePermChannel L A σ ρ) =
      kProdCorrelation (fun _ : L => A) k ρ := by
  simp only [kProdCorrelation_eq_intIdeal]
  exact intIdealCorrelation_sitePermChannel σ (kProdNonemptyIntIdeal (Fintype.card L) k) ρ

theorem kProdEntanglement_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (k : ℕ) (ρ : H_L (fun _ : L => A)) :
    kProdEntanglement (fun _ : L => A) k (sitePermChannel L A σ ρ) =
      kProdEntanglement (fun _ : L => A) k ρ := by
  simp only [kProdEntanglement_eq_intIdeal]
  exact intIdealEntanglement_sitePermChannel σ (kProdNonemptyIntIdeal (Fintype.card L) k) ρ

/-- Chain monotonicity Eq. (43b) for `kProdCorrelation`:
`l ≤ k ↔ ∀ ρ, ρ.IsDensityMatrix → C_{k-prod}(ρ) ≤ C_{l-prod}(ρ)`. -/
theorem kProdCorrelation_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L)
    (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    l ≤ k ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → kProdCorrelation α k ρ ≤ kProdCorrelation α l ρ := by
  rw [← kProdSetIdeal_le_iff hk1 hkn hl1 hln]
  exact xiIdealCorrelation_anti_iff α (kProdSetIdeal L l) (kProdSetIdeal L k)

/-- Chain monotonicity Eq. (43d) for `kProdEntanglement`:
`l ≤ k ↔ ∀ ρ, ρ.IsDensityMatrix → E_{k-prod}(ρ) ≤ E_{l-prod}(ρ)`. -/
theorem kProdEntanglement_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L)
    (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    l ≤ k ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → kProdEntanglement α k ρ ≤ kProdEntanglement α l ρ := by
  rw [← kProdSetIdeal_le_iff hk1 hkn hl1 hln]
  exact xiIdealEntanglement_anti_iff α (kProdSetIdeal L l) (kProdSetIdeal L k)

/-! ### Strict `k`-Producibility Classes -/

/-- Set of `k`-producibility ideals `{kProdSetIdeal L k | 1 ≤ k ≤ |L|}` in `SetPartIdeal L`. -/
def kProdIdealSubposet (L : Type*) [Fintype L] [DecidableEq L] : Set (SetPartIdeal L) :=
  {ξI : SetPartIdeal L | ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card L ∧ ξI = kProdSetIdeal L k}

theorem kProdIdealSubposet_def (L : Type*) [Fintype L] [DecidableEq L] :
    kProdIdealSubposet L =
      {ξI : SetPartIdeal L | ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card L ∧ ξI = kProdSetIdeal L k} :=
  rfl

theorem top_mem_kProdIdealSubposet (L : Type*) [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) : (⊤ : SetPartIdeal L) ∈ kProdIdealSubposet L :=
  ⟨Fintype.card L, hn, le_rfl, (kProdSetIdeal_eq_top_of_le le_rfl).symm⟩

/-- Upward filter `\uparrow\{\boldsymbol{\xi}_{k\text{-prod}}\} =
\{\boldsymbol{\xi}_{l\text{-prod}} \mid l \ge k\}` inside `kProdIdealSubposet L`. -/
def kProdChainFilter (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    NonemptyUpperSet (kProdIdealSubposet L) where
  toUpperSet :=
    { carrier := {x : kProdIdealSubposet L | kProdSetIdeal L k ≤ x.1}
      upper' := fun _ _ hxy hx => Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hx).trans hxy) }
  nonempty' := ⟨⟨kProdSetIdeal L k, ⟨k, hk1, hkn, rfl⟩⟩, (le_rfl : kProdSetIdeal L k ≤ _)⟩

@[simp, grind =]
theorem mem_kProdChainFilter_iff (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (x : kProdIdealSubposet L) :
    x ∈ kProdChainFilter L hk1 hkn ↔ kProdSetIdeal L k ≤ x.1 := Iff.rfl

/-- Strict `k`-producibly uncorrelated states `\mathcal{C}_{k\text{-prod unc}}` (Section 5.1)
as the coarsened Level III class on `kProdIdealSubposet L`. -/
def KProdStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    Set (H_L α) :=
  CoarseClassUncorrStateSet α (kProdIdealSubposet L) (kProdChainFilter L hk1 hkn)

/-- Strict `k`-producibly separable states `\mathcal{C}_{k\text{-prod sep}}` (Section 5.1)
as the coarsened Level III class on `kProdIdealSubposet L`. -/
def KProdStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    Set (H_L α) :=
  CoarseClassSepStateSet α (kProdIdealSubposet L) (kProdChainFilter L hk1 hkn)

theorem kProdStrictUncorrClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    KProdStrictUncorrClass α hk1 hkn =
      CoarseClassUncorrStateSet α (kProdIdealSubposet L) (kProdChainFilter L hk1 hkn) := rfl

theorem kProdStrictSepClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    KProdStrictSepClass α hk1 hkn =
      CoarseClassSepStateSet α (kProdIdealSubposet L) (kProdChainFilter L hk1 hkn) := rfl

private lemma kProdChainFilter_eq_iff (L : Type*) [Fintype L] [DecidableEq L]
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hkn₁ : k₁ ≤ Fintype.card L)
    (hk₂ : 1 ≤ k₂) (hkn₂ : k₂ ≤ Fintype.card L) :
    kProdChainFilter L hk₁ hkn₁ = kProdChainFilter L hk₂ hkn₂ ↔ k₁ = k₂ := by
  constructor
  · intro heq
    have h1 : kProdSetIdeal L k₂ ≤ kProdSetIdeal L k₁ := by
      have hm : (⟨kProdSetIdeal L k₁, ⟨k₁, hk₁, hkn₁, rfl⟩⟩ : kProdIdealSubposet L) ∈
          kProdChainFilter L hk₂ hkn₂ :=
        heq ▸ (mem_kProdChainFilter_iff L hk₁ hkn₁ _).mpr le_rfl
      exact (mem_kProdChainFilter_iff L hk₂ hkn₂ _).mp hm
    have h2 : kProdSetIdeal L k₁ ≤ kProdSetIdeal L k₂ := by
      have hm : (⟨kProdSetIdeal L k₂, ⟨k₂, hk₂, hkn₂, rfl⟩⟩ : kProdIdealSubposet L) ∈
          kProdChainFilter L hk₁ hkn₁ :=
        heq.symm ▸ (mem_kProdChainFilter_iff L hk₂ hkn₂ _).mpr le_rfl
      exact (mem_kProdChainFilter_iff L hk₁ hkn₁ _).mp hm
    rw [kProdSetIdeal_le_iff hk₁ hkn₁ hk₂ hkn₂] at h1
    rw [kProdSetIdeal_le_iff hk₂ hkn₂ hk₁ hkn₁] at h2
    omega
  · rintro rfl; rfl

private lemma kProdSetIdeal_mono_nat {L : Type*} [Fintype L] [DecidableEq L]
    {l k : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (hkn : k ≤ Fintype.card L) :
    kProdSetIdeal L l ≤ kProdSetIdeal L k :=
  (kProdSetIdeal_le_iff (hl1.trans hlk) hkn hl1 (hlk.trans hkn)).mpr hlk

private lemma mem_kProdStrictClass_iff_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    {α : L → Type*} [∀ i, Fintype (α i)]
    (D : ℕ → Set (H_L α)) (F : SetPartIdeal L → Set (H_L α))
    (hF_def : ∀ m : ℕ, D m = F (kProdSetIdeal L m))
    (hF_mono : ∀ ⦃υI ξI : SetPartIdeal L⦄, υI ≤ ξI → F υI ⊆ F ξI)
    (hF_sub : ∀ m : ℕ, D m ⊆ FullStateSpace α)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (ρ : H_L α) :
    (ρ.IsDensityMatrix ∧
      (∀ x : kProdIdealSubposet L, x ∈ kProdChainFilter L hk1 hkn → ρ ∈ F x.1) ∧
      (∀ x : kProdIdealSubposet L, x ∉ kProdChainFilter L hk1 hkn → ρ ∉ F x.1)) ↔
      ρ ∈ D k \ (if k = 1 then ∅ else D (k - 1)) := by
  simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨_, h_in, h_out⟩
    refine ⟨?_, ?_⟩
    · rw [hF_def]
      exact h_in ⟨kProdSetIdeal L k, ⟨k, hk1, hkn, rfl⟩⟩
        ((mem_kProdChainFilter_iff L hk1 hkn _).mpr le_rfl)
    · split_ifs with hk_eq
      · simp
      · have hkm1 : 1 ≤ k - 1 := by omega
        have hk1_le : k - 1 ≤ Fintype.card L := by omega
        have hnot_mem : (⟨kProdSetIdeal L (k - 1), ⟨k - 1, hkm1, hk1_le, rfl⟩⟩ :
            kProdIdealSubposet L) ∉ kProdChainFilter L hk1 hkn := by
          rw [mem_kProdChainFilter_iff, kProdSetIdeal_le_iff hkm1 hk1_le hk1 hkn]
          omega
        rw [hF_def]
        exact h_out _ hnot_mem
  · rintro ⟨hmem, hnotmem⟩
    refine ⟨hF_sub k hmem, ?_, ?_⟩
    · rintro ⟨ξI, l, hl1, hln, rfl⟩ hle
      rw [mem_kProdChainFilter_iff] at hle
      rw [hF_def] at hmem
      exact hF_mono hle hmem
    · rintro ⟨ξI, l, hl1, hln, rfl⟩ hnot_le hρl
      rw [mem_kProdChainFilter_iff] at hnot_le
      have hlk : l < k := by
        by_contra hle
        push Not at hle
        exact hnot_le (kProdSetIdeal_mono_nat hk1 hle hln)
      have hne_1 : k ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne_1, hF_def] at hnotmem
      exact hnotmem (hF_mono (kProdSetIdeal_mono_nat hl1 (by omega) (by omega)) hρl)

/-- Set-difference characterization of strict `k`-producibly uncorrelated states:
`\mathcal{C}_{k\text{-prod unc}} = \mathcal{D}_{k\text{-prod unc}} \setminus
\mathcal{D}_{(k-1)\text{-prod unc}}` (with `\emptyset` when `k = 1`). -/
theorem kProdStrictUncorrClass_eq_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    KProdStrictUncorrClass α hk1 hkn =
      KProdUncorrStateSet α k \
        (if k = 1 then ∅ else KProdUncorrStateSet α (k - 1)) := by
  ext ρ
  rw [kProdStrictUncorrClass_def, mem_coarseClassUncorrStateSet_iff]
  exact mem_kProdStrictClass_iff_sdiff (KProdUncorrStateSet α) (XiIdealUncorrStateSet α)
    (fun _ => rfl) (fun _ _ h => xiIdealUncorrStateSet_mono α h)
    (kProdUncorrStateSet_subset_fullStateSpace α) hk1 hkn ρ

/-- Set-difference characterization of strict `k`-producibly separable states:
`\mathcal{C}_{k\text{-prod sep}} = \mathcal{D}_{k\text{-prod sep}} \setminus
\mathcal{D}_{(k-1)\text{-prod sep}}` (with `\emptyset` when `k = 1`). -/
theorem kProdStrictSepClass_eq_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) :
    KProdStrictSepClass α hk1 hkn =
      KProdSepStateSet α k \
        (if k = 1 then ∅ else KProdSepStateSet α (k - 1)) := by
  ext ρ
  rw [kProdStrictSepClass_def, mem_coarseClassSepStateSet_iff]
  exact mem_kProdStrictClass_iff_sdiff (KProdSepStateSet α) (XiIdealSepStateSet α)
    (fun _ => rfl) (fun _ _ h => xiIdealSepStateSet_mono α h)
    (kProdSepStateSet_subset_fullStateSpace α) hk1 hkn ρ

theorem disjoint_kProdStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    (hne : k ≠ l) :
    Disjoint (KProdStrictUncorrClass α hk1 hkn) (KProdStrictUncorrClass α hl1 hln) :=
  disjoint_coarseClassUncorrStateSet α (kProdIdealSubposet L)
    (mt (kProdChainFilter_eq_iff L hk1 hkn hl1 hln).mp hne)

theorem disjoint_kProdStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    (hne : k ≠ l) :
    Disjoint (KProdStrictSepClass α hk1 hkn) (KProdStrictSepClass α hl1 hln) :=
  disjoint_coarseClassSepStateSet α (kProdIdealSubposet L)
    (mt (kProdChainFilter_eq_iff L hk1 hkn hl1 hln).mp hne)

/-- Every nonempty upper set in `kProdIdealSubposet L` is a principal chain filter
`kProdChainFilter L hk1 hkn`. -/
private lemma kProd_nonemptyUpperSet_eq_chainFilter {L : Type*} [Fintype L] [DecidableEq L]
    (u : NonemptyUpperSet (kProdIdealSubposet L)) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L), u = kProdChainFilter L hk1 hkn := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 (Fintype.card L)).filter fun k =>
    ∃ h : k ∈ Set.Icc 1 (Fintype.card L),
      (⟨kProdSetIdeal L k, ⟨k, h.1, h.2, rfl⟩⟩ : kProdIdealSubposet L) ∈ u
  have hS_ne : S.Nonempty := by
    obtain ⟨⟨ξI, k, hk1, hkn, rfl⟩, hu⟩ := u.nonempty
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ⟨hk1, hkn⟩, hu⟩⟩
  let k_min : ℕ := S.min' hS_ne
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  obtain ⟨⟨hk1, hkn⟩, hu_min⟩ := hk_mem.2
  refine ⟨k_min, hk1, hkn, NonemptyUpperSet.ext_set ?_⟩
  ext x
  rcases x with ⟨ξI, l, hl1, hln, rfl⟩
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_kProdChainFilter_iff,
    kProdSetIdeal_le_iff hl1 hln hk1 hkn]
  constructor
  · intro hl_u
    exact Finset.min'_le S l (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hln⟩,
      ⟨hl1, hln⟩, hl_u⟩)
  · intro hle
    exact u.upper (kProdSetIdeal_mono_nat hk1 hle hln) hu_min

/-- Strict `k`-producibly uncorrelated classes cover `FullStateSpace α`. -/
theorem iUnion_kProdStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    (⋃ k : ℕ, ⋃ hk : 1 ≤ k ∧ k ≤ Fintype.card L, KProdStrictUncorrClass α hk.1 hk.2) =
      FullStateSpace α := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun k hk ρ hρ => ?_
    exact (kProdStrictUncorrClass_def α hk.1 hk.2 ▸ hρ).1
  · intro ρ hρ
    have hcov : ρ ∈ ⋃ u : NonemptyUpperSet (kProdIdealSubposet L),
        CoarseClassUncorrStateSet α (kProdIdealSubposet L) u :=
      (iUnion_coarseClassUncorrStateSet α (top_mem_kProdIdealSubposet L hn)).symm ▸ hρ
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcov
    obtain ⟨k, hk1, hkn, rfl⟩ := kProd_nonemptyUpperSet_eq_chainFilter u
    exact Set.mem_iUnion₂.mpr ⟨k, ⟨hk1, hkn⟩, hu⟩

/-- Strict `k`-producibly separable classes cover `FullStateSpace α`. -/
theorem iUnion_kProdStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    (⋃ k : ℕ, ⋃ hk : 1 ≤ k ∧ k ≤ Fintype.card L, KProdStrictSepClass α hk.1 hk.2) =
      FullStateSpace α := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun k hk ρ hρ => ?_
    exact (kProdStrictSepClass_def α hk.1 hk.2 ▸ hρ).1
  · intro ρ hρ
    have hcov : ρ ∈ ⋃ u : NonemptyUpperSet (kProdIdealSubposet L),
        CoarseClassSepStateSet α (kProdIdealSubposet L) u :=
      (iUnion_coarseClassSepStateSet α (top_mem_kProdIdealSubposet L hn)).symm ▸ hρ
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcov
    obtain ⟨k, hk1, hkn, rfl⟩ := kProd_nonemptyUpperSet_eq_chainFilter u
    exact Set.mem_iUnion₂.mpr ⟨k, ⟨hk1, hkn⟩, hu⟩

private lemma le_of_kProdChainFilter_le {L : Type*} [Fintype L] [DecidableEq L] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    (hle : kProdChainFilter L hk1 hkn ≤ kProdChainFilter L hl1 hln) : l ≤ k := by
  let x : kProdIdealSubposet L := ⟨kProdSetIdeal L k, ⟨k, hk1, hkn, rfl⟩⟩
  have hmem : kProdSetIdeal L l ≤ kProdSetIdeal L k :=
    (mem_kProdChainFilter_iff L hl1 hln x).mp
      (hle ((mem_kProdChainFilter_iff L hk1 hkn x).mpr le_rfl))
  exact (kProdSetIdeal_le_iff hk1 hkn hl1 hln).mp hmem

theorem le_of_lo_kProdStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    {ρ : H_L α} (hρ : ρ ∈ KProdStrictUncorrClass α hk1 hkn)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    (hΦρ : Φ ρ ∈ KProdStrictUncorrClass α hl1 hln) :
    l ≤ k :=
  le_of_kProdChainFilter_le hk1 hkn hl1 hln
    (le_of_lo_coarseClassUncorrStateSet α (kProdIdealSubposet L) hρ hΦ hΦρ)

theorem le_of_locc_kProdStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    {ρ : H_L α} (hρ : ρ ∈ KProdStrictSepClass α hk1 hkn)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    (hΦρ : Φ ρ ∈ KProdStrictSepClass α hl1 hln) :
    l ≤ k :=
  le_of_kProdChainFilter_le hk1 hkn hl1 hln
    (le_of_locc_coarseClassSepStateSet α (kProdIdealSubposet L) hρ hΦ hΦρ)

theorem le_of_locc_postState_kProdStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L)
    {ρ : H_L α} (hρ : ρ ∈ KProdStrictSepClass α hk1 hkn) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ) (ω : Ω)
    (hpost : ℰ.postState ω ρ ∈ KProdStrictSepClass α hl1 hln) :
    l ≤ k :=
  le_of_kProdChainFilter_le hk1 hkn hl1 hln
    (le_of_locc_postState_coarseClassSepStateSet α (kProdIdealSubposet L) hρ hℰ ω hpost)

end KProducibility

end Papers.arxiv_1906_10798
