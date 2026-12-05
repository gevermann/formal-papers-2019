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
# `k`-Stretchability of Correlation, Entanglement, and Strict Classes

This module formalizes Section 5.3 of Szilárd Szalay,
*"k-stretchability of entanglement, and the duality of k-separability and k-producibility"*
(*Quantum* 3, 204 (2019); `arXiv:1906.10798`):

- State sets `KStrUncorrStateSet α k` (`\mathcal{D}_{k\text{-str unc}}`) and
  `KStrSepStateSet α k` (`\mathcal{D}_{k\text{-str sep}}`), mixture characterization, compactness,
  convexity, `LO`/`LOCC` closure, `sitePermChannel` invariance, boundary identities
  (`k < -(n - 1)` and `n - 1 ≤ k`), and order embeddings Eq. (53a),
  Eq. (53b) over achieved ranks.
- Measures `kStrCorrelation α k` (Eq. (54a)) and `kStrEntanglement α k`
  (Eq. (54b)), minimum over `max_{X ∈ ξ} |X| - |ξ| ≤ k`, nonnegativity, pure-state
  coincidence, faithfulness, `LO`/strong-`LOCC` monotonicity, convexity, `sitePermChannel`
  invariance, and chain monotonicity Eq. (55a), Eq. (55b) over achieved ranks.
- Strict classes `KStrStrictUncorrClass` and `KStrStrictSepClass` over `kStrIdealSubposet L`
  (indexed by achieved ranks `kStrRankPred L k`), set-difference characterizations via predecessor
  achieved rank `kStrPrevRank L k` (accounting for unachieved gap ranks `±(|L| - 2)` when
  `2 ≤ |L|`), disjointness, exact state-space partitions, and `LO`/selective-`LOCC` conversion
  hierarchies.

## Main declarations

- `KStrUncorrStateSet`, `KStrSepStateSet`, `mem_kStrUncorrStateSet_iff`,
  `mem_kStrSepStateSet_iff_mixture`, `kStrUncorrStateSet_subset_iff`,
  `kStrSepStateSet_subset_iff`: `k`-stretchably uncorrelated and separable states.
- `kStrCorrelation`, `kStrEntanglement`, `isLeast_kStrCorrelation`,
  `kStrCorrelation_eq_zero_iff`, `kStrEntanglement_eq_zero_iff`, `kStrCorrelation_lo_le`,
  `kStrEntanglement_strong_monotonicity`, `kStrCorrelation_anti_iff`,
  `kStrEntanglement_anti_iff`: `k`-stretchability measures and properties.
- `kStrRankPred`, `kStrPrevRank`, `kStrIdealSubposet`, `kStrChainFilter`, `KStrStrictUncorrClass`,
  `KStrStrictSepClass`, `kStrStrictUncorrClass_eq_sdiff`, `kStrStrictSepClass_eq_sdiff`,
  `disjoint_kStrStrictUncorrClass`, `disjoint_kStrStrictSepClass`, `iUnion_kStrStrictUncorrClass`,
  `iUnion_kStrStrictSepClass`, `le_of_lo_kStrStrictUncorrClass`, `le_of_locc_kStrStrictSepClass`:
  strict `k`-stretchability classes.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`): Section 5.3
  (Eq. (53), Eq. (54),
  Eq. (55a), Eq. (55b), strict `k`-stretchability classes).

## Formalization notes

- For `2 ≤ |L|`, the ranks `-(|L| - 2)` and `|L| - 2` are not achieved by any partition of `L`,
  making `kStrSetIdeal L (±(|L| - 2)) = kStrSetIdeal L (±(|L| - 2) - 1)`. Thus the chain
  biconditionals Eq. (53), Eq. (55a), Eq. (55b) and
  injective strict-class indexing require excluding the gap ranks `±(|L| - 2)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator
open scoped Papers.arxiv_1906_10798

section KStretchability

/-! ### `k`-Stretchably Uncorrelated and Separable State Sets (`Section 5.3`) -/

/-- The set `\mathcal{D}_{k\text{-str unc}} :=
\mathcal{D}_{\boldsymbol{\xi}_{k\text{-str}}\text{-unc}}` of `k`-stretchably uncorrelated
states. -/
def KStrUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) : Set (H_L α) :=
  XiIdealUncorrStateSet α (kStrSetIdeal L k)

theorem kStrUncorrStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    KStrUncorrStateSet α k = XiIdealUncorrStateSet α (kStrSetIdeal L k) := rfl

@[simp]
theorem kStrUncorrStateSet_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    KStrUncorrStateSet α k =
      IntIdealUncorrStateSet α (kStrNonemptyIntIdeal (Fintype.card L) k) := by
  rw [kStrUncorrStateSet_def, intIdealUncorrStateSet_eq_xiIdeal, embedII_kStrNonemptyIntIdeal]

theorem mem_kStrUncorrStateSet_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L)
    {k : ℤ} (hk : -(Fintype.card L - 1 : ℤ) ≤ k) {ρ : H_L α} :
    ρ ∈ KStrUncorrStateSet α k ↔
      ∃ ξ : SetPart L, setPartRank ξ ≤ k ∧ ρ ∈ XiUncorrStateSet α ξ := by
  rw [kStrUncorrStateSet_def, mem_xiIdealUncorrStateSet_iff]
  refine exists_congr fun ξ => and_congr_left fun _ => ?_
  rw [mem_kStrSetIdeal_iff hn hk]

/-- The set `\mathcal{D}_{k\text{-str sep}} := \mathrm{Conv}(\mathcal{D}_{k\text{-str unc}})`
of `k`-stretchably separable (`k`-stretchable) states. -/
def KStrSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) : Set (H_L α) :=
  convexHull ℝ (KStrUncorrStateSet α k)

theorem kStrSepStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    KStrSepStateSet α k = convexHull ℝ (KStrUncorrStateSet α k) := rfl

@[simp]
theorem kStrSepStateSet_eq_xiIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    KStrSepStateSet α k = XiIdealSepStateSet α (kStrSetIdeal L k) := rfl

@[simp]
theorem kStrSepStateSet_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    KStrSepStateSet α k =
      IntIdealSepStateSet α (kStrNonemptyIntIdeal (Fintype.card L) k) := by
  rw [kStrSepStateSet_eq_xiIdeal, intIdealSepStateSet_eq_xiIdeal, embedII_kStrNonemptyIntIdeal]

theorem kStrUncorrStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    KStrUncorrStateSet α k ⊆ FullStateSpace α :=
  xiIdealUncorrStateSet_subset_fullStateSpace α (kStrSetIdeal L k)

theorem kStrSepStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    KStrSepStateSet α k ⊆ FullStateSpace α :=
  xiIdealSepStateSet_subset_fullStateSpace α (kStrSetIdeal L k)

theorem isCompact_kStrUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    IsCompact (KStrUncorrStateSet α k) :=
  isCompact_xiIdealUncorrStateSet α (kStrSetIdeal L k)

theorem isCompact_kStrSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    IsCompact (KStrSepStateSet α k) :=
  isCompact_xiIdealSepStateSet α (kStrSetIdeal L k)

theorem convex_kStrSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (k : ℤ) :
    Convex ℝ (KStrSepStateSet α k) :=
  convex_xiIdealSepStateSet α (kStrSetIdeal L k)

/-- Explicit mixture formula for `KStrSepStateSet α k`: convex combinations of `ξ`-tensor products
with `setPartRank ξ ≤ k`. -/
theorem mem_kStrSepStateSet_iff_mixture {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L)
    {k : ℤ} (hk : -(Fintype.card L - 1 : ℤ) ≤ k) {ρ : H_L α} :
    ρ ∈ KStrSepStateSet α k ↔
      ∃ (N : ℕ) (p : Fin N → ℝ) (ξ : Fin N → SetPart L)
        (σs : ∀ j : Fin N, ∀ X : (ξ j).parts, H_X α X.1),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, setPartRank (ξ j) ≤ k) ∧
          (∀ j X, (σs j X).IsDensityMatrix) ∧
          ρ = ∑ j : Fin N, p j • partitionTensor α (ξ j) (σs j) := by
  classical
  constructor
  · intro hρ
    rw [kStrSepStateSet_def, convexHull_eq] at hρ
    obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hρ
    have hρ_eq : ρ = ∑ m ∈ s, w m • z m := by
      simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    have hpart (j : Fin (Fintype.card s)) :
        ∃ (ξj : SetPart L) (σj : ∀ X : ξj.parts, H_X α X.1),
          setPartRank ξj ≤ k ∧ (∀ X, (σj X).IsDensityMatrix) ∧
            z (e j).1 = partitionTensor α ξj σj := by
      obtain ⟨ξj, hξj, σj, hσj, hzj⟩ :=
        (mem_kStrUncorrStateSet_iff α hn hk).mp (hz_mem (e j).1 (e j).2)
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
    refine (convex_kStrSepStateSet α k).sum_mem (fun j _ => hp_nn j) hp_sum fun j _ => ?_
    exact subset_convexHull ℝ _ ((mem_kStrUncorrStateSet_iff α hn hk).mpr
      ⟨ξ j, hkξ j, σs j, hdm j, rfl⟩)

theorem IsLOChannel.mapsTo_kStrUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ) :
    Set.MapsTo Φ (KStrUncorrStateSet α k) (KStrUncorrStateSet α k) :=
  hΦ.mapsTo_xiIdealUncorrStateSet α (kStrSetIdeal L k)

theorem IsLOCCInstrument.postState_mem_kStrSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    (ω : Ω) {ρ : H_L α} (hρ : ρ ∈ KStrSepStateSet α k) :
    ℰ.postState ω ρ ∈ KStrSepStateSet α k :=
  hℰ.postState_mem_xiIdealSepStateSet α (kStrSetIdeal L k) ω hρ

theorem IsLOCCChannel.mapsTo_kStrSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ) :
    Set.MapsTo Φ (KStrSepStateSet α k) (KStrSepStateSet α k) :=
  hΦ.mapsTo_xiIdealSepStateSet α (kStrSetIdeal L k)

theorem sitePermChannel_mem_kStrUncorrStateSet_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nontrivial A] (σ : Equiv.Perm L) (k : ℤ)
    (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ ∈ KStrUncorrStateSet (fun _ : L => A) k ↔
      ρ ∈ KStrUncorrStateSet (fun _ : L => A) k := by
  have hmem : kStrSetIdeal L k ∈ P_II_pinv L := ⟨kStrNonemptyIntIdeal (Fintype.card L) k,
    embedII_kStrNonemptyIntIdeal L k⟩
  constructor
  · intro h
    have h1 := (mem_P_II_pinv_iff_sitePermChannel (A := A) (kStrSetIdeal L k)).mp hmem σ⁻¹ _ h
    have hid : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) = ρ := by
      rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
    rwa [hid] at h1
  · exact (mem_P_II_pinv_iff_sitePermChannel (A := A) (kStrSetIdeal L k)).mp hmem σ ρ

theorem sitePermChannel_mem_kStrSepStateSet_iff {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Nontrivial A] (σ : Equiv.Perm L) (k : ℤ)
    (ρ : H_L (fun _ : L => A)) :
    sitePermChannel L A σ ρ ∈ KStrSepStateSet (fun _ : L => A) k ↔
      ρ ∈ KStrSepStateSet (fun _ : L => A) k := by
  have hmem : kStrSetIdeal L k ∈ P_II_pinv L := ⟨kStrNonemptyIntIdeal (Fintype.card L) k,
    embedII_kStrNonemptyIntIdeal L k⟩
  constructor
  · intro h
    have h1 := (mem_P_II_pinv_iff_sitePermChannel_sep (A := A) (kStrSetIdeal L k)).mp hmem σ⁻¹ _ h
    have hid : sitePermChannel L A σ⁻¹ (sitePermChannel L A σ ρ) = ρ := by
      rw [← sitePermChannel_mul, inv_mul_cancel, sitePermChannel_one, QuantumChannel.id_apply]
    rwa [hid] at h1
  · exact (mem_P_II_pinv_iff_sitePermChannel_sep (A := A) (kStrSetIdeal L k)).mp hmem σ ρ

/-- Boundary identity for `k < -(|L| - 1)`: `KStrUncorrStateSet α k = XiUncorrStateSet α ⊥`. -/
theorem kStrUncorrStateSet_eq_bot_of_lt {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L)
    {k : ℤ} (hk : k < -(Fintype.card L - 1 : ℤ)) :
    KStrUncorrStateSet α k = XiUncorrStateSet α ⊥ := by
  rw [kStrUncorrStateSet_def, kStrSetIdeal_eq_bot_of_lt hn hk]
  exact xiIdealUncorrStateSet_principal α ⊥

/-- Boundary identity for `k < -(|L| - 1)` (separable):
`KStrSepStateSet α k = XiSepStateSet α ⊥`. -/
theorem kStrSepStateSet_eq_bot_of_lt {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L)
    {k : ℤ} (hk : k < -(Fintype.card L - 1 : ℤ)) :
    KStrSepStateSet α k = XiSepStateSet α ⊥ := by
  rw [kStrSepStateSet_def, kStrUncorrStateSet_eq_bot_of_lt α hn hk, xiSepStateSet_def]

/-- Boundary identity for `k ≥ |L| - 1`: `KStrUncorrStateSet α k = FullStateSpace α`. -/
theorem kStrUncorrStateSet_eq_top_of_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L)
    {k : ℤ} (hk : (Fintype.card L - 1 : ℤ) ≤ k) :
    KStrUncorrStateSet α k = FullStateSpace α := by
  have htop : (principalLower (⊤ : SetPart L) : SetPartIdeal L) = ⊤ := by
    apply NonemptyLowerSet.ext_set
    ext ξ
    exact ⟨fun _ => Set.mem_univ ξ, fun _ => NonemptyLowerSet.mem_principalLower_iff.mpr le_top⟩
  rw [kStrUncorrStateSet_def, kStrSetIdeal_eq_top_of_le hn hk, ← htop,
    xiIdealUncorrStateSet_principal α ⊤, xiUncorrStateSet_top α]

/-- Exact achieved-rank predicate in `kStrIdealSubposet L`: `-(|L| - 1) ≤ k ≤ |L| - 1` and
`k ≠ ±(|L| - 2)` when `2 ≤ |L|`. -/
def kStrRankPred (L : Type*) [Fintype L] (k : ℤ) : Prop :=
  -(Fintype.card L - 1 : ℤ) ≤ k ∧ k ≤ (Fintype.card L - 1 : ℤ) ∧
    (2 ≤ Fintype.card L → k ≠ -(Fintype.card L - 2 : ℤ) ∧ k ≠ (Fintype.card L - 2 : ℤ))

theorem kStrRankPred_def (L : Type*) [Fintype L] (k : ℤ) :
    kStrRankPred L k ↔
      -(Fintype.card L - 1 : ℤ) ≤ k ∧ k ≤ (Fintype.card L - 1 : ℤ) ∧
        (2 ≤ Fintype.card L →
          k ≠ -(Fintype.card L - 2 : ℤ) ∧ k ≠ (Fintype.card L - 2 : ℤ)) := Iff.rfl

theorem kStrUncorrStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (hn : 0 < Fintype.card L) {l k : ℤ}
    (hk_low : -(Fintype.card L - 1 : ℤ) ≤ k) (hk_high : k ≤ (Fintype.card L - 1 : ℤ))
    (hl_low : -(Fintype.card L - 1 : ℤ) ≤ l) (hl_high : l ≤ (Fintype.card L - 1 : ℤ))
    (hl_ach : 2 ≤ Fintype.card L →
      l ≠ -(Fintype.card L - 2 : ℤ) ∧ l ≠ (Fintype.card L - 2 : ℤ)) :
    KStrUncorrStateSet α l ⊆ KStrUncorrStateSet α k ↔ l ≤ k := by
  rw [kStrUncorrStateSet_def, kStrUncorrStateSet_def, xiIdealUncorrStateSet_subset_iff]
  exact kStrSetIdeal_le_iff hn hk_low hk_high hl_low hl_high hl_ach

theorem kStrSepStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (hn : 0 < Fintype.card L) {l k : ℤ}
    (hk_low : -(Fintype.card L - 1 : ℤ) ≤ k) (hk_high : k ≤ (Fintype.card L - 1 : ℤ))
    (hl_low : -(Fintype.card L - 1 : ℤ) ≤ l) (hl_high : l ≤ (Fintype.card L - 1 : ℤ))
    (hl_ach : 2 ≤ Fintype.card L →
      l ≠ -(Fintype.card L - 2 : ℤ) ∧ l ≠ (Fintype.card L - 2 : ℤ)) :
    KStrSepStateSet α l ⊆ KStrSepStateSet α k ↔ l ≤ k := by
  rw [kStrSepStateSet_eq_xiIdeal, kStrSepStateSet_eq_xiIdeal, xiIdealSepStateSet_subset_iff]
  exact kStrSetIdeal_le_iff hn hk_low hk_high hl_low hl_high hl_ach

/-! ### `k`-Stretchability Correlation & Entanglement Measures (Eq. (54a),
Eq. (54b), Eq. (55a), Eq. (55b)) -/

/-- `k`-stretchability correlation
`C_{k\text{-str}}(\rho) := C_{\boldsymbol{\xi}_{k\text{-str}}}(\rho)` (Eq. (54a)). -/
def kStrCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) (ρ : H_L α) : ℝ :=
  xiIdealCorrelation α (kStrSetIdeal L k) ρ

/-- `k`-stretchability entanglement
`E_{k\text{-str}}(\rho) := E_{\boldsymbol{\xi}_{k\text{-str}}}(\rho)` (Eq. (54b)). -/
def kStrEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) (ρ : H_L α) : ℝ :=
  xiIdealEntanglement α (kStrSetIdeal L k) ρ

theorem kStrCorrelation_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) (ρ : H_L α) :
    kStrCorrelation α k ρ = xiIdealCorrelation α (kStrSetIdeal L k) ρ := rfl

theorem kStrEntanglement_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) (ρ : H_L α) :
    kStrEntanglement α k ρ = xiIdealEntanglement α (kStrSetIdeal L k) ρ := rfl

@[simp]
theorem kStrCorrelation_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) (ρ : H_L α) :
    kStrCorrelation α k ρ =
      intIdealCorrelation α (kStrNonemptyIntIdeal (Fintype.card L) k) ρ := by
  rw [kStrCorrelation_def, intIdealCorrelation_eq_xiIdeal, embedII_kStrNonemptyIntIdeal]

@[simp]
theorem kStrEntanglement_eq_intIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) (ρ : H_L α) :
    kStrEntanglement α k ρ =
      intIdealEntanglement α (kStrNonemptyIntIdeal (Fintype.card L) k) ρ := by
  rw [kStrEntanglement_def, intIdealEntanglement_eq_xiIdeal, embedII_kStrNonemptyIntIdeal]

/-- Minimum-over-partitions formula Eq. (54a):
`C_{k\text{-str}}(\rho) = \min_{\xi : \max_{X \in \xi} |X| - |\xi| \le k} C_\xi(\rho)`. -/
theorem isLeast_kStrCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) {k : ℤ} (hk : -(Fintype.card L - 1 : ℤ) ≤ k)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    IsLeast ((fun ξ => xiCorrelation α ξ ρ) '' {ξ : SetPart L | setPartRank ξ ≤ k})
      (kStrCorrelation α k ρ) := by
  have heq : {ξ : SetPart L | setPartRank ξ ≤ k} = (kStrSetIdeal L k : Set (SetPart L)) := by
    ext ξ
    simp [mem_kStrSetIdeal_iff hn hk]
  rw [heq, kStrCorrelation_def]
  exact isLeast_xiIdealCorrelation α (kStrSetIdeal L k) hρ

theorem kStrCorrelation_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ kStrCorrelation α k ρ :=
  xiIdealCorrelation_nonneg α (kStrSetIdeal L k) hρ

theorem kStrEntanglement_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ kStrEntanglement α k ρ :=
  xiIdealEntanglement_nonneg α (kStrSetIdeal L k) hρ

theorem kStrEntanglement_eq_kStrCorrelation_of_isPureState {L : Type*} [Fintype L]
    [DecidableEq L] (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℤ) {π : H_L α} (hπ : IsPureState π) :
    kStrEntanglement α k π = kStrCorrelation α k π :=
  xiIdealEntanglement_eq_xiIdealCorrelation_of_isPureState α (kStrSetIdeal L k) hπ

theorem kStrCorrelation_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kStrCorrelation α k ρ = 0 ↔ ρ ∈ KStrUncorrStateSet α k :=
  xiIdealCorrelation_eq_zero_iff α (kStrSetIdeal L k) hρ

theorem kStrEntanglement_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kStrEntanglement α k ρ = 0 ↔ ρ ∈ KStrSepStateSet α k :=
  xiIdealEntanglement_eq_zero_iff α (kStrSetIdeal L k) hρ

theorem kStrCorrelation_lo_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℤ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kStrCorrelation α k (Φ ρ) ≤ kStrCorrelation α k ρ :=
  xiIdealCorrelation_lo_le α (kStrSetIdeal L k) hΦ hρ

theorem convexOn_kStrEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℤ) :
    ConvexOn ℝ (FullStateSpace α) (kStrEntanglement α k) :=
  convexOn_xiIdealEntanglement α (kStrSetIdeal L k)

theorem kStrEntanglement_strong_monotonicity {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℤ) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Ω, ℰ.prob ω ρ * kStrEntanglement α k (ℰ.postState ω ρ) ≤
      kStrEntanglement α k ρ :=
  xiIdealEntanglement_strong_monotonicity α (kStrSetIdeal L k) hℰ hρ

theorem kStrEntanglement_locc_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (k : ℤ) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kStrEntanglement α k (Φ ρ) ≤ kStrEntanglement α k ρ :=
  xiIdealEntanglement_locc_le α (kStrSetIdeal L k) hΦ hρ

theorem kStrCorrelation_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (k : ℤ) (ρ : H_L (fun _ : L => A)) :
    kStrCorrelation (fun _ : L => A) k (sitePermChannel L A σ ρ) =
      kStrCorrelation (fun _ : L => A) k ρ := by
  simp only [kStrCorrelation_eq_intIdeal]
  exact intIdealCorrelation_sitePermChannel σ (kStrNonemptyIntIdeal (Fintype.card L) k) ρ

theorem kStrEntanglement_sitePermChannel {L A : Type*} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm L) (k : ℤ) (ρ : H_L (fun _ : L => A)) :
    kStrEntanglement (fun _ : L => A) k (sitePermChannel L A σ ρ) =
      kStrEntanglement (fun _ : L => A) k ρ := by
  simp only [kStrEntanglement_eq_intIdeal]
  exact intIdealEntanglement_sitePermChannel σ (kStrNonemptyIntIdeal (Fintype.card L) k) ρ

/-- Chain monotonicity Eq. (55a) for `kStrCorrelation` on achieved ranks:
`l ≤ k ↔ ∀ ρ, ρ.IsDensityMatrix → C_{k-str}(ρ) ≤ C_{l-str}(ρ)`. -/
theorem kStrCorrelation_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (hn : 0 < Fintype.card L) {l k : ℤ}
    (hk_low : -(Fintype.card L - 1 : ℤ) ≤ k) (hk_high : k ≤ (Fintype.card L - 1 : ℤ))
    (hl_low : -(Fintype.card L - 1 : ℤ) ≤ l) (hl_high : l ≤ (Fintype.card L - 1 : ℤ))
    (hl_ach : 2 ≤ Fintype.card L →
      l ≠ -(Fintype.card L - 2 : ℤ) ∧ l ≠ (Fintype.card L - 2 : ℤ)) :
    l ≤ k ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → kStrCorrelation α k ρ ≤ kStrCorrelation α l ρ := by
  rw [← kStrSetIdeal_le_iff hn hk_low hk_high hl_low hl_high hl_ach]
  exact xiIdealCorrelation_anti_iff α (kStrSetIdeal L l) (kStrSetIdeal L k)

/-- Chain monotonicity Eq. (55b) for `kStrEntanglement` on achieved ranks:
`l ≤ k ↔ ∀ ρ, ρ.IsDensityMatrix → E_{k-str}(ρ) ≤ E_{l-str}(ρ)`. -/
theorem kStrEntanglement_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (hn : 0 < Fintype.card L) {l k : ℤ}
    (hk_low : -(Fintype.card L - 1 : ℤ) ≤ k) (hk_high : k ≤ (Fintype.card L - 1 : ℤ))
    (hl_low : -(Fintype.card L - 1 : ℤ) ≤ l) (hl_high : l ≤ (Fintype.card L - 1 : ℤ))
    (hl_ach : 2 ≤ Fintype.card L →
      l ≠ -(Fintype.card L - 2 : ℤ) ∧ l ≠ (Fintype.card L - 2 : ℤ)) :
    l ≤ k ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → kStrEntanglement α k ρ ≤ kStrEntanglement α l ρ := by
  rw [← kStrSetIdeal_le_iff hn hk_low hk_high hl_low hl_high hl_ach]
  exact xiIdealEntanglement_anti_iff α (kStrSetIdeal L l) (kStrSetIdeal L k)

/-! ### Strict `k`-Stretchability Classes -/

/-- Set of achieved `k`-stretchability ideals `{kStrSetIdeal L k | kStrRankPred L k}` in
`SetPartIdeal L`. -/
def kStrIdealSubposet (L : Type*) [Fintype L] [DecidableEq L] : Set (SetPartIdeal L) :=
  {ξI : SetPartIdeal L | ∃ k : ℤ, kStrRankPred L k ∧ ξI = kStrSetIdeal L k}

theorem kStrIdealSubposet_def (L : Type*) [Fintype L] [DecidableEq L] :
    kStrIdealSubposet L =
      {ξI : SetPartIdeal L | ∃ k : ℤ, kStrRankPred L k ∧ ξI = kStrSetIdeal L k} := rfl

theorem top_mem_kStrIdealSubposet (L : Type*) [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) : (⊤ : SetPartIdeal L) ∈ kStrIdealSubposet L := by
  refine ⟨(Fintype.card L - 1 : ℤ), ⟨by omega, le_rfl, fun _ => ⟨by omega, by omega⟩⟩, ?_⟩
  exact (kStrSetIdeal_eq_top_of_le hn le_rfl).symm

/-- Upward filter `\uparrow\{\boldsymbol{\xi}_{k\text{-str}}\}` inside `kStrIdealSubposet L` for
an achieved rank `k`. -/
def kStrChainFilter (L : Type*) [Fintype L] [DecidableEq L] {k : ℤ}
    (hk : kStrRankPred L k) :
    NonemptyUpperSet (kStrIdealSubposet L) where
  toUpperSet :=
    { carrier := {x : kStrIdealSubposet L | kStrSetIdeal L k ≤ x.1}
      upper' := fun _ _ hxy hx => Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hx).trans hxy) }
  nonempty' := ⟨⟨kStrSetIdeal L k, ⟨k, hk, rfl⟩⟩, (le_rfl : kStrSetIdeal L k ≤ _)⟩

@[simp, grind =]
theorem mem_kStrChainFilter_iff (L : Type*) [Fintype L] [DecidableEq L] {k : ℤ}
    (hk : kStrRankPred L k) (x : kStrIdealSubposet L) :
    x ∈ kStrChainFilter L hk ↔ kStrSetIdeal L k ≤ x.1 := Iff.rfl

/-- Strict `k`-stretchably uncorrelated states `\mathcal{C}_{k\text{-str unc}}` (Section 5.3)
as the coarsened Level III class on `kStrIdealSubposet L` for an achieved rank `k`. -/
def KStrStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℤ} (hk : kStrRankPred L k) :
    Set (H_L α) :=
  CoarseClassUncorrStateSet α (kStrIdealSubposet L) (kStrChainFilter L hk)

/-- Strict `k`-stretchably separable states `\mathcal{C}_{k\text{-str sep}}` (Section 5.3)
as the coarsened Level III class on `kStrIdealSubposet L` for an achieved rank `k`. -/
def KStrStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℤ} (hk : kStrRankPred L k) :
    Set (H_L α) :=
  CoarseClassSepStateSet α (kStrIdealSubposet L) (kStrChainFilter L hk)

theorem kStrStrictUncorrClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℤ} (hk : kStrRankPred L k) :
    KStrStrictUncorrClass α hk =
      CoarseClassUncorrStateSet α (kStrIdealSubposet L) (kStrChainFilter L hk) := rfl

theorem kStrStrictSepClass_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {k : ℤ} (hk : kStrRankPred L k) :
    KStrStrictSepClass α hk =
      CoarseClassSepStateSet α (kStrIdealSubposet L) (kStrChainFilter L hk) := rfl

private lemma kStrSetIdeal_mono_int {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {l k : ℤ} (hlk : l ≤ k) :
    kStrSetIdeal L l ≤ kStrSetIdeal L k := by
  rcases lt_or_ge l (-(Fintype.card L - 1 : ℤ)) with hl_lt | hl_low
  · rw [kStrSetIdeal_eq_bot_of_lt hn hl_lt]
    exact bot_le
  · rcases le_or_gt ((Fintype.card L - 1 : ℤ)) k with hk_ge | hk_lt
    · rw [kStrSetIdeal_eq_top_of_le hn hk_ge]
      exact le_top
    · intro ξ hξ
      rw [mem_kStrSetIdeal_iff hn hl_low] at hξ
      rw [mem_kStrSetIdeal_iff hn (hl_low.trans hlk)]
      omega

private lemma kStrChainFilter_eq_iff (L : Type*) [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k₁ k₂ : ℤ} (hk₁ : kStrRankPred L k₁) (hk₂ : kStrRankPred L k₂) :
    kStrChainFilter L hk₁ = kStrChainFilter L hk₂ ↔ k₁ = k₂ := by
  constructor
  · intro heq
    have h1 : kStrSetIdeal L k₂ ≤ kStrSetIdeal L k₁ := by
      have hm : (⟨kStrSetIdeal L k₁, ⟨k₁, hk₁, rfl⟩⟩ : kStrIdealSubposet L) ∈
          kStrChainFilter L hk₂ :=
        heq ▸ (mem_kStrChainFilter_iff L hk₁ _).mpr le_rfl
      exact (mem_kStrChainFilter_iff L hk₂ _).mp hm
    have h2 : kStrSetIdeal L k₁ ≤ kStrSetIdeal L k₂ := by
      have hm : (⟨kStrSetIdeal L k₂, ⟨k₂, hk₂, rfl⟩⟩ : kStrIdealSubposet L) ∈
          kStrChainFilter L hk₁ :=
        heq.symm ▸ (mem_kStrChainFilter_iff L hk₂ _).mpr le_rfl
      exact (mem_kStrChainFilter_iff L hk₁ _).mp hm
    rw [kStrSetIdeal_le_iff hn hk₁.1 hk₁.2.1 hk₂.1 hk₂.2.1 hk₂.2.2] at h1
    rw [kStrSetIdeal_le_iff hn hk₂.1 hk₂.2.1 hk₁.1 hk₁.2.1 hk₁.2.2] at h2
    omega
  · rintro rfl; rfl

/-- Immediate predecessor rank below `k` in the achieved-rank chain (skipping gap ranks
`±(|L| - 2)` when `2 ≤ |L|`, so `kStrPrevRank L k = k - 2` when `k - 1 = ±(|L| - 2)`,
equivalently `kStrSetIdeal L (k - 1) = kStrSetIdeal L (kStrPrevRank L k)`). -/
def kStrPrevRank (L : Type*) [Fintype L] (k : ℤ) : ℤ :=
  if 2 ≤ Fintype.card L ∧
      (k - 1 = -(Fintype.card L - 2 : ℤ) ∨ k - 1 = (Fintype.card L - 2 : ℤ))
    then k - 2
    else k - 1

/-- Definitional expansion of `kStrPrevRank`. -/
theorem kStrPrevRank_def (L : Type*) [Fintype L] (k : ℤ) :
    kStrPrevRank L k =
      if 2 ≤ Fintype.card L ∧
          (k - 1 = -(Fintype.card L - 2 : ℤ) ∨ k - 1 = (Fintype.card L - 2 : ℤ))
        then k - 2
        else k - 1 := rfl

theorem kStrSetIdeal_sub_one_eq_prevRank {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℤ} (_hk : kStrRankPred L k)
    (_hne : k ≠ -(Fintype.card L - 1 : ℤ)) :
    kStrSetIdeal L (k - 1) = kStrSetIdeal L (kStrPrevRank L k) := by
  by_cases hgap : 2 ≤ Fintype.card L ∧
      (k - 1 = -(Fintype.card L - 2 : ℤ) ∨ k - 1 = (Fintype.card L - 2 : ℤ))
  · rw [kStrPrevRank, ite_eq_left_iff.mpr fun h => absurd hgap h]
    apply le_antisymm
    · intro ξ hξ
      have hk1_low : -(Fintype.card L - 1 : ℤ) ≤ k - 1 := by omega
      have hk2_low : -(Fintype.card L - 1 : ℤ) ≤ k - 2 := by omega
      rw [mem_kStrSetIdeal_iff hn hk1_low] at hξ
      rw [mem_kStrSetIdeal_iff hn hk2_low]
      have hnot_eq : setPartRank ξ ≠ k - 1 := by
        intro hreq
        have hach := (exists_partRank_eq hn (k - 1)).mp ⟨setPartType ξ, hreq⟩
        rcases hgap.2 with h | h <;> have := hach.2.2 hgap.1 <;> omega
      omega
    · exact kStrSetIdeal_mono_int hn (by omega)
  · rw [kStrPrevRank, ite_eq_right_iff.mpr fun h => absurd h hgap]

private lemma mem_kStrStrictClass_iff_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    {α : L → Type*} [∀ i, Fintype (α i)]
    (hn : 0 < Fintype.card L)
    (D : ℤ → Set (H_L α)) (F : SetPartIdeal L → Set (H_L α))
    (hF_def : ∀ m : ℤ, D m = F (kStrSetIdeal L m))
    (hF_mono : ∀ ⦃υI ξI : SetPartIdeal L⦄, υI ≤ ξI → F υI ⊆ F ξI)
    (hF_sub : ∀ m : ℤ, D m ⊆ FullStateSpace α)
    {k : ℤ} (hk : kStrRankPred L k) (ρ : H_L α) :
    (ρ.IsDensityMatrix ∧
      (∀ x : kStrIdealSubposet L, x ∈ kStrChainFilter L hk → ρ ∈ F x.1) ∧
      (∀ x : kStrIdealSubposet L, x ∉ kStrChainFilter L hk → ρ ∉ F x.1)) ↔
      ρ ∈ D k \ (if k = -(Fintype.card L - 1 : ℤ) then ∅ else D (k - 1)) := by
  simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨_, h_in, h_out⟩
    refine ⟨?_, ?_⟩
    · rw [hF_def]
      exact h_in ⟨kStrSetIdeal L k, ⟨k, hk, rfl⟩⟩
        ((mem_kStrChainFilter_iff L hk _).mpr le_rfl)
    · split_ifs with hk_eq
      · simp
      · have hprev_pred : kStrRankPred L (kStrPrevRank L k) := by
          unfold kStrRankPred at hk
          unfold kStrPrevRank kStrRankPred
          split_ifs with hgap
          · obtain ⟨hn2, h_or⟩ := hgap
            rcases h_or with h | h
            · refine ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
            · refine ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
          · refine ⟨by omega, by omega, fun hn2 => ⟨?_, ?_⟩⟩ <;> omega
        let xprev : kStrIdealSubposet L := ⟨kStrSetIdeal L (kStrPrevRank L k),
          ⟨kStrPrevRank L k, hprev_pred, rfl⟩⟩
        have hnot_mem : xprev ∉ kStrChainFilter L hk := by
          intro hmem
          have hle : kStrSetIdeal L k ≤ kStrSetIdeal L (kStrPrevRank L k) :=
            (mem_kStrChainFilter_iff L hk xprev).mp hmem
          have hle' : k ≤ kStrPrevRank L k :=
            (kStrSetIdeal_le_iff hn hprev_pred.1 hprev_pred.2.1 hk.1 hk.2.1 hk.2.2).mp hle
          revert hle'; unfold kStrPrevRank; split_ifs <;> omega
        rw [hF_def, kStrSetIdeal_sub_one_eq_prevRank hn hk hk_eq]
        exact h_out xprev hnot_mem
  · rintro ⟨hmem, hnotmem⟩
    refine ⟨hF_sub k hmem, ?_, ?_⟩
    · rintro ⟨ξI, l, hl, rfl⟩ hle
      rw [mem_kStrChainFilter_iff] at hle
      rw [hF_def] at hmem
      exact hF_mono hle hmem
    · rintro ⟨ξI, l, hl, rfl⟩ hnot_le hρl
      rw [mem_kStrChainFilter_iff] at hnot_le
      have hlk : l < k := by
        by_contra hle
        push Not at hle
        exact hnot_le (kStrSetIdeal_mono_int hn hle)
      have hne_low : k ≠ -(Fintype.card L - 1 : ℤ) := by
        have := hl.1
        omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne_low, hF_def] at hnotmem
      exact hnotmem (hF_mono (kStrSetIdeal_mono_int hn (by omega)) hρl)

/-- Set-difference characterization of strict `k`-stretchably uncorrelated states for an achieved
rank `k`:
`\mathcal{C}_{k\text{-str unc}} = \mathcal{D}_{k\text{-str unc}} \setminus
\mathcal{D}_{(k-1)\text{-str unc}}` (with `\emptyset` when `k = -(|L| - 1)`). -/
theorem kStrStrictUncorrClass_eq_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L)
    {k : ℤ} (hk : kStrRankPred L k) :
    KStrStrictUncorrClass α hk =
      KStrUncorrStateSet α k \
        (if k = -(Fintype.card L - 1 : ℤ) then ∅ else KStrUncorrStateSet α (k - 1)) := by
  ext ρ
  rw [kStrStrictUncorrClass_def, mem_coarseClassUncorrStateSet_iff]
  exact mem_kStrStrictClass_iff_sdiff hn (KStrUncorrStateSet α) (XiIdealUncorrStateSet α)
    (fun _ => rfl) (fun _ _ h => xiIdealUncorrStateSet_mono α h)
    (kStrUncorrStateSet_subset_fullStateSpace α) hk ρ

/-- Set-difference characterization of strict `k`-stretchably separable states for an achieved
rank `k`:
`\mathcal{C}_{k\text{-str sep}} = \mathcal{D}_{k\text{-str sep}} \setminus
\mathcal{D}_{(k-1)\text{-str sep}}` (with `\emptyset` when `k = -(|L| - 1)`). -/
theorem kStrStrictSepClass_eq_sdiff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L)
    {k : ℤ} (hk : kStrRankPred L k) :
    KStrStrictSepClass α hk =
      KStrSepStateSet α k \
        (if k = -(Fintype.card L - 1 : ℤ) then ∅ else KStrSepStateSet α (k - 1)) := by
  ext ρ
  rw [kStrStrictSepClass_def, mem_coarseClassSepStateSet_iff]
  exact mem_kStrStrictClass_iff_sdiff hn (KStrSepStateSet α) (XiIdealSepStateSet α)
    (fun _ => rfl) (fun _ _ h => xiIdealSepStateSet_mono α h)
    (kStrSepStateSet_subset_fullStateSpace α) hk ρ

theorem disjoint_kStrStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) {k l : ℤ}
    (hk : kStrRankPred L k) (hl : kStrRankPred L l) (hne : k ≠ l) :
    Disjoint (KStrStrictUncorrClass α hk) (KStrStrictUncorrClass α hl) :=
  disjoint_coarseClassUncorrStateSet α (kStrIdealSubposet L)
    (mt (kStrChainFilter_eq_iff L hn hk hl).mp hne)

theorem disjoint_kStrStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) {k l : ℤ}
    (hk : kStrRankPred L k) (hl : kStrRankPred L l) (hne : k ≠ l) :
    Disjoint (KStrStrictSepClass α hk) (KStrStrictSepClass α hl) :=
  disjoint_coarseClassSepStateSet α (kStrIdealSubposet L)
    (mt (kStrChainFilter_eq_iff L hn hk hl).mp hne)

/-- Every nonempty upper set in `kStrIdealSubposet L` is a principal chain filter
`kStrChainFilter L hk`. -/
private lemma kStr_nonemptyUpperSet_eq_chainFilter {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (u : NonemptyUpperSet (kStrIdealSubposet L)) :
    ∃ (k : ℤ) (hk : kStrRankPred L k), u = kStrChainFilter L hk := by
  classical
  let S : Finset ℤ := (Finset.Icc (-(Fintype.card L - 1 : ℤ)) (Fintype.card L - 1 : ℤ)).filter
    fun k => ∃ hk : kStrRankPred L k,
      (⟨kStrSetIdeal L k, ⟨k, hk, rfl⟩⟩ : kStrIdealSubposet L) ∈ u
  have hS_ne : S.Nonempty := by
    obtain ⟨⟨ξI, k, hk, rfl⟩, hu⟩ := u.nonempty
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, hk.2.1⟩, hk, hu⟩⟩
  let k_min : ℤ := S.min' hS_ne
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  obtain ⟨hk, hu_min⟩ := hk_mem.2
  refine ⟨k_min, hk, NonemptyUpperSet.ext_set ?_⟩
  ext x
  rcases x with ⟨ξI, l, hl, rfl⟩
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_kStrChainFilter_iff,
    kStrSetIdeal_le_iff hn hl.1 hl.2.1 hk.1 hk.2.1 hk.2.2]
  constructor
  · intro hl_u
    exact Finset.min'_le S l (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl.1, hl.2.1⟩, hl, hl_u⟩)
  · intro hle
    exact u.upper (kStrSetIdeal_mono_int hn hle) hu_min

/-- Strict `k`-stretchably uncorrelated classes cover `FullStateSpace α`. -/
theorem iUnion_kStrStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    (⋃ k : ℤ, ⋃ hk : kStrRankPred L k, KStrStrictUncorrClass α hk) =
      FullStateSpace α := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun k hk ρ hρ => ?_
    exact (kStrStrictUncorrClass_def α hk ▸ hρ).1
  · intro ρ hρ
    have hcov : ρ ∈ ⋃ u : NonemptyUpperSet (kStrIdealSubposet L),
        CoarseClassUncorrStateSet α (kStrIdealSubposet L) u :=
      (iUnion_coarseClassUncorrStateSet α (top_mem_kStrIdealSubposet L hn)).symm ▸ hρ
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcov
    obtain ⟨k, hk, rfl⟩ := kStr_nonemptyUpperSet_eq_chainFilter hn u
    exact Set.mem_iUnion₂.mpr ⟨k, hk, hu⟩

/-- Strict `k`-stretchably separable classes cover `FullStateSpace α`. -/
theorem iUnion_kStrStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) :
    (⋃ k : ℤ, ⋃ hk : kStrRankPred L k, KStrStrictSepClass α hk) =
      FullStateSpace α := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun k hk ρ hρ => ?_
    exact (kStrStrictSepClass_def α hk ▸ hρ).1
  · intro ρ hρ
    have hcov : ρ ∈ ⋃ u : NonemptyUpperSet (kStrIdealSubposet L),
        CoarseClassSepStateSet α (kStrIdealSubposet L) u :=
      (iUnion_coarseClassSepStateSet α (top_mem_kStrIdealSubposet L hn)).symm ▸ hρ
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcov
    obtain ⟨k, hk, rfl⟩ := kStr_nonemptyUpperSet_eq_chainFilter hn u
    exact Set.mem_iUnion₂.mpr ⟨k, hk, hu⟩

private lemma le_of_kStrChainFilter_le {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k l : ℤ} (hk : kStrRankPred L k) (hl : kStrRankPred L l)
    (hle : kStrChainFilter L hk ≤ kStrChainFilter L hl) : l ≤ k := by
  let x : kStrIdealSubposet L := ⟨kStrSetIdeal L k, ⟨k, hk, rfl⟩⟩
  have hmem : kStrSetIdeal L l ≤ kStrSetIdeal L k :=
    (mem_kStrChainFilter_iff L hl x).mp (hle ((mem_kStrChainFilter_iff L hk x).mpr le_rfl))
  exact (kStrSetIdeal_le_iff hn hk.1 hk.2.1 hl.1 hl.2.1 hl.2.2).mp hmem

theorem le_of_lo_kStrStrictUncorrClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (hn : 0 < Fintype.card L) {k l : ℤ} (hk : kStrRankPred L k) (hl : kStrRankPred L l)
    {ρ : H_L α} (hρ : ρ ∈ KStrStrictUncorrClass α hk)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOChannel α Φ)
    (hΦρ : Φ ρ ∈ KStrStrictUncorrClass α hl) :
    l ≤ k :=
  le_of_kStrChainFilter_le hn hk hl
    (le_of_lo_coarseClassUncorrStateSet α (kStrIdealSubposet L) hρ hΦ hΦρ)

theorem le_of_locc_kStrStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (hn : 0 < Fintype.card L) {k l : ℤ} (hk : kStrRankPred L k) (hl : kStrRankPred L l)
    {ρ : H_L α} (hρ : ρ ∈ KStrStrictSepClass α hk)
    {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)} (hΦ : IsLOCCChannel α Φ)
    (hΦρ : Φ ρ ∈ KStrStrictSepClass α hl) :
    l ≤ k :=
  le_of_kStrChainFilter_le hn hk hl
    (le_of_locc_coarseClassSepStateSet α (kStrIdealSubposet L) hρ hΦ hΦρ)

theorem le_of_locc_postState_kStrStrictSepClass {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (hn : 0 < Fintype.card L) {k l : ℤ} (hk : kStrRankPred L k) (hl : kStrRankPred L l)
    {ρ : H_L α} (hρ : ρ ∈ KStrStrictSepClass α hk) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ) (ω : Ω)
    (hpost : ℰ.postState ω ρ ∈ KStrStrictSepClass α hl) :
    l ≤ k :=
  le_of_kStrChainFilter_le hn hk hl
    (le_of_locc_postState_coarseClassSepStateSet α (kStrIdealSubposet L) hρ hℰ ω hpost)

end KStretchability

end Papers.arxiv_1906_10798
