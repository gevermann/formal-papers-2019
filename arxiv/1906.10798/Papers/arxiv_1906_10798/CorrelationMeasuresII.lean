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

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_1906_10798.ConvexRoofEntanglement
public import Papers.arxiv_1906_10798.CorrelationMeasuresI
public import Papers.arxiv_1906_10798.LevelIStates
public import Papers.arxiv_1906_10798.LocalOperations
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.PosetCoarsening
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.QuantumDataProcessing
public import Papers.arxiv_1906_10798.RelEntDistance
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Level II State Classes, Correlation, and Convex-Roof Entanglement Measures

This module formalizes Section 2.3 of Szilárd Szalay,
*"k-stretchability of entanglement, and the duality of k-separability and k-producibility"*
(*Quantum* 3, 204 (2019); `arXiv:1906.10798`): the Level II state classes
`\mathcal{D}_{\boldsymbol{\xi}\text{-unc}}` and `\mathcal{D}_{\boldsymbol{\xi}\text{-sep}}`
indexed by nonempty set-partition ideals `\boldsymbol{\xi} \in P_{\mathrm{II}}`, their
preparation from `⊥`-uncorrelated states and closure under `LO`/`LOCC`, block-GHZ witnesses,
Level II order embeddings Eq. (9), Level II correlation `C_{\boldsymbol{\xi}}` (Eq. (10a)), and
convex-roof entanglement of formation `E_{\boldsymbol{\xi}}` (Eq. (10b), Eq. (10c)),
together with faithfulness, `LO`/selective-`LOCC` monotonicity, convexity, and biconditional
multipartite monotonicity Eq. (11).

## Main declarations

- `XiIdealUncorrStateSet`, `XiIdealSepStateSet`, `isCompact_xiIdealUncorrStateSet`,
  `isCompact_xiIdealSepStateSet`, `convex_xiIdealSepStateSet`, `xiIdealUncorrStateSet_principal`,
  `xiIdealSepStateSet_principal`: Level II state classes (Eq. (8a), Eq. (8b))
  and compatibility with principal ideals `\downarrow\{\xi\}`.
- `mem_xiIdealUncorrStateSet_iff_prepare`, `mem_xiIdealSepStateSet_iff_prepare_mixture`,
  `IsXiLOCCInstrument.mono`, `IsLOCCInstrument.isXiLOCCInstrument`,
  `IsLOChannel.mapsTo_xiIdealUncorrStateSet`, `IsLOCCInstrument.postState_mem_xiIdealSepStateSet`,
  `IsLOCCChannel.mapsTo_xiIdealSepStateSet`: state-preparation characterizations from
  `⊥`-uncorrelated states and `LO`/`LOCC` closure.
- `blockGHZProductState`, `isPureState_blockGHZProductState`,
  `blockGHZProductState_mem_xiUncorrStateSet`, `blockGHZProductState_notMem_xiIdealSepStateSet`,
  `xiIdealUncorrStateSet_subset_iff`, `xiIdealSepStateSet_subset_iff`,
  `xiIdealUncorrOrderEmbedding`, `xiIdealSepOrderEmbedding`: pure block-GHZ witnesses separating
  non-principal ideals and the Level II order embeddings Eq. (9).
- `xiIdealCorrelation`, `xiIdealCorrelation_eq_inf`, `xiIdealEntanglement`,
  `xiIdealEntanglement_eq_xiIdealCorrelation_of_isPureState`, `xiIdealCorrelation_eq_zero_iff`,
  `xiIdealEntanglement_eq_zero_iff`, `xiIdealCorrelation_lo_le`, `convexOn_xiIdealEntanglement`,
  `xiIdealEntanglement_strong_monotonicity`, `xiIdealEntanglement_locc_le`,
  `xiIdealCorrelation_anti_iff`, `xiIdealEntanglement_anti_iff`: Level II measures, minimum over
  `\xi \in \boldsymbol{\xi}` (Eq. (10a)), faithfulness, `LO`/strong-`LOCC` monotonicity,
  convexity, and biconditional multipartite monotonicity (Eq. (11a), Eq. (11b)).

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`): Section 2.3
  (Eq. (8a)–Eq. (11b)) and Appendix B
 .

## Formalization notes
None.
-/
@[expose] public section
noncomputable section

namespace Papers.arxiv_1906_10798
open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator
open scoped Papers.arxiv_1906_10798
section LevelII

/-! ### Level II State Classes (Eq. (8a), Eq. (8b)) -/

/-- The set `\mathcal{D}_{\boldsymbol{\xi}\text{-unc}} := \bigcup_{\xi \in \boldsymbol{\xi}}
\mathcal{D}_{\xi\text{-unc}}` of `\boldsymbol{\xi}`-uncorrelated quantum states
(Eq. (8a)). -/
def XiIdealUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) : Set (H_L α) :=
  ⋃ (ξ : SetPart L) (_ : ξ ∈ ξI), XiUncorrStateSet α ξ

/-- The set `\mathcal{D}_{\boldsymbol{\xi}\text{-sep}} :=
\mathrm{Conv}(\mathcal{D}_{\boldsymbol{\xi}\text{-unc}})` of `\boldsymbol{\xi}`-separable quantum
states (Eq. (8b)). -/
def XiIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) : Set (H_L α) :=
  convexHull ℝ (XiIdealUncorrStateSet α ξI)

/-- Definitional expansion of `XiIdealUncorrStateSet`. -/
theorem xiIdealUncorrStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) :
    XiIdealUncorrStateSet α ξI = ⋃ (ξ : SetPart L) (_ : ξ ∈ ξI), XiUncorrStateSet α ξ := rfl

/-- Definitional expansion of `XiIdealSepStateSet`. -/
theorem xiIdealSepStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) :
    XiIdealSepStateSet α ξI = convexHull ℝ (XiIdealUncorrStateSet α ξI) := rfl

@[simp, grind =]
theorem mem_xiIdealUncorrStateSet_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) {ρ : H_L α} :
    ρ ∈ XiIdealUncorrStateSet α ξI ↔ ∃ ξ ∈ ξI, ρ ∈ XiUncorrStateSet α ξ := by
  simp [XiIdealUncorrStateSet]

theorem xiIdealUncorrStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) :
    XiIdealUncorrStateSet α ξI ⊆ FullStateSpace α := by
  intro ρ hρ
  obtain ⟨ξ, _, hξ⟩ := (mem_xiIdealUncorrStateSet_iff α ξI).mp hρ
  exact xiUncorrStateSet_subset_fullStateSpace α ξ hξ

theorem xiIdealUncorrStateSet_subset_xiIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) :
    XiIdealUncorrStateSet α ξI ⊆ XiIdealSepStateSet α ξI :=
  subset_convexHull ℝ (XiIdealUncorrStateSet α ξI)

theorem convex_xiIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) :
    Convex ℝ (XiIdealSepStateSet α ξI) :=
  convex_convexHull ℝ (XiIdealUncorrStateSet α ξI)

theorem xiIdealSepStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) :
    XiIdealSepStateSet α ξI ⊆ FullStateSpace α :=
  convexHull_min (xiIdealUncorrStateSet_subset_fullStateSpace α ξI)
    Matrix.convex_setOf_isDensityMatrix

theorem bot_mem_setPartIdeal {L : Type*} [Fintype L] [DecidableEq L] (ξI : SetPartIdeal L) :
    (⊥ : SetPart L) ∈ ξI := by
  obtain ⟨ξ, hξ⟩ := ξI.nonempty
  exact ξI.lower bot_le hξ

/-- On a principal ideal `\downarrow\{\xi\}`, `\mathcal{D}_{\downarrow\{\xi\}\text{-unc}} =
\mathcal{D}_{\xi\text{-unc}}`. -/
@[simp]
theorem xiIdealUncorrStateSet_principal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    XiIdealUncorrStateSet α (principalLower ξ) = XiUncorrStateSet α ξ := by
  apply Set.Subset.antisymm
  · intro ρ hρ
    obtain ⟨υ, hυ, hρ_υ⟩ := (mem_xiIdealUncorrStateSet_iff α (principalLower ξ)).mp hρ
    exact xiUncorrStateSet_mono α (NonemptyLowerSet.mem_principalLower_iff.mp hυ) hρ_υ
  · intro ρ hρ
    exact (mem_xiIdealUncorrStateSet_iff α (principalLower ξ)).mpr
      ⟨ξ, NonemptyLowerSet.mem_principalLower_iff.mpr le_rfl, hρ⟩

@[simp]
theorem xiIdealSepStateSet_principal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    XiIdealSepStateSet α (principalLower ξ) = XiSepStateSet α ξ := by
  rw [xiIdealSepStateSet_def, xiIdealUncorrStateSet_principal, xiSepStateSet_def]

/-- `\mathcal{D}_{\boldsymbol{\xi}\text{-unc}}` is compact (finite union of compact sets). -/
theorem isCompact_xiIdealUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) :
    IsCompact (XiIdealUncorrStateSet α ξI) := by
  classical
  have heq :
      XiIdealUncorrStateSet α ξI =
        ⋃ ξ ∈ (Finset.univ.filter fun ξ : SetPart L => ξ ∈ ξI), XiUncorrStateSet α ξ := by
    ext ρ; simp [XiIdealUncorrStateSet]
  rw [heq]
  exact Finset.isCompact_biUnion _ fun ξ _ => isCompact_xiUncorrStateSet α ξ

theorem isCompact_xiIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξI : SetPartIdeal L) :
    IsCompact (XiIdealSepStateSet α ξI) :=
  (isCompact_xiIdealUncorrStateSet α ξI).convexHull

theorem exists_finite_relEnt_xiIdealUncorr {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) (ρ : H_L α) :
    ∃ σ₀ ∈ XiIdealUncorrStateSet α ξI, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal) := by
  obtain ⟨σ₀, hσ₀, d₀, hd₀⟩ := exists_finite_relEnt_xiUncorr α ⊥ ρ
  exact ⟨σ₀, (mem_xiIdealUncorrStateSet_iff α ξI).mpr ⟨⊥, bot_mem_setPartIdeal ξI, hσ₀⟩, d₀, hd₀⟩

theorem exists_finite_relEnt_xiIdealSep {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) (ρ : H_L α) :
    ∃ σ₀ ∈ XiIdealSepStateSet α ξI, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal) := by
  obtain ⟨σ₀, hσ₀, d₀, hd₀⟩ := exists_finite_relEnt_xiIdealUncorr α ξI ρ
  exact ⟨σ₀, xiIdealUncorrStateSet_subset_xiIdealSepStateSet α ξI hσ₀, d₀, hd₀⟩

/-! ### State Preparation from `⊥`-Uncorrelated States and `LO`/`LOCC` Closure -/

/-- Exact preparation characterization of `\boldsymbol{\xi}`-uncorrelated states (Section 2.3):
`ρ ∈ XiIdealUncorrStateSet α ξI` if and only if `ρ = Φ(ω)` for some uncorrelated state
`ω ∈ XiUncorrStateSet α ⊥` and some `ξ-LO` channel `Φ` with `ξ ∈ ξI`. -/
theorem mem_xiIdealUncorrStateSet_iff_prepare {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {ρ : H_L α} :
    ρ ∈ XiIdealUncorrStateSet α ξI ↔
      ∃ (ξ : SetPart L) (_ : ξ ∈ ξI) (ω : H_L α) (_ : ω ∈ XiUncorrStateSet α ⊥)
        (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)),
        IsXiLOChannel α ξ Φ ∧ Φ ω = ρ := by
  constructor
  · intro hρ
    obtain ⟨ξ, hξ, σs, hσs, rfl⟩ := (mem_xiIdealUncorrStateSet_iff α ξI).mp hρ
    obtain ⟨⟨τs, hτs, hω₀_eq⟩, _⟩ := maximallyMixed_mem_xiUncorrStateSet α ⊥
    obtain ⟨Φ, hΦ_lo, hΦ_app⟩ := exists_isXiLOChannel_prepare α ξ hτs hσs
    exact ⟨ξ, hξ, (Fintype.card (∀ i : L, α i) : ℝ)⁻¹ • (1 : H_L α),
      ⟨τs, hτs, hω₀_eq⟩, Φ, hΦ_lo, hω₀_eq.symm ▸ hΦ_app⟩
  · rintro ⟨ξ, hξ, ω, hω, Φ, hΦ, rfl⟩
    exact (mem_xiIdealUncorrStateSet_iff α ξI).mpr
      ⟨ξ, hξ, hΦ.mapsTo_xiUncorrStateSet α ξ (xiUncorrStateSet_mono α bot_le hω)⟩

/-- Exact preparation characterization of `\boldsymbol{\xi}`-separable states via mixtures of
`ξ-LO` channels on uncorrelated states (Section 2.3): `ρ ∈ XiIdealSepStateSet α ξI` if and only if
`ρ = ∑ j : Fin N, p j • Φ j (ω j)` for some probability distribution `p`, `⊥`-uncorrelated states
`ω j`, partitions `ξ j ∈ ξI`, and `ξ j`-LO channels `Φ j`. -/
theorem mem_xiIdealSepStateSet_iff_prepare_mixture {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {ρ : H_L α} :
    ρ ∈ XiIdealSepStateSet α ξI ↔
      ∃ (N : ℕ) (p : Fin N → ℝ) (ξ : Fin N → SetPart L) (ω : Fin N → H_L α)
        (Φ : Fin N → QuantumChannel (∀ i : L, α i) (∀ i : L, α i)),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, ξ j ∈ ξI) ∧
          (∀ j, ω j ∈ XiUncorrStateSet α ⊥) ∧ (∀ j, IsXiLOChannel α (ξ j) (Φ j)) ∧
          ρ = ∑ j : Fin N, p j • Φ j (ω j) := by
  classical
  constructor
  · intro hρ
    rw [xiIdealSepStateSet_def, convexHull_eq] at hρ
    obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hρ
    have hρ_eq : ρ = ∑ k ∈ s, w k • z k := by
      simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    have hprep (j : Fin (Fintype.card s)) :
        ∃ (ξj : SetPart L) (_ : ξj ∈ ξI) (ωj : H_L α) (_ : ωj ∈ XiUncorrStateSet α ⊥)
          (Φj : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)),
          IsXiLOChannel α ξj Φj ∧ Φj ωj = z (e j).1 :=
      (mem_xiIdealUncorrStateSet_iff_prepare α ξI).mp (hz_mem (e j).1 (e j).2)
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
  · rintro ⟨N, p, ξ, ω, Φ, hp_nn, hp_sum, hξ, hω, hΦ, rfl⟩
    refine (convex_xiIdealSepStateSet α ξI).sum_mem (fun j _ => hp_nn j) hp_sum fun j _ => ?_
    refine xiIdealUncorrStateSet_subset_xiIdealSepStateSet α ξI ?_
    exact (mem_xiIdealUncorrStateSet_iff_prepare α ξI).mpr
      ⟨ξ j, hξ j, ω j, hω j, Φ j, hΦ j, rfl⟩

/-- Every `LO` (`⊥-LO`) channel maps `\mathcal{D}_{\boldsymbol{\xi}\text{-unc}}` into itself. -/
theorem IsLOChannel.mapsTo_xiIdealUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξI : SetPartIdeal L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOChannel α Φ) :
    Set.MapsTo Φ (XiIdealUncorrStateSet α ξI) (XiIdealUncorrStateSet α ξI) := by
  intro ρ hρ
  obtain ⟨ξ, hξ, hρ_ξ⟩ := (mem_xiIdealUncorrStateSet_iff α ξI).mp hρ
  exact (mem_xiIdealUncorrStateSet_iff α ξI).mpr
    ⟨ξ, hξ, (hΦ.isXiLOChannel α ξ).mapsTo_xiUncorrStateSet α ξ hρ_ξ⟩

private lemma sum_kraus_single_apply {κ idx : Type*} [Fintype κ] [Fintype idx] [DecidableEq idx]
    (K : κ → Matrix idx idx ℂ) (u₀ v₀ a b : idx) :
    ((∑ s : κ, K s * (Matrix.single u₀ v₀ (1 : ℂ) : Matrix idx idx ℂ) * (K s)ᴴ :
      Matrix idx idx ℂ) a b) = ∑ s : κ, K s a u₀ * star (K s b v₀) := by
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single v₀]
  · rw [Finset.sum_eq_single u₀]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · intro r _ hr
    have h0 : (∑ j : idx, K s a j * if u₀ = j ∧ v₀ = r then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [Ne.symm hr]
    rw [h0, zero_mul]
  · simp

/-- If `υ ≤ ξ`, every `υ-LOCC` instrument is also a `ξ-LOCC` instrument. -/
theorem IsXiLOCCInstrument.mono {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {υ ξ : SetPart L} (hle : υ ≤ ξ) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsXiLOCCInstrument α υ ℰ) :
    IsXiLOCCInstrument α ξ ℰ := by
  classical
  induction hℰ with
  | trivial => exact IsXiLOCCInstrument.trivial
  | @single_part Y₀ Ω' _ ℰ₀ =>
    obtain ⟨X_set, hX_mem, hYX⟩ := hle Y₀.2
    let X₀ : ξ.parts := ⟨X_set, hX_mem⟩
    let Z : Finset L := X₀.1 \ Y₀.1
    let mY := ∀ i : Y₀.1, α i.1
    let mZ := ∀ i : Z, α i.1
    let mX := ∀ i : X₀.1, α i.1
    let eX : mX ≃ mY × mZ :=
      { toFun := fun u => (fun i => u ⟨i.1, hYX i.2⟩,
          fun j => u ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)
        invFun := fun p i =>
          if hiY : i.1 ∈ Y₀.1 then p.1 ⟨i.1, hiY⟩
          else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hiY⟩⟩
        left_inv := fun u => funext fun ⟨i, hi⟩ => by by_cases h : i ∈ Y₀.1 <;> simp [h]
        right_inv := fun ⟨a, b⟩ => Prod.ext
          (funext fun ⟨i, hi⟩ => by simp [hi])
          (funext fun ⟨j, hj⟩ => by simp [(Finset.mem_sdiff.mp hj).2]) }
    let K₀ (ω : Ω') : (mY × mY) → CStarMatrix mY mY ℂ := Classical.choose (ℰ₀.op ω).exists_kraus
    let L₀ (ω : Ω') (s : mY × mY) : Matrix mY mY ℂ := (CStarMatrix.ofMatrix.symm (K₀ ω s))ᴴ
    let LX (ω : Ω') (s : mY × mY) : Matrix mX mX ℂ :=
      (Matrix.kroneckerMap (· * ·) (L₀ ω s) (1 : Matrix mZ mZ ℂ)).submatrix eX eX
    let opX (ω : Ω') : CStarMatrix mX mX ℂ →CP CStarMatrix mX mX ℂ :=
      CStarMatrix.krausMap fun s : mY × mY => CStarMatrix.ofMatrix ((LX ω s)ᴴ)
    have hcomp_L₀ : ∑ ω : Ω', ∑ s : mY × mY, (L₀ ω s)ᴴ * L₀ ω s = 1 := by
      ext u v
      have htr_eq (Y : Matrix mY mY ℂ) :
          ((∑ ω : Ω', ∑ s : mY × mY, (L₀ ω s)ᴴ * L₀ ω s) * Y).trace = Y.trace := by
        have hY (ω : Ω') :
            ℰ₀.apply ω Y = ∑ s : mY × mY, L₀ ω s * Y * (L₀ ω s)ᴴ := by
          have hspec := Classical.choose_spec (ℰ₀.op ω).exists_kraus (CStarMatrix.ofMatrix Y)
          have happ := congrArg CStarMatrix.ofMatrix.symm hspec
          rw [QuantumInstrument.apply_def, happ]
          ext a b
          simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply,
            L₀, K₀, conjTranspose_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
            CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply]
          rfl
        rw [Finset.sum_mul, Matrix.trace_sum]
        have h1 :
            (∑ ω : Ω', ((∑ s : mY × mY, (L₀ ω s)ᴴ * L₀ ω s) * Y).trace) =
              ∑ ω : Ω', (ℰ₀.apply ω Y).trace := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_mul, Matrix.trace_sum, hY ω, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.trace_mul_cycle (L₀ ω s) Y (L₀ ω s)ᴴ, Matrix.mul_assoc]
        rw [h1, ← Matrix.trace_sum]
        exact ℰ₀.tracePreserving_sum Y
      have hs := htr_eq (Matrix.single v u 1)
      have htr_single (M : Matrix mY mY ℂ) : (M * Matrix.single v u 1).trace = M u v := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · simp
        · intro r _ hr; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hr]
        · simp
      have h1_single : (Matrix.single v u (1 : ℂ)).trace = (1 : Matrix mY mY ℂ) u v := by
        rw [← Matrix.one_mul (Matrix.single v u (1 : ℂ))]
        exact htr_single 1
      rwa [htr_single, h1_single] at hs
    have hcomp_LX : ∑ ω : Ω', ∑ s : mY × mY, (LX ω s)ᴴ * LX ω s = 1 := by
      have hterm (ω : Ω') (s : mY × mY) :
          (LX ω s)ᴴ * LX ω s =
            (Matrix.kroneckerMap (· * ·) ((L₀ ω s)ᴴ * L₀ ω s) (1 : Matrix mZ mZ ℂ)).submatrix
              eX eX := by
        dsimp only [LX]
        have hct :
            ((Matrix.kroneckerMap (· * ·) (L₀ ω s) (1 : Matrix mZ mZ ℂ)).submatrix eX eX)ᴴ =
              ((Matrix.kroneckerMap (· * ·) (L₀ ω s) (1 : Matrix mZ mZ ℂ))ᴴ).submatrix eX eX := rfl
        rw [hct, submatrix_mul_equiv]
        congr 1
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [↓reduceIte, mul_one]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro d _ hne; simp [hne]
          · simp
        · simp only [hb, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
          by_cases hd : d = b₁
          · subst hd; simp [hb]
          · simp [hd]
      simp_rw [hterm]
      ext u v
      simp only [Matrix.sum_apply, submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h2 : (eX u).2 = (eX v).2
      · simp only [h2, ↓reduceIte, mul_one, ← Matrix.sum_apply, hcomp_L₀, Matrix.one_apply]
        by_cases h1 : (eX u).1 = (eX v).1
        · have huv : u = v := eX.injective (Prod.ext h1 h2)
          simp [huv]
        · have huv : u ≠ v := fun h => h1 (congrArg (Prod.fst ∘ eX) h)
          simp [h1, huv]
      · have huv : u ≠ v := fun h => h2 (congrArg (Prod.snd ∘ eX) h)
        simp [h2, huv]
    let ℰX : QuantumInstrument mX Ω' :=
      { op := opX
        tracePreserving_sum := fun A => by
          have happ (ω : Ω') :
              CStarMatrix.ofMatrix.symm (opX ω (CStarMatrix.ofMatrix A)) =
                ∑ s : mY × mY, LX ω s * A * (LX ω s)ᴴ := by
            ext a b
            simp only [opX, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.krausMap_apply,
              CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
              CStarMatrix.ofMatrix_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
            refine Finset.sum_congr (M := ℂ) rfl fun s _ => ?_
            refine Finset.sum_congr (M := ℂ) rfl fun r _ => ?_
            congr 1
            refine Finset.sum_congr (M := ℂ) rfl fun t _ => ?_
            rw [star_star]
          simp_rw [happ, Matrix.trace_sum]
          have hcyc :
              (∑ ω : Ω', ∑ s : mY × mY, (LX ω s * A * (LX ω s)ᴴ).trace) =
                ∑ ω : Ω', ∑ s : mY × mY, ((LX ω s)ᴴ * LX ω s * A).trace :=
            Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun s _ => by
              rw [Matrix.trace_mul_cycle (LX ω s) A (LX ω s)ᴴ, Matrix.mul_assoc]
          rw [hcyc]
          simp_rw [← Matrix.trace_sum, ← Finset.sum_mul]
          rw [hcomp_LX, Matrix.one_mul] }
    have heq_inst : singlePartInstrument α υ Y₀ ℰ₀ = singlePartInstrument α ξ X₀ ℰX := by
      suffices h_op : ∀ ω : Ω',
          (singlePartInstrument α υ Y₀ ℰ₀).op ω = (singlePartInstrument α ξ X₀ ℰX).op ω by
        cases h1 : singlePartInstrument α υ Y₀ ℰ₀
        cases h2 : singlePartInstrument α ξ X₀ ℰX
        congr 1
        funext ω
        have := h_op ω
        rwa [h1, h2] at this
      intro ω
      apply DFunLike.ext
      intro A
      apply CStarMatrix.ofMatrix.symm.injective
      let M : H_L α := CStarMatrix.ofMatrix.symm A
      have hA : A = CStarMatrix.ofMatrix M := (CStarMatrix.ofMatrix.apply_symm_apply A).symm
      rw [hA]
      let lhsLin : H_L α →ₗ[ℂ] H_L α :=
        { toFun := fun B => CStarMatrix.ofMatrix.symm
            (singlePartCPMap α υ Y₀ (ℰ₀.op ω) (CStarMatrix.ofMatrix B))
          map_add' := fun B C => by
            change CStarMatrix.ofMatrix.symm
              (singlePartCPMap α υ Y₀ (ℰ₀.op ω)
                (CStarMatrix.ofMatrix B + CStarMatrix.ofMatrix C)) = _
            rw [map_add]; rfl
          map_smul' := fun c B => by
            change CStarMatrix.ofMatrix.symm
              (singlePartCPMap α υ Y₀ (ℰ₀.op ω) (c • CStarMatrix.ofMatrix B)) = _
            rw [map_smul]; rfl }
      let rhsLin : H_L α →ₗ[ℂ] H_L α :=
        { toFun := fun B => CStarMatrix.ofMatrix.symm
            (singlePartCPMap α ξ X₀ (ℰX.op ω) (CStarMatrix.ofMatrix B))
          map_add' := fun B C => by
            change CStarMatrix.ofMatrix.symm
              (singlePartCPMap α ξ X₀ (ℰX.op ω)
                (CStarMatrix.ofMatrix B + CStarMatrix.ofMatrix C)) = _
            rw [map_add]; rfl
          map_smul' := fun c B => by
            change CStarMatrix.ofMatrix.symm
              (singlePartCPMap α ξ X₀ (ℰX.op ω) (c • CStarMatrix.ofMatrix B)) = _
            rw [map_smul]; rfl }
      suffices hsingle : ∀ σ τ : (∀ i : L, α i),
          lhsLin (Matrix.single σ τ 1) = rhsLin (Matrix.single σ τ 1) by
        change lhsLin M = rhsLin M
        rw [Matrix.matrix_eq_sum_single M]
        have hsmul_s (σ τ : ∀ i : L, α i) :
            Matrix.single σ τ (M σ τ) = M σ τ • Matrix.single σ τ (1 : ℂ) := by
          ext a b; simp [Matrix.single_apply]
        simp_rw [map_sum, hsmul_s, map_smul, hsingle]
      intro σ τ
      have hpt_gen (ζ : SetPart L) :
          Matrix.single σ τ (1 : ℂ) =
            partitionTensor α ζ fun W : ζ.parts =>
              Matrix.single (fun i : W.1 => σ i.1) (fun i : W.1 => τ i.1) (1 : ℂ) := by
        ext p q
        simp only [Matrix.single_apply, partitionTensor_apply]
        by_cases h : σ = p ∧ τ = q
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [ite_eq_right_iff.mpr fun h1 => absurd h1 h]
          rw [not_and_or] at h
          rcases h with hp | hq
          · obtain ⟨k, hk⟩ := Function.ne_iff.mp hp
            let Wk : ζ.parts := ⟨ζ.part k, ζ.part_mem.2 (Finset.mem_univ k)⟩
            have hne_W : (fun i : Wk.1 => σ i.1) ≠ (fun i : Wk.1 => p i.1) :=
              fun heq => hk (congrFun heq ⟨k, ζ.mem_part_self.2 (Finset.mem_univ k)⟩)
            exact (Finset.prod_eq_zero (Finset.mem_univ Wk) (by simp [hne_W])).symm
          · obtain ⟨k, hk⟩ := Function.ne_iff.mp hq
            let Wk : ζ.parts := ⟨ζ.part k, ζ.part_mem.2 (Finset.mem_univ k)⟩
            have hne_W : (fun i : Wk.1 => τ i.1) ≠ (fun i : Wk.1 => q i.1) :=
              fun heq => hk (congrFun heq ⟨k, ζ.mem_part_self.2 (Finset.mem_univ k)⟩)
            exact (Finset.prod_eq_zero (Finset.mem_univ Wk) (by simp [hne_W])).symm
      have hlhs :
          lhsLin (Matrix.single σ τ 1) =
            partitionTensor α υ
              (applyOnPart α υ Y₀
                (fun B => CStarMatrix.ofMatrix.symm (ℰ₀.op ω (CStarMatrix.ofMatrix B)))
                fun Y : υ.parts =>
                  Matrix.single (fun i : Y.1 => σ i.1) (fun i : Y.1 => τ i.1) 1) := by
        dsimp only [lhsLin, LinearMap.coe_mk, AddHom.coe_mk]
        conv_lhs => rw [hpt_gen υ]
        exact singlePartCPMap_partitionTensor α υ Y₀ (ℰ₀.op ω) _
      have hrhs :
          rhsLin (Matrix.single σ τ 1) =
            partitionTensor α ξ
              (applyOnPart α ξ X₀
                (fun B => CStarMatrix.ofMatrix.symm (ℰX.op ω (CStarMatrix.ofMatrix B)))
                fun X : ξ.parts =>
                  Matrix.single (fun i : X.1 => σ i.1) (fun i : X.1 => τ i.1) 1) := by
        dsimp only [rhsLin, LinearMap.coe_mk, AddHom.coe_mk]
        conv_lhs => rw [hpt_gen ξ]
        exact singlePartCPMap_partitionTensor α ξ X₀ (ℰX.op ω) _
      rw [hlhs, hrhs]
      have hℰ₀_val (B : Matrix mY mY ℂ) :
          CStarMatrix.ofMatrix.symm (ℰ₀.op ω (CStarMatrix.ofMatrix B)) =
            ∑ s : mY × mY, L₀ ω s * B * (L₀ ω s)ᴴ := by
        have hspec := Classical.choose_spec (ℰ₀.op ω).exists_kraus (CStarMatrix.ofMatrix B)
        have happ := congrArg CStarMatrix.ofMatrix.symm hspec
        rw [happ]
        ext a b
        simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply,
          L₀, K₀, conjTranspose_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
          CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply]
        rfl
      have hℰX_val (B : Matrix mX mX ℂ) :
          CStarMatrix.ofMatrix.symm (ℰX.op ω (CStarMatrix.ofMatrix B)) =
            ∑ s : mY × mY, LX ω s * B * (LX ω s)ᴴ := by
        ext a b
        simp only [ℰX, opX, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.krausMap_apply,
          CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
          CStarMatrix.ofMatrix_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
        refine Finset.sum_congr (M := ℂ) rfl fun s _ => ?_
        refine Finset.sum_congr (M := ℂ) rfl fun r _ => ?_
        congr 1
        refine Finset.sum_congr (M := ℂ) rfl fun t _ => ?_
        rw [star_star]
      ext p q
      rw [partitionTensor_apply, partitionTensor_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ Y₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀),
        applyOnPart_self, applyOnPart_self, hℰ₀_val, hℰX_val,
        sum_kraus_single_apply (L₀ ω), sum_kraus_single_apply (LX ω)]
      by_cases hrest : ∀ k : L, k ∉ Y₀.1 → σ k = p k ∧ τ k = q k
      · have hprod_υ :
            (∏ x ∈ Finset.univ.erase Y₀,
                applyOnPart α υ Y₀
                  (fun B => CStarMatrix.ofMatrix.symm (ℰ₀.op ω (CStarMatrix.ofMatrix B)))
                  (fun Y : υ.parts =>
                    Matrix.single (fun i : Y.1 => σ i.1) (fun i : Y.1 => τ i.1) 1) x
                  (fun i => p i.1) (fun i => q i.1)) = 1 := by
          refine Finset.prod_eq_one fun Y hY => ?_
          have hne : Y ≠ Y₀ := (Finset.mem_erase.mp hY).1
          rw [applyOnPart_of_ne α υ hne]
          have hσp : (fun i : Y.1 => σ i.1) = (fun i : Y.1 => p i.1) := funext fun i =>
            (hrest i.1 fun hi₀ => hne (Subtype.ext (υ.eq_of_mem_parts Y.2 Y₀.2 i.2 hi₀))).1
          have hτq : (fun i : Y.1 => τ i.1) = (fun i : Y.1 => q i.1) := funext fun i =>
            (hrest i.1 fun hi₀ => hne (Subtype.ext (υ.eq_of_mem_parts Y.2 Y₀.2 i.2 hi₀))).2
          simp [hσp, hτq]
        have hprod_ξ :
            (∏ x ∈ Finset.univ.erase X₀,
                applyOnPart α ξ X₀
                  (fun B => CStarMatrix.ofMatrix.symm (ℰX.op ω (CStarMatrix.ofMatrix B)))
                  (fun X : ξ.parts =>
                    Matrix.single (fun i : X.1 => σ i.1) (fun i : X.1 => τ i.1) 1) x
                  (fun i => p i.1) (fun i => q i.1)) = 1 := by
          refine Finset.prod_eq_one fun X hX => ?_
          have hne : X ≠ X₀ := (Finset.mem_erase.mp hX).1
          rw [applyOnPart_of_ne α ξ hne]
          have hσp : (fun i : X.1 => σ i.1) = (fun i : X.1 => p i.1) := funext fun i =>
            (hrest i.1 fun hiY => hne (Subtype.ext (ξ.eq_of_mem_parts X.2 X₀.2 i.2 (hYX hiY)))).1
          have hτq : (fun i : X.1 => τ i.1) = (fun i : X.1 => q i.1) := funext fun i =>
            (hrest i.1 fun hiY => hne (Subtype.ext (ξ.eq_of_mem_parts X.2 X₀.2 i.2 (hYX hiY)))).2
          simp [hσp, hτq]
        rw [hprod_υ, hprod_ξ, mul_one, mul_one]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hpZ : (eX fun i : X₀.1 => p i.1).2 = (eX fun i : X₀.1 => σ i.1).2 :=
          funext fun ⟨k, hk⟩ => (hrest k (Finset.mem_sdiff.mp hk).2).1.symm
        have hqZ : (eX fun i : X₀.1 => q i.1).2 = (eX fun i : X₀.1 => τ i.1).2 :=
          funext fun ⟨k, hk⟩ => (hrest k (Finset.mem_sdiff.mp hk).2).2.symm
        dsimp only [LX]
        simp only [submatrix_apply, Matrix.kroneckerMap_apply]
        rw [hpZ, hqZ, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one]
        rfl
      · push Not at hrest
        obtain ⟨k, hk_notY, hk_ne⟩ := hrest
        let Yk : υ.parts := ⟨υ.part k, υ.part_mem.2 (Finset.mem_univ k)⟩
        have hYk_ne : Yk ≠ Y₀ := fun heq => hk_notY (heq ▸ υ.mem_part_self.2 (Finset.mem_univ k))
        have hlhs0 :
            applyOnPart α υ Y₀
              (fun B => CStarMatrix.ofMatrix.symm (ℰ₀.op ω (CStarMatrix.ofMatrix B)))
              (fun Y : υ.parts =>
                Matrix.single (fun i : Y.1 => σ i.1) (fun i : Y.1 => τ i.1) 1) Yk
              (fun i => p i.1) (fun i => q i.1) = 0 := by
          rw [applyOnPart_of_ne α υ hYk_ne]
          simp only [Matrix.single_apply, ite_eq_right_iff]
          rintro ⟨h1, h2⟩
          exact False.elim (hk_ne (congrFun h1 ⟨k, υ.mem_part_self.2 (Finset.mem_univ k)⟩)
            (congrFun h2 ⟨k, υ.mem_part_self.2 (Finset.mem_univ k)⟩))
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hYk_ne, Finset.mem_univ Yk⟩) hlhs0,
          mul_zero]
        by_cases hkX : k ∈ X₀.1
        · have hkZ : k ∈ Z := Finset.mem_sdiff.mpr ⟨hkX, hk_notY⟩
          have hsum0 :
              (∑ s : mY × mY,
                  LX ω s (fun i => p i.1) (fun i => σ i.1) *
                    star (LX ω s (fun i => q i.1) (fun i => τ i.1))) = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            dsimp only [LX]
            simp only [submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases hσp_k : σ k = p k
            · have hτq_k : τ k ≠ q k := hk_ne hσp_k
              have hneZ : (eX fun i : X₀.1 => q i.1).2 ≠ (eX fun i : X₀.1 => τ i.1).2 :=
                fun heq => hτq_k (congrFun heq ⟨k, hkZ⟩).symm
              simp [hneZ]
            · have hneZ : (eX fun i : X₀.1 => p i.1).2 ≠ (eX fun i : X₀.1 => σ i.1).2 :=
                fun heq => hσp_k (congrFun heq ⟨k, hkZ⟩).symm
              simp [hneZ]
          rw [hsum0, zero_mul]
        · let Xk : ξ.parts := ⟨ξ.part k, ξ.part_mem.2 (Finset.mem_univ k)⟩
          have hXk_ne : Xk ≠ X₀ := fun heq => hkX (heq ▸ ξ.mem_part_self.2 (Finset.mem_univ k))
          have hrhs0 :
              applyOnPart α ξ X₀
                (fun B => CStarMatrix.ofMatrix.symm (ℰX.op ω (CStarMatrix.ofMatrix B)))
                (fun X : ξ.parts =>
                  Matrix.single (fun i : X.1 => σ i.1) (fun i : X.1 => τ i.1) 1) Xk
                (fun i => p i.1) (fun i => q i.1) = 0 := by
            rw [applyOnPart_of_ne α ξ hXk_ne]
            simp only [Matrix.single_apply, ite_eq_right_iff]
            rintro ⟨h1, h2⟩
            exact False.elim (hk_ne (congrFun h1 ⟨k, ξ.mem_part_self.2 (Finset.mem_univ k)⟩)
              (congrFun h2 ⟨k, ξ.mem_part_self.2 (Finset.mem_univ k)⟩))
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hXk_ne, Finset.mem_univ Xk⟩) hrhs0,
            mul_zero]
    rw [heq_inst]
    exact IsXiLOCCInstrument.single_part X₀ ℰX
  | step ℰ₁ _ ℰ₂ _ ih₁ ih₂ =>
    exact IsXiLOCCInstrument.step ℰ₁ ih₁ ℰ₂ ih₂

/-- Every `LOCC` (`⊥-LOCC`) instrument is a `ξ-LOCC` instrument for every `ξ : SetPart L`. -/
theorem IsLOCCInstrument.isXiLOCCInstrument {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ) :
    IsXiLOCCInstrument α ξ ℰ :=
  ((isLOCCInstrument_iff α ℰ).mp hℰ).mono α bot_le

/-- Every selective `LOCC` instrument maps `\mathcal{D}_{\boldsymbol{\xi}\text{-sep}}` into itself
on every outcome. -/
theorem IsLOCCInstrument.postState_mem_xiIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξI : SetPartIdeal L) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    (ω : Ω) {ρ : H_L α} (hρ : ρ ∈ XiIdealSepStateSet α ξI) :
    ℰ.postState ω ρ ∈ XiIdealSepStateSet α ξI := by
  classical
  have hρdm := xiIdealSepStateSet_subset_fullStateSpace α ξI hρ
  by_cases hp : ℰ.prob ω ρ = 0
  · simpa [QuantumInstrument.postState_def, hp] using hρ
  · have hpos : 0 < ℰ.prob ω ρ :=
      lt_of_le_of_ne ((ℰ.prob_nonneg_and_sum_eq_one hρdm).1 ω) (Ne.symm hp)
    rw [xiIdealSepStateSet_def, convexHull_eq] at hρ
    obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hρ
    have hρ_eq : ρ = ∑ k ∈ s, w k • z k := by
      simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
    have hlin_apply : ℰ.apply ω ρ = ∑ k ∈ s, w k • ℰ.apply ω (z k) := by
      rw [hρ_eq]
      have hmap_sum :
          ∀ (t : Finset ι), ℰ.apply ω (∑ k ∈ t, w k • z k) = ∑ k ∈ t, w k • ℰ.apply ω (z k) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, QuantumInstrument.apply_def]
          have h0 : CStarMatrix.ofMatrix (0 : H_L α) = 0 := rfl
          rw [h0, map_zero]; rfl
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          simp only [QuantumInstrument.apply_def]
          have hadd :
              CStarMatrix.ofMatrix (w a • z a + ∑ k ∈ t, w k • z k) =
                (w a : ℂ) • CStarMatrix.ofMatrix (z a) +
                  CStarMatrix.ofMatrix (∑ k ∈ t, w k • z k) := by
            ext i k; simp [Complex.real_smul]
          rw [hadd, map_add, map_smul _ (w a : ℂ)]
          ext i k
          simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.add_apply,
            CStarMatrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
          change (w a : ℂ) * ((ℰ.op ω) (CStarMatrix.ofMatrix (z a))) i k + _ =
            (w a • ((ℰ.op ω) (CStarMatrix.ofMatrix (z a))) i k) + _
          rw [Complex.real_smul]
      exact hmap_sum s
    have hprob_sum : ℰ.prob ω ρ = ∑ k ∈ s, w k * ℰ.prob ω (z k) := by
      simp only [QuantumInstrument.prob_def, hlin_apply, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_smul]
      exact Complex.re_ofReal_mul (w k) _
    let w' : ι → ℝ := fun k => (ℰ.prob ω ρ)⁻¹ * (w k * ℰ.prob ω (z k))
    have hw'_nn (k : ι) (hk : k ∈ s) : 0 ≤ w' k :=
      mul_nonneg (inv_nonneg.mpr hpos.le)
        (mul_nonneg (hw_nn k hk)
          ((ℰ.prob_nonneg_and_sum_eq_one
            (xiIdealUncorrStateSet_subset_fullStateSpace α ξI (hz_mem k hk))).1 ω))
    have hsum_w' : ∑ k ∈ s, w' k = 1 := by
      dsimp only [w']
      rw [← Finset.mul_sum, ← hprob_sum, inv_mul_cancel₀ hp]
    have hpost_eq : ℰ.postState ω ρ = ∑ k ∈ s, w' k • ℰ.postState ω (z k) := by
      rw [QuantumInstrument.postState_def, ite_eq_right_iff.mpr fun h => absurd h hp,
        hlin_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hzk_dm := xiIdealUncorrStateSet_subset_fullStateSpace α ξI (hz_mem k hk)
      rw [(ℰ.isDensityMatrix_postState ω hzk_dm).2, smul_smul, smul_smul]
      congr 1; dsimp only [w']; ring
    rw [hpost_eq]
    refine (convex_xiIdealSepStateSet α ξI).sum_mem hw'_nn hsum_w' fun k hk => ?_
    obtain ⟨ξ, hξ, hzk_ξ⟩ := (mem_xiIdealUncorrStateSet_iff α ξI).mp (hz_mem k hk)
    have hpost_ξ : ℰ.postState ω (z k) ∈ XiSepStateSet α ξ :=
      (hℰ.isXiLOCCInstrument α ξ).postState_mem_xiSepStateSet α ξ ω
        (xiUncorrStateSet_subset_xiSepStateSet α ξ hzk_ξ)
    exact convexHull_mono
      (fun σ hσ => (mem_xiIdealUncorrStateSet_iff α ξI).mpr ⟨ξ, hξ, hσ⟩) hpost_ξ

/-- Every `LOCC` channel maps `\mathcal{D}_{\boldsymbol{\xi}\text{-sep}}` into itself. -/
theorem IsLOCCChannel.mapsTo_xiIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξI : SetPartIdeal L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOCCChannel α Φ) :
    Set.MapsTo Φ (XiIdealSepStateSet α ξI) (XiIdealSepStateSet α ξI) := by
  rcases (isLOCCChannel_iff α Φ).mp hΦ with ⟨Ω, _, ℰ, hℰ, rfl⟩
  intro ρ hρ
  have hρdm := xiIdealSepStateSet_subset_fullStateSpace α ξI hρ
  rw [ℰ.totalChannel_apply hρdm]
  obtain ⟨hp_nn, hp_sum⟩ := ℰ.prob_nonneg_and_sum_eq_one hρdm
  exact (convex_xiIdealSepStateSet α ξI).sum_mem (fun ω _ => hp_nn ω) hp_sum fun ω _ =>
    (IsLOCCInstrument.postState_mem_xiIdealSepStateSet α ξI
      ((isLOCCInstrument_iff α ℰ).mpr hℰ) ω hρ)

/-! ### Block-GHZ Pure Product Witnesses and Level II Order Isomorphisms (Eq. (9)) -/

/-- Pure GHZ state `(1/√2)(|a₀ ... a₀⟩ + |a₁ ... a₁⟩)` on a nonempty block `Y : Finset L` when
`|Y| ≥ 2` (and pure product `|a₀⟩` when `|Y| = 1`): every proper nonempty subset `S ⊂ Y` has mixed
marginal, while the block state itself is pure. -/
def blockGHZState {L : Type*} (α : L → Type*) [∀ i, DecidableEq (α i)]
    (a₀ a₁ : ∀ i : L, α i) (Y : Finset L) : H_X α Y :=
  if Y.card ≤ 1 then
    let ψ₁ : (∀ i : Y, α i.1) → ℂ := fun u => if ∀ i : Y, u i = a₀ i.1 then 1 else 0
    Matrix.of fun u v => ψ₁ u * star (ψ₁ v)
  else
    let ψ₂ : (∀ i : Y, α i.1) → ℂ := fun u =>
      if ∀ i : Y, u i = a₀ i.1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if ∀ i : Y, u i = a₁ i.1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0
    Matrix.of fun u v => ψ₂ u * star (ψ₂ v)

/-- `blockGHZState` is a pure state on `H_X α Y` whenever `Y` is nonempty and `a₀ i ≠ a₁ i` for
every `i ∈ Y`. -/
theorem isPureState_blockGHZState {L : Type*} [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {a₀ a₁ : ∀ i : L, α i} (ha : ∀ i, a₀ i ≠ a₁ i)
    {Y : Finset L} (hY : Y.Nonempty) :
    IsPureState (blockGHZState α a₀ a₁ Y) := by
  dsimp only [blockGHZState]
  split_ifs with hcard
  · rw [isPureState_iff_exists_vec]
    let u₀ : ∀ i : Y, α i.1 := fun i => a₀ i.1
    refine ⟨fun u => if ∀ i : Y, u i = a₀ i.1 then 1 else 0, ?_, rfl⟩
    rw [Finset.sum_eq_single u₀]
    · simp [u₀]
    · intro u _ hne
      have hn : ¬ ∀ i : Y, u i = a₀ i.1 := fun hall => hne (funext hall)
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h hn]; simp
    · simp
  · rw [isPureState_iff_exists_vec]
    let u₀ : ∀ i : Y, α i.1 := fun i => a₀ i.1
    let u₁ : ∀ i : Y, α i.1 := fun i => a₁ i.1
    obtain ⟨i₀, hi₀⟩ := hY
    have hu_ne : u₀ ≠ u₁ := fun heq => ha i₀ (congrFun heq ⟨i₀, hi₀⟩)
    let ψ : (∀ i : Y, α i.1) → ℂ := fun u =>
      if ∀ i : Y, u i = a₀ i.1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if ∀ i : Y, u i = a₁ i.1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0
    refine ⟨ψ, ?_, rfl⟩
    have hval (u : ∀ i : Y, α i.1) :
        ‖ψ u‖ ^ 2 = if u = u₀ ∨ u = u₁ then (2⁻¹ : ℝ) else 0 := by
      by_cases h0 : u = u₀
      · subst h0
        have hψ0 : ψ u₀ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp [ψ, u₀]
        simp [hψ0]
      · by_cases h1 : u = u₁
        · subst h1
          have hn0 : ¬ ∀ i : Y, u₁ i = a₀ i.1 := fun hall => hu_ne (funext hall).symm
          have hψ1 : ψ u₁ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
            dsimp only [ψ]
            rw [ite_eq_right_iff.mpr fun h => absurd h hn0,
              ite_eq_left_iff.mpr fun h => absurd (fun _ => rfl) h]
          simp [hψ1, hu_ne.symm]
        · simp only [h0, h1, or_self, ↓reduceIte]
          have hn0 : ¬ ∀ i : Y, u i = a₀ i.1 := fun hall => h0 (funext hall)
          have hn1 : ¬ ∀ i : Y, u i = a₁ i.1 := fun hall => h1 (funext hall)
          have hψz : ψ u = 0 := by
            dsimp only [ψ]
            rw [ite_eq_right_iff.mpr fun h => absurd h hn0,
              ite_eq_right_iff.mpr fun h => absurd h hn1]
          simp [hψz]
    simp_rw [hval]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.univ.filter fun u => u = u₀ ∨ u = u₁) = {u₀, u₁} := by ext u; simp
    rw [hfilt, Finset.sum_pair hu_ne]
    norm_num

/-- Multi-block GHZ product state `\bigotimes_{Y \in \upsilon} |\mathrm{GHZ}_Y\rangle\langle
\mathrm{GHZ}_Y|` for any set partition `υ : SetPart L`. -/
def blockGHZProductState {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, DecidableEq (α i)]
    (a₀ a₁ : ∀ i : L, α i) (υ : SetPart L) : H_L α :=
  partitionTensor α υ fun Y => blockGHZState α a₀ a₁ Y.1

/-- `blockGHZProductState` belongs to `XiUncorrStateSet α υ` and is a pure state (`IsPureState`).
-/
theorem isPureState_and_mem_blockGHZProductState {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {a₀ a₁ : ∀ i : L, α i} (ha : ∀ i, a₀ i ≠ a₁ i) (υ : SetPart L) :
    IsPureState (blockGHZProductState α a₀ a₁ υ) ∧
      blockGHZProductState α a₀ a₁ υ ∈ XiUncorrStateSet α υ := by
  have hY_pure (Y : υ.parts) : IsPureState (blockGHZState α a₀ a₁ Y.1) :=
    isPureState_blockGHZState α ha (Finset.nonempty_iff_ne_empty.mpr (υ.ne_bot Y.2))
  have hdm : ∀ Y : υ.parts, (blockGHZState α a₀ a₁ Y.1).IsDensityMatrix :=
    fun Y => (hY_pure Y).isDensityMatrix
  have hpt_dm : (blockGHZProductState α a₀ a₁ υ).IsDensityMatrix :=
    isDensityMatrix_partitionTensor α υ hdm
  have hent0 : (blockGHZProductState α a₀ a₁ υ).vonNeumannEntropy = 0 := by
    rw [blockGHZProductState, vonNeumannEntropy_partitionTensor α υ hdm]
    exact Finset.sum_eq_zero fun Y _ =>
      (vonNeumannEntropy_eq_zero_iff_isPureState (hdm Y)).mpr (hY_pure Y)
  exact ⟨(vonNeumannEntropy_eq_zero_iff_isPureState hpt_dm).mp hent0,
    ⟨fun Y => blockGHZState α a₀ a₁ Y.1, hdm, rfl⟩⟩

/-- Key exact separation property of `blockGHZProductState`: if `blockGHZProductState α a₀ a₁ υ`
belongs to `XiUncorrStateSet α ξ` (with `a₀ i ≠ a₁ i` for all `i`), then `υ ≤ ξ`. -/
theorem le_of_blockGHZProductState_mem_xiUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {a₀ a₁ : ∀ i : L, α i} (ha : ∀ i, a₀ i ≠ a₁ i)
    {υ ξ : SetPart L} (hmem : blockGHZProductState α a₀ a₁ υ ∈ XiUncorrStateSet α ξ) :
    υ ≤ ξ := by
  intro Y hY
  obtain ⟨i, hiY⟩ := Finset.nonempty_iff_ne_empty.mpr (υ.ne_bot hY)
  let X₀ := ξ.part i
  have hX₀ : X₀ ∈ ξ.parts := ξ.part_mem.2 (Finset.mem_univ i)
  have hiX₀ : i ∈ X₀ := ξ.mem_part_self.2 (Finset.mem_univ i)
  refine ⟨X₀, hX₀, fun j hjY => ?_⟩
  by_contra hjX₀
  have hij : i ≠ j := fun heq => hjX₀ (heq ▸ hiX₀)
  have hY_gt1 : ¬ (Y.card ≤ 1) := by
    intro hle1
    have heq := Finset.card_le_one.mp hle1 i hiY j hjY
    exact hij heq
  set π := blockGHZProductState α a₀ a₁ υ
  obtain ⟨hπ_pure, _⟩ := isPureState_and_mem_blockGHZProductState α ha υ
  obtain ⟨σs, hσs_dm, hπ_pt⟩ := hmem
  have hent0 : π.vonNeumannEntropy = 0 :=
    (vonNeumannEntropy_eq_zero_iff_isPureState hπ_pure.isDensityMatrix).mpr hπ_pure
  have hent_pt : π.vonNeumannEntropy = ∑ X : ξ.parts, (σs X).vonNeumannEntropy := by
    rw [hπ_pt, vonNeumannEntropy_partitionTensor α ξ hσs_dm]
  have hσX₀_ent0 : (σs ⟨X₀, hX₀⟩).vonNeumannEntropy = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun X _ =>
      (hσs_dm X).posSemidef.vonNeumannEntropy_nonneg (by rw [(hσs_dm X).re_trace])).mp
      (hent_pt.symm.trans hent0) ⟨X₀, hX₀⟩ (Finset.mem_univ _)
  have hσX₀_pure : IsPureState (σs ⟨X₀, hX₀⟩) :=
    (vonNeumannEntropy_eq_zero_iff_isPureState (hσs_dm ⟨X₀, hX₀⟩)).mp hσX₀_ent0
  have hmarg_eq : subsystemMarginal α X₀ π = σs ⟨X₀, hX₀⟩ := by
    rw [hπ_pt]
    exact subsystemMarginal_partitionTensor α ξ σs (fun X => (hσs_dm X).trace) X₀ hX₀
  let M := subsystemMarginal α X₀ π
  have hM_isPure : IsPureState M := by
    dsimp only [M]
    rwa [hmarg_eq]
  obtain ⟨φ, _, hM_vec⟩ := (isPureState_iff_exists_vec M).mp hM_isPure
  have hrank1 (u v : ∀ k : X₀, α k.1) : M u u * M v v = M u v * M v u := by
    rw [hM_vec]
    simp only [Matrix.of_apply]
    ring
  let u₀ : ∀ k : X₀, α k.1 := fun k => a₀ k.1
  let u₁ : ∀ k : X₀, α k.1 := fun k => if k.1 ∈ Y then a₁ k.1 else a₀ k.1
  let Ysub : υ.parts := ⟨Y, hY⟩
  have hπ_diag_nn (g : ∀ k : L, α k) : 0 ≤ RCLike.re (π g g) := by
    have h := hπ_pure.isDensityMatrix.posSemidef.dotProduct_mulVec_nonneg (Pi.single g 1)
    have hval : star (Pi.single g (1 : ℂ)) ⬝ᵥ (π *ᵥ Pi.single g 1) = π g g := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at h
    exact (RCLike.nonneg_iff.mp h).1
  have hM_u₀_u₁ : M u₀ u₁ = 0 := by
    dsimp only [M]
    rw [subsystemMarginal_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    let g₀ := (subsystemSplit α X₀).symm (u₀, τ)
    let g₁ := (subsystemSplit α X₀).symm (u₁, τ)
    have hg₀_i : g₀ i = a₀ i := subsystemSplit_symm_apply_mem α X₀ u₀ τ hiX₀
    have hg₁_i : g₁ i = a₁ i := by
      have h := subsystemSplit_symm_apply_mem α X₀ u₁ τ hiX₀
      simpa [g₁, u₁, hiY] using h
    have hg₀_j : g₀ j = τ ⟨j, hjX₀⟩ := subsystemSplit_symm_apply_notMem α X₀ u₀ τ hjX₀
    have hg₁_j : g₁ j = τ ⟨j, hjX₀⟩ := subsystemSplit_symm_apply_notMem α X₀ u₁ τ hjX₀
    dsimp only [π, blockGHZProductState]
    rw [partitionTensor_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ Ysub) ?_
    change blockGHZState α a₀ a₁ Y (fun k : Y => g₀ k.1) (fun k : Y => g₁ k.1) = 0
    dsimp only [blockGHZState]
    rw [ite_eq_right_iff.mpr fun h => absurd h hY_gt1]
    simp only [Matrix.of_apply]
    by_cases hτj : τ ⟨j, hjX₀⟩ = a₀ j
    · have hn0_1 : ¬ ∀ k : Y, g₁ k.1 = a₀ k.1 := fun hall =>
        ha i ((hall ⟨i, hiY⟩).symm.trans hg₁_i)
      have hn1_1 : ¬ ∀ k : Y, g₁ k.1 = a₁ k.1 := fun hall =>
        ha j ((hg₁_j.trans hτj).symm.trans (hall ⟨j, hjY⟩))
      rw [ite_eq_right_iff.mpr fun h => absurd h hn0_1,
        ite_eq_right_iff.mpr fun h => absurd h hn1_1, star_zero, mul_zero]
    · have hn0_0 : ¬ ∀ k : Y, g₀ k.1 = a₀ k.1 := fun hall =>
        hτj (hg₀_j.symm.trans (hall ⟨j, hjY⟩))
      have hn1_0 : ¬ ∀ k : Y, g₀ k.1 = a₁ k.1 := fun hall =>
        ha i (hg₀_i.symm.trans (hall ⟨i, hiY⟩))
      rw [ite_eq_right_iff.mpr fun h => absurd h hn0_0,
        ite_eq_right_iff.mpr fun h => absurd h hn1_0, zero_mul]
  have hsqrt2_sq :
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((2⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hM_u₀_pos : 0 < RCLike.re (M u₀ u₀) := by
    dsimp only [M]
    rw [subsystemMarginal_apply, map_sum]
    let τ₀ : ∀ k : {k : L // k ∉ X₀}, α k.1 := fun k => a₀ k.1
    have hg₀_eq : (subsystemSplit α X₀).symm (u₀, τ₀) = a₀ := by
      funext k
      by_cases hk : k ∈ X₀
      · exact subsystemSplit_symm_apply_mem α X₀ u₀ τ₀ hk
      · exact subsystemSplit_symm_apply_notMem α X₀ u₀ τ₀ hk
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun τ _ => hπ_diag_nn _) (Finset.mem_univ τ₀))
    rw [hg₀_eq]
    dsimp only [π, blockGHZProductState]
    rw [partitionTensor_apply]
    have hfactor_pos (Z : υ.parts) :
        ∃ r : ℝ, 0 < r ∧
          blockGHZState α a₀ a₁ Z.1 (fun k : Z.1 => a₀ k.1) (fun k : Z.1 => a₀ k.1) = (r : ℂ) := by
      dsimp only [blockGHZState]
      split_ifs with hc
      · exact ⟨1, one_pos, by simp⟩
      · refine ⟨2⁻¹, by norm_num, ?_⟩
        rw [Matrix.of_apply]
        have ht : ∀ i : Z.1, a₀ i.1 = a₀ i.1 := fun _ => rfl
        rw [ite_eq_left_iff.mpr fun h => absurd ht h]
        exact hsqrt2_sq
    choose r hr_pos hr_eq using hfactor_pos
    simp_rw [hr_eq]
    rw [← Complex.ofReal_prod]
    change 0 < Complex.re (∏ Z : υ.parts, r Z : ℝ)
    rw [Complex.ofReal_re]
    exact Finset.prod_pos fun Z _ => hr_pos Z
  have hM_u₁_pos : 0 < RCLike.re (M u₁ u₁) := by
    dsimp only [M]
    rw [subsystemMarginal_apply, map_sum]
    let τ₁ : ∀ k : {k : L // k ∉ X₀}, α k.1 := fun k => if k.1 ∈ Y then a₁ k.1 else a₀ k.1
    let g₁ : ∀ k : L, α k := fun k => if k ∈ Y then a₁ k else a₀ k
    have hg₁_eq : (subsystemSplit α X₀).symm (u₁, τ₁) = g₁ := by
      funext k
      by_cases hk : k ∈ X₀
      · rw [subsystemSplit_symm_apply_mem α X₀ u₁ τ₁ hk]
      · rw [subsystemSplit_symm_apply_notMem α X₀ u₁ τ₁ hk]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun τ _ => hπ_diag_nn _) (Finset.mem_univ τ₁))
    rw [hg₁_eq]
    dsimp only [π, blockGHZProductState]
    rw [partitionTensor_apply]
    have hfactor_pos (Z : υ.parts) :
        ∃ r : ℝ, 0 < r ∧
          blockGHZState α a₀ a₁ Z.1 (fun k : Z.1 => g₁ k.1) (fun k : Z.1 => g₁ k.1) = (r : ℂ) := by
      by_cases hZY : Z = Ysub
      · subst hZY
        have hgY (k : Y) : g₁ k.1 = a₁ k.1 := ite_eq_left_iff.mpr fun h => absurd k.2 h
        dsimp only [blockGHZState]
        rw [ite_eq_right_iff.mpr fun h => absurd h hY_gt1, Matrix.of_apply]
        have hn0 : ¬ ∀ k : Y, g₁ k.1 = a₀ k.1 := fun hall =>
          ha i ((hall ⟨i, hiY⟩).symm.trans (hgY ⟨i, hiY⟩))
        rw [ite_eq_right_iff.mpr fun h => absurd h hn0,
          ite_eq_left_iff.mpr fun h => absurd hgY h]
        exact ⟨2⁻¹, by norm_num, hsqrt2_sq⟩
      · have hgZ (k : Z.1) : g₁ k.1 = a₀ k.1 := by
          have hk_notY : k.1 ∉ Y := fun hkY =>
            hZY (Subtype.ext (υ.eq_of_mem_parts Z.2 hY k.2 hkY))
          exact ite_eq_right_iff.mpr fun h => absurd h hk_notY
        dsimp only [blockGHZState]
        split_ifs with hc
        · exact ⟨1, one_pos, by simp [hgZ]⟩
        · rw [Matrix.of_apply, ite_eq_left_iff.mpr fun h => absurd hgZ h]
          exact ⟨2⁻¹, by norm_num, hsqrt2_sq⟩
    choose r hr_pos hr_eq using hfactor_pos
    simp_rw [hr_eq]
    rw [← Complex.ofReal_prod]
    change 0 < Complex.re (∏ Z : υ.parts, r Z : ℝ)
    rw [Complex.ofReal_re]
    exact Finset.prod_pos fun Z _ => hr_pos Z
  have hu₀_ne : M u₀ u₀ ≠ 0 := fun h0 => by simp [h0] at hM_u₀_pos
  have hu₁_ne : M u₁ u₁ ≠ 0 := fun h0 => by simp [h0] at hM_u₁_pos
  have hprod_eq := hrank1 u₀ u₁
  rw [hM_u₀_u₁, zero_mul] at hprod_eq
  exact mul_ne_zero hu₀_ne hu₁_ne hprod_eq

/-- If `υ ∉ ξI`, then the pure block-GHZ state `blockGHZProductState α a₀ a₁ υ` does NOT belong to
`XiIdealSepStateSet α ξI`! -/
theorem blockGHZProductState_notMem_xiIdealSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {a₀ a₁ : ∀ i : L, α i} (ha : ∀ i, a₀ i ≠ a₁ i)
    {υ : SetPart L} {ξI : SetPartIdeal L} (hnot : υ ∉ ξI) :
    blockGHZProductState α a₀ a₁ υ ∉ XiIdealSepStateSet α ξI := by
  intro hmem
  obtain ⟨hπ_pure, _⟩ := isPureState_and_mem_blockGHZProductState α ha υ
  rw [xiIdealSepStateSet_def,
    isPureState_mem_convexHull_iff (xiIdealUncorrStateSet_subset_fullStateSpace α ξI) hπ_pure,
    mem_xiIdealUncorrStateSet_iff] at hmem
  obtain ⟨ξ, hξ, hπ_ξ⟩ := hmem
  exact hnot (ξI.lower (le_of_blockGHZProductState_mem_xiUncorrStateSet α ha hπ_ξ) hξ)

/-- Forward monotonicity of Level II uncorrelated state classes (Eq. (9a)):
if `υI ≤ ξI`, then `XiIdealUncorrStateSet α υI ⊆ XiIdealUncorrStateSet α ξI`. -/
theorem xiIdealUncorrStateSet_mono {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {υI ξI : SetPartIdeal L} (hle : υI ≤ ξI) :
    XiIdealUncorrStateSet α υI ⊆ XiIdealUncorrStateSet α ξI := by
  intro ρ hρ
  obtain ⟨υ, hυ, hρ_υ⟩ := (mem_xiIdealUncorrStateSet_iff α υI).mp hρ
  exact (mem_xiIdealUncorrStateSet_iff α ξI).mpr ⟨υ, hle hυ, hρ_υ⟩

/-- Forward monotonicity of Level II separable state classes (Eq. (9b)):
if `υI ≤ ξI`, then `XiIdealSepStateSet α υI ⊆ XiIdealSepStateSet α ξI`. -/
theorem xiIdealSepStateSet_mono {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {υI ξI : SetPartIdeal L} (hle : υI ≤ ξI) :
    XiIdealSepStateSet α υI ⊆ XiIdealSepStateSet α ξI :=
  convexHull_mono (xiIdealUncorrStateSet_mono α hle)

/-- Exact Level II order-embedding characterization (Eq. (9a)) for uncorrelated
state classes when `∀ i, Nontrivial (α i)`:
`\mathcal{D}_{\boldsymbol{\upsilon}\text{-unc}} \subseteq
\mathcal{D}_{\boldsymbol{\xi}\text{-unc}} \iff \boldsymbol{\upsilon} \preceq \boldsymbol{\xi}`. -/
theorem xiIdealUncorrStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (υI ξI : SetPartIdeal L) :
    XiIdealUncorrStateSet α υI ⊆ XiIdealUncorrStateSet α ξI ↔ υI ≤ ξI := by
  classical
  refine ⟨fun hsub υ hυ => ?_, xiIdealUncorrStateSet_mono α⟩
  by_contra hnot
  have hpairs : ∀ i : L, ∃ x y : α i, x ≠ y := fun i => exists_pair_ne (α i)
  choose a₀ a₁ ha using hpairs
  have hmem_υI : blockGHZProductState α a₀ a₁ υ ∈ XiIdealUncorrStateSet α υI :=
    (mem_xiIdealUncorrStateSet_iff α υI).mpr
      ⟨υ, hυ, (isPureState_and_mem_blockGHZProductState α ha υ).2⟩
  have hmem_sep : blockGHZProductState α a₀ a₁ υ ∈ XiIdealSepStateSet α ξI :=
    xiIdealUncorrStateSet_subset_xiIdealSepStateSet α ξI (hsub hmem_υI)
  exact blockGHZProductState_notMem_xiIdealSepStateSet α ha hnot hmem_sep

/-- Exact Level II order-embedding characterization (Eq. (9b)) for separable
state classes when `∀ i, Nontrivial (α i)`:
`\mathcal{D}_{\boldsymbol{\upsilon}\text{-sep}} \subseteq
\mathcal{D}_{\boldsymbol{\xi}\text{-sep}} \iff \boldsymbol{\upsilon} \preceq \boldsymbol{\xi}`. -/
theorem xiIdealSepStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (υI ξI : SetPartIdeal L) :
    XiIdealSepStateSet α υI ⊆ XiIdealSepStateSet α ξI ↔ υI ≤ ξI := by
  classical
  refine ⟨fun hsub υ hυ => ?_, xiIdealSepStateSet_mono α⟩
  by_contra hnot
  have hpairs : ∀ i : L, ∃ x y : α i, x ≠ y := fun i => exists_pair_ne (α i)
  choose a₀ a₁ ha using hpairs
  have hmem_υI : blockGHZProductState α a₀ a₁ υ ∈ XiIdealSepStateSet α υI :=
    xiIdealUncorrStateSet_subset_xiIdealSepStateSet α υI
      ((mem_xiIdealUncorrStateSet_iff α υI).mpr
        ⟨υ, hυ, (isPureState_and_mem_blockGHZProductState α ha υ).2⟩)
  exact blockGHZProductState_notMem_xiIdealSepStateSet α ha hnot (hsub hmem_υI)

/-- Order embedding `SetPartIdeal L ↪o Set (H_L α)` sending `\boldsymbol{\xi}` to
`\mathcal{D}_{\boldsymbol{\xi}\text{-unc}}` (Eq. (9a)). -/
def xiIdealUncorrOrderEmbedding {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] :
    SetPartIdeal L ↪o Set (H_L α) where
  toFun := XiIdealUncorrStateSet α
  inj' υI ξI h := le_antisymm
    ((xiIdealUncorrStateSet_subset_iff α υI ξI).mp h.subset)
    ((xiIdealUncorrStateSet_subset_iff α ξI υI).mp h.symm.subset)
  map_rel_iff' := xiIdealUncorrStateSet_subset_iff α _ _

/-- Order embedding `SetPartIdeal L ↪o Set (H_L α)` sending `\boldsymbol{\xi}` to
`\mathcal{D}_{\boldsymbol{\xi}\text{-sep}}` (Eq. (9b)). -/
def xiIdealSepOrderEmbedding {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] :
    SetPartIdeal L ↪o Set (H_L α) where
  toFun := XiIdealSepStateSet α
  inj' υI ξI h := le_antisymm
    ((xiIdealSepStateSet_subset_iff α υI ξI).mp h.subset)
    ((xiIdealSepStateSet_subset_iff α ξI υI).mp h.symm.subset)
  map_rel_iff' := xiIdealSepStateSet_subset_iff α _ _

/-! ### Level II Correlation `C_{\boldsymbol{\xi}}` and Entanglement `E_{\boldsymbol{\xi}}` -/

/-- Level II `\boldsymbol{\xi}`-correlation (Eq. (10a)):
`C_{\boldsymbol{\xi}}(\rho) := \min_{\sigma \in \mathcal{D}_{\boldsymbol{\xi}\text{-unc}}}
D(\rho \Vert \sigma)`. -/
def xiIdealCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξI : SetPartIdeal L) (ρ : H_L α) : ℝ :=
  relEntInf (XiIdealUncorrStateSet α ξI) ρ

/-- Definitional expansion of `xiIdealCorrelation`. -/
theorem xiIdealCorrelation_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξI : SetPartIdeal L) (ρ : H_L α) :
    xiIdealCorrelation α ξI ρ = relEntInf (XiIdealUncorrStateSet α ξI) ρ := rfl

/-- Exact minimum identity (Eq. (10a)): for every density matrix `ρ`, `C_{\boldsymbol{\xi}}
(\rho)` is the minimum of `C_\xi(\rho)` over `\xi \in \boldsymbol{\xi}`! -/
theorem isLeast_xiIdealCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    IsLeast ((fun ξ => xiCorrelation α ξ ρ) '' (ξI : Set (SetPart L)))
      (xiIdealCorrelation α ξI ρ) := by
  obtain ⟨_, σ_star, hσ_star, hmin⟩ :=
    exists_isLeast_relEntInf (isCompact_xiIdealUncorrStateSet α ξI)
      (xiIdealUncorrStateSet_subset_fullStateSpace α ξI) hρ
      (exists_finite_relEnt_xiIdealUncorr α ξI ρ)
  obtain ⟨ξ₀, hξ₀, hσ_ξ₀⟩ := (mem_xiIdealUncorrStateSet_iff α ξI).mp hσ_star
  have hle_all (ξ : SetPart L) (hξ : ξ ∈ ξI) :
      xiIdealCorrelation α ξI ρ ≤ xiCorrelation α ξ ρ :=
    relEntInf_mono_set
      (fun σ hσ => (mem_xiIdealUncorrStateSet_iff α ξI).mpr ⟨ξ, hξ, hσ⟩)
      (xiIdealUncorrStateSet_subset_fullStateSpace α ξI) hρ
      (exists_finite_relEnt_xiUncorr α ξ ρ)
  have hge_ξ₀ : xiCorrelation α ξ₀ ρ ≤ xiIdealCorrelation α ξI ρ :=
    relEntInf_le_of_mem (xiUncorrStateSet_subset_fullStateSpace α ξ₀) hρ hσ_ξ₀ hmin
  have heq_ξ₀ : xiCorrelation α ξ₀ ρ = xiIdealCorrelation α ξI ρ :=
    le_antisymm hge_ξ₀ (hle_all ξ₀ hξ₀)
  refine ⟨⟨ξ₀, hξ₀, heq_ξ₀⟩, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hle_all ξ hξ

/-- Finset-infimum formula (Eq. (10a)):
`C_{\boldsymbol{\xi}}(\rho) = \inf'_{\xi \in \boldsymbol{\xi}} C_\xi(\rho)`. -/
theorem xiIdealCorrelation_eq_inf' {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix)
    (S : Finset (SetPart L)) (hS : ∀ ξ, ξ ∈ S ↔ ξ ∈ ξI) (hne : S.Nonempty) :
    xiIdealCorrelation α ξI ρ = S.inf' hne (fun ξ => xiCorrelation α ξ ρ) := by
  obtain ⟨⟨ξ₀, hξ₀, heq_ξ₀⟩, hlb⟩ := isLeast_xiIdealCorrelation α ξI hρ
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    exact fun ξ hξ => hlb ⟨ξ, (hS ξ).mp hξ, rfl⟩
  · rw [← heq_ξ₀]
    exact Finset.inf'_le _ ((hS ξ₀).mpr hξ₀)

/-- Continuity of `xiIdealCorrelation α ξI` on `FullStateSpace α` (minimum of finitely many
continuous functions `xiCorrelation α ξ`). -/
theorem continuousOn_xiIdealCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) :
    ContinuousOn (xiIdealCorrelation α ξI) (FullStateSpace α) := by
  classical
  let S : Finset (SetPart L) := Finset.univ.filter (· ∈ ξI)
  obtain ⟨ξ₀, hξ₀⟩ := ξI.nonempty
  have hne : S.Nonempty := ⟨ξ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ξ₀, hξ₀⟩⟩
  have hS (ξ : SetPart L) : ξ ∈ S ↔ ξ ∈ ξI := by simp [S]
  have heq :
      Set.EqOn (xiIdealCorrelation α ξI)
        (fun ρ : H_L α => S.inf' hne (fun ξ => xiCorrelation α ξ ρ)) (FullStateSpace α) :=
    fun ρ hρ => xiIdealCorrelation_eq_inf' α ξI hρ S hS hne
  refine ContinuousOn.congr ?_ heq
  have hind :
      ∀ (T : Finset (SetPart L)) (hT : T.Nonempty),
        ContinuousOn (fun ρ : H_L α => T.inf' hT (fun ξ => xiCorrelation α ξ ρ))
          (FullStateSpace α) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
    | @insert a T ha ih =>
      intro hT
      by_cases hTe : T.Nonempty
      · have hinf :
            (fun ρ : H_L α => (insert a T).inf' hT (fun ξ => xiCorrelation α ξ ρ)) =
              fun ρ => min (xiCorrelation α a ρ) (T.inf' hTe (fun ξ => xiCorrelation α ξ ρ)) :=
          funext fun ρ => Finset.inf'_insert hTe _
        rw [hinf]
        exact (continuousOn_xiCorrelation α a).inf (ih hTe)
      · rcases Finset.not_nonempty_iff_eq_empty.mp hTe with rfl
        simpa using continuousOn_xiCorrelation α a
  exact hind S hne

/-- Level II `\boldsymbol{\xi}`-entanglement of formation (Eq. (10c)):
`E_{\boldsymbol{\xi}}(\rho) := \mathrm{conv}(C_{\boldsymbol{\xi}}|_{\mathrm{pure}})(\rho)`. -/
def xiIdealEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξI : SetPartIdeal L) (ρ : H_L α) : ℝ :=
  convexRoof (xiIdealCorrelation α ξI) ρ

theorem xiIdealEntanglement_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξI : SetPartIdeal L) (ρ : H_L α) :
    xiIdealEntanglement α ξI ρ = convexRoof (xiIdealCorrelation α ξI) ρ := rfl

@[simp]
theorem xiIdealCorrelation_principal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (ρ : H_L α) :
    xiIdealCorrelation α (principalLower ξ) ρ = xiCorrelation α ξ ρ := by
  rw [xiIdealCorrelation_def, xiIdealUncorrStateSet_principal, xiCorrelation_def]

@[simp]
theorem xiIdealEntanglement_principal {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (ρ : H_L α) :
    xiIdealEntanglement α (principalLower ξ) ρ = xiEntanglement α ξ ρ := by
  rw [xiIdealEntanglement_def, xiEntanglement_def]
  congr 1; funext σ; exact xiIdealCorrelation_principal α ξ σ

/-- Pure-state coincidence (Eq. (10b)): `E_{\boldsymbol{\xi}}(\pi) =
C_{\boldsymbol{\xi}}(\pi)` for every pure state `π`. -/
theorem xiIdealEntanglement_eq_xiIdealCorrelation_of_isPureState {L : Type*} [Fintype L]
    [DecidableEq L] (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξI : SetPartIdeal L) {π : H_L α} (hπ : IsPureState π) :
    xiIdealEntanglement α ξI π = xiIdealCorrelation α ξI π :=
  convexRoof_eq_of_isPureState (xiIdealCorrelation α ξI) hπ

theorem xiIdealCorrelation_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ xiIdealCorrelation α ξI ρ :=
  (exists_isLeast_relEntInf (isCompact_xiIdealUncorrStateSet α ξI)
    (xiIdealUncorrStateSet_subset_fullStateSpace α ξI) hρ
    (exists_finite_relEnt_xiIdealUncorr α ξI ρ)).1

theorem xiIdealEntanglement_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ xiIdealEntanglement α ξI ρ :=
  convexRoof_nonneg (fun _ hπ => xiIdealCorrelation_nonneg α ξI hπ.isDensityMatrix) hρ

/-- Faithfulness of `C_{\boldsymbol{\xi}}` (Section 2.3):
`C_{\boldsymbol{\xi}}(\rho) = 0 \iff \rho \in \mathcal{D}_{\boldsymbol{\xi}\text{-unc}}`. -/
theorem xiIdealCorrelation_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiIdealCorrelation α ξI ρ = 0 ↔ ρ ∈ XiIdealUncorrStateSet α ξI :=
  relEntInf_eq_zero_iff (isCompact_xiIdealUncorrStateSet α ξI)
    (xiIdealUncorrStateSet_subset_fullStateSpace α ξI) hρ
    (exists_finite_relEnt_xiIdealUncorr α ξI ρ)

theorem xiIdealSepStateSet_eq_convexHull_pure_uncorr {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (ξI : SetPartIdeal L) :
    XiIdealSepStateSet α ξI =
      convexHull ℝ {π : H_L α | IsPureState π ∧ π ∈ XiIdealUncorrStateSet α ξI} := by
  classical
  apply Set.Subset.antisymm
  · rw [xiIdealSepStateSet_def]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro ρ hρ
    obtain ⟨ξ, hξ, hρ_ξ⟩ := (mem_xiIdealUncorrStateSet_iff α ξI).mp hρ
    have hmem_ξ : ρ ∈ convexHull ℝ {π : H_L α | IsPureState π ∧ π ∈ XiUncorrStateSet α ξ} := by
      rw [← xiSepStateSet_eq_convexHull_pure_uncorr α ξ]
      exact xiUncorrStateSet_subset_xiSepStateSet α ξ hρ_ξ
    have hsub :
        {π : H_L α | IsPureState π ∧ π ∈ XiUncorrStateSet α ξ} ⊆
          {π : H_L α | IsPureState π ∧ π ∈ XiIdealUncorrStateSet α ξI} :=
      fun π hπ => ⟨hπ.1, (mem_xiIdealUncorrStateSet_iff α ξI).mpr ⟨ξ, hξ, hπ.2⟩⟩
    exact convexHull_mono hsub hmem_ξ
  · exact convexHull_mono fun _ h => h.2

/-- Faithfulness of `E_{\boldsymbol{\xi}}` (Section 2.3):
`E_{\boldsymbol{\xi}}(\rho) = 0 \iff \rho \in \mathcal{D}_{\boldsymbol{\xi}\text{-sep}}`. -/
theorem xiIdealEntanglement_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiIdealEntanglement α ξI ρ = 0 ↔ ρ ∈ XiIdealSepStateSet α ξI := by
  have hset :
      {π : H_L α | IsPureState π ∧ xiIdealCorrelation α ξI π = 0} =
        {π : H_L α | IsPureState π ∧ π ∈ XiIdealUncorrStateSet α ξI} := by
    ext π
    exact and_congr_right fun hπ => xiIdealCorrelation_eq_zero_iff α ξI hπ.isDensityMatrix
  rw [xiIdealEntanglement_def,
    convexRoof_eq_zero_iff_mem_convexHull
      ((continuousOn_xiIdealCorrelation α ξI).mono fun _ h => h.isDensityMatrix)
      (fun _ h => xiIdealCorrelation_nonneg α ξI h.isDensityMatrix) hρ,
    hset, ← xiIdealSepStateSet_eq_convexHull_pure_uncorr α ξI]

/-- `LO` monotonicity of `C_{\boldsymbol{\xi}}` (Section 2.3 and Appendix B):
`C_{\boldsymbol{\xi}}(\Phi(\rho)) \le C_{\boldsymbol{\xi}}(\rho)` for every `LO` channel `Φ`. -/
theorem xiIdealCorrelation_lo_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOChannel α Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiIdealCorrelation α ξI (Φ ρ) ≤ xiIdealCorrelation α ξI ρ :=
  relEntInf_channel_le (isCompact_xiIdealUncorrStateSet α ξI)
    (xiIdealUncorrStateSet_subset_fullStateSpace α ξI)
    (xiIdealUncorrStateSet_subset_fullStateSpace α ξI)
    (hΦ.mapsTo_xiIdealUncorrStateSet α ξI) hρ
    (exists_finite_relEnt_xiIdealUncorr α ξI ρ)

theorem convexOn_xiIdealEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) :
    ConvexOn ℝ (FullStateSpace α) (xiIdealEntanglement α ξI) :=
  convexOn_convexRoof
    ((continuousOn_xiIdealCorrelation α ξI).mono fun _ h => h.isDensityMatrix)
    fun _ h => xiIdealCorrelation_nonneg α ξI h.isDensityMatrix

/-- **Strong monotonicity of `E_{\boldsymbol{\xi}}` under selective `LOCC` instruments**
(Section 2.3): `\sum_\omega p_\omega(\rho) E_{\boldsymbol{\xi}}(\rho_\omega) \le
E_{\boldsymbol{\xi}}(\rho)` for every `LOCC` instrument `ℰ` and density matrix `ρ`. -/
theorem xiIdealEntanglement_strong_monotonicity {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsLOCCInstrument α ℰ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Ω, ℰ.prob ω ρ * xiIdealEntanglement α ξI (ℰ.postState ω ρ) ≤
      xiIdealEntanglement α ξI ρ := by
  classical
  have hpure_bound {π : H_L α} (hπ : IsPureState π) :
      ∑ ω : Ω, ℰ.prob ω π * xiIdealEntanglement α ξI (ℰ.postState ω π) ≤
        xiIdealCorrelation α ξI π := by
    obtain ⟨⟨ξ₀, hξ₀, heq_ξ₀⟩, _⟩ := isLeast_xiIdealCorrelation α ξI hπ.isDensityMatrix
    have hle_ξ₀ (σ : H_L α) (hσ : σ.IsDensityMatrix) :
        xiIdealEntanglement α ξI σ ≤ xiEntanglement α ξ₀ σ :=
      convexRoof_mono
        (fun _ h => xiIdealCorrelation_nonneg α ξI h.isDensityMatrix)
        ((continuousOn_xiCorrelation α ξ₀).mono fun _ h => h.isDensityMatrix)
        (fun τ hτ => (isLeast_xiIdealCorrelation α ξI hτ.isDensityMatrix).2 ⟨ξ₀, hξ₀, rfl⟩)
        hσ
    calc ∑ ω : Ω, ℰ.prob ω π * xiIdealEntanglement α ξI (ℰ.postState ω π)
        ≤ ∑ ω : Ω, ℰ.prob ω π * xiEntanglement α ξ₀ (ℰ.postState ω π) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (hle_ξ₀ _ (ℰ.isDensityMatrix_postState ω hπ.isDensityMatrix).1)
            ((ℰ.prob_nonneg_and_sum_eq_one hπ.isDensityMatrix).1 ω)
      _ ≤ xiEntanglement α ξ₀ π :=
          xiEntanglement_strong_monotonicity α ξ₀ (hℰ.isXiLOCCInstrument α ξ₀) hπ.isDensityMatrix
      _ = xiCorrelation α ξ₀ π := xiEntanglement_eq_xiCorrelation_of_isPureState α ξ₀ hπ
      _ = xiIdealCorrelation α ξI π := heq_ξ₀
  obtain ⟨_, N, p, π, hp_nn, hp_sum, hπ, hcomb, heq⟩ :=
    exists_isLeast_convexRoof
      ((continuousOn_xiIdealCorrelation α ξI).mono fun _ h => h.isDensityMatrix)
      (fun _ h => xiIdealCorrelation_nonneg α ξI h.isDensityMatrix) hρ
  have hlin_apply (ω : Ω) : ℰ.apply ω ρ = ∑ j : Fin N, p j • ℰ.apply ω (π j) := by
    let f : H_L α →ₗ[ℝ] H_L α :=
      { toFun := ℰ.apply ω
        map_add' := fun A B => by
          have h : CStarMatrix.ofMatrix (A + B) =
              CStarMatrix.ofMatrix A + CStarMatrix.ofMatrix B := rfl
          simp only [QuantumInstrument.apply_def, h, map_add]; rfl
        map_smul' := fun c A => by
          have h : CStarMatrix.ofMatrix (c • A) = (c : ℂ) • CStarMatrix.ofMatrix A := by
            ext i k; simp [Complex.real_smul]
          ext i k
          simp only [QuantumInstrument.apply_def, h, map_smul, CStarMatrix.ofMatrix_symm_apply,
            CStarMatrix.smul_apply, Matrix.smul_apply, RingHom.id_apply]
          change (c : ℂ) * _ = c • _
          rw [Complex.real_smul] }
    change f ρ = ∑ j : Fin N, p j • f (π j)
    rw [← hcomb, map_sum]
    exact Finset.sum_congr rfl fun j _ => f.map_smul (p j) (π j)
  have hprob_lin (ω : Ω) : ℰ.prob ω ρ = ∑ j : Fin N, p j * ℰ.prob ω (π j) := by
    simp only [QuantumInstrument.prob_def, hlin_apply ω, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul]
    exact Complex.re_ofReal_mul (p j) _
  have hω_bound (ω : Ω) :
      ℰ.prob ω ρ * xiIdealEntanglement α ξI (ℰ.postState ω ρ) ≤
        ∑ j : Fin N, p j * (ℰ.prob ω (π j) * xiIdealEntanglement α ξI (ℰ.postState ω (π j))) := by
    by_cases hp0 : ℰ.prob ω ρ = 0
    · rw [hp0, zero_mul]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j)
        (mul_nonneg ((ℰ.prob_nonneg_and_sum_eq_one (hπ j).isDensityMatrix).1 ω)
          (xiIdealEntanglement_nonneg α ξI
            (ℰ.isDensityMatrix_postState ω (hπ j).isDensityMatrix).1))
    · have hp_pos : 0 < ℰ.prob ω ρ :=
        lt_of_le_of_ne ((ℰ.prob_nonneg_and_sum_eq_one hρ).1 ω) (Ne.symm hp0)
      let w : Fin N → ℝ := fun j => (ℰ.prob ω ρ)⁻¹ * (p j * ℰ.prob ω (π j))
      have hw_nn (j : Fin N) : 0 ≤ w j :=
        mul_nonneg (inv_nonneg.mpr hp_pos.le)
          (mul_nonneg (hp_nn j) ((ℰ.prob_nonneg_and_sum_eq_one (hπ j).isDensityMatrix).1 ω))
      have hw_sum : ∑ j : Fin N, w j = 1 := by
        dsimp only [w]
        rw [← Finset.mul_sum, ← hprob_lin ω, inv_mul_cancel₀ hp0]
      have hpost_eq : ℰ.postState ω ρ = ∑ j : Fin N, w j • ℰ.postState ω (π j) := by
        rw [QuantumInstrument.postState_def, ite_eq_right_iff.mpr fun h => absurd h hp0,
          hlin_apply ω, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(ℰ.isDensityMatrix_postState ω (hπ j).isDensityMatrix).2, smul_smul, smul_smul]
        congr 1; dsimp only [w]; ring
      have hjensen := (convexOn_xiIdealEntanglement α ξI).map_sum_le
        (t := Finset.univ) (w := w) (p := fun j => ℰ.postState ω (π j))
        (fun j _ => hw_nn j) hw_sum
        fun j _ => (ℰ.isDensityMatrix_postState ω (hπ j).isDensityMatrix).1
      rw [← hpost_eq] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen hp_pos.le
      refine hmul.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]
      rw [smul_eq_mul]
      field_simp [hp0]
  calc ∑ ω : Ω, ℰ.prob ω ρ * xiIdealEntanglement α ξI (ℰ.postState ω ρ)
      ≤ ∑ ω : Ω, ∑ j : Fin N,
          p j * (ℰ.prob ω (π j) * xiIdealEntanglement α ξI (ℰ.postState ω (π j))) :=
        Finset.sum_le_sum fun ω _ => hω_bound ω
    _ = ∑ j : Fin N, p j * ∑ ω : Ω,
          ℰ.prob ω (π j) * xiIdealEntanglement α ξI (ℰ.postState ω (π j)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : Fin N, p j * xiIdealCorrelation α ξI (π j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpure_bound (hπ j)) (hp_nn j)
    _ = xiIdealEntanglement α ξI ρ := heq.symm

/-- Non-selective `LOCC` monotonicity of `E_{\boldsymbol{\xi}}`:
`E_{\boldsymbol{\xi}}(\Phi(\rho)) \le E_{\boldsymbol{\xi}}(\rho)` for every `LOCC` channel `Φ`. -/
theorem xiIdealEntanglement_locc_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξI : SetPartIdeal L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOCCChannel α Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiIdealEntanglement α ξI (Φ ρ) ≤ xiIdealEntanglement α ξI ρ := by
  rcases (isLOCCChannel_iff α Φ).mp hΦ with ⟨Ω, _, ℰ, hℰ, rfl⟩
  rw [ℰ.totalChannel_apply hρ]
  obtain ⟨hp_nn, hp_sum⟩ := ℰ.prob_nonneg_and_sum_eq_one hρ
  calc xiIdealEntanglement α ξI (∑ ω : Ω, ℰ.prob ω ρ • ℰ.postState ω ρ)
      ≤ ∑ ω : Ω, ℰ.prob ω ρ * xiIdealEntanglement α ξI (ℰ.postState ω ρ) :=
        (convexOn_xiIdealEntanglement α ξI).map_sum_le (fun ω _ => hp_nn ω) hp_sum
          fun ω _ => (ℰ.isDensityMatrix_postState ω hρ).1
    _ ≤ xiIdealEntanglement α ξI ρ :=
        xiIdealEntanglement_strong_monotonicity α ξI ((isLOCCInstrument_iff α ℰ).mpr hℰ) hρ

/-! ### Level II Multipartite Monotonicity (Eq. (11)) -/

/-- Forward Level II multipartite monotonicity of `C_{\boldsymbol{\xi}}` (Eq. (11a)):
if `υI ≤ ξI`, then `C_{\boldsymbol{\xi}}(\rho) \le C_{\boldsymbol{\upsilon}}(\rho)`. -/
theorem xiIdealCorrelation_anti {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {υI ξI : SetPartIdeal L} (hle : υI ≤ ξI) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiIdealCorrelation α ξI ρ ≤ xiIdealCorrelation α υI ρ :=
  relEntInf_mono_set (xiIdealUncorrStateSet_mono α hle)
    (xiIdealUncorrStateSet_subset_fullStateSpace α ξI) hρ
    (exists_finite_relEnt_xiIdealUncorr α υI ρ)

/-- Forward Level II multipartite monotonicity of `E_{\boldsymbol{\xi}}` (Eq. (11b)):
if `υI ≤ ξI`, then `E_{\boldsymbol{\xi}}(\rho) \le E_{\boldsymbol{\upsilon}}(\rho)`. -/
theorem xiIdealEntanglement_anti {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {υI ξI : SetPartIdeal L} (hle : υI ≤ ξI) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiIdealEntanglement α ξI ρ ≤ xiIdealEntanglement α υI ρ :=
  convexRoof_mono
    (fun _ hπ => xiIdealCorrelation_nonneg α ξI hπ.isDensityMatrix)
    ((continuousOn_xiIdealCorrelation α υI).mono fun _ hπ => hπ.isDensityMatrix)
    (fun _ hπ => xiIdealCorrelation_anti α hle hπ.isDensityMatrix)
    hρ

/-- Exact biconditional Level II multipartite monotonicity for `C_{\boldsymbol{\xi}}`
(Eq. (11a)): when `∀ i, Nontrivial (α i)`,
`\boldsymbol{\upsilon} \preceq \boldsymbol{\xi} \iff
\forall \rho \in \mathcal{D}_L,\; C_{\boldsymbol{\xi}}(\rho) \le C_{\boldsymbol{\upsilon}}(\rho)`.
-/
theorem xiIdealCorrelation_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (υI ξI : SetPartIdeal L) :
    υI ≤ ξI ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → xiIdealCorrelation α ξI ρ ≤ xiIdealCorrelation α υI ρ := by
  refine ⟨fun hle ρ hρ => xiIdealCorrelation_anti α hle hρ, fun hall => ?_⟩
  rw [← xiIdealUncorrStateSet_subset_iff α υI ξI]
  intro ρ hρ
  have hρdm := xiIdealUncorrStateSet_subset_fullStateSpace α υI hρ
  have h0 : xiIdealCorrelation α υI ρ = 0 := (xiIdealCorrelation_eq_zero_iff α υI hρdm).mpr hρ
  have hle0 : xiIdealCorrelation α ξI ρ ≤ 0 := (hall ρ hρdm).trans_eq h0
  exact (xiIdealCorrelation_eq_zero_iff α ξI hρdm).mp
    (le_antisymm hle0 (xiIdealCorrelation_nonneg α ξI hρdm))

/-- Exact biconditional Level II multipartite monotonicity for `E_{\boldsymbol{\xi}}`
(Eq. (11b)): when `∀ i, Nontrivial (α i)`,
`\boldsymbol{\upsilon} \preceq \boldsymbol{\xi} \iff
\forall \rho \in \mathcal{D}_L,\; E_{\boldsymbol{\xi}}(\rho) \le E_{\boldsymbol{\upsilon}}(\rho)`.
-/
theorem xiIdealEntanglement_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (υI ξI : SetPartIdeal L) :
    υI ≤ ξI ↔
      ∀ ρ : H_L α, ρ.IsDensityMatrix → xiIdealEntanglement α ξI ρ ≤ xiIdealEntanglement α υI ρ := by
  refine ⟨fun hle ρ hρ => xiIdealEntanglement_anti α hle hρ, fun hall => ?_⟩
  rw [← xiIdealSepStateSet_subset_iff α υI ξI]
  intro ρ hρ
  have hρdm := xiIdealSepStateSet_subset_fullStateSpace α υI hρ
  have h0 : xiIdealEntanglement α υI ρ = 0 := (xiIdealEntanglement_eq_zero_iff α υI hρdm).mpr hρ
  have hle0 : xiIdealEntanglement α ξI ρ ≤ 0 := (hall ρ hρdm).trans_eq h0
  exact (xiIdealEntanglement_eq_zero_iff α ξI hρdm).mp
    (le_antisymm hle0 (xiIdealEntanglement_nonneg α ξI hρdm))
end LevelII
end Papers.arxiv_1906_10798
