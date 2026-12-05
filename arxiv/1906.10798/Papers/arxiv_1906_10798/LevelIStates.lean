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
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.RelEntDistance
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Level I Quantum State Classes and Order Embeddings

This module formalizes the Level I state classes (`\mathcal{D}_{\xi\text{-unc}}` and
`\mathcal{D}_{\xi\text{-sep}}`), their compactness and convexity, pure Bell-product witnesses,
and the Level I order embeddings Eq. (4) from Szilárd Szalay, *"k-stretchability of
entanglement, and the duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019);
`arXiv:1906.10798`, Section 2.2).

## Main declarations

- `XiUncorrStateSet`, `XiSepStateSet`: sets `\mathcal{D}_{\xi\text{-unc}}` of `ξ`-uncorrelated
  (product) states and `\mathcal{D}_{\xi\text{-sep}} = \mathrm{Conv}(\mathcal{D}_{\xi\text{-unc}})`
  of `ξ`-separable states (Eq. (3a), Eq. (3b)).
- `isCompact_xiUncorrStateSet`, `isCompact_xiSepStateSet`, `convex_xiSepStateSet`,
  `maximallyMixed_mem_xiUncorrStateSet`: compactness, convexity, and full-rank membership.
- `twoSiteBellProductState`, `isPureState_twoSiteBellProductState`,
  `twoSiteBellProductState_mem_xiUncorrStateSet`, `twoSiteBellProductState_notMem_xiSepStateSet`:
  pure Bell-pair product states witnessing strict refinement separation.
- `xiUncorrStateSet_mono`, `xiSepStateSet_mono`, `xiUncorrStateSet_subset_iff`,
  `xiSepStateSet_subset_iff`, `xiUncorrOrderEmbedding`, `xiSepOrderEmbedding`: order embeddings
  Eq. (4) from `SetPart L` into the inclusion lattice of state classes.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.2: Eq. (3a), Eq. (3b),
    Eq. (4).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator

section LevelIStates

/-! ### Level I State Classes: `ξ`-Uncorrelated and `ξ`-Separable States -/

/-- The set `\mathcal{D}_{\xi\text{-unc}}` of `ξ`-uncorrelated (product) quantum states
`ρ = ⨂_{X ∈ ξ} ρ_X` (Eq. (3a)). -/
def XiUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) : Set (H_L α) :=
  {ρ | ∃ σs : ∀ X : ξ.parts, H_X α X.1,
    (∀ X, (σs X).IsDensityMatrix) ∧ ρ = partitionTensor α ξ σs}

/-- The set `\mathcal{D}_{\xi\text{-sep}} = \mathrm{Conv}(\mathcal{D}_{\xi\text{-unc}})` of
`ξ`-separable quantum states (Eq. (3b)). -/
def XiSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) : Set (H_L α) :=
  convexHull ℝ (XiUncorrStateSet α ξ)

/-- Definitional expansion of `XiUncorrStateSet`. -/
theorem xiUncorrStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    XiUncorrStateSet α ξ =
      {ρ | ∃ σs : ∀ X : ξ.parts, H_X α X.1,
        (∀ X, (σs X).IsDensityMatrix) ∧ ρ = partitionTensor α ξ σs} := rfl

/-- Definitional expansion of `XiSepStateSet`. -/
theorem xiSepStateSet_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    XiSepStateSet α ξ = convexHull ℝ (XiUncorrStateSet α ξ) := rfl

/-- Every `ξ`-uncorrelated state is a valid density matrix. -/
theorem xiUncorrStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    XiUncorrStateSet α ξ ⊆ FullStateSpace α := by
  rintro ρ ⟨σs, hσs, rfl⟩
  exact isDensityMatrix_partitionTensor α ξ hσs

/-- `\mathcal{D}_{\xi\text{-unc}} ⊆ \mathcal{D}_{\xi\text{-sep}}`. -/
theorem xiUncorrStateSet_subset_xiSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    XiUncorrStateSet α ξ ⊆ XiSepStateSet α ξ :=
  subset_convexHull ℝ (XiUncorrStateSet α ξ)

/-- `\mathcal{D}_{\xi\text{-sep}}` is convex. -/
theorem convex_xiSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    Convex ℝ (XiSepStateSet α ξ) :=
  convex_convexHull ℝ (XiUncorrStateSet α ξ)

/-- Every `ξ`-separable state is a valid density matrix. -/
theorem xiSepStateSet_subset_fullStateSpace {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    XiSepStateSet α ξ ⊆ FullStateSpace α :=
  convexHull_min (xiUncorrStateSet_subset_fullStateSpace α ξ)
    Matrix.convex_setOf_isDensityMatrix

/-- For `ξ = ⊤` (the trivial single-block partition `{L}`), every density matrix is `⊤`-uncorrelated
(`\mathcal{D}_{\top\text{-unc}} = \mathcal{D}`). -/
theorem xiUncorrStateSet_top {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] :
    XiUncorrStateSet α ⊤ = FullStateSpace α := by
  apply Set.Subset.antisymm (xiUncorrStateSet_subset_fullStateSpace α ⊤)
  intro ρ hρ
  by_cases hL : Nonempty L
  · have huniv_ne : (Finset.univ : Finset L) ≠ ⊥ := Finset.univ_nonempty.ne_empty
    have htop_parts : (⊤ : SetPart L).parts = {Finset.univ} := by
      have htop_le : (⊤ : SetPart L) ≤ Finpartition.indiscrete huniv_ne := fun X _ =>
        ⟨Finset.univ, by simp [Finpartition.indiscrete_parts], Finset.subset_univ X⟩
      have htop_eq : (⊤ : SetPart L) = Finpartition.indiscrete huniv_ne :=
        le_antisymm htop_le le_top
      rw [htop_eq]
      exact Finpartition.indiscrete_parts huniv_ne
    let Xtop : (⊤ : SetPart L).parts := ⟨Finset.univ, by rw [htop_parts]; simp⟩
    let eL : (∀ i : Finset.univ, α i.1) ≃ (∀ i : L, α i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        invFun := fun g i => g i.1
        left_inv := fun f => funext fun ⟨i, _⟩ => rfl
        right_inv := fun g => funext fun _ => rfl }
    have huniq : ∀ X : (⊤ : SetPart L).parts, X = Xtop := fun X => by
      apply Subtype.ext
      have hmem : X.1 ∈ ({Finset.univ} : Finset (Finset L)) := htop_parts ▸ X.2
      exact Finset.mem_singleton.mp hmem
    let σs : ∀ X : (⊤ : SetPart L).parts, H_X α X.1 := fun X =>
      huniq X ▸ ρ.submatrix eL eL
    have hσs (X : (⊤ : SetPart L).parts) : (σs X).IsDensityMatrix := by
      rcases huniq X with rfl
      exact (isDensityMatrix_submatrix_equiv eL).mpr hρ
    refine ⟨σs, hσs, ?_⟩
    ext p q
    rw [partitionTensor_apply]
    rw [Finset.prod_eq_single Xtop]
    · dsimp only [σs]
      simp [eL]
    · intro X _ hne; exact absurd (huniq X) hne
    · intro hmem; exact absurd (Finset.mem_univ Xtop) hmem
  · have hEmpty : IsEmpty L := not_nonempty_iff.mp hL
    have hparts_emp : (⊤ : SetPart L).parts = ∅ := by
      ext X
      simp only [Finset.notMem_empty, iff_false]
      intro hX
      obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.mpr ((⊤ : SetPart L).ne_bot hX)
      exact hEmpty.false x
    refine ⟨fun X => (Finset.notMem_empty X.1 (hparts_emp ▸ X.2)).elim,
      fun X => (Finset.notMem_empty X.1 (hparts_emp ▸ X.2)).elim, ?_⟩
    have htr : ρ.trace = 1 := hρ.trace
    let dflt : ∀ i : L, α i := fun i => hEmpty.elim i
    have huniq_fn : ∀ f : ∀ i : L, α i, f = dflt := fun f => funext fun i => hEmpty.elim i
    have htr1 : ρ dflt dflt = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply] at htr
      rw [Finset.sum_eq_single dflt (fun x _ hx => absurd (huniq_fn x) hx)
        (fun h => absurd (Finset.mem_univ dflt) h)] at htr
      exact htr
    ext p q
    rw [huniq_fn p, huniq_fn q, htr1, partitionTensor_apply]
    exact (Finset.prod_eq_one fun X _ =>
      (Finset.notMem_empty X.1 (hparts_emp ▸ X.2)).elim).symm

/-- `\mathcal{D}_{\top\text{-sep}} = \mathcal{D}`. -/
theorem xiSepStateSet_top {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] :
    XiSepStateSet α ⊤ = FullStateSpace α := by
  rw [XiSepStateSet, xiUncorrStateSet_top]
  exact Matrix.convex_setOf_isDensityMatrix.convexHull_eq

/-- Continuity of `partitionTensor α ξ`. -/
theorem continuous_partitionTensor {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) (ξ : SetPart L) :
    Continuous (partitionTensor α ξ) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  have heq :
      (fun σs : ∀ Y : ξ.parts, H_X α Y.1 => partitionTensor α ξ σs p q) =
        fun σs => ∏ X : ξ.parts, σs X (fun i : X.1 => p i.1) (fun i : X.1 => q i.1) := by
    funext σs
    exact partitionTensor_apply α ξ σs p q
  rw [heq]
  have hterm (X : ξ.parts) :
      Continuous fun σs : ∀ Y : ξ.parts, H_X α Y.1 =>
        σs X (fun i : X.1 => p i.1) (fun i : X.1 => q i.1) :=
    (continuous_id.matrix_elem (fun i : X.1 => p i.1) (fun i : X.1 => q i.1)).comp
      (continuous_apply X)
  fun_prop

/-- `\mathcal{D}_{\xi\text{-unc}}` is compact. -/
theorem isCompact_xiUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    IsCompact (XiUncorrStateSet α ξ) := by
  have hprod : IsCompact (Set.pi Set.univ fun X : ξ.parts => StateSpace α X.1) :=
    isCompact_univ_pi fun X => isCompact_stateSpace α X.1
  have himg :
      XiUncorrStateSet α ξ =
        (partitionTensor α ξ) '' (Set.pi Set.univ fun X : ξ.parts => StateSpace α X.1) := by
    ext ρ
    simp [XiUncorrStateSet, eq_comm]
  rw [himg]
  exact hprod.image (continuous_partitionTensor α ξ)

/-- `\mathcal{D}_{\xi\text{-sep}}` is compact (convex hull of a compact set in finite dimensions).
-/
theorem isCompact_xiSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : SetPart L) :
    IsCompact (XiSepStateSet α ξ) :=
  (isCompact_xiUncorrStateSet α ξ).convexHull

/-- The maximally mixed state `(card (∀ i, α i))⁻¹ • 1` belongs to `\mathcal{D}_{\xi\text{-unc}}`
for every partition `ξ` and is positive definite (hence has finite relative entropy from every
state). -/
theorem maximallyMixed_mem_xiUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) :
    ((Fintype.card (∀ i : L, α i) : ℝ)⁻¹ • (1 : H_L α)) ∈ XiUncorrStateSet α ξ ∧
      ((Fintype.card (∀ i : L, α i) : ℝ)⁻¹ • (1 : H_L α)).PosDef := by
  let σs : ∀ X : ξ.parts, H_X α X.1 := fun X =>
    (Fintype.card (∀ i : X.1, α i.1) : ℝ)⁻¹ • (1 : H_X α X.1)
  have hσs (X : ξ.parts) : (σs X).IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hcard_eq :
      Fintype.card (∀ i : L, α i) = ∏ X : ξ.parts, Fintype.card (∀ i : X.1, α i.1) := by
    rw [← Fintype.card_pi]
    exact Fintype.card_congr (partitionPiEquiv α ξ)
  have hpt : partitionTensor α ξ σs = (Fintype.card (∀ i : L, α i) : ℝ)⁻¹ • (1 : H_L α) := by
    ext p q
    simp only [partitionTensor_apply, σs, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, mul_one, ← Complex.ofReal_prod]
      congr 1
      rw [hcard_eq, Nat.cast_prod, Finset.prod_inv_distrib]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hpq, mul_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
      let X₀ : ξ.parts := ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
      have hne_X₀ : (fun j : X₀.1 => p j.1) ≠ (fun j : X₀.1 => q j.1) := fun h =>
        hi (congrFun h ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ X₀) (by simp [hne_X₀])
  have hpos : 0 < (Fintype.card (∀ i : L, α i) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨⟨σs, hσs, hpt.symm⟩, Matrix.PosDef.one.smul hpos⟩

/-- Every density matrix `ρ` has finite relative entropy with respect to at least one state in
`XiUncorrStateSet α ξ`. -/
theorem exists_finite_relEnt_xiUncorr {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) (ρ : H_L α) :
    ∃ σ₀ ∈ XiUncorrStateSet α ξ, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal) := by
  obtain ⟨hmem, hpd⟩ := maximallyMixed_mem_xiUncorrStateSet α ξ
  exact ⟨_, hmem, _, Matrix.relativeEntropy_of_posDef hpd⟩

/-- Every density matrix `ρ` has finite relative entropy with respect to at least one state in
`XiSepStateSet α ξ`. -/
theorem exists_finite_relEnt_xiSep {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) (ρ : H_L α) :
    ∃ σ₀ ∈ XiSepStateSet α ξ, ∃ d₀ : ℝ, Matrix.relativeEntropy ρ σ₀ = (d₀ : EReal) := by
  obtain ⟨σ₀, hσ₀, d₀, hd₀⟩ := exists_finite_relEnt_xiUncorr α ξ ρ
  exact ⟨σ₀, xiUncorrStateSet_subset_xiSepStateSet α ξ hσ₀, d₀, hd₀⟩

/-! ### Order Isomorphisms of Level I State Classes (Eq. (4)) -/

/-- Refinement monotonicity of uncorrelated state classes: if `υ ≤ ξ` (`υ` refines `ξ`), then
`\mathcal{D}_{\upsilon\text{-unc}} ⊆ \mathcal{D}_{\xi\text{-unc}}` (Eq. (4)). -/
theorem xiUncorrStateSet_mono {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {υ ξ : SetPart L} (hle : υ ≤ ξ) :
    XiUncorrStateSet α υ ⊆ XiUncorrStateSet α ξ := by
  rintro ρ ⟨σs, hσs, rfl⟩
  classical
  let τs (X : ξ.parts) : H_X α X.1 :=
    let partsX := {Y : υ.parts // Y.1 ⊆ X.1}
    let eX : (∀ i : X.1, α i.1) ≃ (∀ Y : partsX, ∀ i : Y.1.1, α i.1) :=
      { toFun := fun f Y i => f ⟨i.1, Y.2 i.2⟩
        invFun := fun g ⟨i, hiX⟩ =>
          have hiY : υ.part i ⊆ X.1 := by
            obtain ⟨Z, hZξ, hsubZ⟩ := hle (υ.part_mem.2 (Finset.mem_univ i))
            have hiZ : i ∈ Z := hsubZ (υ.mem_part_self.2 (Finset.mem_univ i))
            rwa [ξ.eq_of_mem_parts X.2 hZξ hiX hiZ]
          g ⟨⟨υ.part i, υ.part_mem.2 (Finset.mem_univ i)⟩, hiY⟩
            ⟨i, υ.mem_part_self.2 (Finset.mem_univ i)⟩
        left_inv := fun f => funext fun ⟨i, hiX⟩ => rfl
        right_inv := fun g => funext fun ⟨⟨Y, hYυ⟩, hYX⟩ => funext fun ⟨i, hiY⟩ => by
          have hp : υ.part i = Y := υ.part_eq_of_mem hYυ hiY
          have hsub_eq :
              ∀ (h1 : υ.part i ⊆ X.1),
                (⟨⟨υ.part i, υ.part_mem.2 (Finset.mem_univ i)⟩, h1⟩ : partsX) =
                  ⟨⟨Y, hYυ⟩, hYX⟩ := fun _ => Subtype.ext (Subtype.ext hp)
          have hmem_self : i ∈ υ.part i := υ.mem_part_self.2 (Finset.mem_univ i)
          have hcast :
              ∀ (P : partsX) (hP : P = ⟨⟨Y, hYυ⟩, hYX⟩) (hiP : i ∈ P.1.1),
                g P ⟨i, hiP⟩ = g ⟨⟨Y, hYυ⟩, hYX⟩ ⟨i, hiY⟩ := by
            rintro P rfl _
            rfl
          exact hcast _ (hsub_eq _) hmem_self }
    (Matrix.piKronecker fun Y : partsX => σs Y.1).submatrix eX eX
  have hτs (X : ξ.parts) : (τs X).IsDensityMatrix := by
    dsimp only [τs]
    refine (isDensityMatrix_submatrix_equiv _).mpr ?_
    refine isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.piKronecker fun Y => (hσs Y.1).posSemidef, ?_⟩
    rw [Matrix.trace_piKronecker]
    exact Finset.prod_eq_one fun Y _ => (hσs Y.1).trace
  refine ⟨τs, hτs, ?_⟩
  ext p q
  rw [partitionTensor_apply, partitionTensor_apply]
  have hrhs :
      (∏ X : ξ.parts, τs X (fun i : X.1 => p i.1) (fun i : X.1 => q i.1)) =
        ∏ X : ξ.parts, ∏ Y : {Y : υ.parts // Y.1 ⊆ X.1},
          σs Y.1 (fun i : Y.1.1 => p i.1) (fun i : Y.1.1 => q i.1) := by
    refine Finset.prod_congr rfl fun X _ => ?_
    dsimp only [τs]
    rw [submatrix_apply, Matrix.piKronecker_apply]
    rfl
  rw [hrhs]
  let sigEquiv : υ.parts ≃ Σ X : ξ.parts, {Y : υ.parts // Y.1 ⊆ X.1} :=
    { toFun := fun Y =>
        let X_set := Classical.choose (hle Y.2)
        have hX := Classical.choose_spec (hle Y.2)
        ⟨⟨X_set, hX.1⟩, ⟨Y, hX.2⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨X, hX⟩, ⟨Y, hYX⟩⟩ => by
        obtain ⟨x, hxY⟩ := Finset.nonempty_iff_ne_empty.mpr (υ.ne_bot Y.2)
        have hspec := Classical.choose_spec (hle Y.2)
        have hX_eq : Classical.choose (hle Y.2) = X :=
          ξ.eq_of_mem_parts hspec.1 hX (hspec.2 hxY) (hYX hxY)
        have hfst : (⟨Classical.choose (hle Y.2), hspec.1⟩ : ξ.parts) = ⟨X, hX⟩ :=
          Subtype.ext hX_eq
        have hsnd :
            ∀ (Z : ξ.parts) (hZ : Z = ⟨X, hX⟩) (hYZ : Y.1 ⊆ Z.1),
              (⟨Z, ⟨Y, hYZ⟩⟩ : Σ W : ξ.parts, {U : υ.parts // U.1 ⊆ W.1}) =
                ⟨⟨X, hX⟩, ⟨Y, hYX⟩⟩ := by
          rintro Z rfl _
          rfl
        exact hsnd _ hfst _ }
  have hprod_sig :=
    Fintype.prod_sigma (fun s : Σ X : ξ.parts, {Y : υ.parts // Y.1 ⊆ X.1} =>
      (σs s.2.1) (fun i : s.2.1.1 => p i.1) (fun i : s.2.1.1 => q i.1))
  rw [← hprod_sig]
  exact Finset.prod_equiv sigEquiv (fun _ => by simp) fun Y _ => rfl

/-- Refinement monotonicity of separable state classes: if `υ ≤ ξ`, then
`\mathcal{D}_{\upsilon\text{-sep}} ⊆ \mathcal{D}_{\xi\text{-sep}}` (Eq. (4)). -/
theorem xiSepStateSet_mono {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] {υ ξ : SetPart L} (hle : υ ≤ ξ) :
    XiSepStateSet α υ ⊆ XiSepStateSet α ξ :=
  convexHull_mono (xiUncorrStateSet_mono α hle)

/-- Pure two-party GHZ/Bell state on `i ≠ j` tensored with pure local states on all other
subsystems: belongs to `XiUncorrStateSet α υ` whenever `i` and `j` lie in the same block of `υ`,
and has strictly positive entanglement across every partition `ξ` separating `i` and `j`! -/
def twoSiteBellProductState {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ k, DecidableEq (α k)]
    {i j : L} (_hij : i ≠ j)
    (a₀ a₁ : α i) (b₀ b₁ : α j) (defVal : ∀ k : L, α k) : H_L α :=
  let ψ : (∀ k : L, α k) → ℂ := fun σ =>
    if (∀ k, k ≠ i → k ≠ j → σ k = defVal k) then
      if σ i = a₀ ∧ σ j = b₀ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if σ i = a₁ ∧ σ j = b₁ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0
    else 0
  Matrix.of fun σ τ => ψ σ * star (ψ τ)

/-- `twoSiteBellProductState` is a pure state (`IsPureState`) whenever `a₀ ≠ a₁` and `b₀ ≠ b₁`. -/
theorem isPureState_twoSiteBellProductState {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {i j : L} (hij : i ≠ j)
    {a₀ a₁ : α i} (ha : a₀ ≠ a₁) {b₀ b₁ : α j} (hb : b₀ ≠ b₁)
    (defVal : ∀ k : L, α k) :
    IsPureState (twoSiteBellProductState α hij a₀ a₁ b₀ b₁ defVal) := by
  rw [isPureState_iff_exists_vec]
  let σ₀ : ∀ k : L, α k := Function.update (Function.update defVal i a₀) j b₀
  let σ₁ : ∀ k : L, α k := Function.update (Function.update defVal i a₁) j b₁
  have hσ₀_i : σ₀ i = a₀ := by simp [σ₀, Function.update_of_ne hij]
  have hσ₀_j : σ₀ j = b₀ := by simp [σ₀]
  have hσ₁_i : σ₁ i = a₁ := by simp [σ₁, Function.update_of_ne hij]
  have hσ₁_j : σ₁ j = b₁ := by simp [σ₁]
  have hσ₀_ne_σ₁ : σ₀ ≠ σ₁ := fun h => ha (by simpa [hσ₀_i, hσ₁_i] using congrFun h i)
  let ψ : (∀ k : L, α k) → ℂ := fun σ =>
    if (∀ k, k ≠ i → k ≠ j → σ k = defVal k) then
      if σ i = a₀ ∧ σ j = b₀ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if σ i = a₁ ∧ σ j = b₁ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0
    else 0
  refine ⟨ψ, ?_, rfl⟩
  have hψ_val (σ : ∀ k : L, α k) :
      ‖ψ σ‖ ^ 2 = if σ = σ₀ ∨ σ = σ₁ then (2⁻¹ : ℝ) else 0 := by
    have hnorm_inv : ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2⁻¹ : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num)]
    by_cases h0 : σ = σ₀
    · subst h0
      have hrest : ∀ k, k ≠ i → k ≠ j → σ₀ k = defVal k := fun k hki hkj => by
        simp [σ₀, Function.update_of_ne hkj, Function.update_of_ne hki]
      have hψ0 : ψ σ₀ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
        dsimp only [ψ]
        rw [ite_eq_left_iff.mpr fun h => absurd hrest h,
          ite_eq_left_iff.mpr fun h => absurd ⟨hσ₀_i, hσ₀_j⟩ h]
      simp [hψ0]
    · by_cases h1 : σ = σ₁
      · subst h1
        have hrest : ∀ k, k ≠ i → k ≠ j → σ₁ k = defVal k := fun k hki hkj => by
          simp [σ₁, Function.update_of_ne hkj, Function.update_of_ne hki]
        have hnot0 : ¬ (σ₁ i = a₀ ∧ σ₁ j = b₀) := fun h => ha (hσ₁_i.symm.trans h.1).symm
        have hψ1 : ψ σ₁ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
          dsimp only [ψ]
          rw [ite_eq_left_iff.mpr fun h => absurd hrest h,
            ite_eq_right_iff.mpr fun h => absurd h hnot0,
            ite_eq_left_iff.mpr fun h => absurd ⟨hσ₁_i, hσ₁_j⟩ h]
        simp [hψ1, hσ₀_ne_σ₁.symm]
      · simp only [h0, h1, or_self, ↓reduceIte]
        have hψ0 : ψ σ = 0 := by
          dsimp only [ψ]
          split_ifs with hrest hc0 hc1
          · exfalso; apply h0; funext k
            by_cases hkj : k = j
            · subst hkj; simpa [σ₀] using hc0.2
            · by_cases hki : k = i
              · subst hki; simpa [σ₀, Function.update_of_ne hij] using hc0.1
              · simp [σ₀, Function.update_of_ne hkj, Function.update_of_ne hki, hrest k hki hkj]
          · exfalso; apply h1; funext k
            by_cases hkj : k = j
            · subst hkj; simpa [σ₁] using hc1.2
            · by_cases hki : k = i
              · subst hki; simpa [σ₁, Function.update_of_ne hij] using hc1.1
              · simp [σ₁, Function.update_of_ne hkj, Function.update_of_ne hki, hrest k hki hkj]
          · rfl
          · rfl
        simp [hψ0]
  simp_rw [hψ_val]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.univ.filter fun x => x = σ₀ ∨ x = σ₁) = {σ₀, σ₁} := by
    ext x; simp
  rw [hfilt, Finset.sum_pair hσ₀_ne_σ₁]
  norm_num

/-- If `i` and `j` belong to the same block `Y₀` of `υ`, then `twoSiteBellProductState` belongs
to `XiUncorrStateSet α υ`. -/
theorem twoSiteBellProductState_mem_xiUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {i j : L} (hij : i ≠ j)
    {a₀ a₁ : α i} (ha : a₀ ≠ a₁) {b₀ b₁ : α j} (hb : b₀ ≠ b₁)
    (defVal : ∀ k : L, α k)
    {υ : SetPart L} {Y₀ : Finset L} (hY₀ : Y₀ ∈ υ.parts) (hiY : i ∈ Y₀) (hjY : j ∈ Y₀) :
    twoSiteBellProductState α hij a₀ a₁ b₀ b₁ defVal ∈ XiUncorrStateSet α υ := by
  let Ysub : υ.parts := ⟨Y₀, hY₀⟩
  let ψY : (∀ k : Y₀, α k.1) → ℂ := fun u =>
    if (∀ k : Y₀, k.1 ≠ i → k.1 ≠ j → u k = defVal k.1) then
      if u ⟨i, hiY⟩ = a₀ ∧ u ⟨j, hjY⟩ = b₀ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if u ⟨i, hiY⟩ = a₁ ∧ u ⟨j, hjY⟩ = b₁ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0
    else 0
  let ψother (Y : υ.parts) : (∀ k : Y.1, α k.1) → ℂ := fun u =>
    if ∀ k : Y.1, u k = defVal k.1 then 1 else 0
  let σs : ∀ Y : υ.parts, H_X α Y.1 := fun Y =>
    if h : Y = Ysub then
      h ▸ Matrix.of fun u v => ψY u * star (ψY v)
    else
      Matrix.of fun u v => ψother Y u * star (ψother Y v)
  have hσs_dm (Y : υ.parts) : (σs Y).IsDensityMatrix := by
    dsimp only [σs]
    split_ifs with h
    · subst h
      refine (IsPureState.isDensityMatrix ?_)
      rw [isPureState_iff_exists_vec]
      let u₀ : ∀ k : Y₀, α k.1 := fun k =>
        if hkj : k.1 = j then hkj ▸ b₀
        else if hki : k.1 = i then hki ▸ a₀
        else defVal k.1
      let u₁ : ∀ k : Y₀, α k.1 := fun k =>
        if hkj : k.1 = j then hkj ▸ b₁
        else if hki : k.1 = i then hki ▸ a₁
        else defVal k.1
      have hu₀_i : u₀ ⟨i, hiY⟩ = a₀ := by simp [u₀, hij]
      have hu₀_j : u₀ ⟨j, hjY⟩ = b₀ := by simp [u₀]
      have hu₁_i : u₁ ⟨i, hiY⟩ = a₁ := by simp [u₁, hij]
      have hu₁_j : u₁ ⟨j, hjY⟩ = b₁ := by simp [u₁]
      have hu_ne : u₀ ≠ u₁ := fun heq =>
        ha (by simpa [hu₀_i, hu₁_i] using congrFun heq ⟨i, hiY⟩)
      refine ⟨ψY, ?_, rfl⟩
      have hval (u : ∀ k : Y₀, α k.1) :
          ‖ψY u‖ ^ 2 = if u = u₀ ∨ u = u₁ then (2⁻¹ : ℝ) else 0 := by
        by_cases h0 : u = u₀
        · subst h0
          have hr : ∀ k : Y₀, k.1 ≠ i → k.1 ≠ j → u₀ k = defVal k.1 := fun k hki hkj => by
            simp [u₀, hkj, hki]
          have hψ0 : ψY u₀ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
            dsimp only [ψY]
            rw [ite_eq_left_iff.mpr fun h => absurd hr h,
              ite_eq_left_iff.mpr fun h => absurd ⟨hu₀_i, hu₀_j⟩ h]
          simp [hψ0]
        · by_cases h1 : u = u₁
          · subst h1
            have hr : ∀ k : Y₀, k.1 ≠ i → k.1 ≠ j → u₁ k = defVal k.1 := fun k hki hkj => by
              simp [u₁, hkj, hki]
            have hn0 : ¬ (u₁ ⟨i, hiY⟩ = a₀ ∧ u₁ ⟨j, hjY⟩ = b₀) := fun h =>
              ha (hu₁_i.symm.trans h.1).symm
            have hψ1 : ψY u₁ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
              dsimp only [ψY]
              rw [ite_eq_left_iff.mpr fun h => absurd hr h,
                ite_eq_right_iff.mpr fun h => absurd h hn0,
                ite_eq_left_iff.mpr fun h => absurd ⟨hu₁_i, hu₁_j⟩ h]
            simp [hψ1, hu_ne.symm]
          · simp only [h0, h1, or_self, ↓reduceIte]
            have hz : ψY u = 0 := by
              dsimp only [ψY]
              split_ifs with hr hc0 hc1
              · exfalso; apply h0; funext ⟨k, hk⟩
                by_cases hkj : k = j
                · subst hkj; simpa [u₀] using hc0.2
                · by_cases hki : k = i
                  · subst hki; simpa [u₀, hij] using hc0.1
                  · simp [u₀, hkj, hki, hr ⟨k, hk⟩ hki hkj]
              · exfalso; apply h1; funext ⟨k, hk⟩
                by_cases hkj : k = j
                · subst hkj; simpa [u₁] using hc1.2
                · by_cases hki : k = i
                  · subst hki; simpa [u₁, hij] using hc1.1
                  · simp [u₁, hkj, hki, hr ⟨k, hk⟩ hki hkj]
              · rfl
              · rfl
            simp [hz]
      simp_rw [hval]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.univ.filter fun u => u = u₀ ∨ u = u₁) = {u₀, u₁} := by
        ext u; simp
      rw [hfilt, Finset.sum_pair hu_ne]
      norm_num
    · refine (IsPureState.isDensityMatrix ?_)
      rw [isPureState_iff_exists_vec]
      let u_def : ∀ k : Y.1, α k.1 := fun k => defVal k.1
      refine ⟨ψother Y, ?_, rfl⟩
      rw [Finset.sum_eq_single u_def]
      · simp [ψother, u_def]
      · intro u _ hne
        have hn : ¬ ∀ k : Y.1, u k = defVal k.1 := fun hall => hne (funext hall)
        have hz : ψother Y u = 0 := by
          dsimp only [ψother]
          exact ite_eq_right_iff.mpr fun h => absurd h hn
        simp [hz]
      · simp
  refine ⟨σs, hσs_dm, ?_⟩
  ext p q
  rw [partitionTensor_apply]
  let ψ_glob : (∀ k : L, α k) → ℂ := fun σ =>
    if (∀ k, k ≠ i → k ≠ j → σ k = defVal k) then
      if σ i = a₀ ∧ σ j = b₀ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if σ i = a₁ ∧ σ j = b₁ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0
    else 0
  have hfactor (σ : ∀ k : L, α k) :
      ψ_glob σ =
        ψY (fun k : Y₀ => σ k.1) *
          ∏ Y ∈ Finset.univ.erase Ysub, ψother Y (fun k : Y.1 => σ k.1) := by
    by_cases hrest : ∀ k, k ≠ i → k ≠ j → σ k = defVal k
    · have hrestY : ∀ k : Y₀, k.1 ≠ i → k.1 ≠ j → σ k.1 = defVal k.1 :=
        fun k hki hkj => hrest k.1 hki hkj
      have hprod1 : (∏ Y ∈ Finset.univ.erase Ysub, ψother Y (fun k : Y.1 => σ k.1)) = 1 := by
        refine Finset.prod_eq_one fun Y hY => ?_
        have hne : Y ≠ Ysub := (Finset.mem_erase.mp hY).1
        have hallY : ∀ k : Y.1, σ k.1 = defVal k.1 := fun k => by
          have hki : k.1 ≠ i := fun heq =>
            hne (Subtype.ext (υ.eq_of_mem_parts Y.2 hY₀ (heq ▸ k.2) hiY))
          have hkj : k.1 ≠ j := fun heq =>
            hne (Subtype.ext (υ.eq_of_mem_parts Y.2 hY₀ (heq ▸ k.2) hjY))
          exact hrest k.1 hki hkj
        dsimp only [ψother]
        exact ite_eq_left_iff.mpr fun h => absurd hallY h
      rw [hprod1, mul_one]
      dsimp only [ψ_glob, ψY]
      rw [ite_eq_left_iff.mpr fun h => absurd hrest h,
        ite_eq_left_iff.mpr fun h => absurd hrestY h]
    · push Not at hrest
      obtain ⟨k₀, hk₀i, hk₀j, hk₀_ne⟩ := hrest
      have hlhs : ψ_glob σ = 0 := by
        dsimp only [ψ_glob]
        exact ite_eq_right_iff.mpr fun hall => absurd (hall k₀ hk₀i hk₀j) hk₀_ne
      rw [hlhs]
      by_cases hk₀Y : k₀ ∈ Y₀
      · have hnY : ¬ ∀ k : Y₀, k.1 ≠ i → k.1 ≠ j → σ k.1 = defVal k.1 := fun hall =>
          hk₀_ne (hall ⟨k₀, hk₀Y⟩ hk₀i hk₀j)
        have hψY0 : ψY (fun k : Y₀ => σ k.1) = 0 := by
          dsimp only [ψY]
          exact ite_eq_right_iff.mpr fun h => absurd h hnY
        rw [hψY0, zero_mul]
      · let Yk : υ.parts := ⟨υ.part k₀, υ.part_mem.2 (Finset.mem_univ k₀)⟩
        have hYk_ne : Yk ≠ Ysub := fun heq => by
          have hk_in : k₀ ∈ Yk.1 := υ.mem_part_self.2 (Finset.mem_univ k₀)
          rw [heq] at hk_in
          exact hk₀Y hk_in
        have hψk0 : ψother Yk (fun k : Yk.1 => σ k.1) = 0 := by
          have hnot : ¬ ∀ k : Yk.1, σ k.1 = defVal k.1 := fun hall =>
            hk₀_ne (hall ⟨k₀, υ.mem_part_self.2 (Finset.mem_univ k₀)⟩)
          dsimp only [ψother]
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hYk_ne, Finset.mem_univ Yk⟩) hψk0,
          mul_zero]
  change ψ_glob p * star (ψ_glob q) = _
  rw [hfactor p, hfactor q, star_mul]
  have hstar_prod :
      star (∏ Y ∈ Finset.univ.erase Ysub, ψother Y fun k => q k.1) =
        ∏ Y ∈ Finset.univ.erase Ysub, star (ψother Y fun k => q k.1) := by
    simp only [Complex.star_def, map_prod]
  rw [hstar_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ Ysub)]
  have hYsub_apply :
      σs Ysub (fun k : Ysub.1 => p k.1) (fun k : Ysub.1 => q k.1) =
        ψY (fun k : Y₀ => p k.1) * star (ψY (fun k : Y₀ => q k.1)) := by
    dsimp only [σs]
    rw [dite_eq_left_iff.mpr fun h => absurd rfl h]
    rfl
  rw [hYsub_apply]
  have hrest_apply :
      (∏ x ∈ Finset.univ.erase Ysub, σs x (fun k : x.1 => p k.1) (fun k : x.1 => q k.1)) =
        (∏ x ∈ Finset.univ.erase Ysub, ψother x (fun k : x.1 => p k.1)) *
          ∏ x ∈ Finset.univ.erase Ysub, star (ψother x (fun k : x.1 => q k.1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x ≠ Ysub := (Finset.mem_erase.mp hx).1
    simp [σs, hne]
  rw [hrest_apply]
  ring

/-- If `i` belongs to block `X₀ ∈ ξ.parts` and `j ∉ X₀`, then `twoSiteBellProductState` cannot
belong to `XiSepStateSet α ξ` (since its `X₀`-marginal is mixed while the global state is pure,
whereas every pure state in `convexHull ℝ (XiUncorrStateSet α ξ)` is an extreme point of
`FullStateSpace α` and hence must lie in `XiUncorrStateSet α ξ` with pure marginals). -/
theorem twoSiteBellProductState_notMem_xiSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {i j : L} (hij : i ≠ j)
    {a₀ a₁ : α i} (ha : a₀ ≠ a₁) {b₀ b₁ : α j} (hb : b₀ ≠ b₁)
    (defVal : ∀ k : L, α k)
    {ξ : SetPart L} {X₀ : Finset L} (hX₀ : X₀ ∈ ξ.parts) (hiX : i ∈ X₀) (hjX : j ∉ X₀) :
    twoSiteBellProductState α hij a₀ a₁ b₀ b₁ defVal ∉ XiSepStateSet α ξ := by
  intro hmem
  set π := twoSiteBellProductState α hij a₀ a₁ b₀ b₁ defVal
  have hπ_pure : IsPureState π := isPureState_twoSiteBellProductState α hij ha hb defVal
  -- First show `π` is an extreme point of `FullStateSpace α`: if `π = ∑ t ∈ s, w t • ρ_t` with
  -- `w t > 0`, `∑ w t = 1`, `ρ_t ∈ XiUncorrStateSet α ξ`, then `ρ_t = π` for some `t`!
  rw [XiSepStateSet, convexHull_eq] at hmem
  obtain ⟨ι, t, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hmem
  obtain ⟨k₀, hk₀_mem, hwk₀_pos⟩ : ∃ k₀ ∈ t, 0 < w k₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k ∈ t, w k = 0 :=
      Finset.sum_eq_zero fun k hk => le_antisymm (hall k hk) (hw_nn k hk)
    linarith
  have hzk₀_eq : z k₀ = π := by
    obtain ⟨ψ, hψ_norm, hπ_eq⟩ := (isPureState_iff_exists_vec π).mp hπ_pure
    have hzk_dm (k : ι) (hk : k ∈ t) : (z k).IsDensityMatrix :=
      xiUncorrStateSet_subset_fullStateSpace α ξ (hz_mem k hk)
    have h1π_idem : (1 - π) * (1 - π) = 1 - π := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hπ_pure.mul_self]
      abel
    have h1π_herm : (1 - π).IsHermitian :=
      Matrix.isHermitian_one.sub hπ_pure.isDensityMatrix.isHermitian
    have h1π_psd : (1 - π).PosSemidef := by
      rw [show 1 - π = (1 - π)ᴴ * (1 - π) by rw [h1π_herm.eq, h1π_idem]]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 - π)
    have htr_zero : ((1 - π) * π).trace = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hπ_pure.mul_self, sub_self, Matrix.trace_zero]
    have hsum_tr :
        ∑ k ∈ t, w k * RCLike.re ((1 - π) * z k).trace = 0 := by
      have h1 : π = ∑ k ∈ t, w k • z k := by
        simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
      have h2 := congrArg (fun M => RCLike.re ((1 - π) * M).trace) h1
      rw [htr_zero, map_zero, Matrix.mul_sum, Matrix.trace_sum, map_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, RCLike.re_to_complex,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
    have hterm_nn (k : ι) (hk : k ∈ t) :
        0 ≤ w k * RCLike.re ((1 - π) * z k).trace := by
      refine mul_nonneg (hw_nn k hk) ?_
      let S := CFC.sqrt (1 - π)
      let T := CFC.sqrt (z k)
      have hS : S * S = 1 - π := CFC.sqrt_mul_sqrt_self (1 - π) h1π_psd.nonneg
      have hT : T * T = z k := CFC.sqrt_mul_sqrt_self (z k) (hzk_dm k hk).posSemidef.nonneg
      have hSh : S.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - π))).isHermitian
      have hTh : T.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (z k))).isHermitian
      have htr_eq : ((1 - π) * z k).trace = ((S * T)ᴴ * (S * T)).trace := by
        rw [conjTranspose_mul, hTh.eq, hSh.eq, Matrix.mul_assoc T S (S * T),
          ← Matrix.mul_assoc S S T, hS, Matrix.trace_mul_comm T, Matrix.mul_assoc, hT]
      rw [htr_eq]
      exact (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (S * T)).trace_nonneg).1
    have hk₀_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_tr k₀ hk₀_mem
    have htr_k₀_re : RCLike.re ((1 - π) * z k₀).trace = 0 :=
      (mul_eq_zero.mp hk₀_zero).resolve_left hwk₀_pos.ne'
    have htr_k₀ : ((1 - π) * z k₀).trace = 0 := by
      have him0 : ((1 - π) * z k₀).trace.im = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, (hzk_dm k₀ hk₀_mem).trace]
        have hconj : star (π * z k₀).trace = (π * z k₀).trace := by
          rw [← Matrix.trace_conjTranspose, conjTranspose_mul,
            (hzk_dm k₀ hk₀_mem).isHermitian.eq, hπ_pure.isDensityMatrix.isHermitian.eq,
            Matrix.trace_mul_comm]
        have him_πz : (π * z k₀).trace.im = 0 := by
          have := congrArg Complex.im hconj
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        simp [him_πz]
      exact Complex.ext htr_k₀_re him0
    -- From `(1 - π).PosSemidef`, `(z k₀).PosSemidef`, and `((1 - π) * z k₀).trace = 0`,
    -- `(1 - π) * z k₀ = 0`, so `z k₀ = π * z k₀ * π = c • π`, and `trace = 1` gives `c = 1`.
    have hmul0 : (1 - π) * z k₀ = 0 := by
      let S := CFC.sqrt (1 - π)
      let T := CFC.sqrt (z k₀)
      have hS : S * S = 1 - π := CFC.sqrt_mul_sqrt_self (1 - π) h1π_psd.nonneg
      have hT : T * T = z k₀ := CFC.sqrt_mul_sqrt_self (z k₀) (hzk_dm k₀ hk₀_mem).posSemidef.nonneg
      have hSh : S.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - π))).isHermitian
      have hTh : T.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (z k₀))).isHermitian
      have hM0 : S * T = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp <| by
        rw [conjTranspose_mul, hTh.eq, hSh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc S T T,
          trace_mul_cycle, hS, hT, htr_k₀]
      rw [← hS, ← hT, Matrix.mul_assoc, ← Matrix.mul_assoc S T T, hM0,
        Matrix.zero_mul, Matrix.mul_zero]
    have hπz : π * z k₀ = z k₀ := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hmul0
      exact hmul0.symm
    have hzπ : z k₀ * π = z k₀ := by
      have := congrArg conjTranspose hπz
      rwa [conjTranspose_mul, (hzk_dm k₀ hk₀_mem).isHermitian.eq,
        hπ_pure.isDensityMatrix.isHermitian.eq] at this
    have hsandwich : π * z k₀ * π = z k₀ := by rw [hπz, hzπ]
    let c : ℂ := ∑ r, ∑ s, star (ψ r) * z k₀ r s * ψ s
    have hπzπ_c : π * z k₀ * π = c • π := by
      rw [hπ_eq]
      ext a b
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, c,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hsandwich] at hπzπ_c
    have htr_c := congrArg Matrix.trace hπzπ_c
    rw [(hzk_dm k₀ hk₀_mem).trace, Matrix.trace_smul, hπ_pure.isDensityMatrix.trace,
      smul_eq_mul, mul_one] at htr_c
    rw [hπzπ_c, ← htr_c, one_smul]
  have hπ_uncorr : π ∈ XiUncorrStateSet α ξ := hzk₀_eq ▸ hz_mem k₀ hk₀_mem
  obtain ⟨σs, hσs_dm, hπ_pt⟩ := hπ_uncorr
  -- Since `π` is pure, `S(π) = 0 = ∑ X, S(σs X)`, so `σs ⟨X₀, hX₀⟩ = subsystemMarginal α X₀ π`
  -- must be pure (`M * M = M`).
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
  have hM_pure : M * M = M := by
    dsimp only [M]
    rw [hmarg_eq]
    exact hσX₀_pure.mul_self
  let u₀ : ∀ k : X₀, α k.1 := fun k =>
    if hki : k.1 = i then hki ▸ a₀ else defVal k.1
  let u₁ : ∀ k : X₀, α k.1 := fun k =>
    if hki : k.1 = i then hki ▸ a₁ else defVal k.1
  have hu₀_i : u₀ ⟨i, hiX⟩ = a₀ := by simp [u₀]
  have hu₁_i : u₁ ⟨i, hiX⟩ = a₁ := by simp [u₁]
  have hu_ne : u₀ ≠ u₁ := fun heq => ha (by simpa [hu₀_i, hu₁_i] using congrFun heq ⟨i, hiX⟩)
  have hsplit_mem (u : ∀ k : X₀, α k.1) (τ : ∀ k : {k : L // k ∉ X₀}, α k.1)
      {k : L} (hk : k ∈ X₀) :
      (subsystemSplit α X₀).symm (u, τ) k = u ⟨k, hk⟩ := by
    have h := congrFun (congrArg Prod.fst ((subsystemSplit α X₀).apply_symm_apply (u, τ))) ⟨k, hk⟩
    exact h
  have hsplit_notMem (u : ∀ k : X₀, α k.1) (τ : ∀ k : {k : L // k ∉ X₀}, α k.1)
      {k : L} (hk : k ∉ X₀) :
      (subsystemSplit α X₀).symm (u, τ) k = τ ⟨k, hk⟩ := by
    have h := congrFun (congrArg Prod.snd ((subsystemSplit α X₀).apply_symm_apply (u, τ))) ⟨k, hk⟩
    exact h
  have hM_u₀_diag : M u₀ u₀ = (2⁻¹ : ℂ) := by
    dsimp only [M]
    rw [subsystemMarginal_apply]
    let τ₀ : ∀ k : {k : L // k ∉ X₀}, α k.1 := fun k =>
      if hkj : k.1 = j then hkj ▸ b₀ else defVal k.1
    rw [Finset.sum_eq_single τ₀]
    · dsimp only [π, twoSiteBellProductState, Matrix.of_apply]
      let gl := (subsystemSplit α X₀).symm (u₀, τ₀)
      have hgl_i : gl i = a₀ := (hsplit_mem u₀ τ₀ hiX).trans hu₀_i
      have hgl_j : gl j = b₀ := by dsimp only [gl]; rw [hsplit_notMem u₀ τ₀ hjX]; simp [τ₀]
      have hgl_rest : ∀ k, k ≠ i → k ≠ j → gl k = defVal k := fun k hki hkj => by
        dsimp only [gl]
        by_cases hkX : k ∈ X₀
        · rw [hsplit_mem u₀ τ₀ hkX]; simp [u₀, hki]
        · rw [hsplit_notMem u₀ τ₀ hkX]; simp [τ₀, hkj]
      change (if ∀ k, k ≠ i → k ≠ j → gl k = defVal k then
          if gl i = a₀ ∧ gl j = b₀ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
          else if gl i = a₁ ∧ gl j = b₁ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
        else 0) * star _ = (2⁻¹ : ℂ)
      rw [ite_eq_left_iff.mpr fun h => absurd hgl_rest h,
        ite_eq_left_iff.mpr fun h => absurd ⟨hgl_i, hgl_j⟩ h]
      rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · intro τ _ hτ_ne
      dsimp only [π, twoSiteBellProductState, Matrix.of_apply]
      let gl := (subsystemSplit α X₀).symm (u₀, τ)
      have hgl_i : gl i = a₀ := (hsplit_mem u₀ τ hiX).trans hu₀_i
      have hzero :
          (if ∀ k, k ≠ i → k ≠ j → gl k = defVal k then
            if gl i = a₀ ∧ gl j = b₀ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
            else if gl i = a₁ ∧ gl j = b₁ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
          else 0) = 0 := by
        split_ifs with hrest hc0 hc1
        · exfalso; apply hτ_ne; funext ⟨k, hk⟩
          by_cases hkj : k = j
          · subst hkj
            have hgj : gl k = τ ⟨k, hk⟩ := hsplit_notMem u₀ τ hk
            simpa [τ₀, hgj] using hc0.2
          · have hki : k ≠ i := fun heq => hk (heq ▸ hiX)
            have hgk : gl k = τ ⟨k, hk⟩ := hsplit_notMem u₀ τ hk
            simpa [τ₀, hkj, hgk] using hrest k hki hkj
        · exfalso; exact ha (hgl_i.symm.trans hc1.1)
        · rfl
        · rfl
      change _ * star _ = 0
      rw [hzero, zero_mul]
    · simp
  have hM_u₀_off (v : ∀ k : X₀, α k.1) (hv : v ≠ u₀) : M u₀ v = 0 := by
    dsimp only [M]
    rw [subsystemMarginal_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    dsimp only [π, twoSiteBellProductState, Matrix.of_apply]
    let gl₁ := (subsystemSplit α X₀).symm (u₀, τ)
    let gl₂ := (subsystemSplit α X₀).symm (v, τ)
    have hgl₁_i : gl₁ i = a₀ := (hsplit_mem u₀ τ hiX).trans hu₀_i
    -- Either `gl₁` or `gl₂` has zero amplitude: if `gl₁` is nonzero then `gl₂ j = b₀ ≠ b₁`,
    -- forcing `gl₂` into the `(a₀, b₀)` branch and hence `v = u₀`.
    by_cases h1 :
        (if ∀ k, k ≠ i → k ≠ j → gl₁ k = defVal k then
          if gl₁ i = a₀ ∧ gl₁ j = b₀ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
          else if gl₁ i = a₁ ∧ gl₁ j = b₁ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
        else 0) = 0
    · change _ * star _ = 0
      rw [h1, zero_mul]
    · have hgj_eq : gl₂ j = gl₁ j :=
        (hsplit_notMem v τ hjX).trans (hsplit_notMem u₀ τ hjX).symm
      have hgj_b0 : gl₁ j = b₀ := by
        split_ifs at h1 with hr hc0 hc1
        · exact hc0.2
        · exfalso; exact ha (hgl₁_i.symm.trans hc1.1)
        · exact absurd rfl h1
        · exact absurd rfl h1
      have h2 :
          (if ∀ k, k ≠ i → k ≠ j → gl₂ k = defVal k then
            if gl₂ i = a₀ ∧ gl₂ j = b₀ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
            else if gl₂ i = a₁ ∧ gl₂ j = b₁ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
          else 0) = 0 := by
        split_ifs with hr2 hc02 hc12
        · exfalso; apply hv; funext ⟨k, hk⟩
          by_cases hki : k = i
          · subst hki
            have hgi : gl₂ k = v ⟨k, hk⟩ := hsplit_mem v τ hk
            simpa [u₀, hgi] using hc02.1
          · have hkj : k ≠ j := fun heq => hjX (heq ▸ hk)
            have hgk : gl₂ k = v ⟨k, hk⟩ := hsplit_mem v τ hk
            simpa [u₀, hki, hgk] using hr2 k hki hkj
        · exfalso; exact hb ((hgj_eq.trans hgj_b0).symm.trans hc12.2)
        · rfl
        · rfl
      change _ * star _ = 0
      rw [h2, star_zero, mul_zero]
  have hsq_u₀ := congr_fun₂ hM_pure u₀ u₀
  rw [Matrix.mul_apply, Finset.sum_eq_single u₀
      (fun v _ hv => by rw [hM_u₀_off v hv, zero_mul]) (by simp),
    hM_u₀_diag] at hsq_u₀
  norm_num at hsq_u₀

/-- Exact order-embedding characterization (Eq. (4)) for `ξ`-uncorrelated states
when every elementary subsystem has dimension at least `2` (`∀ i, Nontrivial (α i)`):
`\mathcal{D}_{\upsilon\text{-unc}} ⊆ \mathcal{D}_{\xi\text{-unc}} ↔ υ ≤ ξ`. -/
theorem xiUncorrStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (υ ξ : SetPart L) :
    XiUncorrStateSet α υ ⊆ XiUncorrStateSet α ξ ↔ υ ≤ ξ := by
  classical
  refine ⟨fun hsub => ?_, xiUncorrStateSet_mono α⟩
  intro Y hY
  obtain ⟨i, hiY⟩ := Finset.nonempty_iff_ne_empty.mpr (υ.ne_bot hY)
  let X₀ := ξ.part i
  have hX₀ : X₀ ∈ ξ.parts := ξ.part_mem.2 (Finset.mem_univ i)
  have hiX₀ : i ∈ X₀ := ξ.mem_part_self.2 (Finset.mem_univ i)
  refine ⟨X₀, hX₀, fun j hjY => ?_⟩
  by_contra hjX₀
  have hij : i ≠ j := fun heq => hjX₀ (heq ▸ hiX₀)
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne (α i)
  obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne (α j)
  let defVal : ∀ k : L, α k := fun k => Classical.arbitrary (α k)
  have hmem_υ := twoSiteBellProductState_mem_xiUncorrStateSet α hij ha hb defVal hY hiY hjY
  have hmem_ξ := xiUncorrStateSet_subset_xiSepStateSet α ξ (hsub hmem_υ)
  exact twoSiteBellProductState_notMem_xiSepStateSet α hij ha hb defVal hX₀ hiX₀ hjX₀ hmem_ξ

/-- Exact order-embedding characterization (Eq. (4)) for `ξ`-separable states
when every elementary subsystem has dimension at least `2` (`∀ i, Nontrivial (α i)`):
`\mathcal{D}_{\upsilon\text{-sep}} ⊆ \mathcal{D}_{\xi\text{-sep}} ↔ υ ≤ ξ`. -/
theorem xiSepStateSet_subset_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)]
    (υ ξ : SetPart L) :
    XiSepStateSet α υ ⊆ XiSepStateSet α ξ ↔ υ ≤ ξ := by
  classical
  refine ⟨fun hsub => ?_, xiSepStateSet_mono α⟩
  intro Y hY
  obtain ⟨i, hiY⟩ := Finset.nonempty_iff_ne_empty.mpr (υ.ne_bot hY)
  let X₀ := ξ.part i
  have hX₀ : X₀ ∈ ξ.parts := ξ.part_mem.2 (Finset.mem_univ i)
  have hiX₀ : i ∈ X₀ := ξ.mem_part_self.2 (Finset.mem_univ i)
  refine ⟨X₀, hX₀, fun j hjY => ?_⟩
  by_contra hjX₀
  have hij : i ≠ j := fun heq => hjX₀ (heq ▸ hiX₀)
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne (α i)
  obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne (α j)
  let defVal : ∀ k : L, α k := fun k => Classical.arbitrary (α k)
  have hmem_υ :=
    xiUncorrStateSet_subset_xiSepStateSet α υ
      (twoSiteBellProductState_mem_xiUncorrStateSet α hij ha hb defVal hY hiY hjY)
  exact twoSiteBellProductState_notMem_xiSepStateSet α hij ha hb defVal hX₀ hiX₀ hjX₀ (hsub hmem_υ)

/-- Order embedding `SetPart L ↪o Set (H_L α)` sending `ξ` to `\mathcal{D}_{\xi\text{-unc}}`
(Eq. (4)). -/
def xiUncorrOrderEmbedding {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] :
    SetPart L ↪o Set (H_L α) where
  toFun := XiUncorrStateSet α
  inj' υ ξ h := le_antisymm
    ((xiUncorrStateSet_subset_iff α υ ξ).mp h.subset)
    ((xiUncorrStateSet_subset_iff α ξ υ).mp h.symm.subset)
  map_rel_iff' := xiUncorrStateSet_subset_iff α _ _

/-- Order embedding `SetPart L ↪o Set (H_L α)` sending `ξ` to `\mathcal{D}_{\xi\text{-sep}}`
(Eq. (4)). -/
def xiSepOrderEmbedding {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, Nontrivial (α i)] :
    SetPart L ↪o Set (H_L α) where
  toFun := XiSepStateSet α
  inj' υ ξ h := le_antisymm
    ((xiSepStateSet_subset_iff α υ ξ).mp h.subset)
    ((xiSepStateSet_subset_iff α ξ υ).mp h.symm.subset)
  map_rel_iff' := xiSepStateSet_subset_iff α _ _

end LevelIStates

end Papers.arxiv_1906_10798
