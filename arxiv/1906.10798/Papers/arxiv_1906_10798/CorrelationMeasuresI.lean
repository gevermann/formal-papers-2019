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
public import Papers.arxiv_1906_10798.LevelIStates
public import Papers.arxiv_1906_10798.LocalOperations
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.PythagoreanMutualInfo
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.QuantumDataProcessing
public import Papers.arxiv_1906_10798.RelEntDistance
public import Papers.arxiv_1906_10798.RelativeEntropyTools
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Level I Correlation, Relative-Entropy Entanglement, and `ξ-LO` / `ξ-LOCC` Monotonicity

This module formalizes `ξ-LO` and `ξ-LOCC` closure of Level I state sets together with the
Level I `ξ`-correlation (`C_\xi`, Eq. (5a)) and relative-entropy `ξ`-entanglement
distance (`\min_{\sigma \in \mathcal{D}_{\xi\text{-sep}}} D(\rho \Vert \sigma)`), their
monotonicity, strong monotonicity under selective `ξ-LOCC` instruments, convexity, faithfulness,
and multipartite monotonicity from Szilárd Szalay, *"k-stretchability of entanglement, and the
duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019);
`arXiv:1906.10798`, Section 2.2 and Appendix B).
(The convex-roof `ξ`-entanglement of formation `E_\xi` of Eq. (5c) is formalized in
`ConvexRoofEntanglement.lean`.)

## Main declarations

- `IsXiLOChannel.mapsTo_xiUncorrStateSet`, `IsXiLOChannel.mapsTo_xiSepStateSet`,
  `IsXiLOCCInstrument.postState_mem_xiSepStateSet`, `IsXiLOCCChannel.mapsTo_xiSepStateSet`:
  closure of Level I state sets under `ξ-LO` and `ξ-LOCC` operations (Eq. (75)).
- `xiCorrelation`, `xiRelEntEntanglement`, `xiCorrelation_eq_mutualInfo`,
  `xiRelEntEntanglement_le_xiCorrelation`, `xiCorrelation_eq_zero_iff`,
  `xiRelEntEntanglement_eq_zero_iff`: Level I `ξ`-correlation (`C_\xi`, Eq. (5a)) and
  relative-entropy `ξ`-entanglement, mutual-information formula, ordering, and faithfulness.
- `xiCorrelation_xiLO_le`, `xiRelEntEntanglement_xiLOCC_le`, `convexOn_xiRelEntEntanglement`,
  `xiRelEntEntanglement_strong_monotonicity`, `xiCorrelation_and_xiRelEntEntanglement_anti`:
  `ξ-LO`/`ξ-LOCC` monotonicity, convexity, strong monotonicity, and multipartite monotonicity.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.2: Eq. (5a), Eq. (75), Eq. (6).
  - Appendix B: monotonicity of `C_\xi` (Eq. (75),
    Eq. (76)).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator

section LevelI

/-! ### Closure Under `ξ-LO` and `ξ-LOCC` Operations (Eq. (75)) -/

/-- Every `ξ-LO` channel maps `\mathcal{D}_{\xi\text{-unc}}` into `\mathcal{D}_{\xi\text{-unc}}`.
-/
theorem IsXiLOChannel.mapsTo_xiUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsXiLOChannel α ξ Φ) :
    Set.MapsTo Φ (XiUncorrStateSet α ξ) (XiUncorrStateSet α ξ) :=
  fun _ hρ => hΦ.mapsTo_xiUncorr α ξ hρ

/-- Every `ξ-LO` channel maps `\mathcal{D}_{\xi\text{-sep}}` into `\mathcal{D}_{\xi\text{-sep}}`.
-/
theorem IsXiLOChannel.mapsTo_xiSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsXiLOChannel α ξ Φ) :
    Set.MapsTo Φ (XiSepStateSet α ξ) (XiSepStateSet α ξ) := by
  classical
  intro ρ hρ
  rw [xiSepStateSet_def, convexHull_eq] at hρ
  obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hρ
  have hρ_eq : ρ = ∑ k ∈ s, w k • z k := by
    simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
  have hΦ_sum :
      ∀ (t : Finset ι), Φ (∑ k ∈ t, w k • z k) = ∑ k ∈ t, w k • Φ (z k) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Φ.map_zero]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Φ.map_add, ih]
      congr 1
      have hr : w a • z a = (w a : ℂ) • z a := by ext i j; simp [Complex.real_smul]
      rw [hr, Φ.map_smul]
      ext i j; simp [Complex.real_smul]
  rw [hρ_eq, hΦ_sum s]
  exact (convex_xiSepStateSet α ξ).sum_mem hw_nn hsum_w fun k hk =>
    xiUncorrStateSet_subset_xiSepStateSet α ξ (hΦ.mapsTo_xiUncorrStateSet α ξ (hz_mem k hk))

/-- Nonnegativity and trace normalization for the outcome maps `ℰ.apply ω` of a quantum instrument.
-/
theorem QuantumInstrument.posSemidef_apply {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    (ℰ.apply ω ρ).PosSemidef := by
  have h1 : (0 : CStarMatrix m m ℂ) ≤ CStarMatrix.ofMatrix ρ :=
    CStarMatrix.nonneg_iff_posSemidef.mpr hρ
  have h2 : (0 : CStarMatrix m m ℂ) ≤ ℰ.op ω (CStarMatrix.ofMatrix ρ) :=
    map_nonneg (ℰ.op ω) h1
  exact CStarMatrix.nonneg_iff_posSemidef.mp h2

/-- Outcome probabilities `p_ω(ρ)` of a quantum instrument are nonnegative and sum to `1`. -/
theorem QuantumInstrument.prob_nonneg_and_sum_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (∀ ω : Ω, 0 ≤ ℰ.prob ω ρ) ∧ (∑ ω : Ω, ℰ.prob ω ρ) = 1 := by
  refine ⟨fun ω => (RCLike.nonneg_iff.mp (ℰ.posSemidef_apply ω hρ.posSemidef).trace_nonneg).1, ?_⟩
  have htr : (∑ ω : Ω, ℰ.apply ω ρ).trace = 1 :=
    (ℰ.tracePreserving_sum ρ).trans hρ.trace
  have hre := congrArg RCLike.re htr
  simpa only [QuantumInstrument.prob_def, Matrix.trace_sum, map_sum, RCLike.one_re] using hre

/-- If `ℰ.prob ω ρ = 0` on a positive semidefinite `ρ`, then `ℰ.apply ω ρ = 0`. -/
theorem QuantumInstrument.apply_eq_zero_of_prob_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hp : ℰ.prob ω ρ = 0) :
    ℰ.apply ω ρ = 0 := by
  have hpsd := ℰ.posSemidef_apply ω hρ
  have htr0 : (ℰ.apply ω ρ).trace = 0 := by
    have him0 : (ℰ.apply ω ρ).trace.im = 0 := by
      have hconj : star (ℰ.apply ω ρ).trace = (ℰ.apply ω ρ).trace := by
        rw [← Matrix.trace_conjTranspose, hpsd.isHermitian.eq]
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext hp him0
  exact hpsd.trace_eq_zero_iff.mp htr0

/-- Every post-measurement state `ℰ.postState ω ρ` of a quantum instrument on a density matrix
`ρ` is a density matrix, and `ℰ.apply ω ρ = ℰ.prob ω ρ • ℰ.postState ω ρ`. -/
theorem QuantumInstrument.isDensityMatrix_postState {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (ℰ.postState ω ρ).IsDensityMatrix ∧
      ℰ.apply ω ρ = ℰ.prob ω ρ • ℰ.postState ω ρ := by
  rw [QuantumInstrument.postState_def]
  split_ifs with hp
  · refine ⟨hρ, ?_⟩
    rw [hp, zero_smul]
    exact ℰ.apply_eq_zero_of_prob_eq_zero ω hρ.posSemidef hp
  · have hpos : 0 < ℰ.prob ω ρ :=
      lt_of_le_of_ne ((ℰ.prob_nonneg_and_sum_eq_one hρ).1 ω) (Ne.symm hp)
    have hpsd := ℰ.posSemidef_apply ω hρ.posSemidef
    have htr_re : (ℰ.apply ω ρ).trace = ((ℰ.prob ω ρ : ℝ) : ℂ) := by
      have him0 : (ℰ.apply ω ρ).trace.im = 0 := by
        have hconj : star (ℰ.apply ω ρ).trace = (ℰ.apply ω ρ).trace := by
          rw [← Matrix.trace_conjTranspose, hpsd.isHermitian.eq]
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext rfl him0
    refine ⟨isDensityMatrix_iff.mpr ⟨hpsd.smul (inv_nonneg.mpr hpos.le), ?_⟩, ?_⟩
    · rw [Matrix.trace_smul, htr_re, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hp, Complex.ofReal_one]
    · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]

/-- The total channel of an instrument equals the convex mixture of its post-measurement states:
`ℰ.totalChannel ρ = ∑ ω, ℰ.prob ω ρ • ℰ.postState ω ρ`. -/
theorem QuantumInstrument.totalChannel_apply {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ℰ.totalChannel ρ = ∑ ω : Ω, ℰ.prob ω ρ • ℰ.postState ω ρ := by
  have hsum : ℰ.totalChannel ρ = ∑ ω : Ω, ℰ.apply ω ρ := by
    ext i j
    change CStarMatrix.ofMatrix.symm (∑ ω : Ω, ℰ.op ω (CStarMatrix.ofMatrix ρ)) i j =
      (∑ ω : Ω, ℰ.apply ω ρ) i j
    simp only [QuantumInstrument.apply_def, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply,
      Matrix.sum_apply]
  rw [hsum]
  exact Finset.sum_congr rfl fun ω _ => (ℰ.isDensityMatrix_postState ω hρ).2

/-- Every selective `ξ-LOCC` instrument maps `\mathcal{D}_{\xi\text{-sep}}` into
`\mathcal{D}_{\xi\text{-sep}}` on every outcome (Eq. (75)): if `ρ ∈ XiSepStateSet α ξ`,
then `ℰ.postState ω ρ ∈ XiSepStateSet α ξ`. -/
theorem IsXiLOCCInstrument.postState_mem_xiSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsXiLOCCInstrument α ξ ℰ) :
    ∀ (ω : Ω) {ρ : H_L α}, ρ ∈ XiSepStateSet α ξ → ℰ.postState ω ρ ∈ XiSepStateSet α ξ := by
  classical
  induction hℰ with
  | trivial =>
    intro ω ρ hρ
    have hρdm : ρ.IsDensityMatrix := xiSepStateSet_subset_fullStateSpace α ξ hρ
    have hprob : (QuantumInstrument.trivial (∀ i : L, α i)).prob ω ρ = 1 := by
      rw [QuantumInstrument.prob_def, QuantumInstrument.trivial_apply, hρdm.re_trace]
    rw [QuantumInstrument.postState_def, hprob]
    simpa [QuantumInstrument.trivial_apply] using hρ
  | single_part X₀ ℰ₀ =>
    intro ω ρ hρ
    set ℰ' := singlePartInstrument α ξ X₀ ℰ₀
    have hρdm : ρ.IsDensityMatrix := xiSepStateSet_subset_fullStateSpace α ξ hρ
    by_cases hp : ℰ'.prob ω ρ = 0
    · simpa [QuantumInstrument.postState_def, hp] using hρ
    · have hpos : 0 < ℰ'.prob ω ρ :=
        lt_of_le_of_ne ((ℰ'.prob_nonneg_and_sum_eq_one hρdm).1 ω) (Ne.symm hp)
      rw [xiSepStateSet_def, convexHull_eq] at hρ
      obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hρ
      have hρ_eq : ρ = ∑ k ∈ s, w k • z k := by
        simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
      have hz_post (k : ι) (hk : k ∈ s) : ℰ'.postState ω (z k) ∈ XiUncorrStateSet α ξ := by
        obtain ⟨σs, hσs, hzk⟩ := hz_mem k hk
        have hzk_dm : (z k).IsDensityMatrix :=
          xiUncorrStateSet_subset_fullStateSpace α ξ (hz_mem k hk)
        by_cases hpk : ℰ'.prob ω (z k) = 0
        · simpa [QuantumInstrument.postState_def, hpk] using hz_mem k hk
        · have happ_zk :
              ℰ'.apply ω (z k) =
                partitionTensor α ξ (applyOnPart α ξ X₀ (ℰ₀.apply ω) σs) := by
            rw [hzk]
            exact singlePartCPMap_partitionTensor α ξ X₀ (ℰ₀.op ω) σs
          have htr_zk : (ℰ'.apply ω (z k)).trace = (ℰ₀.apply ω (σs X₀)).trace := by
            rw [happ_zk, trace_partitionTensor,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀), applyOnPart_self]
            have hprod1 :
                (∏ X ∈ Finset.univ.erase X₀,
                    (applyOnPart α ξ X₀ (ℰ₀.apply ω) σs X).trace) = 1 :=
              Finset.prod_eq_one fun X hX => by
                rw [applyOnPart_of_ne α ξ (Finset.mem_erase.mp hX).1]
                exact (hσs X).trace
            rw [hprod1, mul_one]
          have hp0_eq : ℰ₀.prob ω (σs X₀) = ℰ'.prob ω (z k) := by
            simp only [QuantumInstrument.prob_def, htr_zk]
          have hpost0_dm : (ℰ₀.postState ω (σs X₀)).IsDensityMatrix :=
            (ℰ₀.isDensityMatrix_postState ω (hσs X₀)).1
          have hpost0_val :
              ℰ₀.postState ω (σs X₀) = (ℰ'.prob ω (z k))⁻¹ • ℰ₀.apply ω (σs X₀) := by
            rw [QuantumInstrument.postState_def, hp0_eq,
              ite_eq_right_iff.mpr (fun h => absurd h hpk)]
          refine ⟨applyOnPart α ξ X₀ (fun _ => ℰ₀.postState ω (σs X₀)) σs, fun X => ?_, ?_⟩
          · by_cases hX : X = X₀
            · subst hX; simpa only [applyOnPart_self] using hpost0_dm
            · rw [applyOnPart_of_ne α ξ hX]; exact hσs X
          · rw [QuantumInstrument.postState_def, ite_eq_right_iff.mpr (fun h => absurd h hpk),
              happ_zk]
            ext p q
            rw [Matrix.smul_apply, partitionTensor_apply, partitionTensor_apply,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀),
              applyOnPart_self, applyOnPart_self, hpost0_val, Matrix.smul_apply,
              Complex.real_smul, Complex.real_smul, mul_assoc]
            congr 2
            refine Finset.prod_congr rfl fun X hX => ?_
            have hne : X ≠ X₀ := (Finset.mem_erase.mp hX).1
            rw [applyOnPart_of_ne α ξ hne, applyOnPart_of_ne α ξ hne]
      let w' : ι → ℝ := fun k => (ℰ'.prob ω ρ)⁻¹ * (w k * ℰ'.prob ω (z k))
      have hlin_apply : ℰ'.apply ω ρ = ∑ k ∈ s, w k • ℰ'.apply ω (z k) := by
        rw [hρ_eq]
        have hmap_sum :
            ∀ (t : Finset ι),
              ℰ'.apply ω (∑ k ∈ t, w k • z k) = ∑ k ∈ t, w k • ℰ'.apply ω (z k) := by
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
              ext i j; simp [Complex.real_smul]
            rw [hadd, map_add, map_smul _ (w a : ℂ)]
            ext i j
            simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.add_apply,
              CStarMatrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
            change (w a : ℂ) * ((ℰ'.op ω) (CStarMatrix.ofMatrix (z a))) i j + _ =
              (w a • ((ℰ'.op ω) (CStarMatrix.ofMatrix (z a))) i j) + _
            rw [Complex.real_smul]
        exact hmap_sum s
      have hprob_sum : ℰ'.prob ω ρ = ∑ k ∈ s, w k * ℰ'.prob ω (z k) := by
        simp only [QuantumInstrument.prob_def, hlin_apply, Matrix.trace_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_smul]
        change Complex.re ((w k : ℂ) * (ℰ'.apply ω (z k)).trace) =
          w k * Complex.re (ℰ'.apply ω (z k)).trace
        exact Complex.re_ofReal_mul (w k) _
      have hw'_nn (k : ι) (hk : k ∈ s) : 0 ≤ w' k :=
        mul_nonneg (inv_nonneg.mpr hpos.le)
          (mul_nonneg (hw_nn k hk)
            ((ℰ'.prob_nonneg_and_sum_eq_one
              (xiUncorrStateSet_subset_fullStateSpace α ξ (hz_mem k hk))).1 ω))
      have hsum_w' : ∑ k ∈ s, w' k = 1 := by
        dsimp only [w']
        rw [← Finset.mul_sum, ← hprob_sum, inv_mul_cancel₀ hp]
      have hpost_eq : ℰ'.postState ω ρ = ∑ k ∈ s, w' k • ℰ'.postState ω (z k) := by
        rw [QuantumInstrument.postState_def, ite_eq_right_iff.mpr (fun h => absurd h hp),
          hlin_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hzk_dm := xiUncorrStateSet_subset_fullStateSpace α ξ (hz_mem k hk)
        rw [(ℰ'.isDensityMatrix_postState ω hzk_dm).2, smul_smul, smul_smul]
        congr 1
        dsimp only [w']
        ring
      rw [hpost_eq]
      exact (convex_xiSepStateSet α ξ).sum_mem hw'_nn hsum_w' fun k hk =>
        xiUncorrStateSet_subset_xiSepStateSet α ξ (hz_post k hk)
  | step ℰ₁ h₁ ℰ₂ h₂ ih₁ ih₂ =>
    rintro ⟨ω₁, ω₂⟩ ρ hρ
    have hρdm : ρ.IsDensityMatrix := xiSepStateSet_subset_fullStateSpace α ξ hρ
    have hρ₁_mem : ℰ₁.postState ω₁ ρ ∈ XiSepStateSet α ξ := ih₁ ω₁ hρ
    have hρ₂_mem : (ℰ₂ ω₁).postState ω₂ (ℰ₁.postState ω₁ ρ) ∈ XiSepStateSet α ξ :=
      ih₂ ω₁ ω₂ hρ₁_mem
    have hsmul_apply :
        (ℰ₁.comp ℰ₂).apply (ω₁, ω₂) ρ =
          ℰ₁.prob ω₁ ρ • (ℰ₂ ω₁).apply ω₂ (ℰ₁.postState ω₁ ρ) := by
      rw [QuantumInstrument.comp_apply, (ℰ₁.isDensityMatrix_postState ω₁ hρdm).2]
      rw [QuantumInstrument.apply_def, QuantumInstrument.apply_def]
      have hof :
          CStarMatrix.ofMatrix (ℰ₁.prob ω₁ ρ • ℰ₁.postState ω₁ ρ) =
            (ℰ₁.prob ω₁ ρ : ℂ) • CStarMatrix.ofMatrix (ℰ₁.postState ω₁ ρ) := by
        ext i j; simp [Complex.real_smul]
      rw [hof, map_smul]
      ext i j
      change (((ℰ₁.prob ω₁ ρ : ℂ) • (ℰ₂ ω₁).op ω₂ (CStarMatrix.ofMatrix (ℰ₁.postState ω₁ ρ))) i j) =
        (ℰ₁.prob ω₁ ρ • CStarMatrix.ofMatrix.symm
          ((ℰ₂ ω₁).op ω₂ (CStarMatrix.ofMatrix (ℰ₁.postState ω₁ ρ)))) i j
      simp [CStarMatrix.smul_apply, Complex.real_smul]
    have hprob_comp :
        (ℰ₁.comp ℰ₂).prob (ω₁, ω₂) ρ =
          ℰ₁.prob ω₁ ρ * (ℰ₂ ω₁).prob ω₂ (ℰ₁.postState ω₁ ρ) := by
      rw [QuantumInstrument.prob_def, QuantumInstrument.prob_def, hsmul_apply, Matrix.trace_smul]
      change Complex.re ((ℰ₁.prob ω₁ ρ : ℂ) * ((ℰ₂ ω₁).apply ω₂ (ℰ₁.postState ω₁ ρ)).trace) =
        ℰ₁.prob ω₁ ρ * Complex.re ((ℰ₂ ω₁).apply ω₂ (ℰ₁.postState ω₁ ρ)).trace
      exact Complex.re_ofReal_mul _ _
    by_cases hp : (ℰ₁.comp ℰ₂).prob (ω₁, ω₂) ρ = 0
    · rw [QuantumInstrument.postState_def, ite_eq_left_iff.mpr (fun h => absurd hp h)]
      exact hρ
    · have hp₁ : ℰ₁.prob ω₁ ρ ≠ 0 := fun h => hp (by rw [hprob_comp, h, zero_mul])
      have hp₂ : (ℰ₂ ω₁).prob ω₂ (ℰ₁.postState ω₁ ρ) ≠ 0 :=
        fun h => hp (by rw [hprob_comp, h, mul_zero])
      have hpost_eq :
          (ℰ₁.comp ℰ₂).postState (ω₁, ω₂) ρ = (ℰ₂ ω₁).postState ω₂ (ℰ₁.postState ω₁ ρ) := by
        rw [QuantumInstrument.postState_def, ite_eq_right_iff.mpr (fun h => absurd h hp),
          (ℰ₂ ω₁).postState_def, ite_eq_right_iff.mpr (fun h => absurd h hp₂),
          hsmul_apply, hprob_comp, mul_inv, smul_smul]
        congr 1
        field_simp [hp₁, hp₂]
      rw [hpost_eq]
      exact hρ₂_mem

/-- Every `ξ-LOCC` channel maps `\mathcal{D}_{\xi\text{-sep}}` into `\mathcal{D}_{\xi\text{-sep}}`
(Eq. (75)). -/
theorem IsXiLOCCChannel.mapsTo_xiSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsXiLOCCChannel α ξ Φ) :
    Set.MapsTo Φ (XiSepStateSet α ξ) (XiSepStateSet α ξ) := by
  rcases hΦ with ⟨Ω, _, ℰ, hℰ, rfl⟩
  intro ρ hρ
  have hρdm := xiSepStateSet_subset_fullStateSpace α ξ hρ
  rw [ℰ.totalChannel_apply hρdm]
  obtain ⟨hnn, hsum1⟩ := ℰ.prob_nonneg_and_sum_eq_one hρdm
  exact (convex_xiSepStateSet α ξ).sum_mem (fun ω _ => hnn ω) hsum1
    fun ω _ => hℰ.postState_mem_xiSepStateSet α ξ ω hρ

/-! ### Level I Correlation and Entanglement Measures (`C_\xi` and `E_\xi`) -/

/-- Level I `ξ`-correlation (Eq. (5a)):
`C_\xi(\rho) := \min_{\sigma \in \mathcal{D}_{\xi\text{-unc}}} D(\rho \Vert \sigma)`. -/
def xiCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (ρ : H_L α) : ℝ :=
  relEntInf (XiUncorrStateSet α ξ) ρ

theorem xiCorrelation_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (ρ : H_L α) :
    xiCorrelation α ξ ρ = relEntInf (XiUncorrStateSet α ξ) ρ :=
  rfl

/-- Level I relative-entropy `ξ`-entanglement distance
`\min_{\sigma \in \mathcal{D}_{\xi\text{-sep}}} D(\rho \Vert \sigma)`. -/
def xiRelEntEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (ρ : H_L α) : ℝ :=
  relEntInf (XiSepStateSet α ξ) ρ

theorem xiRelEntEntanglement_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (ρ : H_L α) :
    xiRelEntEntanglement α ξ ρ = relEntInf (XiSepStateSet α ξ) ρ :=
  rfl

/-- Exact closed-form mutual-information identity for `ξ`-correlation (Eq. (5a)):
`C_\xi(\rho) = \sum_{X \in \xi} S(\rho_X) - S(\rho)`. -/
theorem xiCorrelation_eq_mutualInfo {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiCorrelation α ξ ρ =
      (∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) - ρ.vonNeumannEntropy := by
  have hleast := isLeast_relativeEntropy_uncorr α ξ hρ
  let d₀ : ℝ :=
    (∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) - ρ.vonNeumannEntropy
  have hD_least :
      IsLeast {d : ℝ | ∃ σ ∈ XiUncorrStateSet α ξ, Matrix.relativeEntropy ρ σ = (d : EReal)}
        d₀ := by
    refine ⟨⟨partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ,
        ⟨fun X => subsystemMarginal α X.1 ρ,
          fun X => isDensityMatrix_subsystemMarginal α X.1 hρ, rfl⟩,
        relativeEntropy_partitionTensor_marginals α ξ hρ⟩, ?_⟩
    rintro d ⟨σ, ⟨σs, hσs, rfl⟩, hd⟩
    have hle := hleast.2 ⟨σs, hσs, rfl⟩
    rw [hd, EReal.coe_le_coe_iff] at hle
    exact hle
  exact hD_least.csInf_eq

/-- Ordering between relative-entropy `ξ`-entanglement and `ξ`-correlation:
`0 ≤ xiRelEntEntanglement α ξ ρ ≤ xiCorrelation α ξ ρ`. -/
theorem xiRelEntEntanglement_le_xiCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ xiRelEntEntanglement α ξ ρ ∧ xiRelEntEntanglement α ξ ρ ≤ xiCorrelation α ξ ρ := by
  refine ⟨(exists_isLeast_relEntInf (isCompact_xiSepStateSet α ξ)
      (xiSepStateSet_subset_fullStateSpace α ξ) hρ (exists_finite_relEnt_xiSep α ξ ρ)).1, ?_⟩
  exact relEntInf_mono_set (xiUncorrStateSet_subset_xiSepStateSet α ξ)
    (xiSepStateSet_subset_fullStateSpace α ξ) hρ (exists_finite_relEnt_xiUncorr α ξ ρ)

/-- Faithfulness of `C_\xi`: `C_\xi(\rho) = 0 ↔ \rho \in \mathcal{D}_{\xi\text{-unc}}`. -/
theorem xiCorrelation_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiCorrelation α ξ ρ = 0 ↔ ρ ∈ XiUncorrStateSet α ξ :=
  relEntInf_eq_zero_iff (isCompact_xiUncorrStateSet α ξ)
    (xiUncorrStateSet_subset_fullStateSpace α ξ) hρ (exists_finite_relEnt_xiUncorr α ξ ρ)

/-- Faithfulness of relative-entropy `ξ`-entanglement:
`xiRelEntEntanglement α ξ ρ = 0 ↔ ρ ∈ XiSepStateSet α ξ`. -/
theorem xiRelEntEntanglement_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiRelEntEntanglement α ξ ρ = 0 ↔ ρ ∈ XiSepStateSet α ξ :=
  relEntInf_eq_zero_iff (isCompact_xiSepStateSet α ξ)
    (xiSepStateSet_subset_fullStateSpace α ξ) hρ (exists_finite_relEnt_xiSep α ξ ρ)

/-- `ξ-LO` monotonicity of `C_\xi` (Appendix B):
`C_\xi(\Phi(\rho)) \le C_\xi(\rho)` for every `ξ-LO` channel `Φ`. -/
theorem xiCorrelation_xiLO_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsXiLOChannel α ξ Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiCorrelation α ξ (Φ ρ) ≤ xiCorrelation α ξ ρ :=
  relEntInf_channel_le (isCompact_xiUncorrStateSet α ξ)
    (xiUncorrStateSet_subset_fullStateSpace α ξ) (xiUncorrStateSet_subset_fullStateSpace α ξ)
    (hΦ.mapsTo_xiUncorrStateSet α ξ) hρ (exists_finite_relEnt_xiUncorr α ξ ρ)

/-- `ξ-LOCC` monotonicity of relative-entropy `ξ`-entanglement:
`xiRelEntEntanglement α ξ (Φ ρ) ≤ xiRelEntEntanglement α ξ ρ` for every `ξ-LOCC` channel `Φ`. -/
theorem xiRelEntEntanglement_xiLOCC_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsXiLOCCChannel α ξ Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiRelEntEntanglement α ξ (Φ ρ) ≤ xiRelEntEntanglement α ξ ρ :=
  relEntInf_channel_le (isCompact_xiSepStateSet α ξ)
    (xiSepStateSet_subset_fullStateSpace α ξ) (xiSepStateSet_subset_fullStateSpace α ξ)
    (hΦ.mapsTo_xiSepStateSet α ξ) hρ (exists_finite_relEnt_xiSep α ξ ρ)

/-- Convexity of relative-entropy `ξ`-entanglement on density matrices. -/
theorem convexOn_xiRelEntEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) :
    ConvexOn ℝ (FullStateSpace α) (xiRelEntEntanglement α ξ) :=
  convexOn_relEntInf (isCompact_xiSepStateSet α ξ) (convex_xiSepStateSet α ξ)
    (xiSepStateSet_subset_fullStateSpace α ξ) fun ρ _ => exists_finite_relEnt_xiSep α ξ ρ

/-- Classical-quantum flag channel `ρ ↦ ∑ ω, ℰ.apply ω ρ ⊗ |ω⟩⟨ω|` (represented as a block-diagonal
matrix on `(∀ i, α i) × Ω`) built from a quantum instrument `ℰ`, together with its data processing
inequality on block-diagonal matrices. -/
private def instrumentFlagChannel {m Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype Ω] [DecidableEq Ω] (ℰ : QuantumInstrument m Ω) :
    QuantumChannel m (m × Ω) := by
  classical
  let K (ω : Ω) : (m × m) → CStarMatrix m m ℂ := Classical.choose (ℰ.op ω).exists_kraus
  let L (ω : Ω) (s : m × m) : Matrix m m ℂ := (CStarMatrix.ofMatrix.symm (K ω s))ᴴ
  let W (ω : Ω) : Matrix (m × Ω) m ℂ := Matrix.of fun p i => if p = (i, ω) then 1 else 0
  let L_all (p : Ω × (m × m)) : Matrix (m × Ω) m ℂ := W p.1 * L p.1 p.2
  have hcomp : ∑ p : Ω × (m × m), (L_all p)ᴴ * L_all p = 1 := by
    have hW_iso (ω : Ω) : (W ω)ᴴ * W ω = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single ω]
          · simp
          · intro ω' _ hne; simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ ω) hmem
        · intro k _ hk
          exact Finset.sum_eq_zero fun ω' _ => by simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ω' _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    have hL_sum :
        ∀ X : Matrix m m ℂ, ∑ p : Ω × (m × m), L p.1 p.2 * X * (L p.1 p.2)ᴴ =
          ∑ ω : Ω, ℰ.apply ω X := by
      intro X
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hspec := Classical.choose_spec (ℰ.op ω).exists_kraus (CStarMatrix.ofMatrix X)
      have happ := congrArg CStarMatrix.ofMatrix.symm hspec
      rw [QuantumInstrument.apply_def, happ]
      ext a b
      simp only [Matrix.sum_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [L, conjTranspose_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
        CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, CStarMatrix.ofMatrix_symm_apply]
      rfl
    have hsum_eq :
        ∑ p : Ω × (m × m), (L_all p)ᴴ * L_all p =
          ∑ p : Ω × (m × m), (L p.1 p.2)ᴴ * L p.1 p.2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [L_all]
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W p.1)ᴴ, hW_iso p.1,
        Matrix.one_mul]
    rw [hsum_eq]
    ext a b
    have htr_id (X : Matrix m m ℂ) :
        ((∑ p : Ω × (m × m), (L p.1 p.2)ᴴ * L p.1 p.2) * X).trace = X.trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      have hcyc :
          ∑ p : Ω × (m × m), ((L p.1 p.2)ᴴ * L p.1 p.2 * X).trace =
            ∑ p : Ω × (m × m), (L p.1 p.2 * X * (L p.1 p.2)ᴴ).trace :=
        Finset.sum_congr rfl fun p _ => by
          rw [Matrix.trace_mul_cycle (L p.1 p.2) X (L p.1 p.2)ᴴ, Matrix.mul_assoc]
      rw [hcyc, ← Matrix.trace_sum, hL_sum X]
      exact ℰ.tracePreserving_sum X
    have hsingle := htr_id (Matrix.single b a 1)
    have htr_single (M : Matrix m m ℂ) : (M * Matrix.single b a 1).trace = M a b := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · intro r _ hr
        exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hr]
      · simp
    have h1_single : (Matrix.single b a (1 : ℂ)).trace = (1 : Matrix m m ℂ) a b := by
      rw [← Matrix.one_mul (Matrix.single b a (1 : ℂ))]
      exact htr_single (1 : Matrix m m ℂ)
    rw [htr_single, h1_single] at hsingle
    exact hsingle
  exact QuantumChannel.ofKraus L_all hcomp

private lemma instrumentFlagChannel_apply {m Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype Ω] [DecidableEq Ω] (ℰ : QuantumInstrument m Ω) (X : Matrix m m ℂ) :
    instrumentFlagChannel ℰ X = Matrix.blockDiagonal fun ω => ℰ.apply ω X := by
  classical
  dsimp only [instrumentFlagChannel]
  rw [QuantumChannel.ofKraus_apply, Fintype.sum_prod_type]
  let K (ω : Ω) : (m × m) → CStarMatrix m m ℂ := Classical.choose (ℰ.op ω).exists_kraus
  let L (ω : Ω) (s : m × m) : Matrix m m ℂ := (CStarMatrix.ofMatrix.symm (K ω s))ᴴ
  let W (ω : Ω) : Matrix (m × Ω) m ℂ := Matrix.of fun p i => if p = (i, ω) then 1 else 0
  have hω_sum (ω : Ω) : ∑ s : m × m, L ω s * X * (L ω s)ᴴ = ℰ.apply ω X := by
    have hspec := Classical.choose_spec (ℰ.op ω).exists_kraus (CStarMatrix.ofMatrix X)
    have happ := congrArg CStarMatrix.ofMatrix.symm hspec
    rw [QuantumInstrument.apply_def, happ]
    ext a b
    simp only [Matrix.sum_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [L, conjTranspose_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, CStarMatrix.ofMatrix_symm_apply]
    rfl
  have hW_conj (ω : Ω) (A : Matrix m m ℂ) :
      W ω * A * (W ω)ᴴ = Matrix.blockDiagonal fun ω' => if ω' = ω then A else 0 := by
    ext ⟨a, ω₁⟩ ⟨b, ω₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply,
      Matrix.blockDiagonal_apply]
    by_cases h1 : ω₁ = ω
    · subst h1
      by_cases h2 : ω₂ = ω₁
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · simp [h1]
  have hrow (ω : Ω) :
      ∑ s : m × m, (W ω * L ω s) * X * (W ω * L ω s)ᴴ =
        Matrix.blockDiagonal fun ω' => if ω' = ω then ℰ.apply ω X else 0 := by
    have h1 :
        ∑ s : m × m, (W ω * L ω s) * X * (W ω * L ω s)ᴴ =
          W ω * (∑ s : m × m, L ω s * X * (L ω s)ᴴ) * (W ω)ᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, hω_sum ω, hW_conj ω]
  have hsum_row :
      (∑ ω : Ω, ∑ s : m × m,
          (W ω * L ω s) * X * (W ω * L ω s)ᴴ) =
        ∑ ω : Ω, Matrix.blockDiagonal fun ω' => if ω' = ω then ℰ.apply ω X else 0 :=
    Finset.sum_congr rfl fun ω _ => hrow ω
  change (∑ ω : Ω, ∑ s : m × m, (W ω * L ω s) * X * (W ω * L ω s)ᴴ) = _
  rw [hsum_row]
  ext ⟨a, ω₁⟩ ⟨b, ω₂⟩
  simp only [Matrix.sum_apply, Matrix.blockDiagonal_apply]
  by_cases h12 : ω₁ = ω₂
  · subst h12
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ω₁]
    · simp
    · intro ω _ hne
      simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ ω₁) hmem
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h12)]
    exact Finset.sum_eq_zero fun ω _ => ite_eq_right_iff.mpr fun h => absurd h h12

private lemma posSemidef_blockDiagonal {Ω m : Type*} [Finite Ω] [DecidableEq Ω]
    [Finite m]
    {A : Ω → Matrix m m ℂ} (hA : ∀ ω, (A ω).PosSemidef) :
    (Matrix.blockDiagonal A).PosSemidef := by
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext ⟨a, ω₁⟩ ⟨b, ω₂⟩
    simp only [conjTranspose_apply, Matrix.blockDiagonal_apply]
    by_cases h12 : ω₁ = ω₂
    · subst h12; simpa using congr_fun₂ (hA ω₁).isHermitian.eq a b
    · simp [h12, Ne.symm h12]
  · have hsplit :
        star x ⬝ᵥ (Matrix.blockDiagonal A *ᵥ x) =
          ∑ ω : Ω, star (fun i => x (i, ω)) ⬝ᵥ (A ω *ᵥ fun i => x (i, ω)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.blockDiagonal_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Fintype.sum_prod_type]
      simp
    rw [hsplit]
    exact Finset.sum_nonneg fun ω _ => (hA ω).dotProduct_mulVec_nonneg _

/-- Direct-sum additivity of Umegaki relative entropy on block-diagonal positive semidefinite
matrices: `D(⨁_ω A_ω ‖ ⨁_ω B_ω) = ∑_ω D(A_ω ‖ B_ω)`. -/
private lemma relativeEntropy_blockDiagonal {Ω m : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype m] [DecidableEq m]
    (A B : Ω → Matrix m m ℂ) (hA : ∀ ω, (A ω).PosSemidef) (hB : ∀ ω, (B ω).PosSemidef) :
    Matrix.relativeEntropy (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) =
      ∑ ω : Ω, Matrix.relativeEntropy (A ω) (B ω) := by
  have hbdA : (Matrix.blockDiagonal A).PosSemidef := posSemidef_blockDiagonal hA
  have hbdB : (Matrix.blockDiagonal B).PosSemidef := posSemidef_blockDiagonal hB
  have hker_bd (C : Ω → Matrix m m ℂ) (v : m × Ω → ℂ) :
      v ∈ LinearMap.ker (Matrix.blockDiagonal C).mulVecLin ↔
        ∀ ω : Ω, (fun i => v (i, ω)) ∈ LinearMap.ker (C ω).mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Prod.forall,
      Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Pi.zero_apply]
    constructor
    · intro hv ω i
      have hi := hv i ω
      rw [Fintype.sum_prod_type] at hi
      simpa only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hi
    · intro hv i ω
      rw [Fintype.sum_prod_type]
      simpa only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hv ω i
  have hker_iff :
      LinearMap.ker (Matrix.blockDiagonal B).mulVecLin ≤
        LinearMap.ker (Matrix.blockDiagonal A).mulVecLin ↔
        ∀ ω : Ω, LinearMap.ker (B ω).mulVecLin ≤ LinearMap.ker (A ω).mulVecLin := by
    constructor
    · intro hle ω u hu
      let v : m × Ω → ℂ := fun p => if p.2 = ω then u p.1 else 0
      have hvB : v ∈ LinearMap.ker (Matrix.blockDiagonal B).mulVecLin := by
        rw [hker_bd]
        intro ω'
        by_cases h : ω' = ω
        · subst h; simpa [v] using hu
        · have hv0 : (fun i => v (i, ω')) = 0 := funext fun i => by simp [v, h]
          rw [hv0]
          exact LinearMap.map_zero _
      have hvA := (hker_bd A v).mp (hle hvB) ω
      simpa [v] using hvA
    · intro hall v hv
      rw [hker_bd] at hv ⊢
      exact fun ω => hall ω (hv ω)
  by_cases hker : ∀ ω : Ω, LinearMap.ker (B ω).mulVecLin ≤ LinearMap.ker (A ω).mulVecLin
  · have hker_all :
        LinearMap.ker (Matrix.blockDiagonal B).mulVecLin ≤
          LinearMap.ker (Matrix.blockDiagonal A).mulVecLin := hker_iff.mpr hker
    have hcfc_bd (C : Ω → Matrix m m ℂ) (hC : ∀ ω, (C ω).IsHermitian) :
        cfc Real.log (Matrix.blockDiagonal C) =
          Matrix.blockDiagonal fun ω => cfc Real.log (C ω) := by
      let W (ω : Ω) : Matrix (m × Ω) m ℂ := Matrix.of fun p i => if p = (i, ω) then 1 else 0
      have hW_sum : ∑ ω : Ω, W ω * (W ω)ᴴ = 1 := by
        ext ⟨a, ω₁⟩ ⟨b, ω₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply,
          Matrix.one_apply]
        by_cases h12 : ω₁ = ω₂
        · subst h12
          rw [Finset.sum_eq_single ω₁]
          · simp
          · intro ω _ hne; simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ ω₁) hmem
        · rw [ite_eq_right_iff.mpr (fun h => absurd (congrArg Prod.snd h) h12)]
          refine Finset.sum_eq_zero fun ω _ => Finset.sum_eq_zero fun j _ => ?_
          by_cases h1 : ω₁ = ω
          · subst h1; simp [Ne.symm h12]
          · simp [h1]
      have hW_comm (ω : Ω) : Matrix.blockDiagonal C * W ω = W ω * C ω := by
        ext ⟨a, ω₁⟩ j
        simp only [Matrix.mul_apply, Matrix.blockDiagonal_apply, W, Matrix.of_apply]
        rw [Fintype.sum_prod_type]
        by_cases h1 : ω₁ = ω
        · subst h1
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        · have hlhs :
              (∑ k : m, ∑ ω' : Ω,
                  (if ω₁ = ω' then C ω₁ a k else 0) * if (k, ω') = (j, ω) then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ω' _ => ?_
            by_cases hω' : ω' = ω
            · subst hω'; simp [h1]
            · simp [hω']
          have hrhs :
              (∑ k : m, (if (a, ω₁) = (k, ω) then (1 : ℂ) else 0) * C ω k j) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [h1]
          rw [hlhs, hrhs]
      have hbdC_herm : (Matrix.blockDiagonal C).IsHermitian := by
        ext ⟨a, ω₁⟩ ⟨b, ω₂⟩
        simp only [conjTranspose_apply, Matrix.blockDiagonal_apply]
        by_cases h12 : ω₁ = ω₂
        · subst h12; simpa using congr_fun₂ (hC ω₁).eq a b
        · simp [h12, Ne.symm h12]
      have hcfc_W (ω : Ω) :
          cfc Real.log (Matrix.blockDiagonal C) * W ω = W ω * cfc Real.log (C ω) :=
        hbdC_herm.cfc_mul_eq_mul_cfc (hC ω) (hW_comm ω) Real.log
      calc cfc Real.log (Matrix.blockDiagonal C)
          = cfc Real.log (Matrix.blockDiagonal C) * ∑ ω : Ω, W ω * (W ω)ᴴ := by
              rw [hW_sum, Matrix.mul_one]
        _ = ∑ ω : Ω, (cfc Real.log (Matrix.blockDiagonal C) * W ω) * (W ω)ᴴ := by
              rw [Matrix.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => by rw [Matrix.mul_assoc]
        _ = ∑ ω : Ω, W ω * cfc Real.log (C ω) * (W ω)ᴴ := by
              refine Finset.sum_congr rfl fun ω _ => by rw [hcfc_W ω]
        _ = Matrix.blockDiagonal fun ω => cfc Real.log (C ω) := by
              ext ⟨a, ω₁⟩ ⟨b, ω₂⟩
              simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, W,
                Matrix.of_apply, Matrix.blockDiagonal_apply]
              by_cases h12 : ω₁ = ω₂
              · subst h12
                rw [Finset.sum_eq_single ω₁]
                · simp
                · intro ω _ hne; simp [Ne.symm hne]
                · intro hmem; exact absurd (Finset.mem_univ ω₁) hmem
              · rw [ite_eq_right_iff.mpr (fun h => absurd h h12)]
                refine Finset.sum_eq_zero fun ω _ => Finset.sum_eq_zero fun j _ => ?_
                by_cases h2 : ω₂ = ω
                · subst h2; simp [h12]
                · simp [h2]
    rw [Matrix.relativeEntropy_of_ker_le hker_all, hcfc_bd A fun ω => (hA ω).isHermitian,
      hcfc_bd B fun ω => (hB ω).isHermitian]
    have htr_bd :
        (Matrix.blockDiagonal A *
            (Matrix.blockDiagonal (fun ω => cfc Real.log (A ω)) -
              Matrix.blockDiagonal (fun ω => cfc Real.log (B ω)))).trace =
          ∑ ω : Ω, (A ω * (cfc Real.log (A ω) - cfc Real.log (B ω))).trace := by
      have hsub_eq :
          Matrix.blockDiagonal (fun ω => cfc Real.log (A ω)) -
              Matrix.blockDiagonal (fun ω => cfc Real.log (B ω)) =
            Matrix.blockDiagonal fun ω => cfc Real.log (A ω) - cfc Real.log (B ω) := by
        ext ⟨a, ω₁⟩ ⟨b, ω₂⟩
        simp only [Matrix.sub_apply, Matrix.blockDiagonal_apply]
        split_ifs <;> simp
      rw [hsub_eq, ← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]
    rw [htr_bd, map_sum]
    have hterm (ω : Ω) :
        Matrix.relativeEntropy (A ω) (B ω) =
          ((RCLike.re (A ω * (cfc Real.log (A ω) - cfc Real.log (B ω))).trace : ℝ) : EReal) :=
      Matrix.relativeEntropy_of_ker_le (hker ω)
    simp_rw [hterm]
    have hcoe_sum :
        ∀ (s : Finset Ω) (f : Ω → ℝ), ((∑ ω ∈ s, f ω : ℝ) : EReal) = ∑ ω ∈ s, (f ω : EReal) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
    exact hcoe_sum Finset.univ _
  · have hker_not :
        ¬ LinearMap.ker (Matrix.blockDiagonal B).mulVecLin ≤
          LinearMap.ker (Matrix.blockDiagonal A).mulVecLin := mt hker_iff.mp hker
    rw [Matrix.relativeEntropy_of_not_ker_le hker_not]
    push Not at hker
    obtain ⟨ω₀, hω₀⟩ := hker
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀),
      Matrix.relativeEntropy_of_not_ker_le hω₀]
    have hrest_ne_bot :
        (∑ ω ∈ Finset.univ.erase ω₀, Matrix.relativeEntropy (A ω) (B ω)) ≠ ⊥ := by
      intro hbot
      have hge_sum :
          (∑ ω ∈ Finset.univ.erase ω₀,
              ((RCLike.re ((A ω).trace - (B ω).trace) : ℝ) : EReal)) ≤
            ∑ ω ∈ Finset.univ.erase ω₀, Matrix.relativeEntropy (A ω) (B ω) :=
        Finset.sum_le_sum fun ω _ => (hA ω).re_trace_sub_trace_le_relativeEntropy (hB ω)
      have hcoe_sum :
          ∀ (s : Finset Ω) (f : Ω → ℝ), ((∑ ω ∈ s, f ω : ℝ) : EReal) = ∑ ω ∈ s, (f ω : EReal) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
      rw [← hcoe_sum, hbot] at hge_sum
      exact not_lt_of_ge hge_sum (EReal.bot_lt_coe _)
    exact EReal.top_add_of_ne_bot hrest_ne_bot

/-- Scaling identity for relative entropy of two positive-semidefinite matrices multiplied by
nonnegative scalars `p, q > 0`:
`D(p • ρ ‖ q • σ) = p • D(ρ ‖ σ) + (p * Real.log (p / q) : EReal)` for density matrices `ρ, σ`. -/
private lemma relativeEntropy_smul_density {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Matrix.relativeEntropy (p • ρ) (q • σ) =
      (p : EReal) * Matrix.relativeEntropy ρ σ + ((p * Real.log (p / q) : ℝ) : EReal) := by
  have hker_eq (c : ℝ) (hc : 0 < c) (M : Matrix m m ℂ) :
      LinearMap.ker (c • M).mulVecLin = LinearMap.ker M.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · intro h
      have h1 := congrArg (c⁻¹ • ·) h
      simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h1
    · intro h; simp [h]
  have hker_iff :
      LinearMap.ker (q • σ).mulVecLin ≤ LinearMap.ker (p • ρ).mulVecLin ↔
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [hker_eq q hq σ, hker_eq p hp ρ]
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hker' : LinearMap.ker (q • σ).mulVecLin ≤ LinearMap.ker (p • ρ).mulVecLin :=
      hker_iff.mpr hker
    have hcfc_smul_mul (c : ℝ) (hc : 0 < c) {M : Matrix m m ℂ} (hM : M.PosSemidef)
        {N : Matrix m m ℂ} (hN_ker : LinearMap.ker M.mulVecLin ≤ LinearMap.ker N.mulVecLin) :
        (N * cfc Real.log (c • M)).trace =
          (N * cfc Real.log M).trace + ((Real.log c : ℝ) : ℂ) * N.trace := by
      let hH := hM.isHermitian
      let U : Matrix m m ℂ := hH.eigenvectorUnitary
      let ev : m → ℝ := hH.eigenvalues
      have hst : M = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
        simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
      have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      have hUU_unit : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      let uj (j : m) : Matrix m Unit ℂ := Matrix.of fun i _ => U i j
      have hsum_proj : (∑ j : m, uj j * (uj j)ᴴ) = 1 := by
        rw [← hUU_unit]
        ext a b
        simp [uj, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
      have hcfc_diag (d : ℝ) (hd : 0 < d) :
          cfc Real.log (d • M) =
            U * Matrix.diagonal (fun j => ((Real.log (d * ev j) : ℝ) : ℂ)) * Uᴴ := by
        have hM_d : d • M = U * Matrix.diagonal (fun j => ((d * ev j : ℝ) : ℂ)) * Uᴴ := by
          rw [hst]
          ext a b
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Function.comp_apply, Complex.real_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hkj : j = k
          · subst hkj
            simp only [↓reduceIte]
            change (d : ℂ) * (U a j * (ev j : ℂ)) * Uᴴ j b =
              U a j * (((d * ev j : ℝ) : ℂ)) * Uᴴ j b
            rw [Complex.ofReal_mul]
            ring
          · simp [hkj]
        have hcol (j : m) :
            cfc Real.log (d • M) * uj j =
              uj j * (Real.log (d * ev j) • (1 : Matrix Unit Unit ℂ)) := by
          have h1h : ((d * ev j) • (1 : Matrix Unit Unit ℂ)).IsHermitian := by
            rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
          have heig : (d • M) * uj j = uj j * ((d * ev j) • (1 : Matrix Unit Unit ℂ)) := by
            have hU_uj : Uᴴ * uj j = Matrix.of (fun k _ => if k = j then (1 : ℂ) else 0) := by
              ext k _
              have h := congr_fun₂ hU_unit k j
              simpa [uj, Matrix.mul_apply, Matrix.one_apply] using h
            have hdiag_uj :
                Matrix.diagonal (fun k => ((d * ev k : ℝ) : ℂ)) *
                    Matrix.of (fun k (_ : Unit) => if k = j then (1 : ℂ) else 0) =
                  Matrix.of (fun k _ => if k = j then ((d * ev j : ℝ) : ℂ) else 0) := by
              ext k _
              by_cases hkj : k = j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, hkj]
            rw [hM_d, Matrix.mul_assoc, hU_uj, Matrix.mul_assoc, hdiag_uj]
            ext a _
            simp [uj, Matrix.mul_apply, Complex.real_smul]
          have hcfc_j := (hM.smul hd.le).isHermitian.cfc_mul_eq_mul_cfc h1h heig Real.log
          have hcfc_scalar :
              cfc Real.log ((d * ev j) • (1 : Matrix Unit Unit ℂ)) =
                Real.log (d * ev j) • (1 : Matrix Unit Unit ℂ) := by
            have hsmul :
                (d * ev j) • (1 : Matrix Unit Unit ℂ) =
                  algebraMap ℝ (Matrix Unit Unit ℂ) (d * ev j) :=
              (Algebra.algebraMap_eq_smul_one _).symm
            rw [hsmul, cfc_algebraMap]
            exact Algebra.algebraMap_eq_smul_one (Real.log (d * ev j))
          rwa [hcfc_scalar] at hcfc_j
        calc cfc Real.log (d • M)
            = cfc Real.log (d • M) * (∑ j : m, uj j * (uj j)ᴴ) := by
                rw [hsum_proj, Matrix.mul_one]
          _ = ∑ j : m, (cfc Real.log (d • M) * uj j) * (uj j)ᴴ := by
                rw [Matrix.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_assoc]
          _ = ∑ j : m, uj j * (Real.log (d * ev j) • (1 : Matrix Unit Unit ℂ)) * (uj j)ᴴ := by
                refine Finset.sum_congr rfl fun j _ => by rw [hcol j]
          _ = U * Matrix.diagonal (fun j => ((Real.log (d * ev j) : ℝ) : ℂ)) * Uᴴ := by
                ext a b
                simp only [Matrix.sum_apply, Matrix.mul_apply, uj, Matrix.of_apply,
                  Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, conjTranspose_apply,
                  Fintype.sum_unique, Matrix.diagonal_apply, mul_ite, mul_zero,
                  Finset.sum_ite_eq', Finset.mem_univ, Complex.real_smul]
                refine Finset.sum_congr rfl fun j _ => by ring
      have hcfc_M :
          cfc Real.log M = U * Matrix.diagonal (fun j => ((Real.log (ev j) : ℝ) : ℂ)) * Uᴴ := by
        simpa only [one_smul, one_mul] using hcfc_diag 1 one_pos
      rw [hcfc_diag c hc, hcfc_M]
      let P : Matrix m m ℂ := Uᴴ * N * U
      have htr_diag (f : m → ℂ) :
          (N * (U * Matrix.diagonal f * Uᴴ)).trace = ∑ j : m, P j j * f j := by
        have hcyc := Matrix.trace_mul_comm (N * (U * Matrix.diagonal f)) Uᴴ
        have h1 :
            (N * (U * Matrix.diagonal f * Uᴴ)).trace = (P * Matrix.diagonal f).trace := by
          calc (N * (U * Matrix.diagonal f * Uᴴ)).trace
              = (Uᴴ * (N * (U * Matrix.diagonal f))).trace := by
                  simpa only [Matrix.mul_assoc] using hcyc
            _ = (P * Matrix.diagonal f).trace := by simp only [P, Matrix.mul_assoc]
        rw [h1]
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      have hP_tr : N.trace = ∑ j : m, P j j := by
        have h1 := htr_diag (fun _ => (1 : ℂ))
        simpa [Matrix.diagonal_one, hUU_unit] using h1
      rw [htr_diag, htr_diag, hP_tr, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hev : ev j = 0
      · have hMj : M *ᵥ (fun i => U i j) = 0 := by
          have hU_col : Uᴴ *ᵥ (fun i => U i j) = Pi.single j 1 := by
            ext k
            have h := congr_fun₂ hU_unit k j
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
              Pi.single_apply, eq_comm] using h
          rw [hst, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_col]
          have hd0 :
              Matrix.diagonal (RCLike.ofReal ∘ ev) *ᵥ Pi.single j (1 : ℂ) = 0 := by
            ext k
            by_cases hkj : k = j
            · subst hkj; simp [hev]
            · simp [hkj]
          rw [hd0, Matrix.mulVec_zero]
        have hNj : N *ᵥ (fun i => U i j) = 0 := hN_ker hMj
        have hPjj : P j j = 0 := by
          have h1 : P j j = star (fun i => U i j) ⬝ᵥ (N *ᵥ fun i => U i j) := by
            simp only [P, Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.mulVec,
              Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [h1, hNj, dotProduct_zero]
        simp [hPjj]
      · have hev_pos : 0 < ev j := lt_of_le_of_ne (hM.eigenvalues_nonneg j) (Ne.symm hev)
        rw [Real.log_mul hc.ne' hev_pos.ne', Complex.ofReal_add]
        ring
    rw [Matrix.relativeEntropy_of_ker_le hker', Matrix.relativeEntropy_of_ker_le hker,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rw [Matrix.mul_sub, smul_mul_assoc, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, hcfc_smul_mul p hp hρ.posSemidef le_rfl,
      hcfc_smul_mul q hq hσ.posSemidef hker, hρ.trace, mul_one, mul_one,
      Matrix.mul_sub, Matrix.trace_sub]
    change Complex.re ((p : ℂ) * ((ρ * cfc Real.log ρ).trace + (Real.log p : ℂ)) -
        (p : ℂ) * ((ρ * cfc Real.log σ).trace + (Real.log q : ℂ))) =
      p * Complex.re ((ρ * cfc Real.log ρ).trace - (ρ * cfc Real.log σ).trace) +
        p * Real.log (p / q)
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.sub_re,
      Real.log_div hp.ne' hq.ne']
    ring
  · have hker' : ¬ LinearMap.ker (q • σ).mulVecLin ≤ LinearMap.ker (p • ρ).mulVecLin :=
      mt hker_iff.mp hker
    rw [Matrix.relativeEntropy_of_not_ker_le hker', Matrix.relativeEntropy_of_not_ker_le hker,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr hp), EReal.top_add_coe]

/-- **Strong monotonicity of relative-entropy `ξ`-entanglement under selective `ξ-LOCC`
instruments**:
`\sum_\omega p_\omega(\rho) E_{\mathrm{rel},\xi}(\rho_\omega) \le E_{\mathrm{rel},\xi}(\rho)`
for every `ξ-LOCC` instrument `ℰ` and density matrix `ρ`. -/
theorem xiRelEntEntanglement_strong_monotonicity {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsXiLOCCInstrument α ξ ℰ)
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    ∑ ω : Ω, ℰ.prob ω ρ * xiRelEntEntanglement α ξ (ℰ.postState ω ρ) ≤
      xiRelEntEntanglement α ξ ρ := by
  classical
  obtain ⟨_, σ_star, hσ_star, hmin⟩ :=
    exists_isLeast_relEntInf (isCompact_xiSepStateSet α ξ)
      (xiSepStateSet_subset_fullStateSpace α ξ) hρ (exists_finite_relEnt_xiSep α ξ ρ)
  have hσdm := xiSepStateSet_subset_fullStateSpace α ξ hσ_star
  have hdp :=
    relativeEntropy_channel_le (instrumentFlagChannel ℰ) hρ.posSemidef hσdm.posSemidef
  rw [hmin, instrumentFlagChannel_apply, instrumentFlagChannel_apply,
    relativeEntropy_blockDiagonal _ _ (fun ω => ℰ.posSemidef_apply ω hρ.posSemidef)
      (fun ω => ℰ.posSemidef_apply ω hσdm.posSemidef)] at hdp
  let p : Ω → ℝ := fun ω => ℰ.prob ω ρ
  let q : Ω → ℝ := fun ω => ℰ.prob ω σ_star
  obtain ⟨hp_nn, hp_sum⟩ := ℰ.prob_nonneg_and_sum_eq_one hρ
  obtain ⟨hq_nn, hq_sum⟩ := ℰ.prob_nonneg_and_sum_eq_one hσdm
  have hterm_le (ω : Ω) :
      ((p ω * xiRelEntEntanglement α ξ (ℰ.postState ω ρ) + p ω * Real.log (p ω / q ω) : ℝ) :
          EReal) ≤
        Matrix.relativeEntropy (ℰ.apply ω ρ) (ℰ.apply ω σ_star) := by
    by_cases hp0 : p ω = 0
    · have happ0 : ℰ.apply ω ρ = 0 := ℰ.apply_eq_zero_of_prob_eq_zero ω hρ.posSemidef hp0
      rw [hp0, zero_mul, zero_mul, add_zero, EReal.coe_zero, happ0,
        Matrix.relativeEntropy_zero_left]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp_nn ω) (Ne.symm hp0)
      by_cases hq0 : q ω = 0
      · have hσ0 : ℰ.apply ω σ_star = 0 := ℰ.apply_eq_zero_of_prob_eq_zero ω hσdm.posSemidef hq0
        have hρ_ne0 : ℰ.apply ω ρ ≠ 0 := fun h => hp0 (by simp [p, QuantumInstrument.prob_def, h])
        have hker_not :
            ¬ LinearMap.ker (ℰ.apply ω σ_star).mulVecLin ≤
              LinearMap.ker (ℰ.apply ω ρ).mulVecLin := by
          rw [hσ0]
          intro hle
          apply hρ_ne0
          ext i j
          have hv : Pi.single j (1 : ℂ) ∈ LinearMap.ker (0 : H_L α).mulVecLin := by simp
          have h0 := hle hv
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h0
          have hi := congrFun h0 i
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
        rw [Matrix.relativeEntropy_of_not_ker_le hker_not]
        exact le_top
      · have hq_pos : 0 < q ω := lt_of_le_of_ne (hq_nn ω) (Ne.symm hq0)
        rw [(ℰ.isDensityMatrix_postState ω hρ).2, (ℰ.isDensityMatrix_postState ω hσdm).2,
          relativeEntropy_smul_density (ℰ.isDensityMatrix_postState ω hρ).1
            (ℰ.isDensityMatrix_postState ω hσdm).1 hp_pos hq_pos]
        rw [EReal.coe_add, EReal.coe_mul]
        refine add_le_add ?_ (le_refl ((p ω * Real.log (p ω / q ω) : ℝ) : EReal))
        refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr hp_pos.le)
        have hpost_σ_mem := hℰ.postState_mem_xiSepStateSet α ξ ω hσ_star
        cases hval :
            Matrix.relativeEntropy (ℰ.postState ω ρ) (ℰ.postState ω σ_star) using EReal.rec with
        | bot =>
          have hnn :=
            (ℰ.isDensityMatrix_postState ω hρ).1.relativeEntropy_nonneg
              (ℰ.isDensityMatrix_postState ω hσdm).1
          rw [hval] at hnn
          exact absurd hnn (not_le_of_gt EReal.bot_lt_zero)
        | top => exact le_top
        | coe d =>
          rw [EReal.coe_le_coe_iff]
          exact relEntInf_le_of_mem (xiSepStateSet_subset_fullStateSpace α ξ)
            (ℰ.isDensityMatrix_postState ω hρ).1 hpost_σ_mem hval
  have hkl_nonneg : 0 ≤ ∑ ω : Ω, p ω * Real.log (p ω / q ω) := by
    have hq_pos_of_p_pos (ω : Ω) (hpos : 0 < p ω) : 0 < q ω := by
      by_contra hq_le
      have hq0 : q ω = 0 := le_antisymm (not_lt.mp hq_le) (hq_nn ω)
      have hσ0 : ℰ.apply ω σ_star = 0 := ℰ.apply_eq_zero_of_prob_eq_zero ω hσdm.posSemidef hq0
      have hρ_ne0 : ℰ.apply ω ρ ≠ 0 :=
        fun h => hpos.ne' (by simp [p, QuantumInstrument.prob_def, h])
      have hker_not :
          ¬ LinearMap.ker (ℰ.apply ω σ_star).mulVecLin ≤
            LinearMap.ker (ℰ.apply ω ρ).mulVecLin := by
        rw [hσ0]
        intro hle
        apply hρ_ne0
        ext i j
        have hv : Pi.single j (1 : ℂ) ∈ LinearMap.ker (0 : H_L α).mulVecLin := by simp
        have h0 := hle hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h0
        have hi := congrFun h0 i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
      have htop_sum :
          ∑ ω' : Ω, Matrix.relativeEntropy (ℰ.apply ω' ρ) (ℰ.apply ω' σ_star) = ⊤ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω),
          Matrix.relativeEntropy_of_not_ker_le hker_not]
        have hrest_ne_bot :
            (∑ ω' ∈ Finset.univ.erase ω,
                Matrix.relativeEntropy (ℰ.apply ω' ρ) (ℰ.apply ω' σ_star)) ≠ ⊥ := by
          intro hbot
          have hge_sum :
              (∑ ω' ∈ Finset.univ.erase ω,
                  ((RCLike.re ((ℰ.apply ω' ρ).trace - (ℰ.apply ω' σ_star).trace) : ℝ) : EReal)) ≤
                ∑ ω' ∈ Finset.univ.erase ω,
                  Matrix.relativeEntropy (ℰ.apply ω' ρ) (ℰ.apply ω' σ_star) :=
            Finset.sum_le_sum fun ω' _ =>
              (ℰ.posSemidef_apply ω' hρ.posSemidef).re_trace_sub_trace_le_relativeEntropy
                (ℰ.posSemidef_apply ω' hσdm.posSemidef)
          have hcoe_sum :
              ∀ (s : Finset Ω) (f : Ω → ℝ),
                ((∑ x ∈ s, f x : ℝ) : EReal) = ∑ x ∈ s, (f x : EReal) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
          rw [← hcoe_sum, hbot] at hge_sum
          exact not_lt_of_ge hge_sum (EReal.bot_lt_coe _)
        exact EReal.top_add_of_ne_bot hrest_ne_bot
      rw [htop_sum] at hdp
      exact not_lt_of_ge hdp (EReal.coe_lt_top _)
    have hterm_ge (ω : Ω) : p ω - q ω ≤ p ω * Real.log (p ω / q ω) := by
      by_cases hp0 : p ω = 0
      · rw [hp0, zero_sub, zero_mul]
        linarith [hq_nn ω]
      · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp_nn ω) (Ne.symm hp0)
        have hq_pos : 0 < q ω := hq_pos_of_p_pos ω hp_pos
        have hlog_le : Real.log (q ω / p ω) ≤ q ω / p ω - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        have hneg_log : Real.log (p ω / q ω) = -Real.log (q ω / p ω) := by
          rw [← Real.log_inv, inv_div]
        have hmul := mul_le_mul_of_nonneg_left hlog_le hp_pos.le
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne'] at hmul
        rw [hneg_log, mul_neg]
        linarith
    calc (0 : ℝ) = (∑ ω : Ω, p ω) - (∑ ω : Ω, q ω) := by rw [hp_sum, hq_sum, sub_self]
      _ = ∑ ω : Ω, (p ω - q ω) := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ ω : Ω, p ω * Real.log (p ω / q ω) := Finset.sum_le_sum fun ω _ => hterm_ge ω
  have hsum_le :
      ((∑ ω : Ω, (p ω * xiRelEntEntanglement α ξ (ℰ.postState ω ρ) +
          p ω * Real.log (p ω / q ω)) : ℝ) : EReal) ≤
        (xiRelEntEntanglement α ξ ρ : EReal) := by
    have hcoe_sum :
        ∀ (s : Finset Ω) (f : Ω → ℝ), ((∑ x ∈ s, f x : ℝ) : EReal) = ∑ x ∈ s, (f x : EReal) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
    rw [hcoe_sum]
    exact (Finset.sum_le_sum fun ω _ => hterm_le ω).trans hdp
  rw [EReal.coe_le_coe_iff, Finset.sum_add_distrib] at hsum_le
  linarith

/-! ### Multipartite Monotonicity of Level I Relative-Entropy Measures (Eq. (6)) -/

/-- Level I multipartite monotonicity (Eq. (6a)): if `υ ≤ ξ` (`υ` refines `ξ`), then
`C_\xi(\rho) \le C_\upsilon(\rho)` and `xiRelEntEntanglement α ξ ρ ≤ xiRelEntEntanglement α υ ρ`. -/
theorem xiCorrelation_and_xiRelEntEntanglement_anti {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {υ ξ : SetPart L} (hle : υ ≤ ξ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiCorrelation α ξ ρ ≤ xiCorrelation α υ ρ ∧
      xiRelEntEntanglement α ξ ρ ≤ xiRelEntEntanglement α υ ρ :=
  ⟨relEntInf_mono_set (xiUncorrStateSet_mono α hle)
      (xiUncorrStateSet_subset_fullStateSpace α ξ) hρ (exists_finite_relEnt_xiUncorr α υ ρ),
    relEntInf_mono_set (xiSepStateSet_mono α hle)
      (xiSepStateSet_subset_fullStateSpace α ξ) hρ (exists_finite_relEnt_xiSep α υ ρ)⟩

/-- For `ξ = ⊤` (trivial single-block partition `{L}`), both `C_\top(\rho)` and
`xiRelEntEntanglement α ⊤ ρ` vanish for every density matrix `ρ`. -/
theorem xiCorrelation_and_xiRelEntEntanglement_top {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiCorrelation α ⊤ ρ = 0 ∧ xiRelEntEntanglement α ⊤ ρ = 0 :=
  ⟨(xiCorrelation_eq_zero_iff α ⊤ hρ).mpr (by rw [xiUncorrStateSet_top]; exact hρ),
    (xiRelEntEntanglement_eq_zero_iff α ⊤ hρ).mpr (by rw [xiSepStateSet_top]; exact hρ)⟩

end LevelI

end Papers.arxiv_1906_10798


