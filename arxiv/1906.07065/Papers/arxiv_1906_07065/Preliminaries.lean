module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Abolghasemi, Y. Tolooei, Z.
   Moosavianfard, "Invertibility of generalized g-frame multipliers in Hilbert spaces",
   arXiv:1906.07065, https://arxiv.org/abs/1906.07065v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import PaperLib.Analysis.GeneralizedFrame.Defs
public import PaperLib.Analysis.GeneralizedFrame.DualCascade
public import PaperLib.Analysis.GeneralizedFrame.InducedFamily
public import PaperLib.Analysis.GeneralizedFrame.Operators
public import PaperLib.Analysis.GeneralizedFrame.Parameterization
public import PaperLib.Analysis.GeneralizedFrame.Shift
public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Preliminaries on Generalized g-Frame Multipliers

Foundational operator-theoretic infrastructure for generalized g-Bessel and g-frame multipliers
on Hilbert spaces under standard Lean axioms, formalizing Section 1 and the introductory
constructions and structural lemmas of Section 2 of Abolghasemi, Tolooei, and Moosavianfard
(`arXiv:1906.07065v1`).

Given a Hilbert space `H` over an `RCLike` scalar field `𝕜` and dependent Hilbert spaces
`K : ι → Type*`, we reuse `InnerProductSpace.gSynthesisCLM`, `InnerProductSpace.gAnalysisCLM`,
`InnerProductSpace.gFrameCLM`, `InnerProductSpace.gMixedFrameCLM`, and
`InnerProductSpace.canonicalDualGFrame` from `PaperLib.Analysis.GeneralizedFrame`, and develop:

1. Surjectivity characterization of g-frames via `gSynthesisCLM`
   (`isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM`), generalized g-Bessel multipliers
   $M_{U, \Lambda, \Gamma} = T_\Lambda U T_\Gamma^*$ (`gMultiplierCLM`), their adjoint, linearity,
   norm bounds, and block-matrix expansion via $u_{i j} = \pi_i U \iota_j$ (`lpBlockEntry`).
2. Uniformly bounded fiberwise operator families (`IsUniformlyBoundedFamily`), block-diagonal
   symbols $D_u = \mathrm{diag}\{u_i\}_{i \in I}$ (`diagSymbolCLM`), and $\ell^\infty$-scalar
   weights (`scalarSymbolFamily`).
3. Semi-normalized block-diagonal symbols (`invSymbolFamily`, `IsSemiNormalizedSymbol`), their
   invertibility equivalence on `lp K 2`, and fiberwise symbol compositions (`symbolComp`).
4. Necessary g-frame conditions for multiplier invertibility, infinite families of non-injective
   symbols `kerPerturbedInvSymbol` yielding the identity multiplier under nontrivial synthesis
   kernels, and sharpness / counterexample results when synthesis kernels are trivial.
5. Optimal g-frame bounds (`optimalUpperGFrameBound`, `optimalLowerGFrameBound`), $Q$-equivalence
   of g-frames (`AreQEquivalentGFrames`, `AreEquivalentGFrames`), and g-Riesz basis synthesis
   bijectivity and bound equivalence.

## Main declarations

- Synthesis surjectivity, multipliers, and blocks (`Papers.arxiv_1906_07065`):
  `isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM`, `gMultiplierCLM`, `adjoint_gMultiplierCLM`,
  `opNorm_gMultiplierCLM_le`, `lpBlockEntry`, `hasSum_lpBlockEntry_coord`,
  `hasSum_lpBlockEntry_gAnalysisCLM`, `hasSum_gMultiplierCLM_blocks`.
- Block-diagonal and scalar symbols (`Papers.arxiv_1906_07065`): `IsUniformlyBoundedFamily`,
  `diagSymbolCLM`, `diagSymbolCLM_eq_mapCLM`, `adjoint_diagSymbolCLM`, `norm_diagSymbolCLM`,
  `diagSymbolCLM_inj`, `hasSum_gMultiplierCLM_diagSymbolCLM`, `scalarSymbolFamily`,
  `hasSum_gMultiplierCLM_scalarSymbolFamily`.
- Semi-normalized symbols and compositions (`Papers.arxiv_1906_07065`): `invSymbolFamily`,
  `IsSemiNormalizedSymbol`, `isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM`,
  `diagSymbolCLM_invSymbolFamily_eq_ringInverse`, `symbolComp`, `isGBesselWithBound_symbolComp`,
  `gAnalysisCLM_symbolComp`, `gSynthesisCLM_symbolComp`, `gSynthesisCLM_symbolComp_adjoint`,
  `gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right`,
  `gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_left`,
  `IsSemiNormalizedSymbol.isGFrame_symbolComp_iff`.
- Introductory invertibility properties and sharpness (`Papers.arxiv_1906_07065`):
  `isGFrame_of_isUnit_gMultiplierCLM`, `isGFrame_all_of_isUnit_gMultiplierCLM_diagSymbolCLM`,
  `kerPerturbedInvSymbol`, `gMultiplierCLM_kerPerturbedInvSymbol`,
  `exists_infinite_nonInjective_kerPerturbedInvSymbol`,
  `injective_of_isUnit_gMultiplierCLM_of_ker_eq_bot`,
  `subsingleton_range_kerPerturbedInvSymbol_of_ker_eq_bot`,
  `exists_counterexample_intro_kerPerturbedInvSymbol`.
- Optimal bounds, $Q$-equivalence, and g-Riesz bijectivity (`Papers.arxiv_1906_07065`):
  `optimalUpperGFrameBound`, `optimalUpperGFrameBound_eq_opNorm_gFrameCLM`,
  `optimalLowerGFrameBound`, `optimalLowerGFrameBound_eq_inv_opNorm_ringInverse`,
  `isGFrameWithBounds_optimalBounds`, `inv_optimalLowerGFrameBound_eq_sInf`,
  `AreQEquivalentGFrames`, `AreEquivalentGFrames`, `isGFrame_comp_isUnit_iff`,
  `isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM`,
  `isGRieszBasis_iff_isGBessel_and_bijective_gAnalysisCLM`,
  `isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds`.

## Source correspondence

From `main.tex` (`arXiv:1906.07065v1`):

- Section 1, lines 128–152 (Eq. , line 145): reused from
  `PaperLib.Analysis.GeneralizedFrame`, together with
  `isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM`.
- Section 1, lines 154–168 (Eq. ): `gMultiplierCLM`, `lpBlockEntry`,
  `hasSum_gMultiplierCLM_blocks`.
- Section 1, lines 169–177 (Eq. ): `IsUniformlyBoundedFamily`, `diagSymbolCLM`,
  `hasSum_gMultiplierCLM_diagSymbolCLM`, `scalarSymbolFamily`,
  `hasSum_gMultiplierCLM_scalarSymbolFamily`.
- Section 2, lines 197–212: `invSymbolFamily`, `IsSemiNormalizedSymbol`,
  `isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM`, `symbolComp`,
  `isGFrame_of_isUnit_gMultiplierCLM`, `isGFrame_all_of_isUnit_gMultiplierCLM_diagSymbolCLM`,
  `kerPerturbedInvSymbol`, `gMultiplierCLM_kerPerturbedInvSymbol`,
  `exists_infinite_nonInjective_kerPerturbedInvSymbol`,
  `injective_of_isUnit_gMultiplierCLM_of_ker_eq_bot`,
  `subsingleton_range_kerPerturbedInvSymbol_of_ker_eq_bot`,
  `exists_counterexample_intro_kerPerturbedInvSymbol`.
- Section 2, supporting lemmas for Propositions 2.1 and 2.3 and Theorems 2.4 and 2.6 (including
  Eq. , line 252): `optimalUpperGFrameBound`, `optimalLowerGFrameBound`,
  `inv_optimalLowerGFrameBound_eq_sInf`, `AreQEquivalentGFrames`, `AreEquivalentGFrames`,
  `isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM`,
  `isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds`.

## Formalization Notes

- Section 2, lines 199–205 (`arXiv:1906.07065v1`): the introductory remark that for arbitrary
  g-frames $\Lambda$ and $\Gamma$ setting
  $U = T_\Lambda^* S_\Lambda^{-1} S_\Gamma^{-1} T_\Gamma + P_{\ker(T_\Lambda)} R$ always produces
  infinitely many non-injective symbols $U$ with invertible $M_{U, \Lambda, \Gamma}$ requires
  $\mathcal{H} \neq \{0\}$, $\ker(T_\Lambda) \neq \{0\}$, and $\ker(T_\Gamma) \neq \{0\}$
  (`exists_infinite_nonInjective_kerPerturbedInvSymbol`); when $\ker(T_\Gamma) = \{0\}$ every $U$
  with invertible $M_{U, \Lambda, \Gamma}$ is injective, and when $\ker(T_\Lambda) = \{0\}$ the
  family $U(R)$ reduces to a single operator (`injective_of_isUnit_gMultiplierCLM_of_ker_eq_bot`,
  `subsingleton_range_kerPerturbedInvSymbol_of_ker_eq_bot`, and the standing-assumption
  counterexample `exists_counterexample_intro_kerPerturbedInvSymbol` over $\mathcal{H} = \mathbb{C}$
  and $I = \{0\} \subseteq \mathbb{Z}$).
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_1906_07065

/-! ### 1. Generalized g-Bessel Multipliers and Block Matrix Entries -/

section BlockEntries

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]

/-- The `(i, j)` block-matrix entry $u_{i j} = \pi_i U \iota_j : K_j \to K_i$ of a bounded operator
`U : lp K 2 →L[𝕜] lp K 2` on the Hilbert direct sum. -/
noncomputable def lpBlockEntry (U : lp K 2 →L[𝕜] lp K 2) (i j : ι) : K j →L[𝕜] K i :=
  (lp.evalCLM 𝕜 K 2 i).comp (U.comp (lpFiberInclusion 𝕜 K j).toContinuousLinearMap)

/-- Definitional equation for `lpBlockEntry`. -/
theorem lpBlockEntry_def (U : lp K 2 →L[𝕜] lp K 2) (i j : ι) : lpBlockEntry U i j =
    (lp.evalCLM 𝕜 K 2 i).comp (U.comp (lpFiberInclusion 𝕜 K j).toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `lpBlockEntry`. -/
@[simp, grind =] theorem lpBlockEntry_apply (U : lp K 2 →L[𝕜] lp K 2) (i j : ι) (x : K j) :
    lpBlockEntry U i j x = U (lpFiberInclusion 𝕜 K j x) i := by rfl

/-- Operator-norm bound `‖lpBlockEntry U i j‖ ≤ ‖U‖` for every block `(i, j)`. -/
theorem opNorm_lpBlockEntry_le (U : lp K 2 →L[𝕜] lp K 2) (i j : ι) :
    ‖lpBlockEntry U i j‖ ≤ ‖U‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun x ↦ ?_
  calc ‖lpBlockEntry U i j x‖
      ≤ ‖U (lpFiberInclusion 𝕜 K j x)‖ := lp.norm_apply_le_norm (by norm_num) _ i
    _ ≤ ‖U‖ * ‖lpFiberInclusion 𝕜 K j x‖ := U.le_opNorm _
    _ = ‖U‖ * ‖x‖ := by rw [(lpFiberInclusion 𝕜 K j).norm_map]

/-- Unconditional coordinate expansion `HasSum (fun j ↦ lpBlockEntry U i j (c j)) (U c i)`. -/
theorem hasSum_lpBlockEntry_coord (U : lp K 2 →L[𝕜] lp K 2) (i : ι)
    (c : lp K 2) : HasSum (fun j ↦ lpBlockEntry U i j (c j)) (U c i) := by
  classical
  have hs := lp.hasSum_single (E := K) (p := 2) ENNReal.ofNat_ne_top c
  simpa [lpBlockEntry_apply, lpFiberInclusion_apply] using
    ((lp.evalCLM 𝕜 K 2 i).comp U).hasSum hs

/-- Unconditional coordinate expansion of `U (gAnalysisCLM Γ x) i` for a g-Bessel family `Γ`. -/
theorem hasSum_lpBlockEntry_gAnalysisCLM (U : lp K 2 →L[𝕜] lp K 2)
    {Γ : ∀ i : ι, H →L[𝕜] K i} (hΓ : IsGBessel Γ) (i : ι) (x : H) :
    HasSum (fun j ↦ lpBlockEntry U i j (Γ j x)) (U (gAnalysisCLM Γ x) i) := by
  simpa [gAnalysisCLM_apply hΓ] using hasSum_lpBlockEntry_coord U i (gAnalysisCLM Γ x)

end BlockEntries

section MultiplierCLM

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- Surjectivity characterization of g-frames via `gSynthesisCLM`: a fiberwise operator family `Λ`
is a g-frame if and only if `Λ` is g-Bessel and `gSynthesisCLM Λ` is surjective. -/
theorem isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM
    {Λ : ∀ i : ι, H →L[𝕜] K i} :
    IsGFrame Λ ↔ IsGBessel Λ ∧ Function.Surjective (gSynthesisCLM Λ) := by
  refine ⟨fun hΛ ↦ ⟨hΛ.isGBessel, fun x ↦ ⟨gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) x), ?_⟩⟩, ?_⟩
  · rw [← gFrameCLM_apply, ← comp_apply, gFrameCLM_comp_ringInverse hΛ, one_apply_eq_self]
  · rintro ⟨hBess, hsurj⟩
    have hrng : (ContinuousLinearMap.id 𝕜 H).range ≤ (gSynthesisCLM Λ).range := by
      rintro _ ⟨y, rfl⟩; exact hsurj y
    obtain ⟨c, -, hc⟩ := ((ContinuousLinearMap.id 𝕜 H).range_le_iff_exists_adjoint_norm_le
      (gSynthesisCLM Λ)).mp hrng
    obtain ⟨B₀, hB₀⟩ := isGBessel_iff.mp hBess
    let c' : ℝ := max c 1
    have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB : IsGBesselWithBound Λ (max B₀ (c' ^ 2)⁻¹) := hB₀.mono (le_max_left _ _)
    refine isGFrame_iff.mpr ⟨(c' ^ 2)⁻¹, max B₀ (c' ^ 2)⁻¹, isGFrameWithBounds_iff.mpr
      ⟨inv_pos.mpr (sq_pos_of_pos hc'_pos), le_max_right _ _,
        fun x ↦ ⟨hB.summable x, (inv_mul_le_iff₀ (sq_pos_of_pos hc'_pos)).mpr ?_, hB.tsum_le x⟩⟩⟩
    have hx : ‖x‖ ≤ c' * ‖gAnalysisCLM Λ x‖ := by
      have h1 := hc x
      rw [adjoint_id, id_apply, adjoint_gSynthesisCLM] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [← norm_gAnalysisCLM_apply_sq hBess, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2

/-- The generalized g-Bessel multiplier $M_{U, \Lambda, \Gamma} = T_\Lambda U T_\Gamma^*$
associated with a bounded symbol `U : lp K 2 →L[𝕜] lp K 2` and families `Λ`, `Γ`. -/
noncomputable def gMultiplierCLM (U : lp K 2 →L[𝕜] lp K 2)
    (Λ Γ : ∀ i : ι, H →L[𝕜] K i) : H →L[𝕜] H :=
  (gSynthesisCLM Λ).comp (U.comp (gAnalysisCLM Γ))

/-- Definitional equation for `gMultiplierCLM`. -/
theorem gMultiplierCLM_def (U : lp K 2 →L[𝕜] lp K 2) (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    gMultiplierCLM U Λ Γ = (gSynthesisCLM Λ).comp (U.comp (gAnalysisCLM Γ)) := by rfl

/-- Pointwise evaluation of `gMultiplierCLM`. -/
@[simp, grind =] theorem gMultiplierCLM_apply (U : lp K 2 →L[𝕜] lp K 2)
    (Λ Γ : ∀ i : ι, H →L[𝕜] K i) (x : H) :
    gMultiplierCLM U Λ Γ x = gSynthesisCLM Λ (U (gAnalysisCLM Γ x)) := by rfl

/-- The Hilbert-space adjoint of `gMultiplierCLM U Λ Γ` is `gMultiplierCLM U.adjoint Γ Λ`. -/
@[simp] theorem adjoint_gMultiplierCLM (U : lp K 2 →L[𝕜] lp K 2) (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    (gMultiplierCLM U Λ Γ).adjoint = gMultiplierCLM U.adjoint Γ Λ := by
  rw [gMultiplierCLM_def, adjoint_comp, adjoint_comp, adjoint_gSynthesisCLM, ← gSynthesisCLM_def,
    comp_assoc, gMultiplierCLM_def]

/-- With the identity symbol `ContinuousLinearMap.id 𝕜 (lp K 2)`, `gMultiplierCLM` equals
`gMixedFrameCLM Λ Γ`. -/
@[simp] theorem gMultiplierCLM_id (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    gMultiplierCLM (ContinuousLinearMap.id 𝕜 (lp K 2)) Λ Γ = gMixedFrameCLM Λ Γ := by
  rw [gMultiplierCLM_def, id_comp, gMixedFrameCLM_def]

/-- With the multiplicative identity `1`, `gMultiplierCLM` equals `gMixedFrameCLM Λ Γ`. -/
@[simp] theorem gMultiplierCLM_one (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    gMultiplierCLM 1 Λ Γ = gMixedFrameCLM Λ Γ := gMultiplierCLM_id Λ Γ

/-- With the zero symbol, `gMultiplierCLM` vanishes. -/
@[simp] theorem gMultiplierCLM_zero_left (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    gMultiplierCLM 0 Λ Γ = 0 := by
  rw [gMultiplierCLM_def, zero_comp, comp_zero]

/-- Additivity of `gMultiplierCLM` in the symbol `U`. -/
theorem gMultiplierCLM_add_left (U₁ U₂ : lp K 2 →L[𝕜] lp K 2) (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    gMultiplierCLM (U₁ + U₂) Λ Γ = gMultiplierCLM U₁ Λ Γ + gMultiplierCLM U₂ Λ Γ := by
  rw [gMultiplierCLM_def, add_comp, comp_add, gMultiplierCLM_def, gMultiplierCLM_def]

/-- Subtraction linearity of `gMultiplierCLM` in the symbol `U`. -/
theorem gMultiplierCLM_sub_left (U₁ U₂ : lp K 2 →L[𝕜] lp K 2) (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    gMultiplierCLM (U₁ - U₂) Λ Γ = gMultiplierCLM U₁ Λ Γ - gMultiplierCLM U₂ Λ Γ := by
  rw [gMultiplierCLM_def, sub_comp, comp_sub, gMultiplierCLM_def, gMultiplierCLM_def]

/-- Scalar homogeneity of `gMultiplierCLM` in the symbol `U`. -/
theorem gMultiplierCLM_smul_left (c : 𝕜) (U : lp K 2 →L[𝕜] lp K 2)
    (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    gMultiplierCLM (c • U) Λ Γ = c • gMultiplierCLM U Λ Γ := by
  rw [gMultiplierCLM_def, smul_comp, comp_smul, gMultiplierCLM_def]

/-- Operator-norm bound `‖gMultiplierCLM U Λ Γ‖ ≤ √(B₁ * B₂) * ‖U‖` for `B₁`- and `B₂`-g-Bessel
families `Λ` and `Γ`. -/
theorem opNorm_gMultiplierCLM_le (U : lp K 2 →L[𝕜] lp K 2)
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} {B₁ B₂ : ℝ}
    (hΛ : IsGBesselWithBound Λ B₁) (hΓ : IsGBesselWithBound Γ B₂) :
    ‖gMultiplierCLM U Λ Γ‖ ≤ Real.sqrt (B₁ * B₂) * ‖U‖ := by
  calc ‖gMultiplierCLM U Λ Γ‖
      ≤ ‖gSynthesisCLM Λ‖ * ‖U.comp (gAnalysisCLM Γ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖gSynthesisCLM Λ‖ * (‖U‖ * ‖gAnalysisCLM Γ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ Real.sqrt B₁ * (‖U‖ * Real.sqrt B₂) :=
        mul_le_mul hΛ.opNorm_gSynthesisCLM_le
          (mul_le_mul_of_nonneg_left hΓ.opNorm_gAnalysisCLM_le (norm_nonneg U))
          (mul_nonneg (norm_nonneg U) (norm_nonneg _)) (Real.sqrt_nonneg B₁)
    _ = (Real.sqrt B₁ * Real.sqrt B₂) * ‖U‖ := by ring
    _ = Real.sqrt (B₁ * B₂) * ‖U‖ := by rw [Real.sqrt_mul hΛ.nonneg]

/-- Iterated block-matrix series representation of `gMultiplierCLM U Λ Γ x` for g-Bessel families
`Λ` and `Γ`. -/
theorem hasSum_gMultiplierCLM_blocks (U : lp K 2 →L[𝕜] lp K 2)
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGBessel Λ) (hΓ : IsGBessel Γ) (x : H) :
    (∀ i : ι, Summable (fun j ↦ lpBlockEntry U i j (Γ j x))) ∧
      HasSum (fun i ↦ (Λ i).adjoint (∑' j, lpBlockEntry U i j (Γ j x)))
        (gMultiplierCLM U Λ Γ x) := by
  have hcoord : ∀ i : ι, HasSum (fun j ↦ lpBlockEntry U i j (Γ j x))
      (U (gAnalysisCLM Γ x) i) := fun i ↦ hasSum_lpBlockEntry_gAnalysisCLM U hΓ i x
  refine ⟨fun i ↦ (hcoord i).summable, ?_⟩
  have hsyn := hasSum_gSynthesisCLM hΛ (U (gAnalysisCLM Γ x))
  simpa only [(hcoord _).tsum_eq, gMultiplierCLM_apply] using hsyn

end MultiplierCLM

/-! ### 2. Block-Diagonal Symbols and Scalar Weights -/

section DiagSymbolBasic

variable {𝕜 ι : Type*} [RCLike 𝕜]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]

/-- A fiberwise operator family `u : ∀ i : ι, K i →L[𝕜] K i` is uniformly bounded if there exists
`C ≥ 0` bounding every operator norm `‖u i‖`. -/
def IsUniformlyBoundedFamily (u : ∀ i : ι, K i →L[𝕜] K i) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖u i‖ ≤ C

/-- Definitional equation for `IsUniformlyBoundedFamily`. -/
theorem isUniformlyBoundedFamily_def (u : ∀ i : ι, K i →L[𝕜] K i) :
    IsUniformlyBoundedFamily u = ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖u i‖ ≤ C := by rfl

/-- Characterization of `IsUniformlyBoundedFamily`. -/
@[simp, grind =] theorem isUniformlyBoundedFamily_iff {u : ∀ i : ι, K i →L[𝕜] K i} :
    IsUniformlyBoundedFamily u ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖u i‖ ≤ C := by rfl

/-- The fiberwise identity family `i ↦ ContinuousLinearMap.id 𝕜 (K i)` is uniformly bounded. -/
theorem isUniformlyBoundedFamily_id :
    IsUniformlyBoundedFamily (fun i : ι ↦ ContinuousLinearMap.id 𝕜 (K i)) :=
  ⟨1, zero_le_one, fun _ ↦ ContinuousLinearMap.norm_id_le⟩

/-- The fiberwise zero family is uniformly bounded. -/
theorem isUniformlyBoundedFamily_zero :
    IsUniformlyBoundedFamily (fun i : ι ↦ (0 : K i →L[𝕜] K i)) :=
  ⟨0, le_rfl, fun _ ↦ by simp⟩

/-- Closure of `IsUniformlyBoundedFamily` under fiberwise Hilbert-space adjoints. -/
theorem IsUniformlyBoundedFamily.adjoint [∀ i, CompleteSpace (K i)] {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) : IsUniformlyBoundedFamily (fun i ↦ (u i).adjoint) := by
  obtain ⟨C, hC, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  exact ⟨C, hC, fun i ↦ by rw [LinearIsometryEquiv.norm_map]; exact huC i⟩

/-- A fiberwise family of adjoints is uniformly bounded if and only if the original family is. -/
theorem isUniformlyBoundedFamily_adjoint_iff [∀ i, CompleteSpace (K i)]
    {u : ∀ i : ι, K i →L[𝕜] K i} :
    IsUniformlyBoundedFamily (fun i ↦ (u i).adjoint) ↔ IsUniformlyBoundedFamily u :=
  ⟨fun h ↦ by simpa using h.adjoint, IsUniformlyBoundedFamily.adjoint⟩

/-- Closure of `IsUniformlyBoundedFamily` under fiberwise operator composition. -/
theorem IsUniformlyBoundedFamily.comp {u v : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hv : IsUniformlyBoundedFamily v) :
    IsUniformlyBoundedFamily (fun i ↦ (u i).comp (v i)) := by
  obtain ⟨Cu, hCu, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  obtain ⟨Cv, hCv, hvC⟩ := isUniformlyBoundedFamily_iff.mp hv
  exact ⟨Cu * Cv, mul_nonneg hCu hCv, fun i ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (huC i) (hvC i) (norm_nonneg _) hCu)⟩

/-- Closure of `IsUniformlyBoundedFamily` under fiberwise addition. -/
theorem IsUniformlyBoundedFamily.add {u v : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hv : IsUniformlyBoundedFamily v) :
    IsUniformlyBoundedFamily (fun i ↦ u i + v i) := by
  obtain ⟨Cu, hCu, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  obtain ⟨Cv, hCv, hvC⟩ := isUniformlyBoundedFamily_iff.mp hv
  exact ⟨Cu + Cv, add_nonneg hCu hCv, fun i ↦ (norm_add_le _ _).trans (add_le_add (huC i) (hvC i))⟩

/-- Closure of `IsUniformlyBoundedFamily` under fiberwise subtraction. -/
theorem IsUniformlyBoundedFamily.sub {u v : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hv : IsUniformlyBoundedFamily v) :
    IsUniformlyBoundedFamily (fun i ↦ u i - v i) := by
  obtain ⟨Cu, hCu, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  obtain ⟨Cv, hCv, hvC⟩ := isUniformlyBoundedFamily_iff.mp hv
  exact ⟨Cu + Cv, add_nonneg hCu hCv, fun i ↦ (norm_sub_le _ _).trans (add_le_add (huC i) (hvC i))⟩

/-- Closure of `IsUniformlyBoundedFamily` under scalar multiplication. -/
theorem IsUniformlyBoundedFamily.smul (c : 𝕜) {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) : IsUniformlyBoundedFamily (fun i ↦ c • u i) := by
  obtain ⟨C, hC, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun i ↦ ?_⟩
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (huC i) (norm_nonneg c)

/-- The block-diagonal symbol operator $D_u = \mathrm{diag}\{u_i\}_{i \in I}$ on `lp K 2`, acting
coordinatewise via `lp.mapCLM 2 u` when `u` is uniformly bounded and equal to `0` otherwise. -/
noncomputable def diagSymbolCLM (u : ∀ i : ι, K i →L[𝕜] K i) : lp K 2 →L[𝕜] lp K 2 := by
  classical
  exact if hu : IsUniformlyBoundedFamily u then
    lp.mapCLM 2 u (isUniformlyBoundedFamily_iff.mp hu).choose_spec.1
      (isUniformlyBoundedFamily_iff.mp hu).choose_spec.2
  else 0

/-- Definitional characterization of `diagSymbolCLM`. -/
theorem diagSymbolCLM_def (u : ∀ i : ι, K i →L[𝕜] K i)
    [Decidable (IsUniformlyBoundedFamily u)] :
    diagSymbolCLM u = if hu : IsUniformlyBoundedFamily u then
      lp.mapCLM 2 u (isUniformlyBoundedFamily_iff.mp hu).choose_spec.1
        (isUniformlyBoundedFamily_iff.mp hu).choose_spec.2
    else 0 := by
  classical
  simp only [diagSymbolCLM]
  split_ifs <;> rfl

/-- Independence of `diagSymbolCLM u` from the chosen uniform norm bound `C`. -/
theorem diagSymbolCLM_eq_mapCLM {u : ∀ i : ι, K i →L[𝕜] K i} {C : ℝ} (hC : 0 ≤ C)
    (huC : ∀ i, ‖u i‖ ≤ C) : diagSymbolCLM u = lp.mapCLM 2 u hC huC := by
  classical
  have hu : IsUniformlyBoundedFamily u := ⟨C, hC, huC⟩
  rw [diagSymbolCLM_def, dite_eq_left_of_eq_true (eq_true hu)]
  exact lp.mapCLM_congr rfl (isUniformlyBoundedFamily_iff.mp hu).choose_spec.1
    (isUniformlyBoundedFamily_iff.mp hu).choose_spec.2 hC huC

/-- Coordinatewise action `(diagSymbolCLM u c) i = u i (c i)` for uniformly bounded `u`. -/
theorem diagSymbolCLM_apply {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (c : lp K 2) (i : ι) :
    diagSymbolCLM u c i = u i (c i) := by
  obtain ⟨C, hC, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  rw [diagSymbolCLM_eq_mapCLM hC huC]; simp

/-- Outside the uniformly bounded regime, `diagSymbolCLM u` vanishes identically. -/
theorem diagSymbolCLM_of_not_isUniformlyBoundedFamily {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : ¬ IsUniformlyBoundedFamily u) : diagSymbolCLM u = 0 := by
  classical
  rw [diagSymbolCLM_def, dite_eq_right_of_eq_false (eq_false hu)]

/-- Action of `diagSymbolCLM u` on single-coordinate vectors `lp.single 2 i x`. -/
theorem diagSymbolCLM_single [DecidableEq ι] {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (i : ι) (x : K i) :
    diagSymbolCLM u (lp.single 2 i x) = lp.single 2 i (u i x) := by
  obtain ⟨C, hC, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  rw [diagSymbolCLM_eq_mapCLM hC huC, lp.mapCLM_single]

/-- Action of `diagSymbolCLM u` on the isometric fiber inclusion `lpFiberInclusion 𝕜 K i x`. -/
theorem diagSymbolCLM_lpFiberInclusion {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (i : ι) (x : K i) :
    diagSymbolCLM u (lpFiberInclusion 𝕜 K i x) = lpFiberInclusion 𝕜 K i (u i x) := by
  classical
  simp [diagSymbolCLM_single hu]

/-- The `(i, i)` block entry of `diagSymbolCLM u` recovers `u i`. -/
theorem lpBlockEntry_diagSymbolCLM_self {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (i : ι) :
    lpBlockEntry (diagSymbolCLM u) i i = u i := by
  ext x; rw [lpBlockEntry_apply, diagSymbolCLM_apply hu, lpFiberInclusion_apply_self]

/-- Off-diagonal block entries `(i, j)` (`i ≠ j`) of `diagSymbolCLM u` vanish identically. -/
@[simp] theorem lpBlockEntry_diagSymbolCLM_ne {u : ∀ i : ι, K i →L[𝕜] K i} {i j : ι}
    (hij : i ≠ j) : lpBlockEntry (diagSymbolCLM u) i j = 0 := by
  by_cases hu : IsUniformlyBoundedFamily u
  · ext x
    rw [lpBlockEntry_apply, diagSymbolCLM_apply hu, lpFiberInclusion_apply_ne j x hij, map_zero,
      zero_apply]
  · rw [diagSymbolCLM_of_not_isUniformlyBoundedFamily hu]; ext x; simp

/-- The block-diagonal operator of the identity family is the identity on `lp K 2`. -/
@[simp] theorem diagSymbolCLM_id :
    diagSymbolCLM (fun i : ι ↦ ContinuousLinearMap.id 𝕜 (K i)) =
      ContinuousLinearMap.id 𝕜 (lp K 2) := by
  rw [diagSymbolCLM_eq_mapCLM zero_le_one (fun _ ↦ ContinuousLinearMap.norm_id_le), lp.mapCLM_id]

/-- Multiplicativity of `diagSymbolCLM` under fiberwise composition of uniformly bounded
families. -/
theorem diagSymbolCLM_comp {u v : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hv : IsUniformlyBoundedFamily v) :
    diagSymbolCLM (fun i ↦ (u i).comp (v i)) = (diagSymbolCLM u).comp (diagSymbolCLM v) := by
  obtain ⟨Cu, hCu, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  obtain ⟨Cv, hCv, hvC⟩ := isUniformlyBoundedFamily_iff.mp hv
  have huv : ∀ i, ‖(u i).comp (v i)‖ ≤ Cu * Cv := fun i ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (huC i) (hvC i) (norm_nonneg _) hCu)
  rw [diagSymbolCLM_eq_mapCLM hCu huC, diagSymbolCLM_eq_mapCLM hCv hvC,
    diagSymbolCLM_eq_mapCLM (mul_nonneg hCu hCv) huv]
  exact lp.mapCLM_comp u v hCu huC hCv hvC (mul_nonneg hCu hCv) huv

/-- Compatibility of `diagSymbolCLM` with Hilbert-space adjoints:
`(diagSymbolCLM u).adjoint = diagSymbolCLM (fun i ↦ (u i).adjoint)`. -/
@[simp] theorem adjoint_diagSymbolCLM [∀ i, CompleteSpace (K i)] (u : ∀ i : ι, K i →L[𝕜] K i) :
    (diagSymbolCLM u).adjoint = diagSymbolCLM (fun i ↦ (u i).adjoint) := by
  by_cases hu : IsUniformlyBoundedFamily u
  · obtain ⟨C, hC, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
    have huC' : ∀ i, ‖(u i).adjoint‖ ≤ C := fun i ↦ by
      rw [LinearIsometryEquiv.norm_map]; exact huC i
    rw [diagSymbolCLM_eq_mapCLM hC huC, diagSymbolCLM_eq_mapCLM hC huC']
    exact lp.adjoint_mapCLM u hC huC hC huC'
  · have hu' : ¬ IsUniformlyBoundedFamily (fun i ↦ (u i).adjoint) := by
      rwa [isUniformlyBoundedFamily_adjoint_iff]
    rw [diagSymbolCLM_of_not_isUniformlyBoundedFamily hu,
      diagSymbolCLM_of_not_isUniformlyBoundedFamily hu', map_zero]

/-- Each fiber operator norm is bounded by `‖diagSymbolCLM u‖` for uniformly bounded `u`. -/
theorem norm_le_norm_diagSymbolCLM {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (i : ι) : ‖u i‖ ≤ ‖diagSymbolCLM u‖ := by
  obtain ⟨C, hC, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  rw [diagSymbolCLM_eq_mapCLM hC huC]; exact lp.norm_le_norm_mapCLM u hC huC i

/-- Exact operator norm `‖diagSymbolCLM u‖ = ⨆ i, ‖u i‖` for uniformly bounded `u`. -/
theorem norm_diagSymbolCLM {u : ∀ i : ι, K i →L[𝕜] K i} (hu : IsUniformlyBoundedFamily u) :
    ‖diagSymbolCLM u‖ = ⨆ i, ‖u i‖ := by
  obtain ⟨C, hC, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  rw [diagSymbolCLM_eq_mapCLM hC huC]; exact lp.norm_mapCLM u hC huC

/-- Injectivity of `diagSymbolCLM` on uniformly bounded families. -/
theorem diagSymbolCLM_inj {u v : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hv : IsUniformlyBoundedFamily v) :
    diagSymbolCLM u = diagSymbolCLM v ↔ u = v := by
  obtain ⟨Cu, hCu, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  obtain ⟨Cv, hCv, hvC⟩ := isUniformlyBoundedFamily_iff.mp hv
  rw [diagSymbolCLM_eq_mapCLM hCu huC, diagSymbolCLM_eq_mapCLM hCv hvC]
  exact lp.mapCLM_inj hCu huC hCv hvC

/-- Fiberwise scalar-multiple symbol family `i ↦ m i • id` associated with a bounded scalar weight
sequence `m : lp (fun _ : ι ↦ 𝕜) ⊤`. -/
noncomputable def scalarSymbolFamily (m : lp (fun _ : ι ↦ 𝕜) ⊤) (i : ι) : K i →L[𝕜] K i :=
  (m i) • ContinuousLinearMap.id 𝕜 (K i)

/-- Definitional equation for `scalarSymbolFamily`. -/
theorem scalarSymbolFamily_def (m : lp (fun _ : ι ↦ 𝕜) ⊤) (i : ι) :
    scalarSymbolFamily (K := K) m i = (m i) • ContinuousLinearMap.id 𝕜 (K i) := by rfl

/-- Pointwise evaluation of `scalarSymbolFamily`. -/
@[simp, grind =] theorem scalarSymbolFamily_apply (m : lp (fun _ : ι ↦ 𝕜) ⊤) (i : ι) (x : K i) :
    scalarSymbolFamily (K := K) m i x = m i • x := by rfl

/-- Every bounded scalar weight `m : lp (fun _ : ι ↦ 𝕜) ⊤` induces a uniformly bounded fiberwise
symbol family `scalarSymbolFamily m`. -/
theorem isUniformlyBoundedFamily_scalarSymbolFamily (m : lp (fun _ : ι ↦ 𝕜) ⊤) :
    IsUniformlyBoundedFamily (scalarSymbolFamily (K := K) m) := by
  refine ⟨‖m‖, norm_nonneg m, fun i ↦ ?_⟩
  calc ‖scalarSymbolFamily (K := K) m i‖
      = ‖m i‖ * ‖ContinuousLinearMap.id 𝕜 (K i)‖ := norm_smul _ _
    _ ≤ ‖m i‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ = ‖m i‖ := mul_one _
    _ ≤ ‖m‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero m i

end DiagSymbolBasic

section DiagSymbolMultiplier

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- Unconditional single-sum series representation
`HasSum (fun i ↦ (Λ i).adjoint (u i (Γ i x))) (gMultiplierCLM (diagSymbolCLM u) Λ Γ x)`
for a block-diagonal symbol `diagSymbolCLM u` and g-Bessel families `Λ`, `Γ`. -/
theorem hasSum_gMultiplierCLM_diagSymbolCLM {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hu : IsUniformlyBoundedFamily u)
    (hΛ : IsGBessel Λ) (hΓ : IsGBessel Γ) (x : H) :
    HasSum (fun i ↦ (Λ i).adjoint (u i (Γ i x))) (gMultiplierCLM (diagSymbolCLM u) Λ Γ x) := by
  simpa [gMultiplierCLM_apply, diagSymbolCLM_apply hu, gAnalysisCLM_apply hΓ] using
    hasSum_gSynthesisCLM hΛ (diagSymbolCLM u (gAnalysisCLM Γ x))

/-- Reduction of the block-diagonal g-multiplier series to Rahimi's scalar-weighted g-multiplier
series `HasSum (fun i ↦ m i • (Λ i).adjoint (Γ i x))` for `m : lp (fun _ : ι ↦ 𝕜) ⊤`. -/
theorem hasSum_gMultiplierCLM_scalarSymbolFamily (m : lp (fun _ : ι ↦ 𝕜) ⊤)
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGBessel Λ) (hΓ : IsGBessel Γ) (x : H) :
    HasSum (fun i ↦ m i • (Λ i).adjoint (Γ i x))
      (gMultiplierCLM (diagSymbolCLM (scalarSymbolFamily (K := K) m)) Λ Γ x) := by
  simpa only [scalarSymbolFamily_apply, map_smul] using
    hasSum_gMultiplierCLM_diagSymbolCLM (isUniformlyBoundedFamily_scalarSymbolFamily m) hΛ hΓ x

end DiagSymbolMultiplier

/-! ### 3. Semi-Normalized Symbols and Fiberwise Symbol Compositions -/

section SemiNormalizedBasic

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]

private noncomputable def adjointUnits {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (u : (E →L[𝕜] E)ˣ) : (E →L[𝕜] E)ˣ where
  val := (u : E →L[𝕜] E).adjoint
  inv := ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).adjoint
  val_inv := by rw [mul_def, ← adjoint_comp, ← mul_def, u.inv_mul, one_def, adjoint_id]
  inv_val := by rw [mul_def, ← adjoint_comp, ← mul_def, u.mul_inv, one_def, adjoint_id]

private lemma isUnit_adjoint_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {T : E →L[𝕜] E} (hT : IsUnit T) : IsUnit T.adjoint :=
  let ⟨u, hu⟩ := hT; hu ▸ ⟨adjointUnits u, rfl⟩

private lemma adjoint_ringInverse_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (T : E →L[𝕜] E) : (Ring.inverse T).adjoint = Ring.inverse T.adjoint := by
  by_cases hT : IsUnit T
  · obtain ⟨u, rfl⟩ := hT
    have hw : Ring.inverse (u : E →L[𝕜] E).adjoint = ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).adjoint :=
      Ring.inverse_unit (adjointUnits u)
    rw [Ring.inverse_unit u, hw]
  · have hT' : ¬ IsUnit T.adjoint := fun h ↦ hT (by simpa using isUnit_adjoint_clm h)
    rw [Ring.inverse_non_unit _ hT, Ring.inverse_non_unit _ hT', map_zero]

/-- The fiberwise inverse symbol family `i ↦ Ring.inverse (u i)` of `u`. -/
noncomputable def invSymbolFamily (u : ∀ i : ι, K i →L[𝕜] K i) (i : ι) : K i →L[𝕜] K i :=
  Ring.inverse (u i)
/-- Definitional equation for `invSymbolFamily`. -/
theorem invSymbolFamily_def (u : ∀ i : ι, K i →L[𝕜] K i) (i : ι) :
    invSymbolFamily u i = Ring.inverse (u i) := by rfl
/-- Pointwise evaluation of `invSymbolFamily`. -/
@[simp, grind =] theorem invSymbolFamily_apply (u : ∀ i : ι, K i →L[𝕜] K i) (i : ι) (x : K i) :
    invSymbolFamily u i x = Ring.inverse (u i) x := by rfl

/-- Compatibility of `invSymbolFamily` with fiberwise Hilbert-space adjoints:
`(invSymbolFamily u i).adjoint = invSymbolFamily (fun j ↦ (u j).adjoint) i`. -/
theorem adjoint_invSymbolFamily [∀ i, CompleteSpace (K i)] (u : ∀ i : ι, K i →L[𝕜] K i) (i : ι) :
    (invSymbolFamily u i).adjoint = invSymbolFamily (fun j ↦ (u j).adjoint) i :=
  adjoint_ringInverse_clm (u i)

/-- A fiberwise endomorphism family `u : ∀ i : ι, K i →L[𝕜] K i` is a semi-normalized symbol if
`u` is uniformly bounded, each `u i` is invertible, and `invSymbolFamily u` is uniformly
bounded. -/
def IsSemiNormalizedSymbol (u : ∀ i : ι, K i →L[𝕜] K i) : Prop :=
  IsUniformlyBoundedFamily u ∧ (∀ i, IsUnit (u i)) ∧ IsUniformlyBoundedFamily (invSymbolFamily u)
/-- Definitional equation for `IsSemiNormalizedSymbol`. -/
theorem isSemiNormalizedSymbol_def (u : ∀ i : ι, K i →L[𝕜] K i) :
    IsSemiNormalizedSymbol u = (IsUniformlyBoundedFamily u ∧ (∀ i, IsUnit (u i)) ∧
      IsUniformlyBoundedFamily (invSymbolFamily u)) := by rfl
/-- Characterization of `IsSemiNormalizedSymbol`. -/
@[simp, grind =] theorem isSemiNormalizedSymbol_iff {u : ∀ i : ι, K i →L[𝕜] K i} :
    IsSemiNormalizedSymbol u ↔ IsUniformlyBoundedFamily u ∧ (∀ i, IsUnit (u i)) ∧
      IsUniformlyBoundedFamily (invSymbolFamily u) := by rfl

/-- Uniform boundedness of a semi-normalized symbol family. -/
theorem IsSemiNormalizedSymbol.isUniformlyBoundedFamily {u : ∀ i : ι, K i →L[𝕜] K i}
    (h : IsSemiNormalizedSymbol u) : IsUniformlyBoundedFamily u := h.1
/-- Fiberwise invertibility of a semi-normalized symbol family. -/
theorem IsSemiNormalizedSymbol.isUnit {u : ∀ i : ι, K i →L[𝕜] K i}
    (h : IsSemiNormalizedSymbol u) (i : ι) : IsUnit (u i) := h.2.1 i
/-- Uniform boundedness of the fiberwise inverse of a semi-normalized symbol family. -/
theorem IsSemiNormalizedSymbol.isUniformlyBoundedFamily_invSymbolFamily
    {u : ∀ i : ι, K i →L[𝕜] K i} (h : IsSemiNormalizedSymbol u) :
    IsUniformlyBoundedFamily (invSymbolFamily u) := h.2.2

/-- Right-inverse identity `(diagSymbolCLM u).comp (diagSymbolCLM (invSymbolFamily u)) = 1` for a
semi-normalized symbol `u`. -/
theorem diagSymbolCLM_comp_invSymbolFamily {u : ∀ i : ι, K i →L[𝕜] K i}
    (h : IsSemiNormalizedSymbol u) :
    (diagSymbolCLM u).comp (diagSymbolCLM (invSymbolFamily u)) = 1 := by
  rw [← diagSymbolCLM_comp h.isUniformlyBoundedFamily h.isUniformlyBoundedFamily_invSymbolFamily,
    show (fun i ↦ (u i).comp (invSymbolFamily u i)) = fun i ↦ ContinuousLinearMap.id 𝕜 (K i) from
      funext fun i ↦ Ring.mul_inverse_cancel (u i) (h.isUnit i), diagSymbolCLM_id, one_def]

/-- Left-inverse identity `(diagSymbolCLM (invSymbolFamily u)).comp (diagSymbolCLM u) = 1` for a
semi-normalized symbol `u`. -/
theorem diagSymbolCLM_invSymbolFamily_comp {u : ∀ i : ι, K i →L[𝕜] K i}
    (h : IsSemiNormalizedSymbol u) :
    (diagSymbolCLM (invSymbolFamily u)).comp (diagSymbolCLM u) = 1 := by
  rw [← diagSymbolCLM_comp h.isUniformlyBoundedFamily_invSymbolFamily h.isUniformlyBoundedFamily,
    show (fun i ↦ (invSymbolFamily u i).comp (u i)) = fun i ↦ ContinuousLinearMap.id 𝕜 (K i) from
      funext fun i ↦ Ring.inverse_mul_cancel (u i) (h.isUnit i), diagSymbolCLM_id, one_def]

/-- For a semi-normalized symbol `u`, `diagSymbolCLM u` is invertible on `lp K 2`. -/
theorem IsSemiNormalizedSymbol.isUnit_diagSymbolCLM {u : ∀ i : ι, K i →L[𝕜] K i}
    (h : IsSemiNormalizedSymbol u) : IsUnit (diagSymbolCLM u) :=
  ⟨⟨diagSymbolCLM u, diagSymbolCLM (invSymbolFamily u),
    diagSymbolCLM_comp_invSymbolFamily h, diagSymbolCLM_invSymbolFamily_comp h⟩, rfl⟩

/-- For a semi-normalized symbol `u`, `diagSymbolCLM (invSymbolFamily u)` equals
`Ring.inverse (diagSymbolCLM u)`. -/
theorem diagSymbolCLM_invSymbolFamily_eq_ringInverse {u : ∀ i : ι, K i →L[𝕜] K i}
    (h : IsSemiNormalizedSymbol u) :
    diagSymbolCLM (invSymbolFamily u) = Ring.inverse (diagSymbolCLM u) :=
  (Ring.inverse_unit ⟨diagSymbolCLM u, diagSymbolCLM (invSymbolFamily u),
    diagSymbolCLM_comp_invSymbolFamily h, diagSymbolCLM_invSymbolFamily_comp h⟩).symm

/-- A uniformly bounded fiberwise family `u` is semi-normalized if and only if its block-diagonal
operator `diagSymbolCLM u` is a unit in `lp K 2 →L[𝕜] lp K 2`. -/
theorem isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM {u : ∀ i : ι, K i →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) :
    IsSemiNormalizedSymbol u ↔ IsUnit (diagSymbolCLM u) := by
  refine ⟨IsSemiNormalizedSymbol.isUnit_diagSymbolCLM, fun ⟨w, hw⟩ ↦ ?_⟩
  let Winv : lp K 2 →L[𝕜] lp K 2 := ((w⁻¹ : (lp K 2 →L[𝕜] lp K 2)ˣ) : lp K 2 →L[𝕜] lp K 2)
  have hmul : (diagSymbolCLM u).comp Winv = 1 := by rw [← mul_def, ← hw]; exact w.mul_inv
  have hinv_mul : Winv.comp (diagSymbolCLM u) = 1 := by rw [← mul_def, ← hw]; exact w.inv_mul
  have hunit_eq : ∀ i : ι, IsUnit (u i) ∧ invSymbolFamily u i = lpBlockEntry Winv i i := fun i ↦ by
    let vi : K i →L[𝕜] K i := lpBlockEntry Winv i i
    have hvi_right : (u i).comp vi = 1 := by
      ext x
      have h1 := DFunLike.congr_fun hmul (lpFiberInclusion 𝕜 K i x)
      simpa [vi, lpBlockEntry_apply, diagSymbolCLM_apply hu, lpFiberInclusion_apply_self] using
        congr_arg (fun c : lp K 2 ↦ (c : ∀ j, K j) i) h1
    have hvi_left : vi.comp (u i) = 1 := by
      ext x
      have h1 := DFunLike.congr_fun hinv_mul (lpFiberInclusion 𝕜 K i x)
      rw [comp_apply, diagSymbolCLM_lpFiberInclusion hu] at h1
      simpa [vi, lpBlockEntry_apply, lpFiberInclusion_apply_self] using
        congr_arg (fun c : lp K 2 ↦ (c : ∀ j, K j) i) h1
    let wi : (K i →L[𝕜] K i)ˣ := ⟨u i, vi, hvi_right, hvi_left⟩
    exact ⟨⟨wi, rfl⟩, Ring.inverse_unit wi⟩
  refine ⟨hu, fun i ↦ (hunit_eq i).1, ⟨‖Winv‖, norm_nonneg Winv, fun i ↦ ?_⟩⟩
  rw [(hunit_eq i).2]; exact opNorm_lpBlockEntry_le Winv i i

/-- The fiberwise inverse `invSymbolFamily u` of a semi-normalized symbol `u` is again
semi-normalized. -/
theorem IsSemiNormalizedSymbol.invSymbolFamily {u : ∀ i : ι, K i →L[𝕜] K i}
    (h : IsSemiNormalizedSymbol u) :
    IsSemiNormalizedSymbol (Papers.arxiv_1906_07065.invSymbolFamily u) := by
  rw [isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM h.isUniformlyBoundedFamily_invSymbolFamily]
  exact ⟨⟨diagSymbolCLM (Papers.arxiv_1906_07065.invSymbolFamily u), diagSymbolCLM u,
    diagSymbolCLM_invSymbolFamily_comp h, diagSymbolCLM_comp_invSymbolFamily h⟩, rfl⟩

/-- The fiberwise adjoint family `i ↦ (u i).adjoint` of a semi-normalized symbol `u` is again
semi-normalized. -/
theorem IsSemiNormalizedSymbol.adjoint [∀ i, CompleteSpace (K i)] {u : ∀ i : ι, K i →L[𝕜] K i}
    (h : IsSemiNormalizedSymbol u) : IsSemiNormalizedSymbol (fun i ↦ (u i).adjoint) := by
  rw [isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM h.isUniformlyBoundedFamily.adjoint,
    ← adjoint_diagSymbolCLM]
  exact isUnit_adjoint_clm h.isUnit_diagSymbolCLM

/-- Fiberwise composition `i ↦ (u i).comp (Γ i)` of a symbol family `u` with `Γ`. -/
noncomputable def symbolComp (u : ∀ i : ι, K i →L[𝕜] K i)
    (Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) : H →L[𝕜] K i := (u i).comp (Γ i)
/-- Definitional equation for `symbolComp`. -/
theorem symbolComp_def (u : ∀ i : ι, K i →L[𝕜] K i) (Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) :
    symbolComp u Γ i = (u i).comp (Γ i) := by rfl
/-- Pointwise evaluation of `symbolComp`. -/
@[simp, grind =] theorem symbolComp_apply (u : ∀ i : ι, K i →L[𝕜] K i)
    (Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) (x : H) : symbolComp u Γ i x = u i (Γ i x) := by rfl

/-- If `Γ` is `B`-g-Bessel and `‖u i‖ ≤ C` for every `i`, then `symbolComp u Γ` is
`(C ^ 2 * B)`-g-Bessel. -/
theorem isGBesselWithBound_symbolComp {u : ∀ i : ι, K i →L[𝕜] K i}
    {Γ : ∀ i : ι, H →L[𝕜] K i} {B C : ℝ}
    (hΓ : IsGBesselWithBound Γ B) (huC : ∀ i, ‖u i‖ ≤ C) :
    IsGBesselWithBound (symbolComp u Γ) (C ^ 2 * B) := by
  rw [isGBesselWithBound_iff]
  refine ⟨mul_nonneg (sq_nonneg C) hΓ.nonneg, fun f ↦ ?_⟩
  have hle : ∀ i : ι, ‖symbolComp u Γ i f‖ ^ 2 ≤ C ^ 2 * ‖Γ i f‖ ^ 2 := fun i ↦ by
    have hn : ‖u i (Γ i f)‖ ≤ C * ‖Γ i f‖ :=
      ((u i).le_opNorm (Γ i f)).trans (mul_le_mul_of_nonneg_right (huC i) (norm_nonneg (Γ i f)))
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (mul_pow C ‖Γ i f‖ 2)
  have hdom : Summable (fun i ↦ C ^ 2 * ‖Γ i f‖ ^ 2) := (hΓ.summable f).mul_left (C ^ 2)
  have hsum : Summable (fun i ↦ ‖symbolComp u Γ i f‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom
  refine ⟨hsum, ?_⟩
  calc (∑' i, ‖symbolComp u Γ i f‖ ^ 2)
      ≤ ∑' i, C ^ 2 * ‖Γ i f‖ ^ 2 := hsum.tsum_le_tsum hle hdom
    _ = C ^ 2 * ∑' i, ‖Γ i f‖ ^ 2 := tsum_mul_left
    _ ≤ C ^ 2 * (B * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left (hΓ.tsum_le f) (sq_nonneg C)
    _ = (C ^ 2 * B) * ‖f‖ ^ 2 := by ring

/-- Closure of `IsGBessel` under `symbolComp` with a uniformly bounded symbol family `u`. -/
theorem IsGBessel.symbolComp {u : ∀ i : ι, K i →L[𝕜] K i} {Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGBessel Γ) (hu : IsUniformlyBoundedFamily u) :
    IsGBessel (Papers.arxiv_1906_07065.symbolComp u Γ) := by
  obtain ⟨B, hB⟩ := isGBessel_iff.mp hΓ
  obtain ⟨C, _, huC⟩ := isUniformlyBoundedFamily_iff.mp hu
  exact (isGBesselWithBound_symbolComp hB huC).isGBessel

/-- Factorization `gAnalysisCLM (symbolComp u Γ) = (diagSymbolCLM u).comp (gAnalysisCLM Γ)` for a
uniformly bounded symbol `u` and a g-Bessel family `Γ`. -/
theorem gAnalysisCLM_symbolComp {u : ∀ i : ι, K i →L[𝕜] K i} {Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hΓ : IsGBessel Γ) :
    gAnalysisCLM (symbolComp u Γ) = (diagSymbolCLM u).comp (gAnalysisCLM Γ) := by
  ext x i
  rw [comp_apply, gAnalysisCLM_apply (IsGBessel.symbolComp hΓ hu),
    diagSymbolCLM_apply hu, gAnalysisCLM_apply hΓ, symbolComp_apply]

/-- Quantitative transfer of g-frame bounds under `symbolComp u Γ` when `diagSymbolCLM u` is
bounded below by `a > 0` and above by `b ≥ a`. -/
theorem isGFrameWithBounds_symbolComp {u : ∀ i : ι, K i →L[𝕜] K i}
    {Γ : ∀ i : ι, H →L[𝕜] K i} {A B a b : ℝ}
    (hu : IsUniformlyBoundedFamily u) (hΓ : IsGFrameWithBounds Γ A B)
    (ha : 0 < a) (hab : a ≤ b)
    (hlow : ∀ c : lp K 2, a * ‖c‖ ≤ ‖diagSymbolCLM u c‖)
    (hupp : ‖diagSymbolCLM u‖ ≤ b) :
    IsGFrameWithBounds (symbolComp u Γ) (a ^ 2 * A) (b ^ 2 * B) := by
  have hub : ∀ i, ‖u i‖ ≤ b := fun i ↦ (norm_le_norm_diagSymbolCLM hu i).trans hupp
  have hBess : IsGBesselWithBound (symbolComp u Γ) (b ^ 2 * B) :=
    isGBesselWithBound_symbolComp hΓ.isGBesselWithBound hub
  rw [isGFrameWithBounds_iff]
  refine ⟨mul_pos (sq_pos_of_pos ha) hΓ.lower_pos,
    mul_le_mul (pow_le_pow_left₀ ha.le hab 2) hΓ.le hΓ.lower_pos.le (sq_nonneg b),
    fun f ↦ ⟨hBess.summable f, ?_, hBess.tsum_le f⟩⟩
  rw [← norm_gAnalysisCLM_apply_sq hBess.isGBessel, gAnalysisCLM_symbolComp hu hΓ.isGBessel,
    comp_apply]
  calc (a ^ 2 * A) * ‖f‖ ^ 2 = a ^ 2 * (A * ‖f‖ ^ 2) := by ring
    _ ≤ a ^ 2 * ∑' i, ‖Γ i f‖ ^ 2 := mul_le_mul_of_nonneg_left (hΓ.lower_le f) (sq_nonneg a)
    _ = (a * ‖gAnalysisCLM Γ f‖) ^ 2 := by rw [mul_pow, norm_gAnalysisCLM_apply_sq hΓ.isGBessel]
    _ ≤ ‖diagSymbolCLM u (gAnalysisCLM Γ f)‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg _)) (hlow (gAnalysisCLM Γ f)) 2

private lemma isGFrame_symbolComp_of_isSemiNormalized {u : ∀ i : ι, K i →L[𝕜] K i}
    {Γ : ∀ i : ι, H →L[𝕜] K i} (hu : IsSemiNormalizedSymbol u) (hΓ : IsGFrame Γ) :
    IsGFrame (symbolComp u Γ) := by
  obtain ⟨A, B, hAB⟩ := isGFrame_iff.mp hΓ
  let M : ℝ := max ‖diagSymbolCLM (Papers.arxiv_1906_07065.invSymbolFamily u)‖ 1
  have hM_ge : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hab : M⁻¹ ≤ max ‖diagSymbolCLM u‖ 1 :=
    (inv_le_one_of_one_le₀ hM_ge).trans (le_max_right _ _)
  refine (isGFrameWithBounds_symbolComp hu.isUniformlyBoundedFamily hAB (inv_pos.mpr hM_pos) hab
    (fun c ↦ (inv_mul_le_iff₀ hM_pos).mpr ?_) (le_max_left _ _)).isGFrame
  have hc := DFunLike.congr_fun (diagSymbolCLM_invSymbolFamily_comp hu) c
  calc ‖c‖ = ‖diagSymbolCLM (Papers.arxiv_1906_07065.invSymbolFamily u) (diagSymbolCLM u c)‖ :=
          congr_arg norm hc.symm
    _ ≤ ‖diagSymbolCLM (Papers.arxiv_1906_07065.invSymbolFamily u)‖ * ‖diagSymbolCLM u c‖ :=
          le_opNorm _ _
    _ ≤ M * ‖diagSymbolCLM u c‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- For a semi-normalized symbol `u`, `symbolComp u Γ` is a g-frame if and only if `Γ` is a
g-frame. -/
theorem IsSemiNormalizedSymbol.isGFrame_symbolComp_iff {u : ∀ i : ι, K i →L[𝕜] K i}
    {Γ : ∀ i : ι, H →L[𝕜] K i} (hu : IsSemiNormalizedSymbol u) :
    IsGFrame (symbolComp u Γ) ↔ IsGFrame Γ := by
  refine ⟨fun h ↦ ?_, isGFrame_symbolComp_of_isSemiNormalized hu⟩
  have hrec : symbolComp (Papers.arxiv_1906_07065.invSymbolFamily u) (symbolComp u Γ) = Γ := by
    funext i
    rw [symbolComp_def, symbolComp_def, ← comp_assoc, invSymbolFamily_def, ← mul_def,
      Ring.inverse_mul_cancel _ (hu.isUnit i), one_def, id_comp]
  exact hrec ▸ isGFrame_symbolComp_of_isSemiNormalized hu.invSymbolFamily h

end SemiNormalizedBasic

section SymbolCompSynthesis

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- Factorization
`gSynthesisCLM (symbolComp u Γ) = (gSynthesisCLM Γ).comp (diagSymbolCLM u).adjoint`
for a uniformly bounded symbol `u` and a g-Bessel family `Γ`. -/
theorem gSynthesisCLM_symbolComp {u : ∀ i : ι, K i →L[𝕜] K i} {Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hΓ : IsGBessel Γ) :
    gSynthesisCLM (symbolComp u Γ) = (gSynthesisCLM Γ).comp (diagSymbolCLM u).adjoint := by
  rw [gSynthesisCLM_def, gAnalysisCLM_symbolComp hu hΓ, ContinuousLinearMap.adjoint_comp,
    ← gSynthesisCLM_def]

/-- Factorization
`gSynthesisCLM (symbolComp (fun i ↦ (u i).adjoint) Λ) = (gSynthesisCLM Λ).comp (diagSymbolCLM u)`
for a uniformly bounded symbol `u` and a g-Bessel family `Λ`. -/
theorem gSynthesisCLM_symbolComp_adjoint {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hu : IsUniformlyBoundedFamily u) (hΛ : IsGBessel Λ) :
    gSynthesisCLM (symbolComp (fun i ↦ (u i).adjoint) Λ) =
      (gSynthesisCLM Λ).comp (diagSymbolCLM u) := by
  rw [gSynthesisCLM_symbolComp hu.adjoint hΛ, ← adjoint_diagSymbolCLM,
    ContinuousLinearMap.adjoint_adjoint]

/-- Right absorption of a block-diagonal symbol into `gMixedFrameCLM`:
`gMultiplierCLM (diagSymbolCLM u) Λ Γ = gMixedFrameCLM Λ (symbolComp u Γ)`. -/
theorem gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right
    {u : ∀ i : ι, K i →L[𝕜] K i} (hu : IsUniformlyBoundedFamily u)
    (Λ : ∀ i : ι, H →L[𝕜] K i) {Γ : ∀ i : ι, H →L[𝕜] K i} (hΓ : IsGBessel Γ) :
    gMultiplierCLM (diagSymbolCLM u) Λ Γ = gMixedFrameCLM Λ (symbolComp u Γ) := by
  rw [gMixedFrameCLM_def, gAnalysisCLM_symbolComp hu hΓ, gMultiplierCLM_def]

/-- Left absorption of a block-diagonal symbol into `gMixedFrameCLM`:
`gMultiplierCLM (diagSymbolCLM u) Λ Γ = gMixedFrameCLM (symbolComp (fun i ↦ (u i).adjoint) Λ) Γ`. -/
theorem gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_left
    {u : ∀ i : ι, K i →L[𝕜] K i} (hu : IsUniformlyBoundedFamily u)
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGBessel Λ) (Γ : ∀ i : ι, H →L[𝕜] K i) :
    gMultiplierCLM (diagSymbolCLM u) Λ Γ =
      gMixedFrameCLM (symbolComp (fun i ↦ (u i).adjoint) Λ) Γ := by
  rw [gMixedFrameCLM_def, gSynthesisCLM_symbolComp_adjoint hu hΛ, ContinuousLinearMap.comp_assoc,
    gMultiplierCLM_def]

end SymbolCompSynthesis

/-! ### 4. Section 2 Introductory Invertibility Consequences -/

section IntroInvertibility

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

private lemma bijective_adjoint_of_bijective {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] {S : E →L[𝕜] F} (hS : Function.Bijective S) :
    Function.Bijective S.adjoint := by
  let e : E ≃L[𝕜] F := ContinuousLinearEquiv.ofBijective S
    (LinearMap.ker_eq_bot.mpr hS.1) (LinearMap.range_eq_top.mpr hS.2)
  let g : E →L[𝕜] F := (e.symm : F →L[𝕜] E).adjoint
  have hL : g.comp S.adjoint = 1 := by
    simpa only [adjoint_comp, one_def, adjoint_id] using
      congr_arg adjoint (show S.comp (e.symm : F →L[𝕜] E) = 1 by ext y; exact e.apply_symm_apply y)
  have hR : S.adjoint.comp g = 1 := by
    simpa only [adjoint_comp, one_def, adjoint_id] using
      congr_arg adjoint (show (e.symm : F →L[𝕜] E).comp S = 1 by ext x; exact e.symm_apply_apply x)
  exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun hL),
    Function.RightInverse.surjective (DFunLike.congr_fun hR)⟩

private lemma bijective_adjoint_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) : Function.Bijective T.adjoint ↔ Function.Bijective T :=
  ⟨fun h ↦ by simpa using bijective_adjoint_of_bijective h, bijective_adjoint_of_bijective⟩

private lemma isGFrame_right_of_isUnit_gMultiplierCLM {U : lp K 2 →L[𝕜] lp K 2}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΓ : IsGBessel Γ)
    (hM : IsUnit (gMultiplierCLM U Λ Γ)) : IsGFrame Γ := by
  obtain ⟨w, hw⟩ := hM
  obtain ⟨B₀, hB₀⟩ := isGBessel_iff.mp hΓ
  let Minv : H →L[𝕜] H := ((w⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  let C : ℝ := max (‖Minv‖ * (‖gSynthesisCLM Λ‖ * ‖U‖)) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB : IsGBesselWithBound Γ (max B₀ (C ^ 2)⁻¹) := hB₀.mono (le_max_left _ _)
  refine isGFrame_iff.mpr ⟨(C ^ 2)⁻¹, max B₀ (C ^ 2)⁻¹, isGFrameWithBounds_iff.mpr
    ⟨inv_pos.mpr (sq_pos_of_pos hC_pos), le_max_right _ _,
      fun x ↦ ⟨hB.summable x, ?_, hB.tsum_le x⟩⟩⟩
  have hx : Minv (gMultiplierCLM U Λ Γ x) = x :=
    DFunLike.congr_fun (show Minv.comp (gMultiplierCLM U Λ Γ) = 1 by
      rw [← mul_def, ← hw]; exact w.inv_mul) x
  have hnorm : ‖x‖ ≤ C * ‖gAnalysisCLM Γ x‖ := by
    calc ‖x‖ = ‖Minv (gSynthesisCLM Λ (U (gAnalysisCLM Γ x)))‖ := by rw [← gMultiplierCLM_apply, hx]
      _ ≤ ‖Minv‖ * ‖gSynthesisCLM Λ (U (gAnalysisCLM Γ x))‖ := Minv.le_opNorm _
      _ ≤ ‖Minv‖ * (‖gSynthesisCLM Λ‖ * ‖U (gAnalysisCLM Γ x)‖) :=
            mul_le_mul_of_nonneg_left ((gSynthesisCLM Λ).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖Minv‖ * (‖gSynthesisCLM Λ‖ * (‖U‖ * ‖gAnalysisCLM Γ x‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
      _ = (‖Minv‖ * (‖gSynthesisCLM Λ‖ * ‖U‖)) * ‖gAnalysisCLM Γ x‖ := by ring
      _ ≤ C * ‖gAnalysisCLM Γ x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine (inv_mul_le_iff₀ (sq_pos_of_pos hC_pos)).mpr ?_
  rw [← norm_gAnalysisCLM_apply_sq hΓ, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg x) hnorm 2

/-- If `Λ` and `Γ` are g-Bessel families and `gMultiplierCLM U Λ Γ` is invertible, then both `Λ`
and `Γ` are g-frames. -/
theorem isGFrame_of_isUnit_gMultiplierCLM {U : lp K 2 →L[𝕜] lp K 2}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGBessel Λ) (hΓ : IsGBessel Γ)
    (hM : IsUnit (gMultiplierCLM U Λ Γ)) : IsGFrame Λ ∧ IsGFrame Γ := by
  have hM_adj : IsUnit (gMultiplierCLM U.adjoint Γ Λ) := by
    rw [← adjoint_gMultiplierCLM]; exact isUnit_adjoint_clm hM
  exact ⟨isGFrame_right_of_isUnit_gMultiplierCLM hΛ hM_adj,
    isGFrame_right_of_isUnit_gMultiplierCLM hΓ hM⟩

/-- If `u` is uniformly bounded, `Λ` and `Γ` are g-Bessel families, and the block-diagonal
multiplier `gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible, then `Λ`, `Γ`, `symbolComp u Γ`,
and `symbolComp (fun i ↦ (u i).adjoint) Λ` are all g-frames. -/
theorem isGFrame_all_of_isUnit_gMultiplierCLM_diagSymbolCLM
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hΛ : IsGBessel Λ) (hΓ : IsGBessel Γ)
    (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    IsGFrame Λ ∧ IsGFrame Γ ∧ IsGFrame (symbolComp u Γ) ∧
      IsGFrame (symbolComp (fun i ↦ (u i).adjoint) Λ) := by
  obtain ⟨hΛF, hΓF⟩ := isGFrame_of_isUnit_gMultiplierCLM hΛ hΓ hM
  have hM_right : IsUnit (gMultiplierCLM 1 Λ (symbolComp u Γ)) := by
    rwa [gMultiplierCLM_one, ← gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu Λ hΓ]
  have hM_left : IsUnit (gMultiplierCLM 1 (symbolComp (fun i ↦ (u i).adjoint) Λ) Γ) := by
    rwa [gMultiplierCLM_one, ← gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_left hu hΛ Γ]
  exact ⟨hΛF, hΓF,
    (isGFrame_of_isUnit_gMultiplierCLM hΛ (IsGBessel.symbolComp hΓ hu) hM_right).2,
    (isGFrame_of_isUnit_gMultiplierCLM (IsGBessel.symbolComp hΛ hu.adjoint) hΓ hM_left).1⟩

private lemma completeSpace_ker_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    CompleteSpace (LinearMap.ker T.toLinearMap) := T.isClosed_ker.completeSpace_coe

private instance hasOrthogonalProjection_ker_gSynthesisCLM (Λ : ∀ i : ι, H →L[𝕜] K i) :
    (LinearMap.ker (gSynthesisCLM Λ).toLinearMap).HasOrthogonalProjection :=
  have := completeSpace_ker_clm (gSynthesisCLM Λ)
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Kernel-perturbed right-inverse symbol
$U = T_\Lambda^* S_\Lambda^{-1} S_\Gamma^{-1} T_\Gamma + P_{\ker(T_\Lambda)} R$ on `lp K 2`. -/
noncomputable def kerPerturbedInvSymbol (Λ Γ : ∀ i : ι, H →L[𝕜] K i)
    (R : lp K 2 →L[𝕜] lp K 2) : lp K 2 →L[𝕜] lp K 2 :=
  (gAnalysisCLM Λ).comp
    ((Ring.inverse (gFrameCLM Λ)).comp ((Ring.inverse (gFrameCLM Γ)).comp (gSynthesisCLM Γ))) +
    (LinearMap.ker (gSynthesisCLM Λ).toLinearMap).starProjection.comp R
/-- Definitional equation for `kerPerturbedInvSymbol`. -/
theorem kerPerturbedInvSymbol_def (Λ Γ : ∀ i : ι, H →L[𝕜] K i)
    (R : lp K 2 →L[𝕜] lp K 2) : kerPerturbedInvSymbol Λ Γ R =
    (gAnalysisCLM Λ).comp
      ((Ring.inverse (gFrameCLM Λ)).comp ((Ring.inverse (gFrameCLM Γ)).comp (gSynthesisCLM Γ))) +
      (LinearMap.ker (gSynthesisCLM Λ).toLinearMap).starProjection.comp R := by rfl

/-- For any g-frames `Λ` and `Γ` and any bounded operator `R`, `kerPerturbedInvSymbol Λ Γ R` yields
the identity multiplier `1`. -/
theorem gMultiplierCLM_kerPerturbedInvSymbol {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) (hΓ : IsGFrame Γ) (R : lp K 2 →L[𝕜] lp K 2) :
    gMultiplierCLM (kerPerturbedInvSymbol Λ Γ R) Λ Γ = 1 := by
  rw [kerPerturbedInvSymbol_def, gMultiplierCLM_add_left]
  have h1 : gMultiplierCLM
      ((gAnalysisCLM Λ).comp
        ((Ring.inverse (gFrameCLM Λ)).comp ((Ring.inverse (gFrameCLM Γ)).comp (gSynthesisCLM Γ))))
      Λ Γ = 1 := by
    ext x; simp only [gMultiplierCLM_apply, comp_apply, one_apply_eq_self]
    have hΓx : Ring.inverse (gFrameCLM Γ) (gSynthesisCLM Γ (gAnalysisCLM Γ x)) = x := by
      rw [← gFrameCLM_apply, ← comp_apply, ringInverse_comp_gFrameCLM hΓ, one_apply_eq_self]
    rw [hΓx, ← gFrameCLM_apply, ← comp_apply, gFrameCLM_comp_ringInverse hΛ, one_apply_eq_self]
  have h2 : gMultiplierCLM
      ((LinearMap.ker (gSynthesisCLM Λ).toLinearMap).starProjection.comp R) Λ Γ = 0 := by
    ext x; simp only [gMultiplierCLM_apply, comp_apply, zero_apply]
    exact Submodule.starProjection_apply_mem
      (LinearMap.ker (gSynthesisCLM Λ).toLinearMap) (R (gAnalysisCLM Γ x))
  rw [h1, h2, add_zero]

/-- For any g-frames `Λ` and `Γ` and any `R`, `gMultiplierCLM (kerPerturbedInvSymbol Λ Γ R) Λ Γ` is
invertible. -/
theorem isUnit_gMultiplierCLM_kerPerturbedInvSymbol {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) (hΓ : IsGFrame Γ) (R : lp K 2 →L[𝕜] lp K 2) :
    IsUnit (gMultiplierCLM (kerPerturbedInvSymbol Λ Γ R) Λ Γ) := by
  rw [gMultiplierCLM_kerPerturbedInvSymbol hΛ hΓ R]; exact isUnit_one

/-- When `H` is nontrivial and both `gSynthesisCLM Λ` and `gSynthesisCLM Γ` have nontrivial
kernels, there exists a rank-one operator `R₀` such that `c ↦ kerPerturbedInvSymbol Λ Γ (c • R₀)`
is injective on `𝕜` (hence infinite) and every member is non-injective while yielding an invertible
multiplier. -/
theorem exists_infinite_nonInjective_kerPerturbedInvSymbol [Nontrivial H]
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) (hΓ : IsGFrame Γ)
    (hkerΛ : LinearMap.ker (gSynthesisCLM Λ).toLinearMap ≠ ⊥)
    (hkerΓ : LinearMap.ker (gSynthesisCLM Γ).toLinearMap ≠ ⊥) :
    ∃ R₀ : lp K 2 →L[𝕜] lp K 2,
      Function.Injective (fun c : 𝕜 ↦ kerPerturbedInvSymbol Λ Γ (c • R₀)) ∧
      (Set.range (fun c : 𝕜 ↦ kerPerturbedInvSymbol Λ Γ (c • R₀))).Infinite ∧
      ∀ c : 𝕜, ¬ Function.Injective (kerPerturbedInvSymbol Λ Γ (c • R₀)) ∧
        IsUnit (gMultiplierCLM (kerPerturbedInvSymbol Λ Γ (c • R₀)) Λ Γ) := by
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerΛ
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerΓ
  obtain ⟨x₀, hx₀_ne⟩ := exists_ne (0 : H)
  let w₀ : lp K 2 := gAnalysisCLM Γ x₀
  have hw₀_ne : w₀ ≠ 0 := fun hw0 ↦ hx₀_ne <| (isGComplete_iff.mp hΓ.isGComplete) x₀ fun i ↦ by
    simpa [w₀, gAnalysisCLM_apply hΓ.isGBessel] using
      congr_arg (fun c : lp K 2 ↦ (c : ∀ j, K j) i) hw0
  let R₀ : lp K 2 →L[𝕜] lp K 2 := (toSpanSingleton 𝕜 u₀).comp (innerSL 𝕜 w₀)
  have hR₀_v₀ : R₀ v₀ = 0 := by
    have hv₀_zero : gSynthesisCLM Γ v₀ = 0 := hv₀_mem
    have hinner : ⟪w₀, v₀⟫_𝕜 = 0 := inner_eq_zero_symm.mp (by
      change ⟪v₀, gAnalysisCLM Γ x₀⟫_𝕜 = 0
      rw [← inner_gSynthesisCLM_left, hv₀_zero, inner_zero_left])
    simp [R₀, hinner]
  have hinj : Function.Injective (fun c : 𝕜 ↦ kerPerturbedInvSymbol Λ Γ (c • R₀)) := by
    intro c₁ c₂ heq
    have hw := DFunLike.congr_fun heq w₀
    simp only [kerPerturbedInvSymbol_def, add_apply, add_right_inj, comp_apply, smul_apply] at hw
    have hc_mem : ∀ c : 𝕜, c • R₀ w₀ ∈ LinearMap.ker (gSynthesisCLM Λ).toLinearMap := fun c ↦ by
      simp only [R₀, comp_apply, innerSL_apply_apply, toSpanSingleton_apply]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hu₀_mem)
    rw [Submodule.starProjection_eq_self_iff.mpr (hc_mem c₁),
      Submodule.starProjection_eq_self_iff.mpr (hc_mem c₂)] at hw
    simp only [R₀, comp_apply, innerSL_apply_apply, toSpanSingleton_apply, smul_smul] at hw
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hw₀_ne) (smul_left_injective 𝕜 hu₀_ne hw)
  have : Infinite 𝕜 := Infinite.of_injective (Nat.cast : ℕ → 𝕜) Nat.cast_injective
  refine ⟨R₀, hinj, Set.infinite_range_of_injective hinj, fun c ↦ ⟨?_,
    isUnit_gMultiplierCLM_kerPerturbedInvSymbol hΛ hΓ (c • R₀)⟩⟩
  intro hinjc; refine hv₀_ne (hinjc ?_)
  have hv₀_zero : gSynthesisCLM Γ v₀ = 0 := hv₀_mem
  simp [kerPerturbedInvSymbol_def, hv₀_zero, hR₀_v₀]

/-- If `Γ` is a g-frame with `ker (gSynthesisCLM Γ) = ⊥`, then every bounded symbol `U` for which
`gMultiplierCLM U Λ Γ` is invertible must be injective. -/
theorem injective_of_isUnit_gMultiplierCLM_of_ker_eq_bot
    {U : lp K 2 →L[𝕜] lp K 2} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGFrame Γ) (hkerΓ : LinearMap.ker (gSynthesisCLM Γ).toLinearMap = ⊥)
    (hM : IsUnit (gMultiplierCLM U Λ Γ)) : Function.Injective U := by
  have hbijS : Function.Bijective (gSynthesisCLM Γ) :=
    ⟨LinearMap.ker_eq_bot.mp hkerΓ,
      (isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM.mp hΓ).2⟩
  have hbijA : Function.Bijective (gAnalysisCLM Γ) := by
    rwa [gSynthesisCLM_def, bijective_adjoint_iff] at hbijS
  refine (injective_iff_map_eq_zero U).mpr fun c hc ↦ ?_
  obtain ⟨x, rfl⟩ := hbijA.2 c
  obtain ⟨u, hu⟩ := hM
  have hx0 : (u : H →L[𝕜] H) x = 0 := by rw [hu, gMultiplierCLM_apply, hc, map_zero]
  have h1 := DFunLike.congr_fun
    (show ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H).comp (u : H →L[𝕜] H) = 1 from u.inv_mul) x
  rw [comp_apply, hx0, map_zero, one_apply_eq_self] at h1
  rw [← h1, map_zero]

/-- If `ker (gSynthesisCLM Λ) = ⊥`, then `kerPerturbedInvSymbol Λ Γ R` is independent of `R`, so
`Set.range (kerPerturbedInvSymbol Λ Γ)` is a subsingleton. -/
theorem subsingleton_range_kerPerturbedInvSymbol_of_ker_eq_bot
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hkerΛ : LinearMap.ker (gSynthesisCLM Λ).toLinearMap = ⊥) :
    (Set.range (kerPerturbedInvSymbol Λ Γ)).Subsingleton := by
  have hproj : (LinearMap.ker (gSynthesisCLM Λ).toLinearMap).starProjection = 0 := by
    ext1 c
    exact (Submodule.mem_bot 𝕜).mp (hkerΛ.le (Submodule.starProjection_apply_mem _ c))
  rintro _ ⟨R₁, rfl⟩ _ ⟨R₂, rfl⟩
  simp [kerPerturbedInvSymbol_def, hproj]

/-- Counterexample on the separable nontrivial Hilbert space `ℂ` over the nonempty integer subset
`{0} ⊆ ℤ` showing that both nontrivial-kernel hypotheses in
`exists_infinite_nonInjective_kerPerturbedInvSymbol` are necessary: for the Parseval g-frames
`Λ = Γ = fun _ ↦ ContinuousLinearMap.id ℂ ℂ`, every symbol `U` with `gMultiplierCLM U Λ Γ`
invertible is injective, `Set.range (kerPerturbedInvSymbol Λ Γ)` is a subsingleton (hence not
infinite), and every `kerPerturbedInvSymbol Λ Γ R` is injective. -/
theorem exists_counterexample_intro_kerPerturbedInvSymbol :
    ∃ (I : Set ℤ) (Λ Γ : ∀ _ : ↥I, ℂ →L[ℂ] ℂ),
      I.Nonempty ∧ Nontrivial ℂ ∧ TopologicalSpace.SeparableSpace ℂ ∧
      IsParsevalGFrame Λ ∧ IsParsevalGFrame Γ ∧ IsGFrame Λ ∧ IsGFrame Γ ∧
      LinearMap.ker (gSynthesisCLM Λ).toLinearMap = ⊥ ∧
      LinearMap.ker (gSynthesisCLM Γ).toLinearMap = ⊥ ∧
      (∀ U : lp (fun _ : ↥I ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥I ↦ ℂ) 2,
        IsUnit (gMultiplierCLM U Λ Γ) → Function.Injective U) ∧
      (Set.range (kerPerturbedInvSymbol Λ Γ)).Subsingleton ∧
      ¬ (Set.range (kerPerturbedInvSymbol Λ Γ)).Infinite ∧
      ∀ R : lp (fun _ : ↥I ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥I ↦ ℂ) 2,
        Function.Injective (kerPerturbedInvSymbol Λ Γ R) := by
  let I : Set ℤ := {0}
  have : Unique ↥I := ⟨⟨⟨0, rfl⟩⟩, fun ⟨_, hz⟩ ↦ Subtype.ext hz⟩
  let Λ : ∀ _ : ↥I, ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  have hP : IsParsevalGFrame Λ := by
    rw [isParsevalGFrame_iff, isGFrameWithBounds_iff]
    refine ⟨zero_lt_one, le_rfl, fun z ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩ <;> simp [Λ, tsum_fintype]
  have hR : IsGRieszBasis Λ :=
    isGRieszBasis_const_continuousLinearEquiv (ContinuousLinearEquiv.refl ℂ ℂ)
  have hker : LinearMap.ker (gSynthesisCLM Λ).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hR.bijective_gSynthesisCLM.1
  have hinj : ∀ U : lp (fun _ : ↥I ↦ ℂ) 2 →L[ℂ] lp (fun _ : ↥I ↦ ℂ) 2,
      IsUnit (gMultiplierCLM U Λ Λ) → Function.Injective U :=
    fun _ hU ↦ injective_of_isUnit_gMultiplierCLM_of_ker_eq_bot hP.isGFrame hker hU
  have hsub := subsingleton_range_kerPerturbedInvSymbol_of_ker_eq_bot (Γ := Λ) hker
  exact ⟨I, Λ, Λ, Set.singleton_nonempty 0, inferInstance, inferInstance, hP, hP,
    hP.isGFrame, hP.isGFrame, hker, hker, hinj, hsub, fun hinf ↦ hinf hsub.finite,
    fun R ↦ hinj _ (isUnit_gMultiplierCLM_kerPerturbedInvSymbol hP.isGFrame hP.isGFrame R)⟩

end IntroInvertibility

/-! ### 5. Optimal Frame Bounds, Q-Equivalence, and g-Riesz Bijectivity -/

section OptimalDefsAndEquivalence

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]

/-- The optimal upper g-frame (or g-Bessel) bound $\widetilde{B}_\Lambda$ of `Λ`, defined as the
infimum of all g-Bessel bounds of `Λ`. -/
noncomputable def optimalUpperGFrameBound (Λ : ∀ i : ι, H →L[𝕜] K i) : ℝ :=
  sInf {B : ℝ | IsGBesselWithBound Λ B}

/-- Definitional equation for `optimalUpperGFrameBound`. -/
theorem optimalUpperGFrameBound_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    optimalUpperGFrameBound Λ = sInf {B : ℝ | IsGBesselWithBound Λ B} := by rfl

/-- Minimality `optimalUpperGFrameBound Λ ≤ B` for every g-Bessel bound `B` of `Λ`. -/
theorem optimalUpperGFrameBound_le {Λ : ∀ i : ι, H →L[𝕜] K i} {B : ℝ}
    (hB : IsGBesselWithBound Λ B) : optimalUpperGFrameBound Λ ≤ B :=
  csInf_le ⟨0, fun _ h ↦ h.nonneg⟩ hB

/-- The optimal lower g-frame bound $\widetilde{A}_\Lambda$ of `Λ`, defined as the supremum of all
positive lower g-frame constants `A` for `Λ`. -/
noncomputable def optimalLowerGFrameBound (Λ : ∀ i : ι, H →L[𝕜] K i) : ℝ :=
  sSup {A : ℝ | 0 < A ∧ ∀ f : H, A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2}
/-- Definitional equation for `optimalLowerGFrameBound`. -/
theorem optimalLowerGFrameBound_def (Λ : ∀ i : ι, H →L[𝕜] K i) : optimalLowerGFrameBound Λ =
    sSup {A : ℝ | 0 < A ∧ ∀ f : H, A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2} := by rfl

/-- Two g-frames `Θ` and `Λ` are $Q$-equivalent via `Q : H →L[𝕜] H` if `Q` is invertible and
`Θ i = (Λ i).comp Q` for every `i`. -/
def AreQEquivalentGFrames (Θ Λ : ∀ i : ι, H →L[𝕜] K i) (Q : H →L[𝕜] H) : Prop :=
  IsGFrame Θ ∧ IsGFrame Λ ∧ IsUnit Q ∧ ∀ i : ι, Θ i = (Λ i).comp Q
/-- Definitional equation for `AreQEquivalentGFrames`. -/
theorem areQEquivalentGFrames_def (Θ Λ : ∀ i : ι, H →L[𝕜] K i) (Q : H →L[𝕜] H) :
    AreQEquivalentGFrames Θ Λ Q =
      (IsGFrame Θ ∧ IsGFrame Λ ∧ IsUnit Q ∧ ∀ i : ι, Θ i = (Λ i).comp Q) := by rfl
/-- Characterization of `AreQEquivalentGFrames`. -/
@[simp, grind =] theorem areQEquivalentGFrames_iff {Θ Λ : ∀ i : ι, H →L[𝕜] K i} {Q : H →L[𝕜] H} :
    AreQEquivalentGFrames Θ Λ Q ↔
      IsGFrame Θ ∧ IsGFrame Λ ∧ IsUnit Q ∧ ∀ i : ι, Θ i = (Λ i).comp Q := by rfl

/-- Two g-frames `Θ` and `Λ` are equivalent if they are $Q$-equivalent for some invertible
operator `Q : H →L[𝕜] H`. -/
def AreEquivalentGFrames (Θ Λ : ∀ i : ι, H →L[𝕜] K i) : Prop :=
  ∃ Q : H →L[𝕜] H, AreQEquivalentGFrames Θ Λ Q
/-- Definitional equation for `AreEquivalentGFrames`. -/
theorem areEquivalentGFrames_def (Θ Λ : ∀ i : ι, H →L[𝕜] K i) :
    AreEquivalentGFrames Θ Λ = ∃ Q : H →L[𝕜] H, AreQEquivalentGFrames Θ Λ Q := by rfl
/-- Characterization of `AreEquivalentGFrames`. -/
@[simp, grind =] theorem areEquivalentGFrames_iff {Θ Λ : ∀ i : ι, H →L[𝕜] K i} :
    AreEquivalentGFrames Θ Λ ↔ ∃ Q : H →L[𝕜] H, AreQEquivalentGFrames Θ Λ Q := by rfl

private lemma isGFrame_comp_isUnit {Λ : ∀ i : ι, H →L[𝕜] K i} {Q : H →L[𝕜] H}
    (hΛ : IsGFrame Λ) (hQ : IsUnit Q) : IsGFrame (fun i ↦ (Λ i).comp Q) := by
  obtain ⟨A, B, hAB⟩ := isGFrame_iff.mp hΛ
  obtain ⟨u, rfl⟩ := hQ
  let Qinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  let c₁ : ℝ := max ‖Qinv‖ 1
  let c₂ : ℝ := max ‖(u : H →L[𝕜] H)‖ 1
  have hc₁_ge : 1 ≤ c₁ := le_max_right _ _
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one hc₁_ge
  have hc₂_ge : 1 ≤ c₂ := le_max_right _ _
  have hA' : 0 < A * (c₁ ^ 2)⁻¹ := mul_pos hAB.lower_pos (inv_pos.mpr (sq_pos_of_pos hc₁_pos))
  have hle' : A * (c₁ ^ 2)⁻¹ ≤ B * c₂ ^ 2 := by
    calc A * (c₁ ^ 2)⁻¹ ≤ A * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by nlinarith)) hAB.lower_pos.le
      _ ≤ B * 1 := by linarith [hAB.le]
      _ ≤ B * c₂ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hAB.upper_pos.le
  refine isGFrame_iff.mpr ⟨A * (c₁ ^ 2)⁻¹, B * c₂ ^ 2, isGFrameWithBounds_iff.mpr
    ⟨hA', hle', fun f ↦ ⟨hAB.summable ((u : H →L[𝕜] H) f), ?_, ?_⟩⟩⟩
  · have hf : Qinv ((u : H →L[𝕜] H) f) = f := DFunLike.congr_fun u.inv_mul f
    have hn : ‖f‖ ≤ c₁ * ‖(u : H →L[𝕜] H) f‖ := by
      calc ‖f‖ = ‖Qinv ((u : H →L[𝕜] H) f)‖ := by rw [hf]
        _ ≤ ‖Qinv‖ * ‖(u : H →L[𝕜] H) f‖ := Qinv.le_opNorm _
        _ ≤ c₁ * ‖(u : H →L[𝕜] H) f‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hsq : (c₁ ^ 2)⁻¹ * ‖f‖ ^ 2 ≤ ‖(u : H →L[𝕜] H) f‖ ^ 2 :=
      (inv_mul_le_iff₀ (sq_pos_of_pos hc₁_pos)).mpr
        ((pow_le_pow_left₀ (norm_nonneg f) hn 2).trans_eq (mul_pow _ _ 2))
    calc (A * (c₁ ^ 2)⁻¹) * ‖f‖ ^ 2 = A * ((c₁ ^ 2)⁻¹ * ‖f‖ ^ 2) := by ring
      _ ≤ A * ‖(u : H →L[𝕜] H) f‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hAB.lower_pos.le
      _ ≤ ∑' i, ‖Λ i ((u : H →L[𝕜] H) f)‖ ^ 2 := hAB.lower_le _
  · have hn : ‖(u : H →L[𝕜] H) f‖ ≤ c₂ * ‖f‖ :=
      ((u : H →L[𝕜] H).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (mul_pow c₂ ‖f‖ 2)
    exact (hAB.le_upper _).trans
      ((mul_le_mul_of_nonneg_left hsq hAB.upper_pos.le).trans_eq (by ring))

/-- Right-composing a fiberwise family `Λ` with an invertible operator `Q : H →L[𝕜] H` preserves
`IsGFrame`. -/
theorem isGFrame_comp_isUnit_iff {Λ : ∀ i : ι, H →L[𝕜] K i} {Q : H →L[𝕜] H} (hQ : IsUnit Q) :
    IsGFrame (fun i ↦ (Λ i).comp Q) ↔ IsGFrame Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isGFrame_comp_isUnit h hQ⟩
  obtain ⟨u, rfl⟩ := hQ
  have hrec : (fun i ↦ ((Λ i).comp (u : H →L[𝕜] H)).comp ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)) =
      Λ := by
    funext i; rw [comp_assoc, ← mul_def, u.mul_inv, one_def, comp_id]
  exact hrec ▸ isGFrame_comp_isUnit h (Units.isUnit u⁻¹)

/-- Reflexivity of `AreEquivalentGFrames` on g-frames. -/
theorem AreEquivalentGFrames.refl {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) :
    AreEquivalentGFrames Λ Λ :=
  ⟨1, hΛ, hΛ, isUnit_one, fun i ↦ (comp_id (Λ i)).symm⟩

/-- Symmetry of `AreEquivalentGFrames`. -/
theorem AreEquivalentGFrames.symm {Θ Λ : ∀ i : ι, H →L[𝕜] K i}
    (h : AreEquivalentGFrames Θ Λ) : AreEquivalentGFrames Λ Θ := by
  obtain ⟨Q, hΘ, hΛ, ⟨u, rfl⟩, hcomp⟩ := areEquivalentGFrames_iff.mp h
  refine ⟨((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H), hΛ, hΘ, Units.isUnit u⁻¹, fun i ↦ ?_⟩
  rw [hcomp i, comp_assoc, ← mul_def, u.mul_inv, one_def, comp_id]

/-- Transitivity of `AreEquivalentGFrames`. -/
theorem AreEquivalentGFrames.trans {Θ Λ Ξ : ∀ i : ι, H →L[𝕜] K i}
    (h₁ : AreEquivalentGFrames Θ Λ) (h₂ : AreEquivalentGFrames Λ Ξ) :
    AreEquivalentGFrames Θ Ξ := by
  obtain ⟨Q₁, hΘ, _, hQ₁, hcomp₁⟩ := areEquivalentGFrames_iff.mp h₁
  obtain ⟨Q₂, _, hΞ, hQ₂, hcomp₂⟩ := areEquivalentGFrames_iff.mp h₂
  refine ⟨Q₂.comp Q₁, hΘ, hΞ, hQ₂.mul hQ₁, fun i ↦ ?_⟩
  rw [hcomp₁ i, hcomp₂ i, comp_assoc]

private lemma sum_single_coord [DecidableEq ι] (s : Finset ι) (g : ∀ i, K i) (j : ι) :
    (∑ i ∈ s, lp.single 2 i (g i) : lp K 2) j = if j ∈ s then g j else 0 := by
  refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
  rw [Finset.sum_insert hat, lp.coeFn_add, Pi.add_apply, lp.coeFn_single, ih]
  by_cases hja : j = a
  · subst hja; simp [hat]
  · simp [hja]

private lemma norm_sum_single_sq [DecidableEq ι] (s : Finset ι) (g : ∀ i, K i) :
    ‖(∑ i ∈ s, lp.single 2 i (g i) : lp K 2)‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
    (∑ i ∈ s, lp.single 2 i (g i) : lp K 2)
  rw [h2] at hn; simp only [Real.rpow_two] at hn
  rw [hn, tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    change ‖(∑ k ∈ s, lp.single 2 k (g k) : lp K 2) i‖ ^ 2 = ‖g i‖ ^ 2
    rw [sum_single_coord s g i]; simp [hi]
  · intro j hjs
    change ‖(∑ k ∈ s, lp.single 2 k (g k) : lp K 2) j‖ ^ 2 = 0
    rw [sum_single_coord s g j]; simp [hjs]

end OptimalDefsAndEquivalence

section OptimalCompleteAndRiesz

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

private lemma isGBesselWithBound_opNorm_gFrameCLM {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGBessel Λ) : IsGBesselWithBound Λ ‖gFrameCLM Λ‖ := by
  rw [isGBesselWithBound_iff]
  refine ⟨norm_nonneg _, fun f ↦ ⟨hΛ.summable f, ?_⟩⟩
  rw [← norm_gAnalysisCLM_apply_sq hΛ, gFrameCLM_def, gSynthesisCLM_def,
    norm_adjoint_comp_self, ← sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((gAnalysisCLM Λ).le_opNorm f) 2

/-- For any g-Bessel family `Λ`, the optimal upper bound equals `‖gFrameCLM Λ‖`. -/
theorem optimalUpperGFrameBound_eq_opNorm_gFrameCLM {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGBessel Λ) : optimalUpperGFrameBound Λ = ‖gFrameCLM Λ‖ :=
  le_antisymm (optimalUpperGFrameBound_le (isGBesselWithBound_opNorm_gFrameCLM hΛ))
    (le_csInf (isGBessel_iff.mp hΛ) fun _ hB ↦ hB.opNorm_gFrameCLM_le)

/-- For any g-Bessel family `Λ`, `optimalUpperGFrameBound Λ = ‖gAnalysisCLM Λ‖ ^ 2`. -/
theorem optimalUpperGFrameBound_eq_opNorm_gAnalysisCLM_sq {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGBessel Λ) : optimalUpperGFrameBound Λ = ‖gAnalysisCLM Λ‖ ^ 2 := by
  rw [optimalUpperGFrameBound_eq_opNorm_gFrameCLM hΛ, gFrameCLM_def, gSynthesisCLM_def,
    norm_adjoint_comp_self, sq]

/-- Every g-Bessel family `Λ` achieves its optimal upper bound `optimalUpperGFrameBound Λ`. -/
theorem isGBesselWithBound_optimalUpperGFrameBound {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGBessel Λ) : IsGBesselWithBound Λ (optimalUpperGFrameBound Λ) := by
  rw [optimalUpperGFrameBound_eq_opNorm_gFrameCLM hΛ]
  exact isGBesselWithBound_opNorm_gFrameCLM hΛ

private lemma opNorm_ringInverse_gFrameCLM_pos [Nontrivial H] {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) : 0 < ‖Ring.inverse (gFrameCLM Λ)‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hRx : Ring.inverse (gFrameCLM Λ) x ≠ 0 := fun h0 ↦ by
    have hx' := DFunLike.congr_fun (gFrameCLM_comp_ringInverse hΛ) x
    rw [comp_apply, h0, map_zero, one_apply_eq_self] at hx'; exact hx hx'.symm
  exact norm_pos_iff.mpr fun h0 ↦ hRx (by simp [h0])

private lemma norm_sq_le_opNorm_ringInverse_mul {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) (x : H) :
    ‖x‖ ^ 2 ≤ ‖Ring.inverse (gFrameCLM Λ)‖ * ‖gAnalysisCLM Λ x‖ ^ 2 := by
  have hx : gSynthesisCLM (canonicalDualGFrame Λ) (gAnalysisCLM Λ x) = x := by
    rw [← gMixedFrameCLM_apply, gMixedFrameCLM_canonicalDualGFrame_left hΛ, one_apply_eq_self]
  have hnorm : ‖x‖ ≤ ‖gSynthesisCLM (canonicalDualGFrame Λ)‖ * ‖gAnalysisCLM Λ x‖ := by
    conv_lhs => rw [← hx]
    exact (gSynthesisCLM (canonicalDualGFrame Λ)).le_opNorm (gAnalysisCLM Λ x)
  have hsyn_sq : ‖gSynthesisCLM (canonicalDualGFrame Λ)‖ ^ 2 = ‖Ring.inverse (gFrameCLM Λ)‖ := by
    rw [← gFrameCLM_canonicalDualGFrame hΛ, gFrameCLM_def, gSynthesisCLM_def,
      norm_adjoint_comp_self, LinearIsometryEquiv.norm_map, sq]
  calc ‖x‖ ^ 2 ≤ (‖gSynthesisCLM (canonicalDualGFrame Λ)‖ * ‖gAnalysisCLM Λ x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) hnorm 2
    _ = ‖Ring.inverse (gFrameCLM Λ)‖ * ‖gAnalysisCLM Λ x‖ ^ 2 := by rw [mul_pow, hsyn_sq]

private lemma mem_lowerBoundsSet_inv_opNorm_ringInverse [Nontrivial H]
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) :
    ‖Ring.inverse (gFrameCLM Λ)‖⁻¹ ∈
      {A : ℝ | 0 < A ∧ ∀ f : H, A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2} := by
  have hpos := opNorm_ringInverse_gFrameCLM_pos hΛ
  refine ⟨inv_pos.mpr hpos, fun f ↦ (inv_mul_le_iff₀ hpos).mpr ?_⟩
  rw [← norm_gAnalysisCLM_apply_sq hΛ.isGBessel]
  exact norm_sq_le_opNorm_ringInverse_mul hΛ f

private lemma le_inv_opNorm_ringInverse_of_mem_lowerBoundsSet [Nontrivial H]
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) {A : ℝ}
    (hA : A ∈ {A : ℝ | 0 < A ∧ ∀ f : H, A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2}) :
    A ≤ ‖Ring.inverse (gFrameCLM Λ)‖⁻¹ := by
  obtain ⟨hA_pos, hA_le⟩ := hA
  obtain ⟨B₀, hB₀⟩ := isGBessel_iff.mp hΛ.isGBessel
  have hB : IsGBesselWithBound Λ (max B₀ A) := hB₀.mono (le_max_left _ _)
  have hAB : IsGFrameWithBounds Λ A (max B₀ A) := isGFrameWithBounds_iff.mpr
    ⟨hA_pos, le_max_right _ _, fun f ↦ ⟨hB.summable f, hA_le f, hB.tsum_le f⟩⟩
  exact (le_inv_comm₀ hA_pos (opNorm_ringInverse_gFrameCLM_pos hΛ)).mpr
    hAB.opNorm_ringInverse_gFrameCLM_le

/-- On a nontrivial Hilbert space `H`, the optimal lower bound of a g-frame `Λ` equals
`‖Ring.inverse (gFrameCLM Λ)‖⁻¹`. -/
theorem optimalLowerGFrameBound_eq_inv_opNorm_ringInverse [Nontrivial H]
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) :
    optimalLowerGFrameBound Λ = ‖Ring.inverse (gFrameCLM Λ)‖⁻¹ := by
  rw [optimalLowerGFrameBound_def]
  have hmem := mem_lowerBoundsSet_inv_opNorm_ringInverse hΛ
  have hbdd : BddAbove {A : ℝ | 0 < A ∧ ∀ f : H, A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2} :=
    ⟨‖Ring.inverse (gFrameCLM Λ)‖⁻¹, fun _ hA ↦
      le_inv_opNorm_ringInverse_of_mem_lowerBoundsSet hΛ hA⟩
  exact le_antisymm
    (csSup_le ⟨_, hmem⟩ fun _ hA ↦ le_inv_opNorm_ringInverse_of_mem_lowerBoundsSet hΛ hA)
    (le_csSup hbdd hmem)

/-- On a nontrivial Hilbert space `H`,
`(optimalLowerGFrameBound Λ)⁻¹ = ‖Ring.inverse (gFrameCLM Λ)‖` for any g-frame `Λ`. -/
theorem inv_optimalLowerGFrameBound_eq_opNorm_ringInverse [Nontrivial H]
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) :
    (optimalLowerGFrameBound Λ)⁻¹ = ‖Ring.inverse (gFrameCLM Λ)‖ := by
  rw [optimalLowerGFrameBound_eq_inv_opNorm_ringInverse hΛ, inv_inv]

/-- Positivity `0 < optimalLowerGFrameBound Λ` on a nontrivial Hilbert space `H`. -/
theorem optimalLowerGFrameBound_pos [Nontrivial H] {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) : 0 < optimalLowerGFrameBound Λ := by
  rw [optimalLowerGFrameBound_eq_inv_opNorm_ringInverse hΛ]
  exact inv_pos.mpr (opNorm_ringInverse_gFrameCLM_pos hΛ)

/-- Maximality `A ≤ optimalLowerGFrameBound Λ` for any `(A, B)`-g-frame `Λ` on a nontrivial
Hilbert space `H`. -/
theorem le_optimalLowerGFrameBound [Nontrivial H] {Λ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}
    (hΛ : IsGFrameWithBounds Λ A B) : A ≤ optimalLowerGFrameBound Λ := by
  rw [optimalLowerGFrameBound_eq_inv_opNorm_ringInverse hΛ.isGFrame]
  exact le_inv_opNorm_ringInverse_of_mem_lowerBoundsSet hΛ.isGFrame ⟨hΛ.lower_pos, hΛ.lower_le⟩

/-- Every g-frame `Λ` on a nontrivial Hilbert space `H` is a g-frame with its optimal bounds
`optimalLowerGFrameBound Λ` and `optimalUpperGFrameBound Λ`. -/
theorem isGFrameWithBounds_optimalBounds [Nontrivial H] {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) :
    IsGFrameWithBounds Λ (optimalLowerGFrameBound Λ) (optimalUpperGFrameBound Λ) := by
  have hupp := isGBesselWithBound_optimalUpperGFrameBound hΛ.isGBessel
  have hmem : optimalLowerGFrameBound Λ ∈
      {A : ℝ | 0 < A ∧ ∀ f : H, A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2} := by
    rw [optimalLowerGFrameBound_eq_inv_opNorm_ringInverse hΛ]
    exact mem_lowerBoundsSet_inv_opNorm_ringInverse hΛ
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hle : optimalLowerGFrameBound Λ ≤ optimalUpperGFrameBound Λ :=
    le_of_mul_le_mul_right ((hmem.2 x₀).trans (hupp.tsum_le x₀))
      (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
  exact isGFrameWithBounds_iff.mpr
    ⟨hmem.1, hle, fun f ↦ ⟨hupp.summable f, hmem.2 f, hupp.tsum_le f⟩⟩

/-- Variational infimum formula for `(optimalLowerGFrameBound Λ)⁻¹` on a nontrivial Hilbert space
`H` in terms of `gAnalysisCLM Λ`. -/
theorem inv_optimalLowerGFrameBound_eq_sInf [Nontrivial H] {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) :
    (optimalLowerGFrameBound Λ)⁻¹ =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x : H, ‖x‖ ^ 2 ≤ C * ‖gAnalysisCLM Λ x‖ ^ 2} := by
  rw [inv_optimalLowerGFrameBound_eq_opNorm_ringInverse hΛ]
  let S : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ x : H, ‖x‖ ^ 2 ≤ C * ‖gAnalysisCLM Λ x‖ ^ 2}
  have hmem : ‖Ring.inverse (gFrameCLM Λ)‖ ∈ S :=
    ⟨norm_nonneg _, norm_sq_le_opNorm_ringInverse_mul hΛ⟩
  have hlow : ∀ C ∈ S, ‖Ring.inverse (gFrameCLM Λ)‖ ≤ C := by
    rintro C ⟨_, hC⟩
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    have hC_pos : 0 < C := by
      by_contra hle; push Not at hle
      linarith [(hC x₀).trans (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _))]
    have hCinv : C⁻¹ ∈ {A : ℝ | 0 < A ∧ ∀ f : H, A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2} :=
      ⟨inv_pos.mpr hC_pos, fun f ↦ (inv_mul_le_iff₀ hC_pos).mpr
        (by rw [← norm_gAnalysisCLM_apply_sq hΛ.isGBessel]; exact hC f)⟩
    exact (inv_le_inv₀ hC_pos (opNorm_ringInverse_gFrameCLM_pos hΛ)).mp
      (le_inv_opNorm_ringInverse_of_mem_lowerBoundsSet hΛ hCinv)
  exact (le_antisymm (csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩ hmem)
    (le_csInf ⟨_, hmem⟩ hlow)).symm

/-- Bijectivity characterization of g-Riesz bases via `gSynthesisCLM`: a fiberwise operator family
`Λ` is a g-Riesz basis if and only if `Λ` is g-Bessel and `gSynthesisCLM Λ` is bijective. -/
theorem isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM
    {Λ : ∀ i : ι, H →L[𝕜] K i} :
    IsGRieszBasis Λ ↔ IsGBessel Λ ∧ Function.Bijective (gSynthesisCLM Λ) := by
  refine ⟨fun hΛ ↦ ⟨hΛ.isGRieszSequence.isGBessel, hΛ.bijective_gSynthesisCLM⟩,
    fun ⟨hBess, hbij⟩ ↦ ?_⟩
  have hcomp : IsGComplete Λ :=
    (isGComplete_iff_dense_range_gSynthesisCLM hBess).mpr hbij.2.denseRange
  let e : lp K 2 ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective (gSynthesisCLM Λ)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let c₁ : ℝ := max ‖(e.symm : H →L[𝕜] lp K 2)‖ 1
  let c₂ : ℝ := max ‖gSynthesisCLM Λ‖ 1
  have hc₁_ge : 1 ≤ c₁ := le_max_right _ _
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one hc₁_ge
  have hc₂_ge : 1 ≤ c₂ := le_max_right _ _
  refine isGRieszBasis_iff.mpr ⟨hcomp, isGRieszSequence_iff.mpr
    ⟨(c₁ ^ 2)⁻¹, c₂ ^ 2, isGRieszSequenceWithBounds_iff.mpr
      ⟨inv_pos.mpr (sq_pos_of_pos hc₁_pos),
        (inv_le_one_of_one_le₀ (by nlinarith)).trans (by nlinarith), fun s g ↦ ?_⟩⟩⟩
  classical
  let v : lp K 2 := ∑ i ∈ s, lp.single 2 i (g i)
  rw [← norm_sum_single_sq s g, ← gSynthesisCLM_sum_single hBess s g]
  have hlow_norm : ‖v‖ ≤ c₁ * ‖gSynthesisCLM Λ v‖ := by
    calc ‖v‖ = ‖(e.symm : H →L[𝕜] lp K 2) (gSynthesisCLM Λ v)‖ :=
            congr_arg norm (e.symm_apply_apply v).symm
      _ ≤ ‖(e.symm : H →L[𝕜] lp K 2)‖ * ‖gSynthesisCLM Λ v‖ := le_opNorm _ _
      _ ≤ c₁ * ‖gSynthesisCLM Λ v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hupp_norm : ‖gSynthesisCLM Λ v‖ ≤ c₂ * ‖v‖ :=
    ((gSynthesisCLM Λ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  exact ⟨(inv_mul_le_iff₀ (sq_pos_of_pos hc₁_pos)).mpr
      ((pow_le_pow_left₀ (norm_nonneg v) hlow_norm 2).trans_eq (mul_pow _ _ 2)),
    (pow_le_pow_left₀ (norm_nonneg _) hupp_norm 2).trans_eq (mul_pow _ _ 2)⟩

/-- Bijectivity characterization of g-Riesz bases via `gAnalysisCLM`: a fiberwise operator family
`Λ` is a g-Riesz basis if and only if `Λ` is g-Bessel and `gAnalysisCLM Λ` is bijective. -/
theorem isGRieszBasis_iff_isGBessel_and_bijective_gAnalysisCLM
    {Λ : ∀ i : ι, H →L[𝕜] K i} :
    IsGRieszBasis Λ ↔ IsGBessel Λ ∧ Function.Bijective (gAnalysisCLM Λ) := by
  rw [isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM, gSynthesisCLM_def,
    bijective_adjoint_iff]

/-- For a g-Riesz basis `Λ`, `(gAnalysisCLM (canonicalDualGFrame Λ)).comp (gSynthesisCLM Λ) = 1`. -/
theorem IsGRieszBasis.gAnalysisCLM_canonicalDualGFrame_comp_gSynthesisCLM
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGRieszBasis Λ) :
    (gAnalysisCLM (canonicalDualGFrame Λ)).comp (gSynthesisCLM Λ) = 1 := by
  ext1 c; apply hΛ.isGRieszSequence.injective_gSynthesisCLM
  rw [comp_apply, ← gMixedFrameCLM_apply, gMixedFrameCLM_canonicalDualGFrame_right hΛ.isGFrame,
    one_apply_eq_self, one_apply_eq_self]

/-- For a g-Riesz basis `Λ`, `(gSynthesisCLM Λ).comp (gAnalysisCLM (canonicalDualGFrame Λ)) = 1`. -/
theorem IsGRieszBasis.gSynthesisCLM_comp_gAnalysisCLM_canonicalDualGFrame
    {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGRieszBasis Λ) :
    (gSynthesisCLM Λ).comp (gAnalysisCLM (canonicalDualGFrame Λ)) = 1 := by
  rw [← gMixedFrameCLM_def]; exact gMixedFrameCLM_canonicalDualGFrame_right hΛ.isGFrame

/-- Bound-preserving characterization of g-Riesz bases: `Λ` is an `(A, B)`-g-Riesz basis if and
only if `Λ` is a g-Riesz basis and an `(A, B)`-g-frame. -/
theorem isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds
    {Λ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ} :
    IsGRieszBasisWithBounds Λ A B ↔ IsGRieszBasis Λ ∧ IsGFrameWithBounds Λ A B := by
  refine ⟨fun h ↦ ⟨h.isGRieszBasis, h.isGFrameWithBounds⟩, fun ⟨hR, hF⟩ ↦ ?_⟩
  refine isGRieszBasisWithBounds_iff.mpr ⟨hR.isGComplete,
    isGRieszSequenceWithBounds_iff.mpr ⟨hF.lower_pos, hF.le, fun s g ↦ ?_⟩⟩
  classical
  let v : lp K 2 := ∑ i ∈ s, lp.single 2 i (g i)
  rw [← norm_sum_single_sq s g, ← gSynthesisCLM_sum_single hF.isGBessel s g]
  have hv_eq : gAnalysisCLM (canonicalDualGFrame Λ) (gSynthesisCLM Λ v) = v :=
    DFunLike.congr_fun (IsGRieszBasis.gAnalysisCLM_canonicalDualGFrame_comp_gSynthesisCLM hR) v
  have hlow : ‖v‖ ^ 2 ≤ A⁻¹ * ‖gSynthesisCLM Λ v‖ ^ 2 := by
    conv_lhs => rw [← hv_eq]
    rw [norm_gAnalysisCLM_apply_sq hF.canonicalDualGFrame.isGBessel]
    exact hF.canonicalDualGFrame.le_upper (gSynthesisCLM Λ v)
  have hupp : ‖gSynthesisCLM Λ v‖ ≤ Real.sqrt B * ‖v‖ :=
    ((gSynthesisCLM Λ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hF.isGBesselWithBound.opNorm_gSynthesisCLM_le (norm_nonneg v))
  refine ⟨(le_inv_mul_iff₀ hF.lower_pos).mp hlow, ?_⟩
  calc ‖gSynthesisCLM Λ v‖ ^ 2 ≤ (Real.sqrt B * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hupp 2
    _ = B * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hF.upper_pos.le]

end OptimalCompleteAndRiesz

end Papers.arxiv_1906_07065
