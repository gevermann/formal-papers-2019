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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import Papers.arxiv_1906_07065.Preliminaries

/-!
# Invertibility Characterizations and g-Riesz Basis Multipliers

Operator-theoretic characterizations of invertibility for generalized g-Bessel and g-frame
multipliers on Hilbert spaces under standard Lean axioms, formalizing the first four results of
Section 2 of Abolghasemi, Tolooei, and Moosavianfard (`arXiv:1906.07065v1`).

Building on `Papers.arxiv_1906_07065.Preliminaries` and Douglas's right-factorization theory
from `PaperLib.Analysis.InnerProductSpace.DouglasFactorization`, we establish:

1. Kernel-perturbation characterizations of g-Bessel families `Γ` yielding invertible multipliers
   `gMultiplierCLM U Λ Γ` and `gMultiplierCLM (diagSymbolCLM u) Λ Γ` for a g-frame `Λ`, together
   with universal lower bounds on `‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2`, identification of the
   reduced right Douglas factor through `gSynthesisCLM Λ`, Pythagorean norm decompositions, sharp
   pointwise minimum-norm uniqueness, and operator-norm infimum attainment.
2. Positive factorizations $u_i = v_i^* v_i$ identifying `gMultiplierCLM (diagSymbolCLM u) Γ Γ`
   with `gFrameCLM (symbolComp v Γ)`, and the synthesis-operator parameterization of all g-frames
   `Λ` participating in invertible multipliers with `Γ` and `diagSymbolCLM u`.
3. Continuous linear equivalence between the synthesis kernels `ker (gSynthesisCLM Γ)` and
   `ker (gSynthesisCLM Λ)` for invertible multipliers with invertible or semi-normalized symbols,
   yielding equality of synthesis-kernel excesses (`Module.rank`).
4. Complete invertibility, symbol-injectivity, explicit inverse-multiplier representation, and
   orthonormal-basis norm inequalities for multipliers associated with g-Riesz bases.

## Main declarations

- Synthesis-kernel parameterization and minimal-norm right factors (`Papers.arxiv_1906_07065`):
  `isUnit_gMultiplierCLM_iff_exists_ker_decomp`, `isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists`,
  `inv_optimalLowerGFrameBound_le_mul_opNorm_sq`, `rightFactorThru_gSynthesisCLM_eq`,
  `norm_gAnalysisCLM_symbolComp_sq_eq_add`, `pointwise_minNorm_symbolComp_iff`,
  `opNorm_gAnalysisCLM_symbolComp_le_of_eq_canonicalRightFactor`.
- Explicit counterexamples over `ThreeIntIdx` (`Papers.arxiv_1906_07065`):
  `ThreeIntIdx`, `exists_counterexample_prop21_gBessel_not_gFrame`,
  `exists_counterexample_prop21_part2_norm_and_uniqueness`,
  `exists_counterexample_prop21_part2_not_semiNormalized`.
- Positive symbol factorization and synthesis parameterization (`Papers.arxiv_1906_07065`):
  `gMultiplierCLM_diagSymbolCLM_self_eq_gFrameCLM`, `isUnit_gMultiplierCLM_diagSymbolCLM_self`,
  `isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists_gSynthesisCLM`.
- Synthesis-kernel excess invariance (`Papers.arxiv_1906_07065`):
  `kerGSynthesisEquivOfIsUnitMultiplier`, `rank_ker_gSynthesisCLM_eq_of_isUnit_gMultiplierCLM`,
  `rank_ker_gSynthesisCLM_eq_of_isSemiNormalizedSymbol`.
- Multipliers of g-Riesz bases (`Papers.arxiv_1906_07065`):
  `isUnit_gMultiplierCLM_iff_isGRieszBasis`,
  `isUnit_gMultiplierCLM_diagSymbolCLM_iff_isGRieszBasis`,
  `gMultiplierCLM_injective_of_isGRieszBasis`, `isUnit_gMultiplierCLM_iff_isUnit_symbol`,
  `isUnit_gMultiplierCLM_diagSymbolCLM_iff_isSemiNormalizedSymbol`,
  `ringInverse_gMultiplierCLM_of_isGRieszBasis`,
  `ringInverse_gMultiplierCLM_diagSymbolCLM_of_isGRieszBasis`,
  `norm_gMultiplierCLM_bounds_of_isGRieszBasisWithBounds`,
  `norm_gMultiplierCLM_bounds_of_isGRieszBasis`.

## Source correspondence

From `main.tex` (`arXiv:1906.07065v1`):

- Section 2, Proposition 2.1 (, Eq. , lines 219–280):
  `isUnit_gMultiplierCLM_iff_exists_ker_decomp`, `isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists`,
  `inv_optimalLowerGFrameBound_le_mul_opNorm_sq`, `rightFactorThru_gSynthesisCLM_eq`,
  `norm_gAnalysisCLM_symbolComp_sq_eq_add`, `pointwise_minNorm_symbolComp_iff`,
  `opNorm_gAnalysisCLM_symbolComp_le_of_eq_canonicalRightFactor`.
- Section 2, Proposition 2.2 (lines 293–323):
  `gMultiplierCLM_diagSymbolCLM_self_eq_gFrameCLM`, `isUnit_gMultiplierCLM_diagSymbolCLM_self`,
  `isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists_gSynthesisCLM`.
- Section 2, Proposition 2.3 (, lines 335–372):
  `kerGSynthesisEquivOfIsUnitMultiplier`, `rank_ker_gSynthesisCLM_eq_of_isUnit_gMultiplierCLM`,
  `rank_ker_gSynthesisCLM_eq_of_isSemiNormalizedSymbol`.
- Section 2, Theorem 2.4 (, lines 385–431):
  `isUnit_gMultiplierCLM_iff_isGRieszBasis`,
  `isUnit_gMultiplierCLM_diagSymbolCLM_iff_isGRieszBasis`,
  `gMultiplierCLM_injective_of_isGRieszBasis`, `isUnit_gMultiplierCLM_iff_isUnit_symbol`,
  `isUnit_gMultiplierCLM_diagSymbolCLM_iff_isSemiNormalizedSymbol`,
  `ringInverse_gMultiplierCLM_of_isGRieszBasis`,
  `ringInverse_gMultiplierCLM_diagSymbolCLM_of_isGRieszBasis`,
  `norm_gMultiplierCLM_bounds_of_isGRieszBasisWithBounds`,
  `norm_gMultiplierCLM_bounds_of_isGRieszBasis`.

## Formalization Notes

In `arXiv:1906.07065v1`, Section 2, Proposition 2.1 (, lines 219–280):

1. In Proposition 2.1(1) (lines 220–227), `Λ` is stated only to be a g-Bessel sequence while
   $S_\Lambda^{-1}$ appears in Eq. (2.1), and line 227 prints $T_U \Phi = 0$ where the proof on
   line 240 uses $T_\Lambda \Phi = 0$. Assuming `IsGFrame Λ` and `(gSynthesisCLM Λ).comp Φ = 0`
   yields the intended equivalence (`isUnit_gMultiplierCLM_iff_exists_ker_decomp`,
   `isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists`), while
   `exists_counterexample_prop21_gBessel_not_gFrame` exhibits a nonzero g-Bessel non-g-frame `Λ`
   on `EuclideanSpace ℂ (Fin 2)` over `{0, 1, 2} ⊆ ℤ` for which no invertible multiplier exists.
2. In Proposition 2.1(2) (lines 228–233 and 245–278), the lower bound
   $\|T_{U\Gamma}^*\|^2 \geq (\widetilde{A}_\Lambda \|T^{-1}\|^2)^{-1}$ holds universally
   (`inv_optimalLowerGFrameBound_le_mul_opNorm_sq`), whereas the equality
   $\|T_{U\Gamma_0}^*\|^2 = (\widetilde{A}_\Lambda \|T^{-1}\|^2)^{-1}$ on lines 246 and 277 and
   uniqueness of the operator-norm minimizer need not hold when `Λ` is non-tight and `T` is
   anisotropic (`exists_counterexample_prop21_part2_norm_and_uniqueness`), nor does pointwise
   norm minimality force the canonical form without `IsSemiNormalizedSymbol u`
   (`exists_counterexample_prop21_part2_not_semiNormalized`). Requiring pointwise norm minimality
   `∀ x, ‖gAnalysisCLM (symbolComp u Γ) x‖ ≤ ‖gAnalysisCLM (symbolComp u Γ') x‖` and
   semi-normalized `u` restores the sharp characterization (`pointwise_minNorm_symbolComp_iff`),
   while the canonical choice always attains the operator-norm infimum
   (`opNorm_gAnalysisCLM_symbolComp_le_of_eq_canonicalRightFactor`).
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_1906_07065

/-! ### 1. Synthesis-Kernel Parameterization and Douglas Minimum-Norm Right Factors -/

section MinimalNormCharacterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- Characterization of operator families `Γ` participating in an invertible generalized multiplier
`gMultiplierCLM U Λ Γ` with a g-frame `Λ` and bounded symbol `U`. -/
theorem isUnit_gMultiplierCLM_iff_exists_ker_decomp {U : lp K 2 →L[𝕜] lp K 2}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) :
    IsUnit (gMultiplierCLM U Λ Γ) ↔
      ∃ (T : H →L[𝕜] H) (Φ : H →L[𝕜] lp K 2), IsUnit T ∧
        (gSynthesisCLM Λ).comp Φ = 0 ∧
        U.comp (gAnalysisCLM Γ) =
          (gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp T) + Φ := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · refine ⟨gMultiplierCLM U Λ Γ,
      U.comp (gAnalysisCLM Γ) -
        (gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp (gMultiplierCLM U Λ Γ)),
      hM, ?_, (add_sub_cancel _ _).symm⟩
    rw [ContinuousLinearMap.comp_sub, ← gMultiplierCLM_def, ← ContinuousLinearMap.comp_assoc,
      ← gFrameCLM_def, ← ContinuousLinearMap.comp_assoc, gFrameCLM_comp_ringInverse hΛ,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, sub_self]
  · rintro ⟨T, Φ, hT, hΦ, hdecomp⟩
    have hM_eq : gMultiplierCLM U Λ Γ = T := by
      rw [gMultiplierCLM_def, hdecomp, ContinuousLinearMap.comp_add, hΦ, add_zero,
        ← ContinuousLinearMap.comp_assoc, ← gFrameCLM_def, ← ContinuousLinearMap.comp_assoc,
        gFrameCLM_comp_ringInverse hΛ, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    rwa [hM_eq]

/-- Coordinatewise characterization of g-Bessel families `Γ` participating in an invertible
block-diagonal multiplier `gMultiplierCLM (diagSymbolCLM u) Λ Γ` for a uniformly bounded symbol
`u` and g-frame `Λ`. -/
theorem isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hu : IsUniformlyBoundedFamily u)
    (hΛ : IsGFrame Λ) (hΓ : IsGBessel Γ) :
    IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ↔
      ∃ (T : H →L[𝕜] H) (Φ : H →L[𝕜] lp K 2), IsUnit T ∧
        (gSynthesisCLM Λ).comp Φ = 0 ∧
        ∀ i : ι, symbolComp u Γ i =
          (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T) +
            (lp.evalCLM 𝕜 K 2 i).comp Φ := by
  rw [isUnit_gMultiplierCLM_iff_exists_ker_decomp hΛ]
  refine exists_congr fun T ↦ exists_congr fun Φ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · ext x
    have hx := congr_arg (fun c : lp K 2 ↦ (c : ∀ j, K j) i) (DFunLike.congr_fun h x)
    have hphi : ((lp.evalCLM 𝕜 K 2 i).comp Φ) x = (Φ x : ∀ j, K j) i := rfl
    rw [add_apply, hphi]
    simpa [diagSymbolCLM_apply hu, gAnalysisCLM_apply hΓ, gAnalysisCLM_apply hΛ.isGBessel,
      symbolComp_apply] using hx
  · ext x i
    have hx := DFunLike.congr_fun (h i) x
    have hphi : ((lp.evalCLM 𝕜 K 2 i).comp Φ) x = (Φ x : ∀ j, K j) i := rfl
    rw [add_apply, hphi] at hx
    simpa [diagSymbolCLM_apply hu, gAnalysisCLM_apply hΓ, gAnalysisCLM_apply hΛ.isGBessel,
      symbolComp_apply] using hx

/-- Universal lower bound `(optimalLowerGFrameBound Λ * ‖M⁻¹‖ ^ 2)⁻¹ ≤ ‖gAnalysisCLM (uΓ)‖ ^ 2`
for any invertible block-diagonal multiplier `M = gMultiplierCLM (diagSymbolCLM u) Λ Γ` on a
nontrivial Hilbert space `H`. -/
theorem inv_optimalLowerGFrameBound_le_mul_opNorm_sq [Nontrivial H]
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hΛ : IsGFrame Λ) (hΓ : IsGBessel Γ)
    (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    (optimalLowerGFrameBound Λ *
      ‖Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)‖ ^ 2)⁻¹ ≤
      ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2 := by
  set M : H →L[𝕜] H := gMultiplierCLM (diagSymbolCLM u) Λ Γ with hM_def
  have hM_adj : M.adjoint = (gSynthesisCLM (symbolComp u Γ)).comp (gAnalysisCLM Λ) := by
    rw [hM_def, gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu Λ hΓ,
      adjoint_gMixedFrameCLM, gMixedFrameCLM_def]
  have hMinv_pos : 0 < ‖Ring.inverse M‖ := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    have hne : Ring.inverse M x₀ ≠ 0 := fun h0 ↦ by
      have hx' : M (Ring.inverse M x₀) = x₀ :=
        DFunLike.congr_fun (Ring.mul_inverse_cancel M hM) x₀
      rw [h0, map_zero] at hx'
      exact hx₀ hx'.symm
    exact norm_pos_iff.mpr fun h0 ↦ hne (by simp [h0])
  have hMinv_sq_pos : 0 < ‖Ring.inverse M‖ ^ 2 := sq_pos_of_pos hMinv_pos
  have hMaj : ∀ x : H,
      ‖x‖ ^ 2 ≤ (‖Ring.inverse M‖ ^ 2 * ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2) *
        ‖gAnalysisCLM Λ x‖ ^ 2 := by
    intro x
    have hx_id : (Ring.inverse M).adjoint (M.adjoint x) = x := by
      have hmul' : M.comp (Ring.inverse M) = 1 := Ring.mul_inverse_cancel M hM
      have hleft : (Ring.inverse M).adjoint.comp M.adjoint = 1 := by
        simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.one_def,
          ContinuousLinearMap.adjoint_id] using congr_arg ContinuousLinearMap.adjoint hmul'
      exact DFunLike.congr_fun hleft x
    have hnorm1 : ‖x‖ ≤ ‖Ring.inverse M‖ * ‖M.adjoint x‖ := by
      conv_lhs => rw [← hx_id]
      simpa only [LinearIsometryEquiv.norm_map] using
        (Ring.inverse M).adjoint.le_opNorm (M.adjoint x)
    have hnorm2 : ‖M.adjoint x‖ ≤ ‖gAnalysisCLM (symbolComp u Γ)‖ * ‖gAnalysisCLM Λ x‖ := by
      rw [hM_adj, ContinuousLinearMap.comp_apply]
      simpa only [gSynthesisCLM_def, LinearIsometryEquiv.norm_map] using
        (gSynthesisCLM (symbolComp u Γ)).le_opNorm (gAnalysisCLM Λ x)
    have hcomb : ‖x‖ ≤ (‖Ring.inverse M‖ * ‖gAnalysisCLM (symbolComp u Γ)‖) *
        ‖gAnalysisCLM Λ x‖ := by
      calc ‖x‖ ≤ ‖Ring.inverse M‖ * ‖M.adjoint x‖ := hnorm1
        _ ≤ ‖Ring.inverse M‖ * (‖gAnalysisCLM (symbolComp u Γ)‖ * ‖gAnalysisCLM Λ x‖) :=
            mul_le_mul_of_nonneg_left hnorm2 (norm_nonneg _)
        _ = (‖Ring.inverse M‖ * ‖gAnalysisCLM (symbolComp u Γ)‖) * ‖gAnalysisCLM Λ x‖ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg x) hcomb 2).trans_eq (by ring)
  have hsInf_le : (optimalLowerGFrameBound Λ)⁻¹ ≤
      ‖Ring.inverse M‖ ^ 2 * ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2 := by
    rw [inv_optimalLowerGFrameBound_eq_sInf hΛ]
    refine csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩
      ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), hMaj⟩
  rw [mul_inv, mul_comm (optimalLowerGFrameBound Λ)⁻¹]
  exact (inv_mul_le_iff₀ hMinv_sq_pos).mpr hsInf_le

/-- For any g-frame `Λ` and bounded operator `T : H →L[𝕜] H`, `T.range ≤ (gSynthesisCLM Λ).range`
and the reduced right Douglas factor `T.rightFactorThru (gSynthesisCLM Λ)` equals
`(gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp T)`. -/
theorem rightFactorThru_gSynthesisCLM_eq {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) (T : H →L[𝕜] H) :
    T.range ≤ (gSynthesisCLM Λ).range ∧
      T.rightFactorThru (gSynthesisCLM Λ) =
        (gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp T) := by
  let D : H →L[𝕜] lp K 2 := (gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp T)
  have hcomp : (gSynthesisCLM Λ).comp D = T := by
    dsimp only [D]
    rw [← ContinuousLinearMap.comp_assoc, ← gFrameCLM_def, ← ContinuousLinearMap.comp_assoc,
      gFrameCLM_comp_ringInverse hΛ, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hrange : T.range ≤ (gSynthesisCLM Λ).range := by
    rw [← hcomp]
    rintro _ ⟨x, rfl⟩
    exact ⟨D x, rfl⟩
  refine ⟨hrange, ((ContinuousLinearMap.eq_rightFactorThru_iff hrange).mpr ⟨hcomp, ?_⟩).symm⟩
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_orthogonal']
  intro c hc
  have hc0 : gSynthesisCLM Λ c = 0 := hc
  change ⟪gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) (T x)), c⟫_𝕜 = 0
  rw [← inner_eq_zero_symm, ← inner_gSynthesisCLM_left, hc0, inner_zero_left]

/-- Pythagorean norm identity for `gAnalysisCLM (symbolComp u Γ)` whenever
`gMultiplierCLM (diagSymbolCLM u) Λ Γ = T` for a g-frame `Λ` and g-Bessel `Γ`. -/
theorem norm_gAnalysisCLM_symbolComp_sq_eq_add {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} {T : H →L[𝕜] H}
    (hu : IsUniformlyBoundedFamily u) (hΛ : IsGFrame Λ) (hΓ : IsGBessel Γ)
    (hM : gMultiplierCLM (diagSymbolCLM u) Λ Γ = T) (x : H) :
    ‖gAnalysisCLM (symbolComp u Γ) x‖ ^ 2 =
      ‖(gAnalysisCLM Λ) (Ring.inverse (gFrameCLM Λ) (T x))‖ ^ 2 +
        ‖gAnalysisCLM (symbolComp u Γ) x -
          (gAnalysisCLM Λ) (Ring.inverse (gFrameCLM Λ) (T x))‖ ^ 2 := by
  have hD : (gSynthesisCLM Λ).comp (gAnalysisCLM (symbolComp u Γ)) = T := by
    rwa [← gMixedFrameCLM_def, ← gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu Λ hΓ]
  have hpyth := ContinuousLinearMap.norm_apply_sq_eq_rightFactorThru_add hD x
  rw [(rightFactorThru_gSynthesisCLM_eq hΛ T).2] at hpyth
  simpa only [sub_apply, ContinuousLinearMap.comp_apply] using hpyth

/-- Sharp pointwise minimum-norm characterization of `symbolComp u Γ` among all g-Bessel families
`Γ'` realizing the same invertible multiplier `gMultiplierCLM (diagSymbolCLM u) Λ Γ` for a
semi-normalized symbol `u` and g-frame `Λ`. -/
theorem pointwise_minNorm_symbolComp_iff {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hu : IsSemiNormalizedSymbol u)
    (hΛ : IsGFrame Λ) (hΓ : IsGBessel Γ) :
    (IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
      ∀ (Γ' : ∀ i : ι, H →L[𝕜] K i), IsGBessel Γ' →
        gMultiplierCLM (diagSymbolCLM u) Λ Γ' = gMultiplierCLM (diagSymbolCLM u) Λ Γ →
        ∀ x : H, ‖gAnalysisCLM (symbolComp u Γ) x‖ ≤ ‖gAnalysisCLM (symbolComp u Γ') x‖) ↔
      ∃ T : H →L[𝕜] H, IsUnit T ∧
        ∀ i : ι, symbolComp u Γ i = (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T) := by
  refine ⟨fun ⟨hM, hmin⟩ ↦ ?_, ?_⟩
  · set T : H →L[𝕜] H := gMultiplierCLM (diagSymbolCLM u) Λ Γ
    let Θ₀ : ∀ i : ι, H →L[𝕜] K i := fun i ↦ (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T)
    have hΘ₀_eq : Θ₀ = fun i ↦ (canonicalDualGFrame Λ i).comp T := by
      funext i
      rw [canonicalDualGFrame_def, ContinuousLinearMap.comp_assoc]
    have hΘ₀_frame : IsGFrame Θ₀ := by
      rw [hΘ₀_eq]
      exact (isGFrame_comp_isUnit_iff hM).mpr hΛ.canonicalDualGFrame
    let Γ₀ : ∀ i : ι, H →L[𝕜] K i := symbolComp (invSymbolFamily u) Θ₀
    have hΓ₀_bess : IsGBessel Γ₀ :=
      IsGBessel.symbolComp hΘ₀_frame.isGBessel hu.isUniformlyBoundedFamily_invSymbolFamily
    have huΓ₀ : symbolComp u Γ₀ = Θ₀ := by
      funext i
      dsimp only [Γ₀]
      rw [symbolComp_def, symbolComp_def, ← ContinuousLinearMap.comp_assoc, invSymbolFamily_def,
        ← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ (hu.isUnit i),
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    have hAnalysis_Θ₀ : gAnalysisCLM Θ₀ =
        (gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp T) := by
      ext x i
      change (gAnalysisCLM Θ₀ x : ∀ j, K j) i =
        (gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) (T x)) : ∀ j, K j) i
      rw [gAnalysisCLM_apply hΘ₀_frame.isGBessel, gAnalysisCLM_apply hΛ.isGBessel]
      rfl
    have hM_Γ₀ : gMultiplierCLM (diagSymbolCLM u) Λ Γ₀ = T := by
      rw [gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu.isUniformlyBoundedFamily Λ
        hΓ₀_bess, huΓ₀, gMixedFrameCLM_def, hAnalysis_Θ₀, ← ContinuousLinearMap.comp_assoc,
        ← gFrameCLM_def, ← ContinuousLinearMap.comp_assoc, gFrameCLM_comp_ringInverse hΛ,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    refine ⟨T, hM, fun i ↦ ?_⟩
    ext x
    have hle := hmin Γ₀ hΓ₀_bess hM_Γ₀ x
    rw [huΓ₀, hAnalysis_Θ₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hle
    have hle_sq : ‖gAnalysisCLM (symbolComp u Γ) x‖ ^ 2 ≤
        ‖gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) (T x))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hpyth := norm_gAnalysisCLM_symbolComp_sq_eq_add hu.isUniformlyBoundedFamily hΛ hΓ rfl x
    set d : lp K 2 := gAnalysisCLM (symbolComp u Γ) x -
      gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) (T x))
    have hdiff_sq : ‖d‖ ^ 2 = 0 := by linarith [sq_nonneg ‖d‖]
    have hdiff_eq : gAnalysisCLM (symbolComp u Γ) x =
        gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) (T x)) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have hcoord := congr_arg (fun c : lp K 2 ↦ (c : ∀ j, K j) i) hdiff_eq
    simpa [gAnalysisCLM_apply (IsGBessel.symbolComp hΓ hu.isUniformlyBoundedFamily),
      gAnalysisCLM_apply hΛ.isGBessel] using hcoord
  · rintro ⟨T, hT, hcomp⟩
    have hAnalysis : gAnalysisCLM (symbolComp u Γ) =
        (gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp T) := by
      ext x i
      change (gAnalysisCLM (symbolComp u Γ) x : ∀ j, K j) i =
        (gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) (T x)) : ∀ j, K j) i
      rw [gAnalysisCLM_apply (IsGBessel.symbolComp hΓ hu.isUniformlyBoundedFamily),
        gAnalysisCLM_apply hΛ.isGBessel, hcomp i]
      rfl
    have hM_eq : gMultiplierCLM (diagSymbolCLM u) Λ Γ = T := by
      rw [gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu.isUniformlyBoundedFamily Λ hΓ,
        gMixedFrameCLM_def, hAnalysis, ← ContinuousLinearMap.comp_assoc, ← gFrameCLM_def,
        ← ContinuousLinearMap.comp_assoc, gFrameCLM_comp_ringInverse hΛ,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    refine ⟨hM_eq ▸ hT, fun Γ' hΓ' hM' x ↦ ?_⟩
    rw [hM_eq] at hM'
    have hD' : (gSynthesisCLM Λ).comp (gAnalysisCLM (symbolComp u Γ')) = T := by
      rwa [← gMixedFrameCLM_def,
        ← gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu.isUniformlyBoundedFamily Λ hΓ']
    have hle := ContinuousLinearMap.norm_rightFactorThru_apply_le hD' x
    rwa [(rightFactorThru_gSynthesisCLM_eq hΛ T).2, ← hAnalysis] at hle

/-- Operator-norm minimality, variational `sInf` formula, and tight-g-frame exact norm identity
for the canonical right factor `symbolComp u Γ i = (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T)`
of an invertible target `T`. -/
theorem opNorm_gAnalysisCLM_symbolComp_le_of_eq_canonicalRightFactor
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i} {T : H →L[𝕜] H}
    (hu : IsUniformlyBoundedFamily u) (hΛ : IsGFrame Λ) (hΓ : IsGBessel Γ)
    (hT : IsUnit T)
    (hcomp : ∀ i : ι, symbolComp u Γ i = (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T)) :
    gMultiplierCLM (diagSymbolCLM u) Λ Γ = T ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
      (∀ (Γ' : ∀ i : ι, H →L[𝕜] K i), IsGBessel Γ' →
        gMultiplierCLM (diagSymbolCLM u) Λ Γ' = T →
        ‖gAnalysisCLM (symbolComp u Γ)‖ ≤ ‖gAnalysisCLM (symbolComp u Γ')‖) ∧
      ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2 =
        sInf {B : ℝ | 0 ≤ B ∧ ∀ x : H, ‖T.adjoint x‖ ^ 2 ≤ B * ‖gAnalysisCLM Λ x‖ ^ 2} ∧
      (∀ A : ℝ, IsTightGFrameWithBound Λ A → Nontrivial H →
        ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2 = (optimalLowerGFrameBound Λ)⁻¹ * ‖T‖ ^ 2) := by
  have hAnalysis : gAnalysisCLM (symbolComp u Γ) =
      (gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp T) := by
    ext x i
    change (gAnalysisCLM (symbolComp u Γ) x : ∀ j, K j) i =
      (gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) (T x)) : ∀ j, K j) i
    rw [gAnalysisCLM_apply (IsGBessel.symbolComp hΓ hu), gAnalysisCLM_apply hΛ.isGBessel, hcomp i]
    rfl
  have hR_eq : gAnalysisCLM (symbolComp u Γ) = T.rightFactorThru (gSynthesisCLM Λ) := by
    rw [hAnalysis, (rightFactorThru_gSynthesisCLM_eq hΛ T).2]
  have hM_eq : gMultiplierCLM (diagSymbolCLM u) Λ Γ = T := by
    rw [gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu Λ hΓ, gMixedFrameCLM_def,
      hAnalysis, ← ContinuousLinearMap.comp_assoc, ← gFrameCLM_def,
      ← ContinuousLinearMap.comp_assoc, gFrameCLM_comp_ringInverse hΛ,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hOpMin : ∀ (Γ' : ∀ i : ι, H →L[𝕜] K i), IsGBessel Γ' →
      gMultiplierCLM (diagSymbolCLM u) Λ Γ' = T →
      ‖gAnalysisCLM (symbolComp u Γ)‖ ≤ ‖gAnalysisCLM (symbolComp u Γ')‖ := by
    intro Γ' hΓ' hM'
    have hD' : (gSynthesisCLM Λ).comp (gAnalysisCLM (symbolComp u Γ')) = T := by
      rwa [← gMixedFrameCLM_def, ← gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu Λ hΓ']
    rw [hR_eq]
    exact ContinuousLinearMap.opNorm_rightFactorThru_le hD'
  have hsInf : ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2 =
      sInf {B : ℝ | 0 ≤ B ∧ ∀ x : H, ‖T.adjoint x‖ ^ 2 ≤ B * ‖gAnalysisCLM Λ x‖ ^ 2} := by
    set S : Set ℝ := {B : ℝ | 0 ≤ B ∧ ∀ x : H, ‖T.adjoint x‖ ^ 2 ≤ B * ‖gAnalysisCLM Λ x‖ ^ 2}
    have hmem : ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2 ∈ S := by
      refine ⟨sq_nonneg _, fun x ↦ ?_⟩
      have hD : (gSynthesisCLM Λ).comp (gAnalysisCLM (symbolComp u Γ)) = T := by
        rw [← gMixedFrameCLM_def, ← gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_right hu Λ hΓ,
          hM_eq]
      have hmaj : ‖T.adjoint x‖ ≤ ‖gAnalysisCLM (symbolComp u Γ)‖ * ‖gAnalysisCLM Λ x‖ := by
        have hadj : T.adjoint = (gAnalysisCLM (symbolComp u Γ)).adjoint.comp (gAnalysisCLM Λ) := by
          simpa only [ContinuousLinearMap.adjoint_comp, adjoint_gSynthesisCLM] using
            congr_arg ContinuousLinearMap.adjoint hD.symm
        rw [hadj, ContinuousLinearMap.comp_apply]
        simpa only [LinearIsometryEquiv.norm_map] using
          (gAnalysisCLM (symbolComp u Γ)).adjoint.le_opNorm (gAnalysisCLM Λ x)
      exact (pow_le_pow_left₀ (norm_nonneg _) hmaj 2).trans_eq (mul_pow _ _ 2)
    have hlow : ∀ B ∈ S, ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2 ≤ B := by
      rintro B ⟨hB0, hBx⟩
      have hmaj : ∀ z : H, ‖T.adjoint z‖ ≤ Real.sqrt B * ‖(gSynthesisCLM Λ).adjoint z‖ := by
        intro z
        rw [adjoint_gSynthesisCLM, ← Real.sqrt_sq (norm_nonneg (T.adjoint z)),
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg _))]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt hB0]
        exact hBx z
      have htfae : (∀ z : H, ‖T.adjoint z‖ ≤ Real.sqrt B * ‖(gSynthesisCLM Λ).adjoint z‖) ↔
          ∃ D : H →L[𝕜] lp K 2, (gSynthesisCLM Λ).comp D = T ∧ ‖D‖ ≤ Real.sqrt B :=
        (ContinuousLinearMap.douglas_range_le_tfae T (gSynthesisCLM Λ)
          (Real.sqrt_nonneg B)).out 1 3
      obtain ⟨D, hD, hDnorm⟩ := htfae.mp hmaj
      have hRle : ‖gAnalysisCLM (symbolComp u Γ)‖ ≤ Real.sqrt B := by
        rw [hR_eq]
        exact (ContinuousLinearMap.opNorm_rightFactorThru_le hD).trans hDnorm
      exact (pow_le_pow_left₀ (norm_nonneg _) hRle 2).trans_eq (Real.sq_sqrt hB0)
    exact le_antisymm (le_csInf ⟨_, hmem⟩ hlow)
      (csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩ hmem)
  refine ⟨hM_eq, hM_eq ▸ hT, hOpMin, hsInf, fun A hTight hNontriv ↦ ?_⟩
  have hA_pos : 0 < A := (isTightGFrameWithBound_iff.mp hTight).lower_pos
  have hS_eq : gFrameCLM Λ = (A : 𝕜) • (1 : H →L[𝕜] H) := by
    have hselfA : IsSelfAdjoint ((A : 𝕜) • (1 : H →L[𝕜] H)) := by
      rw [IsSelfAdjoint, star_smul, star_one, RCLike.star_def, RCLike.conj_ofReal]
    have hsym : ((gFrameCLM Λ - (A : 𝕜) • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric :=
      ((isSelfAdjoint_gFrameCLM Λ).sub hselfA).isSymmetric
    refine sub_eq_zero.mp ?_
    rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
      ← hsym.inner_map_self_eq_zero]
    intro f
    change ⟪(gFrameCLM Λ - (A : 𝕜) • (1 : H →L[𝕜] H)) f, f⟫_𝕜 = 0
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_gFrameCLM_left,
      inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      norm_gAnalysisCLM_apply_sq hΛ.isGBessel, hTight.tsum_eq f, sub_self]
  have hSinv_eq : Ring.inverse (gFrameCLM Λ) = (A⁻¹ : 𝕜) • (1 : H →L[𝕜] H) := by
    let uA : (H →L[𝕜] H)ˣ :=
      { val := (A : 𝕜) • (1 : H →L[𝕜] H)
        inv := (A⁻¹ : 𝕜) • (1 : H →L[𝕜] H)
        val_inv := by
          ext x
          simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul,
            ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ hA_pos.ne',
            RCLike.ofReal_one, one_smul]
        inv_val := by
          ext x
          simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul,
            ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_cancel₀ hA_pos.ne',
            RCLike.ofReal_one, one_smul] }
    rw [hS_eq]
    exact Ring.inverse_unit uA
  have hOpt_eq : optimalLowerGFrameBound Λ = A := by
    have hle1 : A ≤ optimalLowerGFrameBound Λ :=
      le_optimalLowerGFrameBound (isTightGFrameWithBound_iff.mp hTight)
    have hle2 : optimalLowerGFrameBound Λ ≤ A := by
      have hopt := isGFrameWithBounds_optimalBounds hΛ
      have hupp : optimalUpperGFrameBound Λ ≤ A :=
        optimalUpperGFrameBound_le (isTightGFrameWithBound_iff.mp hTight).isGBesselWithBound
      exact hopt.le.trans hupp
    exact le_antisymm hle2 hle1
  have hnorm_sq : ∀ x : H,
      ‖gAnalysisCLM (symbolComp u Γ) x‖ ^ 2 = A⁻¹ * ‖T x‖ ^ 2 := by
    intro x
    rw [hAnalysis, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      norm_gAnalysisCLM_apply_sq hΛ.isGBessel, hTight.tsum_eq, hSinv_eq, smul_apply,
      one_apply_eq_self, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hA_pos, mul_pow]
    field_simp [hA_pos.ne']
  have hop_eq : ‖gAnalysisCLM (symbolComp u Γ)‖ = Real.sqrt (A⁻¹) * ‖T‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg T))
        fun x ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg (gAnalysisCLM (symbolComp u Γ) x)), hnorm_sq x,
        Real.sqrt_mul (inv_nonneg.mpr hA_pos.le), Real.sqrt_sq (norm_nonneg (T x)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.le_opNorm x) (Real.sqrt_nonneg _)
    · have hT_le : ‖T‖ ≤ (Real.sqrt (A⁻¹))⁻¹ * ‖gAnalysisCLM (symbolComp u Γ)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)) fun x ↦ ?_
        have hx : ‖T x‖ = (Real.sqrt (A⁻¹))⁻¹ * ‖gAnalysisCLM (symbolComp u Γ) x‖ := by
          have h1 : Real.sqrt (A⁻¹) * ‖T x‖ = ‖gAnalysisCLM (symbolComp u Γ) x‖ := by
            rw [← Real.sqrt_sq (norm_nonneg (gAnalysisCLM (symbolComp u Γ) x)), hnorm_sq x,
              Real.sqrt_mul (inv_nonneg.mpr hA_pos.le), Real.sqrt_sq (norm_nonneg (T x))]
          rw [← h1, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (inv_pos.mpr hA_pos)).ne']
        rw [hx, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((gAnalysisCLM (symbolComp u Γ)).le_opNorm x)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr (inv_pos.mpr hA_pos))).mp hT_le
  rw [hop_eq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hA_pos.le), hOpt_eq]

end MinimalNormCharacterization

/-! ### 2. Explicit Three-Element Integer-Subset Counterexamples -/

section Counterexamples

/-- The finite subset `{0, 1, 2}` of `ℤ`, satisfying the standing index-set convention
$I \subseteq \mathbb{Z}$. -/
abbrev ThreeIntIdx : Type := {z : ℤ // z ∈ ({0, 1, 2} : Finset ℤ)}

private def idx0 : ThreeIntIdx := ⟨0, by decide⟩
private def idx1 : ThreeIntIdx := ⟨1, by decide⟩
private def idx2 : ThreeIntIdx := ⟨2, by decide⟩

private lemma finset_univ_threeIntIdx :
    (Finset.univ : Finset ThreeIntIdx) = {idx0, idx1, idx2} := by
  decide

private lemma sum_threeIntIdx {M : Type*} [AddCommMonoid M] (f : ThreeIntIdx → M) :
    (∑ i : ThreeIntIdx, f i) = f idx0 + f idx1 + f idx2 := by
  rw [finset_univ_threeIntIdx]
  have h01 : idx0 ∉ ({idx1, idx2} : Finset ThreeIntIdx) := by decide
  have h12 : idx1 ∉ ({idx2} : Finset ThreeIntIdx) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]

private lemma tsum_threeIntIdx (f : ThreeIntIdx → ℝ) :
    (∑' i : ThreeIntIdx, f i) = f idx0 + f idx1 + f idx2 := by
  rw [tsum_fintype, sum_threeIntIdx]

private noncomputable abbrev H2C : Type := EuclideanSpace ℂ (Fin 2)

private noncomputable def e0H2 : H2C := EuclideanSpace.single 0 1
private noncomputable def e1H2 : H2C := EuclideanSpace.single 1 1

private lemma norm_sq_H2C (z : H2C) : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma inner_e0H2 (z : H2C) : ⟪e0H2, z⟫_ℂ = z 0 := by
  simp [e0H2, PiLp.inner_apply]

private lemma inner_e1H2 (z : H2C) : ⟪e1H2, z⟫_ℂ = z 1 := by
  simp [e1H2, PiLp.inner_apply]

private lemma norm_two_complex : ‖(2 : ℂ)‖ = 2 := by
  norm_num

/-- Counterexample showing that `IsGFrame Λ` is essential in the synthesis-kernel decomposition of
invertible multipliers: on the separable Hilbert space `EuclideanSpace ℂ (Fin 2)` over
`ThreeIntIdx` (`{0, 1, 2} ⊆ ℤ`) with `K _ = ℂ` and identity symbol `u`, there exists a nonzero
g-Bessel family `Λ` (`¬ IsGFrame Λ`) for which no g-Bessel `Γ` produces an invertible multiplier,
while `Γ = 0`, `T = 1`, `Φ = 0` satisfy the formal decomposition identity with
`Ring.inverse (gFrameCLM Λ) = 0`. -/
theorem exists_counterexample_prop21_gBessel_not_gFrame :
    let u : ThreeIntIdx → (ℂ →L[ℂ] ℂ) := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    ∃ Λ : ThreeIntIdx → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
      Λ ≠ 0 ∧ IsGBessel Λ ∧ ¬ IsGFrame Λ ∧
      (∀ Γ : ThreeIntIdx → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
        IsGBessel Γ → ¬ IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) ∧
      ∃ (Γ : ThreeIntIdx → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))
        (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (Φ : EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ThreeIntIdx ↦ ℂ) 2),
        IsGBessel Γ ∧ IsUnit T ∧ (gSynthesisCLM Λ).comp Φ = 0 ∧
        (∀ i : ThreeIntIdx, symbolComp u Γ i =
          (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T) +
            (lp.evalCLM ℂ (fun _ : ThreeIntIdx ↦ ℂ) 2 i).comp Φ) ∧
        ¬ IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) := by
  intro u
  let Λ : ThreeIntIdx → (H2C →L[ℂ] ℂ) :=
    fun i ↦ if i = idx0 then innerSL ℂ e0H2 else 0
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun (congr_fun h0 idx0) e0H2
    simp [Λ, e0H2] at h1
  have hΛ_bess : IsGBessel Λ := by
    refine isGBessel_iff.mpr ⟨1, isGBesselWithBound_iff.mpr
      ⟨zero_le_one, fun z ↦ ⟨Summable.of_finite, ?_⟩⟩⟩
    rw [tsum_threeIntIdx, one_mul, norm_sq_H2C]
    have h0 : ‖Λ idx0 z‖ ^ 2 = ‖z 0‖ ^ 2 := by simp [Λ, inner_e0H2]
    have h1 : ‖Λ idx1 z‖ ^ 2 = 0 := by
      have hne : idx1 ≠ idx0 := by decide
      simp [Λ, hne]
    have h2 : ‖Λ idx2 z‖ ^ 2 = 0 := by
      have hne : idx2 ≠ idx0 := by decide
      simp [Λ, hne]
    rw [h0, h1, h2]
    linarith [sq_nonneg ‖z 1‖]
  have hΛ_not_frame : ¬ IsGFrame Λ := by
    intro hF
    have hcomp := isGComplete_iff.mp hF.isGComplete e1H2
    have hzero : ∀ i : ThreeIntIdx, Λ i e1H2 = 0 := by
      intro i
      by_cases hi : i = idx0
      · subst hi; simp [Λ, inner_e0H2, e1H2]
      · simp [Λ, hi]
    have he1_zero := hcomp hzero
    have h1 : (e1H2 : H2C) 1 = 0 := by rw [he1_zero]; simp
    simp [e1H2] at h1
  have hno_unit : ∀ Γ : ThreeIntIdx → (H2C →L[ℂ] ℂ),
      IsGBessel Γ → ¬ IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) := by
    intro Γ hΓ hM
    exact hΛ_not_frame (isGFrame_of_isUnit_gMultiplierCLM hΛ_bess hΓ hM).1
  have hS_not_unit : ¬ IsUnit (gFrameCLM Λ) :=
    mt isGFrame_iff_isUnit_gFrameCLM.mpr hΛ_not_frame
  have hSinv_zero : Ring.inverse (gFrameCLM Λ) = 0 := Ring.inverse_non_unit _ hS_not_unit
  let Γ0 : ThreeIntIdx → (H2C →L[ℂ] ℂ) := fun _ ↦ 0
  have hΓ0_bess : IsGBessel Γ0 := isGBessel_iff.mpr ⟨0, isGBesselWithBound_iff.mpr
    ⟨le_rfl, fun _ ↦ ⟨Summable.of_finite, by simp [Γ0]⟩⟩⟩
  refine ⟨Λ, hΛ_ne, hΛ_bess, hΛ_not_frame, hno_unit, Γ0, 1, 0, hΓ0_bess, isUnit_one,
    ContinuousLinearMap.comp_zero _, fun i ↦ ?_, hno_unit Γ0 hΓ0_bess⟩
  simp [u, Γ0, symbolComp_def, hSinv_zero]

private noncomputable abbrev ceU : ThreeIntIdx → (ℂ →L[ℂ] ℂ) :=
  fun _ ↦ ContinuousLinearMap.id ℂ ℂ

private noncomputable def ceΛ : ThreeIntIdx → (H2C →L[ℂ] ℂ) :=
  fun i ↦ if i = idx0 then innerSL ℂ e0H2
    else if i = idx1 then (2 : ℂ) • innerSL ℂ e1H2 else 0

private noncomputable def ceΓ₀ : ThreeIntIdx → (H2C →L[ℂ] ℂ) :=
  fun i ↦ if i = idx0 then (2 : ℂ) • innerSL ℂ e0H2
    else if i = idx1 then ((2 : ℂ)⁻¹) • innerSL ℂ e1H2 else 0

private noncomputable def ceΓ₁ : ThreeIntIdx → (H2C →L[ℂ] ℂ) :=
  fun i ↦ if i = idx0 then (2 : ℂ) • innerSL ℂ e0H2
    else if i = idx1 then ((2 : ℂ)⁻¹) • innerSL ℂ e1H2 else innerSL ℂ e1H2

private noncomputable def ceT : H2C →L[ℂ] H2C :=
  (2 : ℂ) • (ContinuousLinearMap.toSpanSingleton ℂ e0H2).comp (innerSL ℂ e0H2) +
    (ContinuousLinearMap.toSpanSingleton ℂ e1H2).comp (innerSL ℂ e1H2)

private noncomputable def ceTinv : H2C →L[ℂ] H2C :=
  ((2 : ℂ)⁻¹) • (ContinuousLinearMap.toSpanSingleton ℂ e0H2).comp (innerSL ℂ e0H2) +
    (ContinuousLinearMap.toSpanSingleton ℂ e1H2).comp (innerSL ℂ e1H2)

private noncomputable def ceS : H2C →L[ℂ] H2C :=
  (ContinuousLinearMap.toSpanSingleton ℂ e0H2).comp (innerSL ℂ e0H2) +
    (4 : ℂ) • (ContinuousLinearMap.toSpanSingleton ℂ e1H2).comp (innerSL ℂ e1H2)

private noncomputable def ceSinv : H2C →L[ℂ] H2C :=
  (ContinuousLinearMap.toSpanSingleton ℂ e0H2).comp (innerSL ℂ e0H2) +
    ((4 : ℂ)⁻¹) • (ContinuousLinearMap.toSpanSingleton ℂ e1H2).comp (innerSL ℂ e1H2)

private lemma idx_ne_10 : idx1 ≠ idx0 := by decide
private lemma idx_ne_20 : idx2 ≠ idx0 := by decide
private lemma idx_ne_21 : idx2 ≠ idx1 := by decide

private lemma ceT_apply (z : H2C) (k : Fin 2) :
    ceT z k = if k = 0 then 2 * z 0 else z 1 := by
  simp only [ceT, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, inner_e0H2, inner_e1H2]
  fin_cases k <;> simp [e0H2, e1H2]

private lemma ceTinv_apply (z : H2C) (k : Fin 2) :
    ceTinv z k = if k = 0 then (2 : ℂ)⁻¹ * z 0 else z 1 := by
  simp only [ceTinv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, inner_e0H2, inner_e1H2]
  fin_cases k <;> simp [e0H2, e1H2]

private lemma ceS_apply (z : H2C) (k : Fin 2) :
    ceS z k = if k = 0 then z 0 else 4 * z 1 := by
  simp only [ceS, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, inner_e0H2, inner_e1H2]
  fin_cases k <;> simp [e0H2, e1H2]

private lemma ceSinv_apply (z : H2C) (k : Fin 2) :
    ceSinv z k = if k = 0 then z 0 else (4 : ℂ)⁻¹ * z 1 := by
  simp only [ceSinv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, inner_e0H2, inner_e1H2]
  fin_cases k <;> simp [e0H2, e1H2]

private lemma isUnit_ceT_and_ringInverse : IsUnit ceT ∧ Ring.inverse ceT = ceTinv := by
  let uT : (H2C →L[ℂ] H2C)ˣ :=
    { val := ceT
      inv := ceTinv
      val_inv := by ext z k; fin_cases k <;> simp [ceT_apply, ceTinv_apply]
      inv_val := by ext z k; fin_cases k <;> simp [ceT_apply, ceTinv_apply] }
  exact ⟨⟨uT, rfl⟩, Ring.inverse_unit uT⟩

private lemma ceΛ_tsum (z : H2C) :
    (∑' i : ThreeIntIdx, ‖ceΛ i z‖ ^ 2) = ‖z 0‖ ^ 2 + 4 * ‖z 1‖ ^ 2 := by
  rw [tsum_threeIntIdx]
  have ha0 : ceΛ idx0 z = z 0 := by simp [ceΛ, inner_e0H2]
  have ha1 : ceΛ idx1 z = 2 * z 1 := by simp [ceΛ, idx_ne_10, inner_e1H2]
  have ha2 : ceΛ idx2 z = 0 := by simp [ceΛ, idx_ne_20, idx_ne_21]
  rw [ha0, ha1, ha2, norm_mul, norm_two_complex, mul_pow, norm_zero]
  ring

private lemma ceΛ_isGFrameWithBounds : IsGFrameWithBounds ceΛ 1 4 := by
  refine isGFrameWithBounds_iff.mpr
    ⟨by norm_num, by norm_num, fun z ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
  · rw [ceΛ_tsum z, norm_sq_H2C]; linarith [sq_nonneg ‖z 1‖]
  · rw [ceΛ_tsum z, norm_sq_H2C]; linarith [sq_nonneg ‖z 0‖]

private lemma ceΓ₀_tsum (z : H2C) :
    (∑' i : ThreeIntIdx, ‖ceΓ₀ i z‖ ^ 2) = 4 * ‖z 0‖ ^ 2 + (1 / 4 : ℝ) * ‖z 1‖ ^ 2 := by
  rw [tsum_threeIntIdx]
  have hb0 : ceΓ₀ idx0 z = 2 * z 0 := by simp [ceΓ₀, inner_e0H2]
  have hb1 : ceΓ₀ idx1 z = (2 : ℂ)⁻¹ * z 1 := by simp [ceΓ₀, idx_ne_10, inner_e1H2]
  have hb2 : ceΓ₀ idx2 z = 0 := by simp [ceΓ₀, idx_ne_20, idx_ne_21]
  rw [hb0, hb1, hb2, norm_mul, norm_mul, norm_inv, norm_two_complex, mul_pow, mul_pow, norm_zero]
  ring

private lemma ceΓ₀_isGFrame : IsGFrame ceΓ₀ := by
  refine isGFrame_iff.mpr ⟨1 / 4, 4, isGFrameWithBounds_iff.mpr
    ⟨by norm_num, by norm_num, fun z ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩⟩
  · rw [ceΓ₀_tsum z, norm_sq_H2C]; linarith [sq_nonneg ‖z 0‖]
  · rw [ceΓ₀_tsum z, norm_sq_H2C]; linarith [sq_nonneg ‖z 1‖]

private lemma ceΓ₁_tsum (z : H2C) :
    (∑' i : ThreeIntIdx, ‖ceΓ₁ i z‖ ^ 2) = 4 * ‖z 0‖ ^ 2 + (5 / 4 : ℝ) * ‖z 1‖ ^ 2 := by
  rw [tsum_threeIntIdx]
  have hc0 : ceΓ₁ idx0 z = 2 * z 0 := by simp [ceΓ₁, inner_e0H2]
  have hc1 : ceΓ₁ idx1 z = (2 : ℂ)⁻¹ * z 1 := by simp [ceΓ₁, idx_ne_10, inner_e1H2]
  have hc2 : ceΓ₁ idx2 z = z 1 := by simp [ceΓ₁, idx_ne_20, idx_ne_21, inner_e1H2]
  rw [hc0, hc1, hc2, norm_mul, norm_mul, norm_inv, norm_two_complex, mul_pow, mul_pow]
  ring

private lemma ceΓ₁_isGFrame : IsGFrame ceΓ₁ := by
  refine isGFrame_iff.mpr ⟨5 / 4, 4, isGFrameWithBounds_iff.mpr
    ⟨by norm_num, by norm_num, fun z ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩⟩
  · rw [ceΓ₁_tsum z, norm_sq_H2C]; linarith [sq_nonneg ‖z 0‖]
  · rw [ceΓ₁_tsum z, norm_sq_H2C]; linarith [sq_nonneg ‖z 1‖]

private lemma adjoint_two_smul_innerSL_e1 (c : ℂ) :
    ((2 : ℂ) • innerSL ℂ e1H2).adjoint c = ((2 : ℂ) * c) • e1H2 := by
  refine ext_inner_right ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, innerSL_apply_apply,
    RCLike.inner_apply, inner_smul_left]
  simp only [map_mul, map_ofNat]
  ring

private lemma ringInverse_gFrameCLM_ceΛ : Ring.inverse (gFrameCLM ceΛ) = ceSinv := by
  have hFrame_eq : gFrameCLM ceΛ = ceS := by
    symm
    refine eq_gFrameCLM_of_forall_hasSum ceΛ_isGFrameWithBounds.isGFrame.isGBessel fun z ↦ ?_
    suffices hsum : (∑ i : ThreeIntIdx, (ceΛ i).adjoint (ceΛ i z)) = ceS z by
      rw [← hsum]
      exact hasSum_fintype _
    rw [sum_threeIntIdx]
    have ht0 : (ceΛ idx0).adjoint (ceΛ idx0 z) = (z 0) • e0H2 := by
      simp [ceΛ, ContinuousLinearMap.adjoint_innerSL_apply, inner_e0H2]
    have ht1 : (ceΛ idx1).adjoint (ceΛ idx1 z) = ((4 : ℂ) * z 1) • e1H2 := by
      have hl1 : ceΛ idx1 = (2 : ℂ) • innerSL ℂ e1H2 := by simp [ceΛ, idx_ne_10]
      have hl1z : ceΛ idx1 z = (2 : ℂ) * z 1 := by simp [ceΛ, idx_ne_10, inner_e1H2]
      rw [hl1z, hl1, adjoint_two_smul_innerSL_e1]
      congr 1
      ring
    have ht2 : (ceΛ idx2).adjoint (ceΛ idx2 z) = 0 := by simp [ceΛ, idx_ne_20, idx_ne_21]
    rw [ht0, ht1, ht2, add_zero]
    ext k
    fin_cases k <;> simp [ceS_apply, e0H2, e1H2]
  let uS : (H2C →L[ℂ] H2C)ˣ :=
    { val := ceS
      inv := ceSinv
      val_inv := by ext z k; fin_cases k <;> simp [ceS_apply, ceSinv_apply]
      inv_val := by ext z k; fin_cases k <;> simp [ceS_apply, ceSinv_apply] }
  rw [hFrame_eq]
  exact Ring.inverse_unit uS

private lemma norm_e0H2 : ‖e0H2‖ = 1 := by
  have hsq : ‖e0H2‖ ^ 2 = 1 := by simp [e0H2]
  nlinarith [norm_nonneg e0H2]

private lemma norm_e1H2 : ‖e1H2‖ = 1 := by
  have hsq : ‖e1H2‖ ^ 2 = 1 := by simp [e1H2]
  nlinarith [norm_nonneg e1H2]

private lemma norm_gAnalysisCLM_ceΓ₀ : ‖gAnalysisCLM (symbolComp ceU ceΓ₀)‖ = 2 := by
  have hsym : symbolComp ceU ceΓ₀ = ceΓ₀ := by funext i; ext z; simp [ceU, symbolComp_apply]
  rw [hsym]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (gAnalysisCLM ceΓ₀ z)),
      ← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg z))]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_gAnalysisCLM_apply_sq ceΓ₀_isGFrame.isGBessel, ceΓ₀_tsum z, mul_pow, norm_sq_H2C]
    linarith [sq_nonneg ‖z 1‖]
  · have hval : ‖gAnalysisCLM ceΓ₀ e0H2‖ = 2 := by
      have hsq : ‖gAnalysisCLM ceΓ₀ e0H2‖ ^ 2 = 2 ^ 2 := by
        rw [norm_gAnalysisCLM_apply_sq ceΓ₀_isGFrame.isGBessel, ceΓ₀_tsum e0H2]
        simp [e0H2]
        norm_num
      nlinarith [norm_nonneg (gAnalysisCLM ceΓ₀ e0H2)]
    have hle := (gAnalysisCLM ceΓ₀).le_opNorm e0H2
    rwa [hval, norm_e0H2, mul_one] at hle

private lemma norm_gAnalysisCLM_ceΓ₁ : ‖gAnalysisCLM (symbolComp ceU ceΓ₁)‖ = 2 := by
  have hsym : symbolComp ceU ceΓ₁ = ceΓ₁ := by funext i; ext z; simp [ceU, symbolComp_apply]
  rw [hsym]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (gAnalysisCLM ceΓ₁ z)),
      ← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg z))]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_gAnalysisCLM_apply_sq ceΓ₁_isGFrame.isGBessel, ceΓ₁_tsum z, mul_pow, norm_sq_H2C]
    linarith [sq_nonneg ‖z 1‖]
  · have hval : ‖gAnalysisCLM ceΓ₁ e0H2‖ = 2 := by
      have hsq : ‖gAnalysisCLM ceΓ₁ e0H2‖ ^ 2 = 2 ^ 2 := by
        rw [norm_gAnalysisCLM_apply_sq ceΓ₁_isGFrame.isGBessel, ceΓ₁_tsum e0H2]
        simp [e0H2]
        norm_num
      nlinarith [norm_nonneg (gAnalysisCLM ceΓ₁ e0H2)]
    have hle := (gAnalysisCLM ceΓ₁).le_opNorm e0H2
    rwa [hval, norm_e0H2, mul_one] at hle

/-- Counterexample showing that operator-norm minimality neither equals
`(optimalLowerGFrameBound Λ * ‖Ring.inverse T‖ ^ 2)⁻¹` nor uniquely determines the canonical right
factor when `Λ` is non-tight and `T` is anisotropic: on `EuclideanSpace ℂ (Fin 2)` over
`ThreeIntIdx` with `K _ = ℂ` and identity semi-normalized symbol `u`, there exist g-frames `Λ`,
`Γ₀`, `Γ₁` and an invertible operator `T` such that `Γ₀` is the canonical right factor realizing
`T` yet `‖gAnalysisCLM (symbolComp u Γ₀)‖ ^ 2 ≠
(optimalLowerGFrameBound Λ * ‖Ring.inverse T‖ ^ 2)⁻¹`, while `Γ₁` also realizes `T` with the exact
same minimal operator norm `‖gAnalysisCLM (symbolComp u Γ₁)‖ = ‖gAnalysisCLM (symbolComp u Γ₀)‖`
without having the form `i ↦ (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T')`. -/
theorem exists_counterexample_prop21_part2_norm_and_uniqueness :
    let u : ThreeIntIdx → (ℂ →L[ℂ] ℂ) := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    IsSemiNormalizedSymbol u ∧
    ∃ (Λ Γ₀ Γ₁ : ThreeIntIdx → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))
      (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsGFrame Λ ∧ IsGFrame Γ₀ ∧ IsGFrame Γ₁ ∧ IsUnit T ∧
      gMultiplierCLM (diagSymbolCLM u) Λ Γ₀ = T ∧
      gMultiplierCLM (diagSymbolCLM u) Λ Γ₁ = T ∧
      (∀ i : ThreeIntIdx, symbolComp u Γ₀ i =
        (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T)) ∧
      ‖gAnalysisCLM (symbolComp u Γ₀)‖ ^ 2 ≠
        (optimalLowerGFrameBound Λ * ‖Ring.inverse T‖ ^ 2)⁻¹ ∧
      ‖gAnalysisCLM (symbolComp u Γ₁)‖ = ‖gAnalysisCLM (symbolComp u Γ₀)‖ ∧
      (∀ Γ' : ThreeIntIdx → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
        IsGBessel Γ' → gMultiplierCLM (diagSymbolCLM u) Λ Γ' = T →
        ‖gAnalysisCLM (symbolComp u Γ₁)‖ ≤ ‖gAnalysisCLM (symbolComp u Γ')‖) ∧
      ¬ ∃ T' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ i : ThreeIntIdx, symbolComp u Γ₁ i =
          (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T') := by
  intro u
  have hu_eq : u = ceU := rfl
  rw [hu_eq]
  have hu_bdd : IsUniformlyBoundedFamily ceU := isUniformlyBoundedFamily_id
  have hu_semi : IsSemiNormalizedSymbol ceU := by
    rw [isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM hu_bdd, diagSymbolCLM_id,
      ← ContinuousLinearMap.one_def]
    exact isUnit_one
  have hΛ_frame : IsGFrame ceΛ := ceΛ_isGFrameWithBounds.isGFrame
  obtain ⟨hT_unit, hRingInv_T⟩ := isUnit_ceT_and_ringInverse
  have hcomp_Γ₀ : ∀ i : ThreeIntIdx,
      symbolComp ceU ceΓ₀ i = (ceΛ i).comp ((Ring.inverse (gFrameCLM ceΛ)).comp ceT) := by
    intro i
    ext z
    rw [symbolComp_apply, ringInverse_gFrameCLM_ceΛ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have hSTz0 : ceSinv (ceT z) 0 = 2 * z 0 := by simp [ceSinv_apply, ceT_apply]
    have hSTz1 : ceSinv (ceT z) 1 = (4 : ℂ)⁻¹ * z 1 := by simp [ceSinv_apply, ceT_apply]
    have hi_cases : i = idx0 ∨ i = idx1 ∨ i = idx2 := by
      have hmem : i ∈ (Finset.univ : Finset ThreeIntIdx) := Finset.mem_univ i
      rw [finset_univ_threeIntIdx] at hmem
      simpa using hmem
    rcases hi_cases with rfl | rfl | rfl
    · simp [ceU, ceΓ₀, ceΛ, inner_e0H2, hSTz0]
    · simp [ceU, ceΓ₀, ceΛ, idx_ne_10, inner_e1H2, hSTz1]
      ring
    · simp [ceU, ceΓ₀, ceΛ, idx_ne_20, idx_ne_21]
  have hCanon := opNorm_gAnalysisCLM_symbolComp_le_of_eq_canonicalRightFactor
    hu_bdd hΛ_frame ceΓ₀_isGFrame.isGBessel hT_unit hcomp_Γ₀
  have hM_Γ₁ : gMultiplierCLM (diagSymbolCLM ceU) ceΛ ceΓ₁ = ceT := by
    rw [← hCanon.1]
    ext z
    have hs0 := hasSum_gMultiplierCLM_diagSymbolCLM hu_bdd hΛ_frame.isGBessel
      ceΓ₀_isGFrame.isGBessel z
    have hs1 := hasSum_gMultiplierCLM_diagSymbolCLM hu_bdd hΛ_frame.isGBessel
      ceΓ₁_isGFrame.isGBessel z
    rw [← hs1.tsum_eq, ← hs0.tsum_eq, tsum_fintype, tsum_fintype, sum_threeIntIdx, sum_threeIntIdx]
    have heq0 : ceΓ₁ idx0 = ceΓ₀ idx0 := rfl
    have heq1 : ceΓ₁ idx1 = ceΓ₀ idx1 := by simp [ceΓ₁, ceΓ₀, idx_ne_10]
    have hΛ2 : ceΛ idx2 = 0 := by simp [ceΛ, idx_ne_20, idx_ne_21]
    simp [heq0, heq1, hΛ2]
  have hOpt_Λ : optimalLowerGFrameBound ceΛ = 1 := by
    refine le_antisymm ?_ (le_optimalLowerGFrameBound ceΛ_isGFrameWithBounds)
    have hle := (isGFrameWithBounds_optimalBounds hΛ_frame).lower_le e0H2
    rw [norm_e0H2, one_pow, mul_one, ceΛ_tsum e0H2] at hle
    simpa [e0H2] using hle
  have hNorm_Tinv : ‖Ring.inverse ceT‖ = 1 := by
    rw [hRingInv_T]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg (ceTinv z)), ← Real.sqrt_sq (norm_nonneg z)]
      refine Real.sqrt_le_sqrt ?_
      have h0 : ceTinv z 0 = (2 : ℂ)⁻¹ * z 0 := by simpa using ceTinv_apply z 0
      have h1 : ceTinv z 1 = z 1 := by simpa using ceTinv_apply z 1
      rw [norm_sq_H2C, norm_sq_H2C, h0, h1, norm_mul, norm_inv, norm_two_complex, mul_pow]
      linarith [sq_nonneg ‖z 0‖]
    · have hval : ‖ceTinv e1H2‖ = 1 := by
        have heq : ceTinv e1H2 = e1H2 := by ext k; fin_cases k <;> simp [ceTinv_apply, e1H2]
        rw [heq, norm_e1H2]
      have hle := ceTinv.le_opNorm e1H2
      rwa [hval, norm_e1H2, mul_one] at hle
  have hFormula_ne : ‖gAnalysisCLM (symbolComp ceU ceΓ₀)‖ ^ 2 ≠
      (optimalLowerGFrameBound ceΛ * ‖Ring.inverse ceT‖ ^ 2)⁻¹ := by
    rw [norm_gAnalysisCLM_ceΓ₀, hOpt_Λ, hNorm_Tinv]
    norm_num
  have hNotCanon_Γ₁ : ¬ ∃ T' : H2C →L[ℂ] H2C,
      ∀ i : ThreeIntIdx, symbolComp ceU ceΓ₁ i =
        (ceΛ i).comp ((Ring.inverse (gFrameCLM ceΛ)).comp T') := by
    rintro ⟨T', hT'⟩
    have h2 := DFunLike.congr_fun (hT' idx2) e1H2
    have hlhs : symbolComp ceU ceΓ₁ idx2 e1H2 = 1 := by
      simp [ceU, symbolComp_apply, ceΓ₁, idx_ne_20, idx_ne_21, e1H2]
    have hrhs : ((ceΛ idx2).comp ((Ring.inverse (gFrameCLM ceΛ)).comp T')) e1H2 = 0 := by
      simp [ceΛ, idx_ne_20, idx_ne_21]
    rw [hlhs, hrhs] at h2
    exact one_ne_zero h2
  refine ⟨hu_semi, ceΛ, ceΓ₀, ceΓ₁, ceT, hΛ_frame, ceΓ₀_isGFrame, ceΓ₁_isGFrame, hT_unit,
    hCanon.1, hM_Γ₁, hcomp_Γ₀, hFormula_ne,
    norm_gAnalysisCLM_ceΓ₁.trans norm_gAnalysisCLM_ceΓ₀.symm, fun Γ' hΓ' hM' ↦ ?_, hNotCanon_Γ₁⟩
  rw [norm_gAnalysisCLM_ceΓ₁, ← norm_gAnalysisCLM_ceΓ₀]
  exact hCanon.2.2.1 Γ' hΓ' hM'

/-- Counterexample showing that `IsSemiNormalizedSymbol u` is essential in the pointwise
minimum-norm characterization of canonical right factors: on `ℂ` over `ThreeIntIdx` (`{0, 1, 2}`
in `ℤ`) with `K _ = ℂ`, there exist a uniformly bounded non-semi-normalized symbol `u` and
g-frames `Λ`, `Γ` such that `gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible and `Γ` attains
both pointwise and operator-norm minimality among all g-Bessel realizations, yet `symbolComp u Γ`
does not have the canonical form `i ↦ (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T)`. -/
theorem exists_counterexample_prop21_part2_not_semiNormalized :
    ∃ (u Λ Γ : ThreeIntIdx → (ℂ →L[ℂ] ℂ)),
      IsUniformlyBoundedFamily u ∧ ¬ IsSemiNormalizedSymbol u ∧
      IsGFrame Λ ∧ IsGFrame Γ ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
      (∀ Γ', IsGBessel Γ' →
        gMultiplierCLM (diagSymbolCLM u) Λ Γ' = gMultiplierCLM (diagSymbolCLM u) Λ Γ →
        (∀ x, ‖gAnalysisCLM (symbolComp u Γ) x‖ ≤ ‖gAnalysisCLM (symbolComp u Γ') x‖) ∧
          ‖gAnalysisCLM (symbolComp u Γ)‖ ≤ ‖gAnalysisCLM (symbolComp u Γ')‖) ∧
      ¬ ∃ T : ℂ →L[ℂ] ℂ, ∀ i : ThreeIntIdx,
        symbolComp u Γ i = (Λ i).comp ((Ring.inverse (gFrameCLM Λ)).comp T) := by
  let u : ThreeIntIdx → (ℂ →L[ℂ] ℂ) :=
    fun i ↦ if i = idx0 then ContinuousLinearMap.id ℂ ℂ else 0
  let Λ : ThreeIntIdx → (ℂ →L[ℂ] ℂ) :=
    fun i ↦ if i = idx2 then 0 else ContinuousLinearMap.id ℂ ℂ
  let Γ : ThreeIntIdx → (ℂ →L[ℂ] ℂ) :=
    fun i ↦ if i = idx1 then 0 else ContinuousLinearMap.id ℂ ℂ
  have hu_bdd : IsUniformlyBoundedFamily u :=
    isUniformlyBoundedFamily_iff.mpr ⟨1, zero_le_one, fun i ↦ by
      by_cases hi : i = idx0 <;> simp [u, hi]⟩
  have hu_not_semi : ¬ IsSemiNormalizedSymbol u := by
    intro huS
    obtain ⟨w, hw⟩ := huS.isUnit idx1
    have h1 := DFunLike.congr_fun w.val_inv (1 : ℂ)
    rw [hw] at h1
    simp [u, idx_ne_10] at h1
  have hΛ_frame : IsGFrame Λ := by
    refine isGFrame_iff.mpr ⟨2, 2, isGFrameWithBounds_iff.mpr ⟨by norm_num, le_rfl, fun z ↦ ?_⟩⟩
    have hz : (∑' i : ThreeIntIdx, ‖Λ i z‖ ^ 2) = 2 * ‖z‖ ^ 2 := by
      rw [tsum_threeIntIdx]; simp [Λ, idx_ne_20.symm, idx_ne_21.symm]; ring
    exact ⟨Summable.of_finite, hz.ge, hz.le⟩
  have hΓ_frame : IsGFrame Γ := by
    refine isGFrame_iff.mpr ⟨2, 2, isGFrameWithBounds_iff.mpr ⟨by norm_num, le_rfl, fun z ↦ ?_⟩⟩
    have hz : (∑' i : ThreeIntIdx, ‖Γ i z‖ ^ 2) = 2 * ‖z‖ ^ 2 := by
      rw [tsum_threeIntIdx]; simp [Γ, idx_ne_10.symm, idx_ne_21]; ring
    exact ⟨Summable.of_finite, hz.ge, hz.le⟩
  have hM_eval : ∀ Γ' : ThreeIntIdx → (ℂ →L[ℂ] ℂ), IsGBessel Γ' →
      gMultiplierCLM (diagSymbolCLM u) Λ Γ' = Γ' idx0 := by
    intro Γ' hΓ'
    ext
    have hs := hasSum_gMultiplierCLM_diagSymbolCLM hu_bdd hΛ_frame.isGBessel hΓ' 1
    rw [← hs.tsum_eq, tsum_fintype, sum_threeIntIdx]
    simp [u, Λ, idx_ne_10, idx_ne_20, idx_ne_20.symm, ContinuousLinearMap.adjoint_id]
  have hM_Γ : gMultiplierCLM (diagSymbolCLM u) Λ Γ = 1 := by
    rw [hM_eval Γ hΓ_frame.isGBessel]; ext; simp [Γ, idx_ne_10.symm]
  refine ⟨u, Λ, Γ, hu_bdd, hu_not_semi, hΛ_frame, hΓ_frame, hM_Γ ▸ isUnit_one,
    fun Γ' hΓ' hEq ↦ ?_, ?_⟩
  · have hΓ'0 : Γ' idx0 = Γ idx0 := by
      rw [← hM_eval Γ' hΓ', ← hM_eval Γ hΓ_frame.isGBessel, hEq]
    have hcomp_eq : symbolComp u Γ' = symbolComp u Γ := by
      funext i; ext
      by_cases hi : i = idx0
      · subst hi; simp [symbolComp_apply, hΓ'0]
      · simp [symbolComp_apply, u, hi]
    rw [hcomp_eq]
    exact ⟨fun _ ↦ le_rfl, le_rfl⟩
  · rintro ⟨T, hT⟩
    have h0 := DFunLike.congr_fun (hT idx0) (1 : ℂ)
    have h1 := DFunLike.congr_fun (hT idx1) (1 : ℂ)
    simp [symbolComp_apply, u, Γ, Λ, idx_ne_10, idx_ne_10.symm, idx_ne_20.symm,
      idx_ne_21.symm] at h0 h1
    exact one_ne_zero (h0.trans h1.symm)

end Counterexamples

/-! ### 3. Positive Symbol Factorization and Synthesis-Operator Parameterization -/

section SynthesisParameterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- When `u` is uniformly bounded, `Γ` is a g-frame, `u i = (v i).adjoint.comp (v i)` for each `i`,
and `symbolComp v Γ` is a g-frame, the diagonal self-multiplier
`gMultiplierCLM (diagSymbolCLM u) Γ Γ` equals the g-frame operator `gFrameCLM (symbolComp v Γ)`. -/
theorem gMultiplierCLM_diagSymbolCLM_self_eq_gFrameCLM
    {u v : ∀ i : ι, K i →L[𝕜] K i} {Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hΓ : IsGFrame Γ)
    (huv : ∀ i : ι, u i = (v i).adjoint.comp (v i))
    (hvΓ : IsGFrame (symbolComp v Γ)) :
    gMultiplierCLM (diagSymbolCLM u) Γ Γ = gFrameCLM (symbolComp v Γ) := by
  refine eq_gFrameCLM_of_forall_hasSum hvΓ.isGBessel fun x ↦ ?_
  have hs := hasSum_gMultiplierCLM_diagSymbolCLM hu hΓ.isGBessel hΓ.isGBessel x
  refine hs.congr_fun fun i ↦ ?_
  rw [symbolComp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, huv i, ContinuousLinearMap.comp_apply]

/-- Invertibility of `gMultiplierCLM (diagSymbolCLM u) Γ Γ` when `u i = (v i).adjoint.comp (v i)`
and `symbolComp v Γ` is a g-frame. -/
theorem isUnit_gMultiplierCLM_diagSymbolCLM_self
    {u v : ∀ i : ι, K i →L[𝕜] K i} {Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hΓ : IsGFrame Γ)
    (huv : ∀ i : ι, u i = (v i).adjoint.comp (v i))
    (hvΓ : IsGFrame (symbolComp v Γ)) :
    IsUnit (gMultiplierCLM (diagSymbolCLM u) Γ Γ) := by
  rw [gMultiplierCLM_diagSymbolCLM_self_eq_gFrameCLM hu hΓ huv hvΓ]
  exact isGFrame_iff_isUnit_gFrameCLM.mp hvΓ

/-- Characterization of operator families `Λ` participating in an invertible block-diagonal
multiplier `gMultiplierCLM (diagSymbolCLM u) Λ Γ` via parameterization of `gSynthesisCLM Λ`, when
`u i = (v i).adjoint.comp (v i)` and `symbolComp v Γ` is a g-frame. -/
theorem isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists_gSynthesisCLM
    {u v : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hΓ : IsGFrame Γ)
    (huv : ∀ i : ι, u i = (v i).adjoint.comp (v i))
    (hvΓ : IsGFrame (symbolComp v Γ)) :
    IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ↔
      ∃ (Ψ : lp K 2 →L[𝕜] H) (T₁ T₂ : H →L[𝕜] H), IsUnit T₁ ∧ IsUnit T₂ ∧
        gSynthesisCLM Λ = T₁.comp
          ((Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Γ Γ)).comp (gSynthesisCLM Γ) +
            (Ring.inverse T₂).comp (Ψ.comp
              (ContinuousLinearMap.id 𝕜 (lp K 2) -
                (diagSymbolCLM u).comp ((gAnalysisCLM Γ).comp
                  ((Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Γ Γ)).comp
                    (gSynthesisCLM Γ)))))) := by
  have hMΓΓ : IsUnit (gMultiplierCLM (diagSymbolCLM u) Γ Γ) :=
    isUnit_gMultiplierCLM_diagSymbolCLM_self hu hΓ huv hvΓ
  set MΓ : H →L[𝕜] H := gMultiplierCLM (diagSymbolCLM u) Γ Γ with hMΓ_def
  set MΓinv : H →L[𝕜] H := Ring.inverse MΓ
  have hMΓ_left : MΓinv * MΓ = 1 := Ring.inverse_mul_cancel MΓ hMΓΓ
  refine ⟨fun hM ↦ ?_, ?_⟩
  · set M : H →L[𝕜] H := gMultiplierCLM (diagSymbolCLM u) Λ Γ with hM_def
    refine ⟨gSynthesisCLM Λ, M, M, hM, hM, ?_⟩
    ext c
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply]
    have h1 : M (Ring.inverse M (gSynthesisCLM Λ c)) = gSynthesisCLM Λ c :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel M hM) (gSynthesisCLM Λ c)
    have h2 : M (Ring.inverse M (gSynthesisCLM Λ
        (diagSymbolCLM u (gAnalysisCLM Γ (MΓinv (gSynthesisCLM Γ c)))))) =
        M (MΓinv (gSynthesisCLM Γ c)) := by
      have hid := DFunLike.congr_fun (Ring.inverse_mul_cancel M hM)
        (MΓinv (gSynthesisCLM Γ c))
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hid
      rw [← gMultiplierCLM_apply, ← hM_def, hid]
    calc gSynthesisCLM Λ c
        = M (MΓinv (gSynthesisCLM Γ c)) +
            (gSynthesisCLM Λ c - M (MΓinv (gSynthesisCLM Γ c))) := by abel
      _ = M (MΓinv (gSynthesisCLM Γ c)) +
            (M (Ring.inverse M (gSynthesisCLM Λ c)) -
              M (Ring.inverse M (gSynthesisCLM Λ
                (diagSymbolCLM u (gAnalysisCLM Γ (MΓinv (gSynthesisCLM Γ c))))))) := by
          rw [h1, h2]
      _ = M (MΓinv (gSynthesisCLM Γ c) +
            Ring.inverse M (gSynthesisCLM Λ
              (c - diagSymbolCLM u (gAnalysisCLM Γ (MΓinv (gSynthesisCLM Γ c)))))) := by
          rw [map_add, map_sub, map_sub, map_sub]
  · rintro ⟨Ψ, T₁, T₂, hT₁, _, hSyn⟩
    have hM_eq : gMultiplierCLM (diagSymbolCLM u) Λ Γ = T₁ := by
      ext x
      rw [gMultiplierCLM_apply, hSyn]
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply]
      have h1 : MΓinv (gSynthesisCLM Γ (diagSymbolCLM u (gAnalysisCLM Γ x))) = x := by
        rw [← gMultiplierCLM_apply, ← hMΓ_def]
        simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
          DFunLike.congr_fun hMΓ_left x
      rw [h1, sub_self, map_zero, map_zero, add_zero]
    rwa [hM_eq]

end SynthesisParameterization

/-! ### 4. Synthesis-Kernel Equivalence and Excess Equality -/

section ExcessEquality

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- Explicit continuous linear equivalence between the synthesis kernels
`LinearMap.ker (gSynthesisCLM Γ).toLinearMap` and `LinearMap.ker (gSynthesisCLM Λ).toLinearMap`
induced by an invertible symbol `U : lp K 2 →L[𝕜] lp K 2` and an invertible multiplier
`gMultiplierCLM U Λ Γ` of g-Bessel families `Λ` and `Γ`. -/
noncomputable def kerGSynthesisEquivOfIsUnitMultiplier
    {U : lp K 2 →L[𝕜] lp K 2} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hU : IsUnit U) (hΛ : IsGBessel Λ) (hΓ : IsGBessel Γ)
    (hM : IsUnit (gMultiplierCLM U Λ Γ)) :
    LinearMap.ker (gSynthesisCLM Γ).toLinearMap ≃L[𝕜]
      LinearMap.ker (gSynthesisCLM Λ).toLinearMap := by
  have hΓF : IsGFrame Γ := (isGFrame_of_isUnit_gMultiplierCLM hΛ hΓ hM).2
  set M : H →L[𝕜] H := gMultiplierCLM U Λ Γ with hM_def
  set Minv : H →L[𝕜] H := Ring.inverse M
  set SΓinv : H →L[𝕜] H := Ring.inverse (gFrameCLM Γ)
  set Uinv : lp K 2 →L[𝕜] lp K 2 := Ring.inverse U
  let fwdOp : lp K 2 →L[𝕜] lp K 2 :=
    U.comp (ContinuousLinearMap.id 𝕜 (lp K 2) -
      (gAnalysisCLM Γ).comp (Minv.comp ((gSynthesisCLM Λ).comp U)))
  let invOp : lp K 2 →L[𝕜] lp K 2 :=
    (ContinuousLinearMap.id 𝕜 (lp K 2) -
      (gAnalysisCLM Γ).comp (SΓinv.comp (gSynthesisCLM Γ))).comp Uinv
  have hfwd_mem : ∀ k : LinearMap.ker (gSynthesisCLM Γ).toLinearMap,
      fwdOp (k : lp K 2) ∈ LinearMap.ker (gSynthesisCLM Λ).toLinearMap := by
    intro k
    change gSynthesisCLM Λ (fwdOp (k : lp K 2)) = 0
    simp only [fwdOp, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_sub]
    have hM_right : gSynthesisCLM Λ (U (gAnalysisCLM Γ (Minv (gSynthesisCLM Λ (U k))))) =
        gSynthesisCLM Λ (U k) := by
      rw [← gMultiplierCLM_apply, ← hM_def]
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (Ring.mul_inverse_cancel M hM) (gSynthesisCLM Λ (U k))
    rw [hM_right, sub_self]
  have hinv_mem : ∀ z : LinearMap.ker (gSynthesisCLM Λ).toLinearMap,
      invOp (z : lp K 2) ∈ LinearMap.ker (gSynthesisCLM Γ).toLinearMap := by
    intro z
    change gSynthesisCLM Γ (invOp (z : lp K 2)) = 0
    simp only [invOp, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_sub]
    have hSΓ_right : gSynthesisCLM Γ (gAnalysisCLM Γ (SΓinv (gSynthesisCLM Γ (Uinv z)))) =
        gSynthesisCLM Γ (Uinv z) := by
      rw [← gFrameCLM_apply]
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (gFrameCLM_comp_ringInverse hΓF) (gSynthesisCLM Γ (Uinv z))
    rw [hSΓ_right, sub_self]
  let fwdCLM : LinearMap.ker (gSynthesisCLM Γ).toLinearMap →L[𝕜]
      LinearMap.ker (gSynthesisCLM Λ).toLinearMap :=
    (fwdOp.comp (LinearMap.ker (gSynthesisCLM Γ).toLinearMap).subtypeL).codRestrict
      (LinearMap.ker (gSynthesisCLM Λ).toLinearMap) hfwd_mem
  let invCLM : LinearMap.ker (gSynthesisCLM Λ).toLinearMap →L[𝕜]
      LinearMap.ker (gSynthesisCLM Γ).toLinearMap :=
    (invOp.comp (LinearMap.ker (gSynthesisCLM Λ).toLinearMap).subtypeL).codRestrict
      (LinearMap.ker (gSynthesisCLM Γ).toLinearMap) hinv_mem
  refine ContinuousLinearEquiv.equivOfInverse fwdCLM invCLM (fun k ↦ ?_) (fun z ↦ ?_)
  · ext1
    change invOp (fwdOp (k : lp K 2)) = (k : lp K 2)
    have hk0 : gSynthesisCLM Γ (k : lp K 2) = 0 := k.2
    have hUinv_U : ∀ c : lp K 2, Uinv (U c) = c := fun c ↦ by
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (Ring.inverse_mul_cancel U hU) c
    simp only [fwdOp, invOp, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, hUinv_U]
    rw [map_sub, hk0, zero_sub, map_neg, map_neg, sub_neg_eq_add]
    have hSΓ_left : SΓinv (gSynthesisCLM Γ (gAnalysisCLM Γ (Minv (gSynthesisCLM Λ (U k))))) =
        Minv (gSynthesisCLM Λ (U k)) := by
      rw [← gFrameCLM_apply]
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (ringInverse_comp_gFrameCLM hΓF) (Minv (gSynthesisCLM Λ (U k)))
    rw [hSΓ_left]
    abel
  · ext1
    change fwdOp (invOp (z : lp K 2)) = (z : lp K 2)
    have hz0 : gSynthesisCLM Λ (z : lp K 2) = 0 := z.2
    have hU_Uinv : ∀ c : lp K 2, U (Uinv c) = c := fun c ↦ by
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (Ring.mul_inverse_cancel U hU) c
    simp only [fwdOp, invOp, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, hU_Uinv, hz0, map_zero]
    have hM_left : Minv (gSynthesisCLM Λ (U (gAnalysisCLM Γ (SΓinv (gSynthesisCLM Γ (Uinv z)))))) =
        SΓinv (gSynthesisCLM Γ (Uinv z)) := by
      rw [← gMultiplierCLM_apply, ← hM_def]
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (Ring.inverse_mul_cancel M hM) (SΓinv (gSynthesisCLM Γ (Uinv z)))
    rw [hM_left, sub_zero, sub_self, sub_zero]

/-- Equality of synthesis-kernel excesses `Module.rank` for g-Bessel families `Γ` and `Λ`
participating in an invertible multiplier `gMultiplierCLM U Λ Γ` with invertible symbol `U`. -/
theorem rank_ker_gSynthesisCLM_eq_of_isUnit_gMultiplierCLM
    {U : lp K 2 →L[𝕜] lp K 2} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hU : IsUnit U) (hΛ : IsGBessel Λ) (hΓ : IsGBessel Γ)
    (hM : IsUnit (gMultiplierCLM U Λ Γ)) :
    Module.rank 𝕜 (LinearMap.ker (gSynthesisCLM Γ).toLinearMap) =
      Module.rank 𝕜 (LinearMap.ker (gSynthesisCLM Λ).toLinearMap) :=
  (kerGSynthesisEquivOfIsUnitMultiplier hU hΛ hΓ hM).toLinearEquiv.rank_eq

/-- Equality of synthesis-kernel excesses `Module.rank` for g-Bessel families `Γ` and `Λ`
participating in an invertible block-diagonal multiplier `gMultiplierCLM (diagSymbolCLM u) Λ Γ`
with a semi-normalized symbol `u`. -/
theorem rank_ker_gSynthesisCLM_eq_of_isSemiNormalizedSymbol
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsSemiNormalizedSymbol u) (hΛ : IsGBessel Λ) (hΓ : IsGBessel Γ)
    (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    Module.rank 𝕜 (LinearMap.ker (gSynthesisCLM Γ).toLinearMap) =
      Module.rank 𝕜 (LinearMap.ker (gSynthesisCLM Λ).toLinearMap) :=
  rank_ker_gSynthesisCLM_eq_of_isUnit_gMultiplierCLM hu.isUnit_diagSymbolCLM hΛ hΓ hM

end ExcessEquality

/-! ### 5. Generalized Multipliers of g-Riesz Bases -/

section GRieszBasisMultipliers

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

private lemma gMultiplierCLM_mul_dual_of_isGRieszBasis
    {U : lp K 2 →L[𝕜] lp K 2} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hU : IsUnit U) (hΛ : IsGRieszBasis Λ) (hΓ : IsGRieszBasis Γ) :
    (gMultiplierCLM U Λ Γ).comp
      (gMultiplierCLM (Ring.inverse U) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ)) = 1 ∧
    (gMultiplierCLM (Ring.inverse U) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ)).comp
      (gMultiplierCLM U Λ Γ) = 1 := by
  have hΓ_dual_left : (gAnalysisCLM Γ).comp (gSynthesisCLM (canonicalDualGFrame Γ)) = 1 := by
    have h := congr_arg ContinuousLinearMap.adjoint
      (IsGRieszBasis.gAnalysisCLM_canonicalDualGFrame_comp_gSynthesisCLM hΓ)
    simpa only [ContinuousLinearMap.adjoint_comp, adjoint_gSynthesisCLM, ← gSynthesisCLM_def,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h
  have hU_right : U.comp (Ring.inverse U) = 1 := Ring.mul_inverse_cancel U hU
  have hU_left : (Ring.inverse U).comp U = 1 := Ring.inverse_mul_cancel U hU
  constructor
  · calc (gMultiplierCLM U Λ Γ).comp
          (gMultiplierCLM (Ring.inverse U) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ))
        = (gSynthesisCLM Λ).comp (U.comp
            (((gAnalysisCLM Γ).comp (gSynthesisCLM (canonicalDualGFrame Γ))).comp
              ((Ring.inverse U).comp (gAnalysisCLM (canonicalDualGFrame Λ))))) := by
          simp only [gMultiplierCLM_def, ContinuousLinearMap.comp_assoc]
      _ = (gSynthesisCLM Λ).comp ((U.comp (Ring.inverse U)).comp
            (gAnalysisCLM (canonicalDualGFrame Λ))) := by
          rw [hΓ_dual_left, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_assoc]
      _ = (gSynthesisCLM Λ).comp (gAnalysisCLM (canonicalDualGFrame Λ)) := by
          rw [hU_right, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = 1 := IsGRieszBasis.gSynthesisCLM_comp_gAnalysisCLM_canonicalDualGFrame hΛ
  · have hΓ_dual_right : (gSynthesisCLM (canonicalDualGFrame Γ)).comp (gAnalysisCLM Γ) = 1 := by
      rw [← gMixedFrameCLM_def]
      exact gMixedFrameCLM_canonicalDualGFrame_left hΓ.isGFrame
    calc (gMultiplierCLM (Ring.inverse U) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ)).comp
          (gMultiplierCLM U Λ Γ)
        = (gSynthesisCLM (canonicalDualGFrame Γ)).comp ((Ring.inverse U).comp
            (((gAnalysisCLM (canonicalDualGFrame Λ)).comp (gSynthesisCLM Λ)).comp
              (U.comp (gAnalysisCLM Γ)))) := by
          simp only [gMultiplierCLM_def, ContinuousLinearMap.comp_assoc]
      _ = (gSynthesisCLM (canonicalDualGFrame Γ)).comp (((Ring.inverse U).comp U).comp
            (gAnalysisCLM Γ)) := by
          rw [IsGRieszBasis.gAnalysisCLM_canonicalDualGFrame_comp_gSynthesisCLM hΛ,
            ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_assoc]
      _ = (gSynthesisCLM (canonicalDualGFrame Γ)).comp (gAnalysisCLM Γ) := by
          rw [hU_left, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = 1 := hΓ_dual_right

/-- When `Λ` is a g-Riesz basis, `Γ` is g-Bessel, and `U : lp K 2 →L[𝕜] lp K 2` is invertible,
`gMultiplierCLM U Λ Γ` is invertible if and only if `Γ` is a g-Riesz basis. -/
theorem isUnit_gMultiplierCLM_iff_isGRieszBasis
    {U : lp K 2 →L[𝕜] lp K 2} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGRieszBasis Λ) (hΓ : IsGBessel Γ) (hU : IsUnit U) :
    IsUnit (gMultiplierCLM U Λ Γ) ↔ IsGRieszBasis Γ := by
  refine ⟨fun hM ↦ ?_, fun hΓR ↦ ?_⟩
  · have hΓF : IsGFrame Γ := (isGFrame_of_isUnit_gMultiplierCLM
      hΛ.isGRieszSequence.isGBessel hΓ hM).2
    let e := kerGSynthesisEquivOfIsUnitMultiplier hU hΛ.isGRieszSequence.isGBessel hΓ hM
    have hkerΓ_bot : LinearMap.ker (gSynthesisCLM Γ).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      have he0 : e ⟨c, hc⟩ = 0 := by
        ext1
        have hsyn0 : gSynthesisCLM Λ (e ⟨c, hc⟩ : lp K 2) = 0 := (e ⟨c, hc⟩).2
        exact hΛ.bijective_gSynthesisCLM.1 (hsyn0.trans (map_zero (gSynthesisCLM Λ)).symm)
      have hc0 := e.injective (he0.trans (map_zero e).symm)
      exact congr_arg Subtype.val hc0
    have hinjΓ : Function.Injective (gSynthesisCLM Γ) :=
      LinearMap.ker_eq_bot.mp hkerΓ_bot
    have hsurjΓ : Function.Surjective (gSynthesisCLM Γ) := by
      intro x
      refine ⟨gAnalysisCLM Γ (Ring.inverse (gFrameCLM Γ) x), ?_⟩
      rw [← gFrameCLM_apply]
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (gFrameCLM_comp_ringInverse hΓF) x
    exact isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM.mpr ⟨hΓ, hinjΓ, hsurjΓ⟩
  · obtain ⟨h1, h2⟩ := gMultiplierCLM_mul_dual_of_isGRieszBasis hU hΛ hΓR
    exact ⟨⟨gMultiplierCLM U Λ Γ,
      gMultiplierCLM (Ring.inverse U) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ), h1, h2⟩, rfl⟩

/-- When `Λ` is a g-Riesz basis, `Γ` is g-Bessel, and `u` is a semi-normalized symbol,
`gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible if and only if `Γ` is a g-Riesz basis. -/
theorem isUnit_gMultiplierCLM_diagSymbolCLM_iff_isGRieszBasis
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGRieszBasis Λ) (hΓ : IsGBessel Γ) (hu : IsSemiNormalizedSymbol u) :
    IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ↔ IsGRieszBasis Γ :=
  isUnit_gMultiplierCLM_iff_isGRieszBasis hΛ hΓ hu.isUnit_diagSymbolCLM

/-- If `Λ` and `Γ` are g-Riesz bases, the symbol-to-multiplier map `U ↦ gMultiplierCLM U Λ Γ`
is injective on `lp K 2 →L[𝕜] lp K 2`. -/
theorem gMultiplierCLM_injective_of_isGRieszBasis
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGRieszBasis Λ) (hΓ : IsGRieszBasis Γ) :
    Function.Injective (fun U : lp K 2 →L[𝕜] lp K 2 ↦ gMultiplierCLM U Λ Γ) := by
  intro U₁ U₂ hEq
  ext1 c
  obtain ⟨x, rfl⟩ := hΓ.bijective_gAnalysisCLM.2 c
  have hx : gSynthesisCLM Λ (U₁ (gAnalysisCLM Γ x)) = gSynthesisCLM Λ (U₂ (gAnalysisCLM Γ x)) := by
    simpa only [gMultiplierCLM_apply] using DFunLike.congr_fun hEq x
  exact hΛ.bijective_gSynthesisCLM.1 hx

/-- If `Λ` and `Γ` are g-Riesz bases, a generalized multiplier `gMultiplierCLM U Λ Γ` is invertible
if and only if its symbol `U : lp K 2 →L[𝕜] lp K 2` is invertible. -/
theorem isUnit_gMultiplierCLM_iff_isUnit_symbol
    {U : lp K 2 →L[𝕜] lp K 2} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGRieszBasis Λ) (hΓ : IsGRieszBasis Γ) :
    IsUnit (gMultiplierCLM U Λ Γ) ↔ IsUnit U := by
  refine ⟨fun hM ↦ ?_, fun hU ↦
    (isUnit_gMultiplierCLM_iff_isGRieszBasis hΛ hΓ.isGRieszSequence.isGBessel hU).mpr hΓ⟩
  set M : H →L[𝕜] H := gMultiplierCLM U Λ Γ
  let W : lp K 2 →L[𝕜] lp K 2 :=
    (gAnalysisCLM Γ).comp ((Ring.inverse M).comp (gSynthesisCLM Λ))
  have hUW : U.comp W = 1 := by
    ext1 c
    apply hΛ.bijective_gSynthesisCLM.1
    calc gSynthesisCLM Λ ((U.comp W) c)
        = M (Ring.inverse M (gSynthesisCLM Λ c)) := by
            simp only [W, M, gMultiplierCLM_apply, ContinuousLinearMap.comp_apply]
      _ = gSynthesisCLM Λ c := by
            simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
              DFunLike.congr_fun (Ring.mul_inverse_cancel M hM) (gSynthesisCLM Λ c)
      _ = gSynthesisCLM Λ ((1 : lp K 2 →L[𝕜] lp K 2) c) := by simp
  have hWU : W.comp U = 1 := by
    ext1 c
    obtain ⟨x, rfl⟩ := hΓ.bijective_gAnalysisCLM.2 c
    have hMx : Ring.inverse M (M x) = x := by
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (Ring.inverse_mul_cancel M hM) x
    calc (W.comp U) (gAnalysisCLM Γ x)
        = gAnalysisCLM Γ (Ring.inverse M (M x)) := by
            simp only [W, M, gMultiplierCLM_apply, ContinuousLinearMap.comp_apply]
      _ = gAnalysisCLM Γ x := by rw [hMx]
      _ = (1 : lp K 2 →L[𝕜] lp K 2) (gAnalysisCLM Γ x) := by simp
  exact ⟨⟨U, W, hUW, hWU⟩, rfl⟩

/-- If `Λ` and `Γ` are g-Riesz bases and `u` is uniformly bounded, the block-diagonal multiplier
`gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible if and only if `u` is semi-normalized. -/
theorem isUnit_gMultiplierCLM_diagSymbolCLM_iff_isSemiNormalizedSymbol
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGRieszBasis Λ) (hΓ : IsGRieszBasis Γ) (hu : IsUniformlyBoundedFamily u) :
    IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ↔ IsSemiNormalizedSymbol u := by
  rw [isUnit_gMultiplierCLM_iff_isUnit_symbol hΛ hΓ,
    isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM hu]

/-- Explicit inverse formula `Ring.inverse (gMultiplierCLM U Λ Γ) =
gMultiplierCLM (Ring.inverse U) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ)` for g-Riesz bases
`Λ` and `Γ` and an invertible symbol `U`. -/
theorem ringInverse_gMultiplierCLM_of_isGRieszBasis
    {U : lp K 2 →L[𝕜] lp K 2} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGRieszBasis Λ) (hΓ : IsGRieszBasis Γ) (hU : IsUnit U) :
    Ring.inverse (gMultiplierCLM U Λ Γ) =
      gMultiplierCLM (Ring.inverse U) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ) := by
  obtain ⟨h1, h2⟩ := gMultiplierCLM_mul_dual_of_isGRieszBasis hU hΛ hΓ
  let w : (H →L[𝕜] H)ˣ :=
    ⟨gMultiplierCLM U Λ Γ,
      gMultiplierCLM (Ring.inverse U) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ), h1, h2⟩
  exact Ring.inverse_unit w

/-- Explicit inverse formula `Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ) =
gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) (canonicalDualGFrame Γ) (canonicalDualGFrame Λ)`
for g-Riesz bases `Λ` and `Γ` and a semi-normalized symbol `u`. -/
theorem ringInverse_gMultiplierCLM_diagSymbolCLM_of_isGRieszBasis
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGRieszBasis Λ) (hΓ : IsGRieszBasis Γ) (hu : IsSemiNormalizedSymbol u) :
    Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ) =
      gMultiplierCLM (diagSymbolCLM (invSymbolFamily u))
        (canonicalDualGFrame Γ) (canonicalDualGFrame Λ) := by
  rw [ringInverse_gMultiplierCLM_of_isGRieszBasis hΛ hΓ hu.isUnit_diagSymbolCLM,
    diagSymbolCLM_invSymbolFamily_eq_ringInverse hu]

/-- Lower and upper operator-norm bounds `(⨆ j, ‖U (b j)‖) * √(AΛ * AΓ) ≤ ‖gMultiplierCLM U Λ Γ‖ ≤
√(BΛ * BΓ) * ‖U‖` for `(AΛ, BΛ)`- and `(AΓ, BΓ)`-g-Riesz bases `Λ`, `Γ` and any orthonormal basis
`b : HilbertBasis ιB 𝕜 (lp K 2)`. -/
theorem norm_gMultiplierCLM_bounds_of_isGRieszBasisWithBounds
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ AΓ BΓ : ℝ}
    (hΛ : IsGRieszBasisWithBounds Λ AΛ BΛ) (hΓ : IsGRieszBasisWithBounds Γ AΓ BΓ)
    (U : lp K 2 →L[𝕜] lp K 2) {ιB : Type*} (b : HilbertBasis ιB 𝕜 (lp K 2)) :
    (⨆ j : ιB, ‖U (b j)‖) * Real.sqrt (AΛ * AΓ) ≤ ‖gMultiplierCLM U Λ Γ‖ ∧
      ‖gMultiplierCLM U Λ Γ‖ ≤ Real.sqrt (BΛ * BΓ) * ‖U‖ := by
  refine ⟨?_, opNorm_gMultiplierCLM_le U hΛ.isGRieszSequenceWithBounds.isGBesselWithBound
    hΓ.isGRieszSequenceWithBounds.isGBesselWithBound⟩
  by_cases hEmpty : IsEmpty ιB
  · rw [Real.iSup_of_isEmpty, zero_mul]
    exact norm_nonneg _
  · rw [not_isEmpty_iff] at hEmpty
    have hAΛ_pos : 0 < AΛ := hΛ.isGRieszSequenceWithBounds.lower_pos
    have hAΓ_pos : 0 < AΓ := hΓ.isGRieszSequenceWithBounds.lower_pos
    have hsqrt_pos : 0 < Real.sqrt (AΛ * AΓ) := Real.sqrt_pos.mpr (mul_pos hAΛ_pos hAΓ_pos)
    have hle_each : ∀ j : ιB,
        ‖U (b j)‖ ≤ ‖gMultiplierCLM U Λ Γ‖ * (Real.sqrt (AΛ * AΓ))⁻¹ := by
      intro j
      obtain ⟨x₀, hx₀⟩ := hΓ.isGRieszBasis.bijective_gAnalysisCLM.2 (b j)
      have hbj_norm : ‖b j‖ = 1 := b.orthonormal.1 j
      have hx₀_sq : AΓ * ‖x₀‖ ^ 2 ≤ 1 := by
        have hlow := hΓ.isGFrameWithBounds.lower_le x₀
        rwa [← norm_gAnalysisCLM_apply_sq hΓ.isGRieszSequenceWithBounds.isGBessel, hx₀, hbj_norm,
          one_pow] at hlow
      have hx₀_norm : Real.sqrt AΓ * ‖x₀‖ ≤ 1 := by
        rw [← Real.sqrt_sq (norm_nonneg x₀), ← Real.sqrt_mul hAΓ_pos.le]
        exact (Real.sqrt_le_sqrt hx₀_sq).trans_eq Real.sqrt_one
      have hsyn_sq : AΛ * ‖U (b j)‖ ^ 2 ≤ ‖gMultiplierCLM U Λ Γ x₀‖ ^ 2 := by
        simpa only [gMultiplierCLM_apply, hx₀] using
          hΛ.isGRieszSequenceWithBounds.le_norm_gSynthesisCLM_sq (U (b j))
      have hsyn_norm : Real.sqrt AΛ * ‖U (b j)‖ ≤ ‖gMultiplierCLM U Λ Γ x₀‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (U (b j))), ← Real.sqrt_mul hAΛ_pos.le,
          ← Real.sqrt_sq (norm_nonneg (gMultiplierCLM U Λ Γ x₀))]
        exact Real.sqrt_le_sqrt hsyn_sq
      have hcomb : Real.sqrt (AΛ * AΓ) * ‖U (b j)‖ ≤ ‖gMultiplierCLM U Λ Γ‖ := by
        calc Real.sqrt (AΛ * AΓ) * ‖U (b j)‖
            = Real.sqrt AΓ * (Real.sqrt AΛ * ‖U (b j)‖) := by
                rw [Real.sqrt_mul hAΛ_pos.le]; ring
          _ ≤ Real.sqrt AΓ * ‖gMultiplierCLM U Λ Γ x₀‖ :=
                mul_le_mul_of_nonneg_left hsyn_norm (Real.sqrt_nonneg AΓ)
          _ ≤ Real.sqrt AΓ * (‖gMultiplierCLM U Λ Γ‖ * ‖x₀‖) :=
                mul_le_mul_of_nonneg_left ((gMultiplierCLM U Λ Γ).le_opNorm x₀)
                  (Real.sqrt_nonneg AΓ)
          _ = ‖gMultiplierCLM U Λ Γ‖ * (Real.sqrt AΓ * ‖x₀‖) := by ring
          _ ≤ ‖gMultiplierCLM U Λ Γ‖ * 1 :=
                mul_le_mul_of_nonneg_left hx₀_norm (norm_nonneg _)
          _ = ‖gMultiplierCLM U Λ Γ‖ := mul_one _
      exact (le_mul_inv_iff₀ hsqrt_pos).mpr (by linarith)
    exact (le_mul_inv_iff₀ hsqrt_pos).mp (ciSup_le hle_each)

/-- Lower and upper operator-norm bounds `(⨆ j, ‖U (b j)‖) * √(AΛ * AΓ) ≤ ‖gMultiplierCLM U Λ Γ‖ ≤
√(BΛ * BΓ) * ‖U‖` for g-Riesz bases `Λ`, `Γ` with g-frame bounds `(AΛ, BΛ)` and `(AΓ, BΓ)` and
any orthonormal basis `b : HilbertBasis ιB 𝕜 (lp K 2)`. -/
theorem norm_gMultiplierCLM_bounds_of_isGRieszBasis
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ AΓ BΓ : ℝ}
    (hΛ : IsGRieszBasis Λ) (hΛb : IsGFrameWithBounds Λ AΛ BΛ)
    (hΓ : IsGRieszBasis Γ) (hΓb : IsGFrameWithBounds Γ AΓ BΓ)
    (U : lp K 2 →L[𝕜] lp K 2) {ιB : Type*} (b : HilbertBasis ιB 𝕜 (lp K 2)) :
    (⨆ j : ιB, ‖U (b j)‖) * Real.sqrt (AΛ * AΓ) ≤ ‖gMultiplierCLM U Λ Γ‖ ∧
      ‖gMultiplierCLM U Λ Γ‖ ≤ Real.sqrt (BΛ * BΓ) * ‖U‖ :=
  norm_gMultiplierCLM_bounds_of_isGRieszBasisWithBounds
    (isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds.mpr ⟨hΛ, hΛb⟩)
    (isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds.mpr ⟨hΓ, hΓb⟩) U b

end GRieszBasisMultipliers

end Papers.arxiv_1906_07065
