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
public import Papers.arxiv_1906_07065.Preliminaries

/-!
# Inverse Representation of Generalized g-Frame Multipliers

Operator-theoretic parameterization of alternate dual g-frames and representation of the inverse of
an invertible generalized g-frame multiplier with a semi-normalized block-diagonal symbol under
standard Lean axioms, formalizing the second half of Section 2 (lines 437–536) of Abolghasemi,
Tolooei, and Moosavianfard (`arXiv:1906.07065v1`).

Given g-frames `Λ` and `Γ` for a Hilbert space `H` with respect to dependent Hilbert fibers
`K : ι → Type*` and a semi-normalized block-diagonal symbol `u : ∀ i : ι, K i →L[𝕜] K i`, we
develop:

1. The operator parameterization of all alternate dual g-frames `Γd` of `Γ` as
   `Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ` with
   `(gSynthesisCLM Γ).comp Ψ = 0` (`isDualGFramePair_iff_exists_ker_gSynthesisCLM`, proving
   Arefijamaal–Ghasemi directly), together with the orthogonal analysis decomposition, frame
   operator decomposition `gFrameCLM Γd = Ring.inverse (gFrameCLM Γ) + Ψ.adjoint.comp Ψ`, the
   general bound `(optimalLowerGFrameBound Γ)⁻¹ ≤ optimalUpperGFrameBound Γd`, and the exact
   equality `optimalUpperGFrameBound Γd = (optimalLowerGFrameBound Γ)⁻¹ + ‖Ψ‖ ^ 2` when `Γ` is a
   tight g-frame.
2. The explicit dual g-frame `multiplierDualGFrame u Λ Γ` (`Γ^\dagger_i = u_i^* Λ_i (M^*)⁻¹`) and
   existence and uniqueness of the dual g-frame representing
   `M_{U, Λ, Γ}⁻¹ = M_{U⁻¹, Γ^\dagger, Λ^d}` uniformly across all dual g-frames `Λ^d` of `Λ`
   (`existsUnique_dualGFrame_ringInverse_gMultiplierCLM`).
3. Characterizations of when `multiplierDualGFrame u Λ Γ` coincides with `canonicalDualGFrame Γ`,
   including the unconditional implication to optimal upper bound `(optimalLowerGFrameBound Γ)⁻¹`,
   the sharp equivalence `canonicalDual_inverse_tfae` with equivalence of
   `symbolComp (fun i ↦ (u i).adjoint) Λ` and `Γ` and pointwise analysis-norm minimality, the
   tight-`Γ` equivalence `multiplierDualGFrame_eq_canonicalDual_iff_optimalUpper_of_isTight`, and
   counterexamples on separable Hilbert spaces indexed by finite subsets of `ℤ`.

## Main declarations

- Alternate dual g-frame parameterization (`Papers.arxiv_1906_07065`):
  `isDualGFramePair_iff_exists_ker_gSynthesisCLM`, `gAnalysisCLM_eq_canonicalDualGFrame_add`,
  `gSynthesisCLM_eq_canonicalDualGFrame_add_adjoint`, `gFrameCLM_eq_ringInverse_add_adjoint_comp`,
  `norm_gAnalysisCLM_dual_sq_eq_add`, `inv_optimalLowerGFrameBound_le_optimalUpperGFrameBound_dual`,
  `optimalUpperGFrameBound_dual_eq_add_of_isTightGFrame`.
- Multiplier inverse representation (`Papers.arxiv_1906_07065`):
  `multiplierDualGFrame`, `multiplierDualGFrame_def`, `multiplierDualGFrame_apply`,
  `isDualGFramePair_multiplierDualGFrame`, `gAnalysisCLM_multiplierDualGFrame`,
  `gSynthesisCLM_multiplierDualGFrame_comp_inv`,
  `ringInverse_gMultiplierCLM_eq_multiplierDualGFrame`,
  `eq_multiplierDualGFrame_of_forall_dualGFrame`,
  `existsUnique_dualGFrame_ringInverse_gMultiplierCLM`.
- Canonical-dual characterizations and counterexamples (`Papers.arxiv_1906_07065`):
  `optimalUpperGFrameBound_multiplierDualGFrame_eq_of_eq_canonicalDual`,
  `canonicalDual_inverse_tfae`, `multiplierDualGFrame_eq_canonicalDual_iff_optimalUpper_of_isTight`,
  `exists_counterexample_thm26_two_not_imp_one`, `exists_counterexample_thm26_three_swap`.

## Source correspondence

From `main.tex` (`arXiv:1906.07065v1`):

- Section 2, lines 514–527 (Eqs. –):
  `isDualGFramePair_iff_exists_ker_gSynthesisCLM`, `gAnalysisCLM_eq_canonicalDualGFrame_add`,
  `gSynthesisCLM_eq_canonicalDualGFrame_add_adjoint`, `gFrameCLM_eq_ringInverse_add_adjoint_comp`,
  `norm_gAnalysisCLM_dual_sq_eq_add`, `inv_optimalLowerGFrameBound_le_optimalUpperGFrameBound_dual`,
  `optimalUpperGFrameBound_dual_eq_add_of_isTightGFrame`.
- Section 2, Theorem 2.5 (, lines 442–484): `multiplierDualGFrame`,
  `isDualGFramePair_multiplierDualGFrame`, `ringInverse_gMultiplierCLM_eq_multiplierDualGFrame`,
  `existsUnique_dualGFrame_ringInverse_gMultiplierCLM`.
- Section 2, Theorem 2.6 (lines 498–535):
  `optimalUpperGFrameBound_multiplierDualGFrame_eq_of_eq_canonicalDual`,
  `canonicalDual_inverse_tfae`, `multiplierDualGFrame_eq_canonicalDual_iff_optimalUpper_of_isTight`.

## Formalization Notes

In `main.tex` (`arXiv:1906.07065v1`), Theorem 2.6 (lines 498–535)
requires two refinements under the paper's standing assumptions:

1. In Eq. (2.7) (lines 522–526), the operator norm of a sum of two positive operators
   `S_{\widetilde{\Gamma}} + \Psi^* \Psi` need not equal the sum of their operator norms when
   `S_{\widetilde{\Gamma}}` is not scalar (i.e., when `\Gamma` is not tight), because the two
   summands need not attain their norms at a common unit vector. Consequently, implication
   `(2) ⇒ (1)` of Theorem 2.6 does not hold for general non-tight g-frames `\Gamma`
   (`exists_counterexample_thm26_two_not_imp_one` on `EuclideanSpace ℂ (Fin 2)` indexed by
   `{0, 1, 2} ⊆ ℤ` with `u = id`), while `(1) ⇒ (2)` holds unconditionally
   (`optimalUpperGFrameBound_multiplierDualGFrame_eq_of_eq_canonicalDual`) and `(1) ↔ (2)` holds
   whenever `\Gamma` is tight (`multiplierDualGFrame_eq_canonicalDual_iff_optimalUpper_of_isTight`),
   or when `(2)` is stated as pointwise analysis-norm minimality (`canonicalDual_inverse_tfae`).
2. In condition (3) (line 503) and condition (4) (lines 504–505), the symbol action is written on
   `\Gamma` (`U\Gamma` and `\Lambda` $Q$-equivalent) rather than on `\Lambda` via the adjoint
   symbol (`U^*\Lambda = \{u_i^* \Lambda_i\}` and `\Gamma` $Q$-equivalent). Since
   `\Gamma^\dagger_i = u_i^* \Lambda_i (M_{U, \Lambda, \Gamma}^*)^{-1}`, equality
   `\Gamma^\dagger = \widetilde{\Gamma}` is equivalent to $Q$-equivalence of
   `symbolComp (fun i ↦ (u i).adjoint) Λ` and `\Gamma` (`canonicalDual_inverse_tfae`); for
   non-scalar `u`, neither implication between `(1)` and equivalence of `symbolComp u Γ` with
   `\Lambda` holds, and condition (4) as written also fails
   (`exists_counterexample_thm26_three_swap` on `ℂ` indexed by `{0, 1} ⊆ ℤ`).
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_1906_07065

/-! ### 1. Alternate Dual g-Frame Parameterization and Norm Decomposition -/

section AlternateDualParameterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
private lemma lp_evalCLM_apply (i : ι) (c : lp K 2) :
    lp.evalCLM 𝕜 K 2 i c = (c : ∀ j, K j) i := rfl

private lemma isGBessel_of_eq_canonicalDualGFrame_add {Γ Γd : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGFrame Γ) (Ψ : H →L[𝕜] lp K 2)
    (hΓd : ∀ i : ι, Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ) :
    IsGBessel Γd := by
  obtain ⟨B₀, hB₀⟩ := isGBessel_iff.mp hΓ.canonicalDualGFrame.isGBessel
  have hB₀_nn : 0 ≤ B₀ := hB₀.nonneg
  refine isGBessel_iff.mpr ⟨2 * B₀ + 2 * ‖Ψ‖ ^ 2, isGBesselWithBound_iff.mpr
    ⟨by positivity, fun x ↦ ?_⟩⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hΨ_hasSum : HasSum (fun i ↦ ‖(Ψ x : ∀ i, K i) i‖ ^ 2) (‖Ψ x‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (Ψ x)
  have hle : ∀ i : ι, ‖Γd i x‖ ^ 2 ≤
      2 * ‖canonicalDualGFrame Γ i x‖ ^ 2 + 2 * ‖(Ψ x : ∀ i, K i) i‖ ^ 2 := fun i ↦ by
    rw [hΓd i, add_apply, ContinuousLinearMap.comp_apply, lp_evalCLM_apply]
    have htri : ‖canonicalDualGFrame Γ i x + (Ψ x : ∀ i, K i) i‖ ≤
        ‖canonicalDualGFrame Γ i x‖ + ‖(Ψ x : ∀ i, K i) i‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖canonicalDualGFrame Γ i x‖ - ‖(Ψ x : ∀ i, K i) i‖)]
  have hdom_hasSum : HasSum
      (fun i ↦ 2 * ‖canonicalDualGFrame Γ i x‖ ^ 2 + 2 * ‖(Ψ x : ∀ i, K i) i‖ ^ 2)
      (2 * (∑' i, ‖canonicalDualGFrame Γ i x‖ ^ 2) + 2 * ‖Ψ x‖ ^ 2) :=
    ((hB₀.summable x).hasSum.mul_left 2).add (hΨ_hasSum.mul_left 2)
  have hsum : Summable (fun i ↦ ‖Γd i x‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom_hasSum.summable
  refine ⟨hsum, ?_⟩
  have hΨ_le : ‖Ψ x‖ ^ 2 ≤ ‖Ψ‖ ^ 2 * ‖x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (Ψ.le_opNorm x) 2).trans_eq (mul_pow _ _ 2)
  calc (∑' i, ‖Γd i x‖ ^ 2)
      ≤ ∑' i, (2 * ‖canonicalDualGFrame Γ i x‖ ^ 2 + 2 * ‖(Ψ x : ∀ i, K i) i‖ ^ 2) :=
        hsum.tsum_le_tsum hle hdom_hasSum.summable
    _ = 2 * (∑' i, ‖canonicalDualGFrame Γ i x‖ ^ 2) + 2 * ‖Ψ x‖ ^ 2 := hdom_hasSum.tsum_eq
    _ ≤ 2 * (B₀ * ‖x‖ ^ 2) + 2 * (‖Ψ‖ ^ 2 * ‖x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hB₀.tsum_le x) (by norm_num))
          (mul_le_mul_of_nonneg_left hΨ_le (by norm_num))
    _ = (2 * B₀ + 2 * ‖Ψ‖ ^ 2) * ‖x‖ ^ 2 := by ring

/-- Analysis operator decomposition `gAnalysisCLM Γd = gAnalysisCLM (canonicalDualGFrame Γ) + Ψ`
for a perturbation of `canonicalDualGFrame Γ` by a bounded operator `Ψ : H →L[𝕜] lp K 2`. -/
theorem gAnalysisCLM_eq_canonicalDualGFrame_add {Γ Γd : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGFrame Γ) (Ψ : H →L[𝕜] lp K 2)
    (hΓd : ∀ i : ι, Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ) :
    gAnalysisCLM Γd = gAnalysisCLM (canonicalDualGFrame Γ) + Ψ := by
  have hBess : IsGBessel Γd := isGBessel_of_eq_canonicalDualGFrame_add hΓ Ψ hΓd
  ext x i
  rw [add_apply, lp.coeFn_add, Pi.add_apply, gAnalysisCLM_apply hBess,
    gAnalysisCLM_apply hΓ.canonicalDualGFrame.isGBessel, hΓd i, add_apply,
    ContinuousLinearMap.comp_apply, lp_evalCLM_apply]

/-- Synthesis operator decomposition
`gSynthesisCLM Γd = gSynthesisCLM (canonicalDualGFrame Γ) + Ψ.adjoint` for a perturbation of
`canonicalDualGFrame Γ` by `Ψ : H →L[𝕜] lp K 2`. -/
theorem gSynthesisCLM_eq_canonicalDualGFrame_add_adjoint {Γ Γd : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGFrame Γ) (Ψ : H →L[𝕜] lp K 2)
    (hΓd : ∀ i : ι, Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ) :
    gSynthesisCLM Γd = gSynthesisCLM (canonicalDualGFrame Γ) + Ψ.adjoint := by
  rw [gSynthesisCLM_def, gAnalysisCLM_eq_canonicalDualGFrame_add hΓ Ψ hΓd, map_add,
    ← gSynthesisCLM_def]

/-- Operator parameterization of all dual g-frames of a g-frame `Γ`: `Γd` forms a dual g-frame pair
with `Γ` if and only if `Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ` for some
`Ψ : H →L[𝕜] lp K 2` satisfying `(gSynthesisCLM Γ).comp Ψ = 0`. -/
theorem isDualGFramePair_iff_exists_ker_gSynthesisCLM {Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGFrame Γ) (Γd : ∀ i : ι, H →L[𝕜] K i) :
    IsDualGFramePair Γ Γd ↔
      ∃ Ψ : H →L[𝕜] lp K 2, (gSynthesisCLM Γ).comp Ψ = 0 ∧
        ∀ i : ι, Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ := by
  refine ⟨fun hpair ↦ ?_, ?_⟩
  · refine ⟨gAnalysisCLM Γd - gAnalysisCLM (canonicalDualGFrame Γ), ?_, fun i ↦ ?_⟩
    · rw [ContinuousLinearMap.comp_sub, ← gMixedFrameCLM_def, ← gMixedFrameCLM_def,
        hpair.symm.gMixedFrameCLM_eq_one, gMixedFrameCLM_canonicalDualGFrame_right hΓ, sub_self]
    · ext x
      rw [add_apply, ContinuousLinearMap.comp_apply, sub_apply, lp_evalCLM_apply, lp.coeFn_sub,
        Pi.sub_apply, gAnalysisCLM_apply hpair.isGFrame_right.isGBessel,
        gAnalysisCLM_apply hΓ.canonicalDualGFrame.isGBessel, add_sub_cancel]
  · rintro ⟨Ψ, hker, hΓd⟩
    have hBess : IsGBessel Γd := isGBessel_of_eq_canonicalDualGFrame_add hΓ Ψ hΓd
    have hmix : gMixedFrameCLM Γ Γd = 1 := by
      rw [gMixedFrameCLM_def, gAnalysisCLM_eq_canonicalDualGFrame_add hΓ Ψ hΓd,
        ContinuousLinearMap.comp_add, ← gMixedFrameCLM_def,
        gMixedFrameCLM_canonicalDualGFrame_right hΓ, hker, add_zero]
    have hM : IsUnit (gMultiplierCLM 1 Γ Γd) := by
      rw [gMultiplierCLM_one, hmix]; exact isUnit_one
    have hΓd_frame : IsGFrame Γd := (isGFrame_of_isUnit_gMultiplierCLM hΓ.isGBessel hBess hM).2
    have hmix_symm : gMixedFrameCLM Γd Γ = 1 := by
      simpa only [adjoint_gMixedFrameCLM, ContinuousLinearMap.one_def,
        ContinuousLinearMap.adjoint_id] using congr_arg ContinuousLinearMap.adjoint hmix
    exact isDualGFramePair_iff.mpr ⟨hΓ, hΓd_frame, hmix_symm⟩

private lemma gSynthesisCLM_canonicalDualGFrame_eq {Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGFrame Γ) :
    gSynthesisCLM (canonicalDualGFrame Γ) =
      (Ring.inverse (gFrameCLM Γ)).comp (gSynthesisCLM Γ) := by
  rw [gSynthesisCLM_def, gAnalysisCLM_canonicalDualGFrame hΓ, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_ringInverse_gFrameCLM Γ).star_eq,
    ← gSynthesisCLM_def]

/-- Frame operator decomposition `gFrameCLM Γd = Ring.inverse (gFrameCLM Γ) + Ψ.adjoint.comp Ψ`
for a dual g-frame `Γd` parameterized by `Ψ` with `(gSynthesisCLM Γ).comp Ψ = 0`. -/
theorem gFrameCLM_eq_ringInverse_add_adjoint_comp {Γ Γd : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGFrame Γ) {Ψ : H →L[𝕜] lp K 2} (hker : (gSynthesisCLM Γ).comp Ψ = 0)
    (hΓd : ∀ i : ι, Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ) :
    gFrameCLM Γd = Ring.inverse (gFrameCLM Γ) + Ψ.adjoint.comp Ψ := by
  have hcross1 : (gSynthesisCLM (canonicalDualGFrame Γ)).comp Ψ = 0 := by
    rw [gSynthesisCLM_canonicalDualGFrame_eq hΓ, ContinuousLinearMap.comp_assoc, hker,
      ContinuousLinearMap.comp_zero]
  have hcross2 : Ψ.adjoint.comp (gAnalysisCLM (canonicalDualGFrame Γ)) = 0 := by
    have h := congr_arg ContinuousLinearMap.adjoint hcross1
    simpa only [ContinuousLinearMap.adjoint_comp, adjoint_gSynthesisCLM, map_zero] using h
  rw [gFrameCLM_def, gSynthesisCLM_eq_canonicalDualGFrame_add_adjoint hΓ Ψ hΓd,
    gAnalysisCLM_eq_canonicalDualGFrame_add hΓ Ψ hΓd, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, ← gFrameCLM_def,
    gFrameCLM_canonicalDualGFrame hΓ, hcross1, hcross2, add_zero, zero_add]

/-- Pointwise Pythagorean identity
`‖gAnalysisCLM Γd x‖ ^ 2 = ‖gAnalysisCLM (canonicalDualGFrame Γ) x‖ ^ 2 + ‖Ψ x‖ ^ 2`
for a dual g-frame `Γd` parameterized by `Ψ` with `(gSynthesisCLM Γ).comp Ψ = 0`. -/
theorem norm_gAnalysisCLM_dual_sq_eq_add {Γ Γd : ∀ i : ι, H →L[𝕜] K i}
    (hΓ : IsGFrame Γ) {Ψ : H →L[𝕜] lp K 2} (hker : (gSynthesisCLM Γ).comp Ψ = 0)
    (hΓd : ∀ i : ι, Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ) (x : H) :
    ‖gAnalysisCLM Γd x‖ ^ 2 =
      ‖gAnalysisCLM (canonicalDualGFrame Γ) x‖ ^ 2 + ‖Ψ x‖ ^ 2 := by
  rw [gAnalysisCLM_eq_canonicalDualGFrame_add hΓ Ψ hΓd, add_apply]
  have horth : ⟪gAnalysisCLM (canonicalDualGFrame Γ) x, Ψ x⟫_𝕜 = 0 := by
    rw [gAnalysisCLM_canonicalDualGFrame hΓ, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, ← gSynthesisCLM_def]
    have hx : gSynthesisCLM Γ (Ψ x) = 0 := DFunLike.congr_fun hker x
    rw [hx, inner_zero_right]
  rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- For any dual g-frame `Γd` of a g-frame `Γ` on a nontrivial Hilbert space `H`,
`(optimalLowerGFrameBound Γ)⁻¹ ≤ optimalUpperGFrameBound Γd`. -/
theorem inv_optimalLowerGFrameBound_le_optimalUpperGFrameBound_dual [Nontrivial H]
    {Γ Γd : ∀ i : ι, H →L[𝕜] K i} (hpair : IsDualGFramePair Γ Γd) :
    (optimalLowerGFrameBound Γ)⁻¹ ≤ optimalUpperGFrameBound Γd := by
  have hΓ := hpair.isGFrame_left
  obtain ⟨Ψ, hker, hΓd⟩ := (isDualGFramePair_iff_exists_ker_gSynthesisCLM hΓ Γd).mp hpair
  rw [inv_optimalLowerGFrameBound_eq_opNorm_ringInverse hΓ,
    optimalUpperGFrameBound_eq_opNorm_gAnalysisCLM_sq hpair.isGFrame_right.isGBessel]
  have hcan_norm : ‖Ring.inverse (gFrameCLM Γ)‖ =
      ‖gAnalysisCLM (canonicalDualGFrame Γ)‖ ^ 2 := by
    rw [← gFrameCLM_canonicalDualGFrame hΓ, gFrameCLM_def, gSynthesisCLM_def,
      ContinuousLinearMap.norm_adjoint_comp_self, sq]
  rw [hcan_norm]
  have hle_op : ‖gAnalysisCLM (canonicalDualGFrame Γ)‖ ≤ ‖gAnalysisCLM Γd‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hpyth := norm_gAnalysisCLM_dual_sq_eq_add hΓ hker hΓd x
    have hsq : ‖gAnalysisCLM (canonicalDualGFrame Γ) x‖ ^ 2 ≤ ‖gAnalysisCLM Γd x‖ ^ 2 := by
      linarith [sq_nonneg ‖Ψ x‖]
    have h1 : ‖gAnalysisCLM (canonicalDualGFrame Γ) x‖ ≤ ‖gAnalysisCLM Γd x‖ := by
      have hroot := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot
    exact h1.trans ((gAnalysisCLM Γd).le_opNorm x)
  exact pow_le_pow_left₀ (norm_nonneg _) hle_op 2

private lemma gFrameCLM_eq_smul_id_of_isTightGFrameWithBound {Γ : ∀ i : ι, H →L[𝕜] K i} {A : ℝ}
    (hΓ : IsTightGFrameWithBound Γ A) :
    gFrameCLM Γ = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  have hA_sa : IsSelfAdjoint ((A : 𝕜) • ContinuousLinearMap.id 𝕜 H) := by
    rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id, RCLike.star_def, RCLike.conj_ofReal]
  let D : H →L[𝕜] H := gFrameCLM Γ - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H
  have hsym : (D : H →ₗ[𝕜] H).IsSymmetric := ((isSelfAdjoint_gFrameCLM Γ).sub hA_sa).isSymmetric
  have hzero : D = 0 := by
    rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
      ← hsym.inner_map_self_eq_zero]
    intro x
    change ⟪(gFrameCLM Γ - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H) x, x⟫_𝕜 = 0
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_ofReal, inner_gFrameCLM_left, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      norm_gAnalysisCLM_apply_sq hΓ.isGFrame.isGBessel, hΓ.tsum_eq x, RCLike.ofReal_mul, sub_self]
  exact sub_eq_zero.mp hzero

private lemma ringInverse_gFrameCLM_of_isTightGFrameWithBound {Γ : ∀ i : ι, H →L[𝕜] K i} {A : ℝ}
    (hΓ : IsTightGFrameWithBound Γ A) :
    Ring.inverse (gFrameCLM Γ) = (A⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  have hA_pos : 0 < A := (isTightGFrameWithBound_iff.mp hΓ).lower_pos
  have hA_ne : (A : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hA_pos.ne'
  let u : (H →L[𝕜] H)ˣ :=
    { val := (A : 𝕜) • ContinuousLinearMap.id 𝕜 H
      inv := (A⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 H
      val_inv := by
        ext x
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, smul_smul,
          mul_inv_cancel₀ hA_ne, one_smul, one_apply_eq_self]
      inv_val := by
        ext x
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, smul_smul,
          inv_mul_cancel₀ hA_ne, one_smul, one_apply_eq_self] }
  rw [gFrameCLM_eq_smul_id_of_isTightGFrameWithBound hΓ]
  exact Ring.inverse_unit u

private lemma optimalLowerGFrameBound_of_isTightGFrameWithBound [Nontrivial H]
    {Γ : ∀ i : ι, H →L[𝕜] K i} {A : ℝ} (hΓ : IsTightGFrameWithBound Γ A) :
    optimalLowerGFrameBound Γ = A := by
  have hA_pos : 0 < A := (isTightGFrameWithBound_iff.mp hΓ).lower_pos
  rw [optimalLowerGFrameBound_eq_inv_opNorm_ringInverse hΓ.isGFrame,
    ringInverse_gFrameCLM_of_isTightGFrameWithBound hΓ, norm_smul, norm_id, mul_one,
    norm_inv, RCLike.norm_ofReal, abs_of_pos hA_pos, inv_inv]

/-- When `Γ` is a tight g-frame on a nontrivial Hilbert space `H`, every dual g-frame `Γd`
parameterized by `Ψ` with `(gSynthesisCLM Γ).comp Ψ = 0` satisfies the exact norm identity
`optimalUpperGFrameBound Γd = (optimalLowerGFrameBound Γ)⁻¹ + ‖Ψ‖ ^ 2`. -/
theorem optimalUpperGFrameBound_dual_eq_add_of_isTightGFrame [Nontrivial H]
    {Γ Γd : ∀ i : ι, H →L[𝕜] K i} (hΓ : IsTightGFrame Γ)
    {Ψ : H →L[𝕜] lp K 2} (hker : (gSynthesisCLM Γ).comp Ψ = 0)
    (hΓd : ∀ i : ι, Γd i = canonicalDualGFrame Γ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ) :
    optimalUpperGFrameBound Γd = (optimalLowerGFrameBound Γ)⁻¹ + ‖Ψ‖ ^ 2 := by
  obtain ⟨A, hA⟩ := isTightGFrame_iff.mp hΓ
  have hA_pos : 0 < A := (isTightGFrameWithBound_iff.mp hA).lower_pos
  have hpair : IsDualGFramePair Γ Γd :=
    (isDualGFramePair_iff_exists_ker_gSynthesisCLM hA.isGFrame Γd).mpr ⟨Ψ, hker, hΓd⟩
  rw [optimalUpperGFrameBound_eq_opNorm_gAnalysisCLM_sq hpair.isGFrame_right.isGBessel,
    optimalLowerGFrameBound_of_isTightGFrameWithBound hA]
  have hcan_sq : ∀ x : H, ‖gAnalysisCLM (canonicalDualGFrame Γ) x‖ ^ 2 = A⁻¹ * ‖x‖ ^ 2 := by
    intro x
    rw [gAnalysisCLM_canonicalDualGFrame hA.isGFrame,
      ringInverse_gFrameCLM_of_isTightGFrameWithBound hA, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hA_pos, mul_pow,
      norm_gAnalysisCLM_apply_sq hA.isGFrame.isGBessel, hA.tsum_eq x]
    field_simp [hA_pos.ne']
  refine le_antisymm ?_ ?_
  · have hbound : ‖gAnalysisCLM Γd‖ ≤ Real.sqrt (A⁻¹ + ‖Ψ‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hpyth := norm_gAnalysisCLM_dual_sq_eq_add hA.isGFrame hker hΓd x
      rw [hcan_sq x] at hpyth
      have hΨx : ‖Ψ x‖ ^ 2 ≤ ‖Ψ‖ ^ 2 * ‖x‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (Ψ.le_opNorm x) 2).trans_eq (mul_pow _ _ 2)
      have hsq : ‖gAnalysisCLM Γd x‖ ^ 2 ≤ (A⁻¹ + ‖Ψ‖ ^ 2) * ‖x‖ ^ 2 := by linarith
      rw [← Real.sqrt_sq (norm_nonneg (gAnalysisCLM Γd x)),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))]
      refine Real.sqrt_le_sqrt ?_
      rwa [mul_pow, Real.sq_sqrt (add_nonneg (inv_nonneg.mpr hA_pos.le) (sq_nonneg _))]
    calc ‖gAnalysisCLM Γd‖ ^ 2 ≤ (Real.sqrt (A⁻¹ + ‖Ψ‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = A⁻¹ + ‖Ψ‖ ^ 2 :=
          Real.sq_sqrt (add_nonneg (inv_nonneg.mpr hA_pos.le) (sq_nonneg _))
  · by_cases hsub : ‖gAnalysisCLM Γd‖ ^ 2 ≤ A⁻¹
    · have hge := inv_optimalLowerGFrameBound_le_optimalUpperGFrameBound_dual hpair
      rw [optimalUpperGFrameBound_eq_opNorm_gAnalysisCLM_sq hpair.isGFrame_right.isGBessel,
        optimalLowerGFrameBound_of_isTightGFrameWithBound hA] at hge
      have hTd_eq : ‖gAnalysisCLM Γd‖ ^ 2 = A⁻¹ := le_antisymm hsub hge
      have hΨ0 : Ψ = 0 := by
        ext x i
        have hpyth := norm_gAnalysisCLM_dual_sq_eq_add hA.isGFrame hker hΓd x
        have hle_Td : ‖gAnalysisCLM Γd x‖ ^ 2 ≤ ‖gAnalysisCLM Γd‖ ^ 2 * ‖x‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) ((gAnalysisCLM Γd).le_opNorm x) 2).trans_eq
            (mul_pow _ _ 2)
        rw [hTd_eq] at hle_Td
        rw [hcan_sq x] at hpyth
        have hΨx0 : ‖Ψ x‖ ^ 2 ≤ 0 := by linarith
        have hnx0 : ‖Ψ x‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hΨx0 (sq_nonneg _))
        rw [norm_eq_zero.mp hnx0]; rfl
      rw [hTd_eq, hΨ0, norm_zero]; linarith
    · push Not at hsub
      have hdiff_nonneg : 0 ≤ ‖gAnalysisCLM Γd‖ ^ 2 - A⁻¹ := sub_nonneg.mpr hsub.le
      have hΨ_le : ‖Ψ‖ ≤ Real.sqrt (‖gAnalysisCLM Γd‖ ^ 2 - A⁻¹) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
        have hpyth := norm_gAnalysisCLM_dual_sq_eq_add hA.isGFrame hker hΓd x
        have hle_Td : ‖gAnalysisCLM Γd x‖ ^ 2 ≤ ‖gAnalysisCLM Γd‖ ^ 2 * ‖x‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) ((gAnalysisCLM Γd).le_opNorm x) 2).trans_eq
            (mul_pow _ _ 2)
        rw [hcan_sq x] at hpyth
        have hsq : ‖Ψ x‖ ^ 2 ≤ (‖gAnalysisCLM Γd‖ ^ 2 - A⁻¹) * ‖x‖ ^ 2 := by linarith
        rw [← Real.sqrt_sq (norm_nonneg (Ψ x)),
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))]
        refine Real.sqrt_le_sqrt ?_
        rwa [mul_pow, Real.sq_sqrt hdiff_nonneg]
      have hΨ_sq := (pow_le_pow_left₀ (norm_nonneg _) hΨ_le 2).trans_eq (Real.sq_sqrt hdiff_nonneg)
      linarith

end AlternateDualParameterization

/-! ### 2. Multiplier Inverse Representation and Unique Dual g-Frame (Theorem 2.5) -/

section MultiplierInverseRepresentation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

private noncomputable def clmAdjointUnits {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (w : (E →L[𝕜] E)ˣ) : (E →L[𝕜] E)ˣ where
  val := (w : E →L[𝕜] E).adjoint
  inv := ((w⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).adjoint
  val_inv := by
    rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, w.inv_mul, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id]
  inv_val := by
    rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, w.mul_inv, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id]

private lemma isUnit_adjoint_of_isUnit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E} (hT : IsUnit T) :
    IsUnit T.adjoint := by
  obtain ⟨w, rfl⟩ := hT
  exact ⟨clmAdjointUnits w, rfl⟩

private lemma adjoint_ringInverse {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (T : E →L[𝕜] E) :
    (Ring.inverse T).adjoint = Ring.inverse T.adjoint := by
  by_cases hT : IsUnit T
  · obtain ⟨w, rfl⟩ := hT
    have hw : (w : E →L[𝕜] E).adjoint = (clmAdjointUnits w : E →L[𝕜] E) := rfl
    rw [Ring.inverse_unit w, hw, Ring.inverse_unit (clmAdjointUnits w)]; rfl
  · have hT' : ¬ IsUnit T.adjoint := fun h ↦ hT (by simpa using isUnit_adjoint_of_isUnit h)
    rw [Ring.inverse_non_unit _ hT, Ring.inverse_non_unit _ hT', map_zero]

/-- The explicit dual g-frame $\Gamma^\dagger_i = u_i^* \Lambda_i (M_{U, \Lambda, \Gamma}^*)^{-1}$
associated with an invertible generalized g-frame multiplier $M_{U, \Lambda, \Gamma}$. -/
noncomputable def multiplierDualGFrame (u : ∀ i : ι, K i →L[𝕜] K i)
    (Λ Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) : H →L[𝕜] K i :=
  (u i).adjoint.comp ((Λ i).comp (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint)

/-- Definitional equation for `multiplierDualGFrame`. -/
theorem multiplierDualGFrame_def (u : ∀ i : ι, K i →L[𝕜] K i)
    (Λ Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) :
    multiplierDualGFrame u Λ Γ i =
      (u i).adjoint.comp
        ((Λ i).comp (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint) := by rfl

/-- Pointwise evaluation of `multiplierDualGFrame`. -/
@[simp, grind =] theorem multiplierDualGFrame_apply (u : ∀ i : ι, K i →L[𝕜] K i)
    (Λ Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) (x : H) :
    multiplierDualGFrame u Λ Γ i x =
      (u i).adjoint (Λ i ((Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint x)) := by
  rfl

private lemma multiplierDualGFrame_eq_symbolComp_comp (u : ∀ i : ι, K i →L[𝕜] K i)
    (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    multiplierDualGFrame u Λ Γ = fun i ↦
      (symbolComp (fun j ↦ (u j).adjoint) Λ i).comp
        (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint := by
  funext i
  rw [multiplierDualGFrame_def, symbolComp_def, ContinuousLinearMap.comp_assoc]

/-- Analysis operator factorization of `multiplierDualGFrame u Λ Γ` as
`(diagSymbolCLM u).adjoint.comp ((gAnalysisCLM Λ).comp (Ring.inverse M).adjoint)` for a
semi-normalized symbol `u` and g-frame `Λ` with invertible multiplier. -/
theorem gAnalysisCLM_multiplierDualGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ)
    (hu : IsSemiNormalizedSymbol u) (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    gAnalysisCLM (multiplierDualGFrame u Λ Γ) =
      (diagSymbolCLM u).adjoint.comp
        ((gAnalysisCLM Λ).comp
          (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint) := by
  have hQ : IsUnit (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint := by
    rw [adjoint_ringInverse]
    obtain ⟨w, hw⟩ := isUnit_adjoint_of_isUnit hM
    rw [← hw, Ring.inverse_unit w]
    exact Units.isUnit w⁻¹
  have hUΛ : IsGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ) :=
    (hu.adjoint.isGFrame_symbolComp_iff).mpr hΛ
  have hΓdag : IsGFrame (multiplierDualGFrame u Λ Γ) := by
    rw [multiplierDualGFrame_eq_symbolComp_comp]
    exact (isGFrame_comp_isUnit_iff hQ).mpr hUΛ
  ext x i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    gAnalysisCLM_apply hΓdag.isGBessel, adjoint_diagSymbolCLM,
    diagSymbolCLM_apply hu.isUniformlyBoundedFamily.adjoint, gAnalysisCLM_apply hΛ.isGBessel,
    multiplierDualGFrame_apply]

/-- For g-frames `Λ`, `Γ`, a semi-normalized symbol `u`, and invertible
`gMultiplierCLM (diagSymbolCLM u) Λ Γ`, `multiplierDualGFrame u Λ Γ` forms a dual g-frame pair
with `Γ`. -/
theorem isDualGFramePair_multiplierDualGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) (hΓ : IsGFrame Γ)
    (hu : IsSemiNormalizedSymbol u) (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    IsDualGFramePair Γ (multiplierDualGFrame u Λ Γ) := by
  have hQ : IsUnit (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint := by
    rw [adjoint_ringInverse]
    obtain ⟨w, hw⟩ := isUnit_adjoint_of_isUnit hM
    rw [← hw, Ring.inverse_unit w]
    exact Units.isUnit w⁻¹
  have hUΛ : IsGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ) :=
    (hu.adjoint.isGFrame_symbolComp_iff).mpr hΛ
  have hΓdag : IsGFrame (multiplierDualGFrame u Λ Γ) := by
    rw [multiplierDualGFrame_eq_symbolComp_comp]
    exact (isGFrame_comp_isUnit_iff hQ).mpr hUΛ
  have hmix : gMixedFrameCLM Γ (multiplierDualGFrame u Λ Γ) = 1 := by
    have hfac : gMixedFrameCLM Γ (multiplierDualGFrame u Λ Γ) =
        (gMultiplierCLM (diagSymbolCLM u) Λ Γ).adjoint.comp
          (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint := by
      ext x
      simp only [gMixedFrameCLM_apply, gAnalysisCLM_multiplierDualGFrame hΛ hu hM,
        adjoint_gMultiplierCLM, gMultiplierCLM_apply, ContinuousLinearMap.comp_apply]
    rw [hfac, adjoint_ringInverse, ← ContinuousLinearMap.mul_def]
    exact Ring.mul_inverse_cancel _ (isUnit_adjoint_of_isUnit hM)
  have hmix_symm : gMixedFrameCLM (multiplierDualGFrame u Λ Γ) Γ = 1 := by
    simpa only [adjoint_gMixedFrameCLM, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id] using congr_arg ContinuousLinearMap.adjoint hmix
  exact isDualGFramePair_iff.mpr ⟨hΓ, hΓdag, hmix_symm⟩

/-- Synthesis operator identity relating
`(gSynthesisCLM (multiplierDualGFrame u Λ Γ)).comp (diagSymbolCLM (invSymbolFamily u))` to
`(Ring.inverse M).comp (gSynthesisCLM Λ)` for an invertible multiplier with semi-normalized
symbol `u`. -/
theorem gSynthesisCLM_multiplierDualGFrame_comp_inv {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ)
    (hu : IsSemiNormalizedSymbol u) (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    (gSynthesisCLM (multiplierDualGFrame u Λ Γ)).comp (diagSymbolCLM (invSymbolFamily u)) =
      (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).comp (gSynthesisCLM Λ) := by
  rw [gSynthesisCLM_def, gAnalysisCLM_multiplierDualGFrame hΛ hu hM,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint,
    ← gSynthesisCLM_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    diagSymbolCLM_comp_invSymbolFamily hu, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id]

/-- For every dual g-frame `Λd` of `Λ`, the inverse of `gMultiplierCLM (diagSymbolCLM u) Λ Γ`
equals `gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) (multiplierDualGFrame u Λ Γ) Λd`. -/
theorem ringInverse_gMultiplierCLM_eq_multiplierDualGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ)
    (hu : IsSemiNormalizedSymbol u) (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    ∀ Λd : ∀ i : ι, H →L[𝕜] K i, IsDualGFramePair Λ Λd →
      Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ) =
        gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) (multiplierDualGFrame u Λ Γ) Λd := by
  intro Λd hpair
  symm
  rw [gMultiplierCLM_def, ← ContinuousLinearMap.comp_assoc,
    gSynthesisCLM_multiplierDualGFrame_comp_inv hΛ hu hM, ContinuousLinearMap.comp_assoc,
    ← gMixedFrameCLM_def, hpair.symm.gMixedFrameCLM_eq_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id]

private lemma completeSpace_ker_gSynthesis (Λ : ∀ i : ι, H →L[𝕜] K i) :
    CompleteSpace (LinearMap.ker (gSynthesisCLM Λ).toLinearMap) :=
  (gSynthesisCLM Λ).isClosed_ker.completeSpace_coe

private instance hasOrthogonalProjection_ker_gSynthesis (Λ : ∀ i : ι, H →L[𝕜] K i) :
    (LinearMap.ker (gSynthesisCLM Λ).toLinearMap).HasOrthogonalProjection :=
  have := completeSpace_ker_gSynthesis Λ
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Uniqueness of the multiplier-inverse dual g-frame: any dual g-frame `Γdag` of `Γ` representing
`Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)` across all dual g-frames `Λd` of `Λ` equals
`multiplierDualGFrame u Λ Γ`. -/
theorem eq_multiplierDualGFrame_of_forall_dualGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ Γdag : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) (hΓ : IsGFrame Γ)
    (hu : IsSemiNormalizedSymbol u) (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ))
    (hΓdag : IsDualGFramePair Γ Γdag)
    (hrep : ∀ Λd : ∀ i : ι, H →L[𝕜] K i, IsDualGFramePair Λ Λd →
      Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ) =
        gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) Γdag Λd) :
    Γdag = multiplierDualGFrame u Λ Γ := by
  by_cases hH : Nontrivial H
  · obtain ⟨e, he_ne⟩ := exists_ne (0 : H)
    have he_inner : ⟪e, e⟫_𝕜 ≠ 0 := inner_self_ne_zero.mpr he_ne
    let UinvAdj : lp K 2 →L[𝕜] lp K 2 := (diagSymbolCLM (invSymbolFamily u)).adjoint
    have hΓ₀ := isDualGFramePair_multiplierDualGFrame hΛ hΓ hu hM
    have hadj_eq : ∀ Λd : ∀ i : ι, H →L[𝕜] K i, IsDualGFramePair Λ Λd →
        (gSynthesisCLM Λd).comp (UinvAdj.comp (gAnalysisCLM Γdag)) =
          (gSynthesisCLM Λd).comp (UinvAdj.comp (gAnalysisCLM (multiplierDualGFrame u Λ Γ))) := by
      intro Λd hΛd
      have heq : gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) Γdag Λd =
          gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) (multiplierDualGFrame u Λ Γ) Λd := by
        rw [← hrep Λd hΛd, ← ringInverse_gMultiplierCLM_eq_multiplierDualGFrame hΛ hu hM Λd hΛd]
      have hadj := congr_arg ContinuousLinearMap.adjoint heq
      rw [adjoint_gMultiplierCLM, adjoint_gMultiplierCLM, gMultiplierCLM_def,
        gMultiplierCLM_def] at hadj
      exact hadj
    have hvec_eq : UinvAdj.comp (gAnalysisCLM Γdag) =
        UinvAdj.comp (gAnalysisCLM (multiplierDualGFrame u Λ Γ)) := by
      ext1 x
      let w : lp K 2 := UinvAdj (gAnalysisCLM Γdag x) -
        UinvAdj (gAnalysisCLM (multiplierDualGFrame u Λ Γ) x)
      have hw_syn : ∀ Λd : ∀ i : ι, H →L[𝕜] K i, IsDualGFramePair Λ Λd →
          gSynthesisCLM Λd w = 0 := fun Λd hΛd ↦ by
        simp only [w, map_sub]
        exact sub_eq_zero.mpr (DFunLike.congr_fun (hadj_eq Λd hΛd) x)
      have hw_can : gSynthesisCLM (canonicalDualGFrame Λ) w = 0 :=
        hw_syn (canonicalDualGFrame Λ) hΛ.isDualGFramePair_canonicalDualGFrame
      have hw_ker : w ∈ LinearMap.ker (gSynthesisCLM Λ).toLinearMap := by
        rw [LinearMap.mem_ker]
        have h1 : Ring.inverse (gFrameCLM Λ) (gSynthesisCLM Λ w) = 0 := by
          rw [← ContinuousLinearMap.comp_apply, ← gSynthesisCLM_canonicalDualGFrame_eq hΛ]
          exact hw_can
        have h2 : gFrameCLM Λ (Ring.inverse (gFrameCLM Λ) (gSynthesisCLM Λ w)) =
            gSynthesisCLM Λ w :=
          DFunLike.congr_fun (gFrameCLM_comp_ringInverse hΛ) (gSynthesisCLM Λ w)
        rw [h1, map_zero] at h2
        exact h2.symm
      have hw_zero : w = 0 := by
        refine ext_inner_right 𝕜 fun z ↦ ?_
        let P : lp K 2 →L[𝕜] lp K 2 := (LinearMap.ker (gSynthesisCLM Λ).toLinearMap).starProjection
        let Ψ : H →L[𝕜] lp K 2 :=
          P.comp ((ContinuousLinearMap.toSpanSingleton 𝕜 z).comp (innerSL 𝕜 e))
        have hkerΨ : (gSynthesisCLM Λ).comp Ψ = 0 := by
          ext y
          simp only [Ψ, P, ContinuousLinearMap.comp_apply, zero_apply]
          exact Submodule.starProjection_apply_mem
            (LinearMap.ker (gSynthesisCLM Λ).toLinearMap) _
        let Λed : ∀ i : ι, H →L[𝕜] K i :=
          fun i ↦ canonicalDualGFrame Λ i + (lp.evalCLM 𝕜 K 2 i).comp Ψ
        have hΛed_pair : IsDualGFramePair Λ Λed :=
          (isDualGFramePair_iff_exists_ker_gSynthesisCLM hΛ Λed).mpr ⟨Ψ, hkerΨ, fun _ ↦ rfl⟩
        have hsyn_ed : gSynthesisCLM Λed w = 0 := hw_syn Λed hΛed_pair
        rw [gSynthesisCLM_eq_canonicalDualGFrame_add_adjoint hΛ Ψ (fun _ ↦ rfl),
          add_apply, hw_can, zero_add] at hsyn_ed
        have hinner0 : ⟪Ψ.adjoint w, e⟫_𝕜 = 0 := by rw [hsyn_ed, inner_zero_left]
        rw [ContinuousLinearMap.adjoint_inner_left] at hinner0
        have hΨe : Ψ e = ⟪e, e⟫_𝕜 • P z := by
          simp [Ψ, ContinuousLinearMap.toSpanSingleton_apply]
        rw [hΨe, inner_smul_right] at hinner0
        have hPwz : ⟪w, P z⟫_𝕜 = 0 := mul_eq_zero.mp hinner0 |>.resolve_left he_inner
        have horth_z : ⟪w, z - P z⟫_𝕜 = 0 := inner_eq_zero_symm.mp
          (Submodule.starProjection_inner_eq_zero z w hw_ker)
        have hsub0 : ⟪w, z⟫_𝕜 - ⟪w, P z⟫_𝕜 = 0 := by rwa [← inner_sub_right]
        rw [sub_eq_zero.mp hsub0, hPwz, inner_zero_left]
      exact sub_eq_zero.mp hw_zero
    have hT_eq : gAnalysisCLM Γdag = gAnalysisCLM (multiplierDualGFrame u Λ Γ) := by
      have hU_left : (diagSymbolCLM u).adjoint.comp UinvAdj = 1 := by
        dsimp only [UinvAdj]
        rw [← ContinuousLinearMap.adjoint_comp, diagSymbolCLM_invSymbolFamily_comp hu,
          ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
      calc gAnalysisCLM Γdag
          = ((diagSymbolCLM u).adjoint.comp UinvAdj).comp (gAnalysisCLM Γdag) := by
              rw [hU_left, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
        _ = (diagSymbolCLM u).adjoint.comp (UinvAdj.comp (gAnalysisCLM Γdag)) :=
              ContinuousLinearMap.comp_assoc _ _ _
        _ = (diagSymbolCLM u).adjoint.comp
              (UinvAdj.comp (gAnalysisCLM (multiplierDualGFrame u Λ Γ))) := by rw [hvec_eq]
        _ = ((diagSymbolCLM u).adjoint.comp UinvAdj).comp
              (gAnalysisCLM (multiplierDualGFrame u Λ Γ)) :=
              (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = gAnalysisCLM (multiplierDualGFrame u Λ Γ) := by
              rw [hU_left, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    funext i
    ext x
    rw [← gAnalysisCLM_apply hΓdag.isGFrame_right.isGBessel,
      ← gAnalysisCLM_apply hΓ₀.isGFrame_right.isGBessel, hT_eq]
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    funext i; ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- For g-frames `Λ` and `Γ`, a semi-normalized symbol `u`, and an invertible block-diagonal
multiplier `gMultiplierCLM (diagSymbolCLM u) Λ Γ`, there exists a unique dual g-frame `Γdag` of `Γ`
representing `Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)` via
`gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) Γdag Λd` for every dual g-frame `Λd` of `Λ`. -/
theorem existsUnique_dualGFrame_ringInverse_gMultiplierCLM {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) (hΓ : IsGFrame Γ)
    (hu : IsSemiNormalizedSymbol u) (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    ∃! Γdag : ∀ i : ι, H →L[𝕜] K i, IsDualGFramePair Γ Γdag ∧
      ∀ Λd : ∀ i : ι, H →L[𝕜] K i, IsDualGFramePair Λ Λd →
        Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ) =
          gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) Γdag Λd :=
  ⟨multiplierDualGFrame u Λ Γ,
    ⟨isDualGFramePair_multiplierDualGFrame hΛ hΓ hu hM,
      ringInverse_gMultiplierCLM_eq_multiplierDualGFrame hΛ hu hM⟩,
    fun _ ⟨hpair, hrep⟩ ↦ eq_multiplierDualGFrame_of_forall_dualGFrame hΛ hΓ hu hM hpair hrep⟩

end MultiplierInverseRepresentation

/-! ### 3. Canonical-Dual Characterizations and Counterexamples (Theorem 2.6) -/

section CanonicalDualCharacterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- On a nontrivial Hilbert space `H`, if `multiplierDualGFrame u Λ Γ = canonicalDualGFrame Γ`
for a g-frame `Γ`, then the optimal upper g-frame bound of `multiplierDualGFrame u Λ Γ` equals
`(optimalLowerGFrameBound Γ)⁻¹`. -/
theorem optimalUpperGFrameBound_multiplierDualGFrame_eq_of_eq_canonicalDual [Nontrivial H]
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΓ : IsGFrame Γ)
    (heq : multiplierDualGFrame u Λ Γ = canonicalDualGFrame Γ) :
    optimalUpperGFrameBound (multiplierDualGFrame u Λ Γ) = (optimalLowerGFrameBound Γ)⁻¹ := by
  rw [heq, optimalUpperGFrameBound_eq_opNorm_gFrameCLM hΓ.canonicalDualGFrame.isGBessel,
    gFrameCLM_canonicalDualGFrame hΓ, inv_optimalLowerGFrameBound_eq_opNorm_ringInverse hΓ]

/-- Four-way equivalence characterizing canonical-dual inverse representation: for g-frames `Λ`
and `Γ` and a semi-normalized symbol `u`, the following are equivalent:
1. `gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible and
   `multiplierDualGFrame u Λ Γ = canonicalDualGFrame Γ`;
2. `gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible and its inverse equals
   `gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) (canonicalDualGFrame Γ) Λd` for every dual
   g-frame `Λd` of `Λ`;
3. `symbolComp (fun i ↦ (u i).adjoint) Λ` and `Γ` are equivalent g-frames;
4. `gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible and `multiplierDualGFrame u Λ Γ` minimizes
   `‖gAnalysisCLM Γd x‖` pointwise over all dual g-frames `Γd` of `Γ`. -/
theorem canonicalDual_inverse_tfae {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Γ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGFrame Λ) (hΓ : IsGFrame Γ)
    (hu : IsSemiNormalizedSymbol u) :
    [IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
        multiplierDualGFrame u Λ Γ = canonicalDualGFrame Γ,
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
        ∀ Λd : ∀ i : ι, H →L[𝕜] K i, IsDualGFramePair Λ Λd →
          Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ) =
            gMultiplierCLM (diagSymbolCLM (invSymbolFamily u)) (canonicalDualGFrame Γ) Λd,
      AreEquivalentGFrames (symbolComp (fun i ↦ (u i).adjoint) Λ) Γ,
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
        ∀ Γd : ∀ i : ι, H →L[𝕜] K i, IsDualGFramePair Γ Γd →
          ∀ x : H, ‖gAnalysisCLM (multiplierDualGFrame u Λ Γ) x‖ ≤ ‖gAnalysisCLM Γd x‖].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨hM, heq⟩
    refine ⟨hM, fun Λd hΛd ↦ ?_⟩
    rw [← heq]
    exact ringInverse_gMultiplierCLM_eq_multiplierDualGFrame hΛ hu hM Λd hΛd
  tfae_have 2 → 1 := by
    rintro ⟨hM, hrep⟩
    refine ⟨hM, (eq_multiplierDualGFrame_of_forall_dualGFrame hΛ hΓ hu hM
      hΓ.isDualGFramePair_canonicalDualGFrame hrep).symm⟩
  tfae_have 1 → 3 := by
    rintro ⟨hM, heq⟩
    have hUΛ : IsGFrame (symbolComp (fun i ↦ (u i).adjoint) Λ) :=
      (hu.adjoint.isGFrame_symbolComp_iff).mpr hΛ
    let M : H →L[𝕜] H := gMultiplierCLM (diagSymbolCLM u) Λ Γ
    let Q : H →L[𝕜] H := (Ring.inverse (gFrameCLM Γ)).comp M.adjoint
    have hM_adj : IsUnit M.adjoint := isUnit_adjoint_of_isUnit hM
    have hSinv_unit : IsUnit (Ring.inverse (gFrameCLM Γ)) := by
      obtain ⟨w, hw⟩ := isGFrame_iff_isUnit_gFrameCLM.mp hΓ
      rw [← hw, Ring.inverse_unit w]
      exact Units.isUnit w⁻¹
    refine areEquivalentGFrames_iff.mpr
      ⟨Q, areQEquivalentGFrames_iff.mpr ⟨hUΛ, hΓ, hSinv_unit.mul hM_adj, fun i ↦ ?_⟩⟩
    have hi := congr_fun heq i
    have hcomp := congr_arg (fun T : H →L[𝕜] K i ↦ T.comp M.adjoint) hi
    rw [multiplierDualGFrame_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      adjoint_ringInverse M, ← ContinuousLinearMap.mul_def (Ring.inverse M.adjoint),
      Ring.inverse_mul_cancel M.adjoint hM_adj, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id, canonicalDualGFrame_def, ContinuousLinearMap.comp_assoc] at hcomp
    rwa [symbolComp_def]
  tfae_have 3 → 1 := by
    intro h3
    obtain ⟨Q, hQequiv⟩ := areEquivalentGFrames_iff.mp h3
    obtain ⟨_, _, hQ, hcomp⟩ := areQEquivalentGFrames_iff.mp hQequiv
    have hsyn_Q : gSynthesisCLM (symbolComp (fun i ↦ (u i).adjoint) Λ) =
        Q.adjoint.comp (gSynthesisCLM Γ) := by
      have hana : gAnalysisCLM (symbolComp (fun i ↦ (u i).adjoint) Λ) =
          (gAnalysisCLM Γ).comp Q := by
        have hUΛ : IsGFrame (symbolComp (fun i ↦ (u i).adjoint) Λ) :=
          (hu.adjoint.isGFrame_symbolComp_iff).mpr hΛ
        ext x i
        rw [ContinuousLinearMap.comp_apply, gAnalysisCLM_apply hUΛ.isGBessel,
          gAnalysisCLM_apply hΓ.isGBessel, hcomp i, ContinuousLinearMap.comp_apply]
      rw [gSynthesisCLM_def, hana, ContinuousLinearMap.adjoint_comp, ← gSynthesisCLM_def]
    have hM_eq : gMultiplierCLM (diagSymbolCLM u) Λ Γ = Q.adjoint.comp (gFrameCLM Γ) := by
      rw [gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_left hu.isUniformlyBoundedFamily
        hΛ.isGBessel Γ, gMixedFrameCLM_def, hsyn_Q, ContinuousLinearMap.comp_assoc, ← gFrameCLM_def]
    have hQ_adj : IsUnit Q.adjoint := isUnit_adjoint_of_isUnit hQ
    have hS_unit : IsUnit (gFrameCLM Γ) := isGFrame_iff_isUnit_gFrameCLM.mp hΓ
    have hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) := by
      rw [hM_eq]; exact hQ_adj.mul hS_unit
    refine ⟨hM, ?_⟩
    obtain ⟨wQ, hwQ⟩ := hQ
    obtain ⟨wS, hwS⟩ := hS_unit
    have hMinv_adj : (Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Λ Γ)).adjoint =
        ((wQ⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H).comp (Ring.inverse (gFrameCLM Γ)) := by
      have hMadj_eq : (gMultiplierCLM (diagSymbolCLM u) Λ Γ).adjoint =
          (gFrameCLM Γ).comp Q := by
        rw [hM_eq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_gFrameCLM Γ).star_eq]
      rw [adjoint_ringInverse, hMadj_eq, ← hwS, ← hwQ, ← ContinuousLinearMap.mul_def]
      have hmul_unit : Ring.inverse ((wS * wQ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) =
          ((((wS * wQ)⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)) := Ring.inverse_unit (wS * wQ)
      rw [Units.val_mul] at hmul_unit
      rw [hmul_unit, mul_inv_rev, Units.val_mul, ContinuousLinearMap.mul_def, Ring.inverse_unit wS]
    rw [multiplierDualGFrame_eq_symbolComp_comp]
    funext i
    rw [hcomp i, ContinuousLinearMap.comp_assoc, hMinv_adj,
      ← ContinuousLinearMap.comp_assoc (Q : H →L[𝕜] H), ← hwQ,
      ← ContinuousLinearMap.mul_def (wQ : H →L[𝕜] H), wQ.mul_inv, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp, canonicalDualGFrame_def]
  tfae_have 1 → 4 := by
    rintro ⟨hM, heq⟩
    refine ⟨hM, fun Γd hpair x ↦ ?_⟩
    rw [heq]
    obtain ⟨Ψ, hker, hΓd⟩ := (isDualGFramePair_iff_exists_ker_gSynthesisCLM hΓ Γd).mp hpair
    have hpyth := norm_gAnalysisCLM_dual_sq_eq_add hΓ hker hΓd x
    have hsq : ‖gAnalysisCLM (canonicalDualGFrame Γ) x‖ ^ 2 ≤ ‖gAnalysisCLM Γd x‖ ^ 2 := by
      linarith [sq_nonneg ‖Ψ x‖]
    have hroot := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot
  tfae_have 4 → 1 := by
    rintro ⟨hM, hmin⟩
    refine ⟨hM, ?_⟩
    have hpair := isDualGFramePair_multiplierDualGFrame hΛ hΓ hu hM
    obtain ⟨Ψ, hker, hΓdag⟩ :=
      (isDualGFramePair_iff_exists_ker_gSynthesisCLM hΓ (multiplierDualGFrame u Λ Γ)).mp hpair
    have hle_can := hmin (canonicalDualGFrame Γ) hΓ.isDualGFramePair_canonicalDualGFrame
    have hΨ0 : ∀ x : H, Ψ x = 0 := fun x ↦ by
      have hpyth := norm_gAnalysisCLM_dual_sq_eq_add hΓ hker hΓdag x
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hle_can x) 2
      have hΨ_sq : ‖Ψ x‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hΨ_sq (sq_nonneg _)))
    funext i; ext x
    rw [hΓdag i, add_apply, ContinuousLinearMap.comp_apply, hΨ0 x, map_zero, add_zero]
  tfae_finish

/-- When `Γ` is a tight g-frame on a nontrivial Hilbert space `H`, equality
`multiplierDualGFrame u Λ Γ = canonicalDualGFrame Γ` holds if and only if
`optimalUpperGFrameBound (multiplierDualGFrame u Λ Γ) = (optimalLowerGFrameBound Γ)⁻¹`. -/
theorem multiplierDualGFrame_eq_canonicalDual_iff_optimalUpper_of_isTight [Nontrivial H]
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) (hΓ : IsTightGFrame Γ) (hu : IsSemiNormalizedSymbol u)
    (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ)) :
    multiplierDualGFrame u Λ Γ = canonicalDualGFrame Γ ↔
      optimalUpperGFrameBound (multiplierDualGFrame u Λ Γ) = (optimalLowerGFrameBound Γ)⁻¹ := by
  refine ⟨optimalUpperGFrameBound_multiplierDualGFrame_eq_of_eq_canonicalDual hΓ.isGFrame,
    fun hopt ↦ ?_⟩
  have hpair := isDualGFramePair_multiplierDualGFrame hΛ hΓ.isGFrame hu hM
  obtain ⟨Ψ, hker, hΓdag⟩ :=
    (isDualGFramePair_iff_exists_ker_gSynthesisCLM hΓ.isGFrame (multiplierDualGFrame u Λ Γ)).mp
      hpair
  have hadd := optimalUpperGFrameBound_dual_eq_add_of_isTightGFrame hΓ hker hΓdag
  rw [hopt] at hadd
  have hΨ_norm : ‖Ψ‖ ^ 2 = 0 := by linarith
  have hΨ0 : Ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hΨ_norm)
  funext i; ext x
  rw [hΓdag i, hΨ0, ContinuousLinearMap.comp_zero, add_zero]

end CanonicalDualCharacterization

/-! ### 4. Counterexamples to Non-Tight Optimal-Bound and Swapped-Symbol Equivalences -/

section Counterexamples

private abbrev IdxThree : Type := {z : ℤ // z ∈ ({0, 1, 2} : Finset ℤ)}
private abbrev IdxTwo : Type := {z : ℤ // z ∈ ({0, 1} : Finset ℤ)}

private def idxThree0 : IdxThree := ⟨0, by decide⟩
private def idxThree1 : IdxThree := ⟨1, by decide⟩
private def idxThree2 : IdxThree := ⟨2, by decide⟩

private def idxTwo0 : IdxTwo := ⟨0, by decide⟩
private def idxTwo1 : IdxTwo := ⟨1, by decide⟩

private lemma sum_idxThree {M : Type*} [AddCommMonoid M] (f : IdxThree → M) :
    (∑ i : IdxThree, f i) = f idxThree0 + f idxThree1 + f idxThree2 := by
  have huniv : (Finset.univ : Finset IdxThree) = {idxThree0, idxThree1, idxThree2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma sum_idxTwo {M : Type*} [AddCommMonoid M] (f : IdxTwo → M) :
    (∑ i : IdxTwo, f i) = f idxTwo0 + f idxTwo1 := by
  have huniv : (Finset.univ : Finset IdxTwo) = {idxTwo0, idxTwo1} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]

private noncomputable def ceVec0 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def ceVec1 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private noncomputable def ceΓThree : IdxThree → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
  scalarGFamily ℂ fun i ↦
    if i.1 = 0 then ceVec0 else if i.1 = 1 then (2 : ℂ) • ceVec1 else 0

private noncomputable def ceΛThree : IdxThree → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
  scalarGFamily ℂ fun i ↦
    if i.1 = 0 then ceVec0 else if i.1 = 1 then (2 : ℂ) • ceVec1 else ceVec1

private lemma ceVec0_apply_zero : ceVec0 0 = 1 := rfl
private lemma ceVec0_apply_one : ceVec0 1 = 0 := rfl
private lemma ceVec1_apply_zero : ceVec1 0 = 0 := rfl
private lemma ceVec1_apply_one : ceVec1 1 = 1 := rfl

private lemma inner_ceVec0 (x : EuclideanSpace ℂ (Fin 2)) : ⟪ceVec0, x⟫_ℂ = x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [ceVec0]

private lemma inner_ceVec1 (x : EuclideanSpace ℂ (Fin 2)) : ⟪ceVec1, x⟫_ℂ = x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [ceVec1]

private lemma isGFrameWithBounds_ceΓThree : IsGFrameWithBounds ceΓThree 1 4 := by
  rw [isGFrameWithBounds_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have htsum : (∑' i : IdxThree, ‖ceΓThree i x‖ ^ 2) = ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 := by
    rw [tsum_fintype, sum_idxThree]
    simp only [ceΓThree, scalarGFamily_apply, idxThree0, idxThree1, idxThree2]
    norm_num [inner_ceVec0, inner_ceVec1, inner_smul_left]
    ring
  have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [htsum, hx]
  exact ⟨Summable.of_finite, by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖],
    by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]⟩

private lemma isGFrameWithBounds_ceΛThree : IsGFrameWithBounds ceΛThree 1 5 := by
  rw [isGFrameWithBounds_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have htsum : (∑' i : IdxThree, ‖ceΛThree i x‖ ^ 2) = ‖x 0‖ ^ 2 + 5 * ‖x 1‖ ^ 2 := by
    rw [tsum_fintype, sum_idxThree]
    simp only [ceΛThree, scalarGFamily_apply, idxThree0, idxThree1, idxThree2]
    norm_num [inner_ceVec0, inner_ceVec1, inner_smul_left]
    ring
  have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [htsum, hx]
  exact ⟨Summable.of_finite, by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖],
    by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]⟩

private noncomputable def diagOneFour :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, (4 : ℂ) * x 1]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp; ring }

private noncomputable def diagOneQuarter :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, (4⁻¹ : ℂ) * x 1]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp; ring }

private lemma gFrameCLM_ceΓThree : gFrameCLM ceΓThree = diagOneFour := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hs := hasSum_gFrameCLM isGFrameWithBounds_ceΓThree.isGBessel x
  rw [hs.unique (hasSum_fintype _), sum_idxThree]
  ext k
  fin_cases k
  · simp [ceΓThree, idxThree0, idxThree1, idxThree2, inner_ceVec0, inner_ceVec1,
      inner_smul_left, ceVec0_apply_zero, ceVec1_apply_zero, diagOneFour]
  · simp [ceΓThree, idxThree0, idxThree1, idxThree2, inner_ceVec0, inner_ceVec1,
      inner_smul_left, map_ofNat, ceVec0_apply_one, ceVec1_apply_one, diagOneFour]; ring

private lemma ringInverse_diagOneFour : Ring.inverse diagOneFour = diagOneQuarter := by
  let w : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    { val := diagOneFour
      inv := diagOneQuarter
      val_inv := by
        ext x j; fin_cases j <;> simp [diagOneFour, diagOneQuarter]
      inv_val := by
        ext x j; fin_cases j <;> simp [diagOneFour, diagOneQuarter] }
  exact Ring.inverse_unit w

private lemma adjoint_diagOneQuarter : diagOneQuarter.adjoint = diagOneQuarter := by
  have hsa : IsSelfAdjoint diagOneQuarter := by
    rw [← ringInverse_diagOneFour, ← gFrameCLM_ceΓThree]
    exact isSelfAdjoint_ringInverse_gFrameCLM ceΓThree
  exact hsa

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` indexed by `{0, 1, 2} ⊆ ℤ` with `K _ = ℂ` and
`u = id`: there exist g-frames `Λ` and non-tight `Γ` with invertible multiplier
`gMultiplierCLM (diagSymbolCLM u) Λ Γ` such that
`optimalUpperGFrameBound (multiplierDualGFrame u Λ Γ) = (optimalLowerGFrameBound Γ)⁻¹` holds
(both equal `1`), yet `multiplierDualGFrame u Λ Γ ≠ canonicalDualGFrame Γ` and neither
`symbolComp (fun i ↦ (u i).adjoint) Λ` with `Γ` nor `symbolComp u Γ` with `Λ` are equivalent
g-frames. -/
theorem exists_counterexample_thm26_two_not_imp_one :
    let u : {z : ℤ // z ∈ ({0, 1, 2} : Finset ℤ)} → (ℂ →L[ℂ] ℂ) :=
      fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    ∃ Λ Γ : {z : ℤ // z ∈ ({0, 1, 2} : Finset ℤ)} → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
      IsGFrame Λ ∧ IsGFrame Γ ∧ IsSemiNormalizedSymbol u ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
      optimalUpperGFrameBound (multiplierDualGFrame u Λ Γ) = (optimalLowerGFrameBound Γ)⁻¹ ∧
      multiplierDualGFrame u Λ Γ ≠ canonicalDualGFrame Γ ∧
      ¬ AreEquivalentGFrames (symbolComp (fun i ↦ (u i).adjoint) Λ) Γ ∧
      ¬ AreEquivalentGFrames (symbolComp u Γ) Λ := by
  intro u
  have hu : IsSemiNormalizedSymbol u := by
    rw [isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM isUniformlyBoundedFamily_id]
    rw [diagSymbolCLM_id, ← ContinuousLinearMap.one_def]
    exact isUnit_one
  have hM_eq : gMultiplierCLM (diagSymbolCLM u) ceΛThree ceΓThree = diagOneFour := by
    rw [diagSymbolCLM_id, gMultiplierCLM_id]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hs := hasSum_gMixedFrameCLM isGFrameWithBounds_ceΛThree.isGBessel
      isGFrameWithBounds_ceΓThree.isGBessel x
    rw [hs.unique (hasSum_fintype _), sum_idxThree]
    ext k
    fin_cases k
    · simp [ceΛThree, ceΓThree, idxThree0, idxThree1, idxThree2, inner_ceVec0, inner_ceVec1,
        inner_smul_left, ceVec0_apply_zero, ceVec1_apply_zero, diagOneFour]
    · simp [ceΛThree, ceΓThree, idxThree0, idxThree1, idxThree2, inner_ceVec0, inner_ceVec1,
        inner_smul_left, map_ofNat, ceVec0_apply_one, ceVec1_apply_one, diagOneFour]; ring
  have hM_unit : IsUnit (gMultiplierCLM (diagSymbolCLM u) ceΛThree ceΓThree) := by
    rw [hM_eq, ← gFrameCLM_ceΓThree]
    exact isGFrame_iff_isUnit_gFrameCLM.mp isGFrameWithBounds_ceΓThree.isGFrame
  refine ⟨ceΛThree, ceΓThree, isGFrameWithBounds_ceΛThree.isGFrame,
    isGFrameWithBounds_ceΓThree.isGFrame, hu, hM_unit, ?_, ?_, ?_, ?_⟩
  · have hlow_Γ : optimalLowerGFrameBound ceΓThree = 1 := by
      refine le_antisymm ?_ (le_optimalLowerGFrameBound isGFrameWithBounds_ceΓThree)
      have hopt := isGFrameWithBounds_optimalBounds isGFrameWithBounds_ceΓThree.isGFrame
      have h0 := hopt.lower_le ceVec0
      have hs0 : ceΓThree idxThree0 ceVec0 = 1 := by
        rw [ceΓThree, scalarGFamily_apply]
        simp only [idxThree0, ↓reduceIte, inner_ceVec0, ceVec0_apply_zero]
      have hs1 : ceΓThree idxThree1 ceVec0 = 0 := by
        rw [ceΓThree, scalarGFamily_apply]
        simp only [idxThree1, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, inner_smul_left,
          inner_ceVec1, ceVec0_apply_one, mul_zero]
      have hs2 : ceΓThree idxThree2 ceVec0 = 0 := by
        rw [ceΓThree, scalarGFamily_apply]
        simp only [idxThree2, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
          ↓reduceIte, inner_zero_left]
      have hsum0 : (∑' i : IdxThree, ‖ceΓThree i ceVec0‖ ^ 2) = 1 := by
        rw [tsum_fintype, sum_idxThree, hs0, hs1, hs2]
        norm_num
      have hn0 : ‖ceVec0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [ceVec0]
      rw [hsum0, hn0, mul_one] at h0
      exact h0
    have hupp_dag : optimalUpperGFrameBound (multiplierDualGFrame u ceΛThree ceΓThree) = 1 := by
      have hB1 : IsGBesselWithBound (multiplierDualGFrame u ceΛThree ceΓThree) 1 := by
        rw [isGBesselWithBound_iff]
        refine ⟨zero_le_one, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
        rw [tsum_fintype, sum_idxThree]
        simp only [multiplierDualGFrame_apply, u, ContinuousLinearMap.adjoint_id,
          ContinuousLinearMap.id_apply, hM_eq, ringInverse_diagOneFour, adjoint_diagOneQuarter]
        have hd0 : (diagOneQuarter x) 0 = x 0 := rfl
        have hd1 : (diagOneQuarter x) 1 = (4⁻¹ : ℂ) * x 1 := rfl
        have ht0 : ‖ceΛThree idxThree0 (diagOneQuarter x)‖ ^ 2 = ‖x 0‖ ^ 2 := by
          simp only [ceΛThree, scalarGFamily_apply, idxThree0]
          norm_num [inner_ceVec0, hd0]
        have ht1 : ‖ceΛThree idxThree1 (diagOneQuarter x)‖ ^ 2 = (4⁻¹ : ℝ) * ‖x 1‖ ^ 2 := by
          simp only [ceΛThree, scalarGFamily_apply, idxThree1]
          norm_num [inner_ceVec1, inner_smul_left, hd1]
          ring
        have ht2 : ‖ceΛThree idxThree2 (diagOneQuarter x)‖ ^ 2 = (16⁻¹ : ℝ) * ‖x 1‖ ^ 2 := by
          simp only [ceΛThree, scalarGFamily_apply, idxThree2]
          norm_num [inner_ceVec1, hd1]
          ring
        have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        rw [ht0, ht1, ht2, hx]
        nlinarith [sq_nonneg ‖x 1‖]
      have hpair := isDualGFramePair_multiplierDualGFrame isGFrameWithBounds_ceΛThree.isGFrame
        isGFrameWithBounds_ceΓThree.isGFrame hu hM_unit
      have hge := inv_optimalLowerGFrameBound_le_optimalUpperGFrameBound_dual hpair
      rw [hlow_Γ, inv_one] at hge
      exact le_antisymm (optimalUpperGFrameBound_le hB1) hge
    rw [hupp_dag, hlow_Γ, inv_one]
  · intro heq
    have h2 := DFunLike.congr_fun (congr_fun heq idxThree2) ceVec1
    simp only [multiplierDualGFrame_apply, canonicalDualGFrame_apply, u,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hM_eq, gFrameCLM_ceΓThree,
      ringInverse_diagOneFour, adjoint_diagOneQuarter] at h2
    have hd1 : (diagOneQuarter ceVec1) 1 = 4⁻¹ := by
      simp [diagOneQuarter, ceVec1_apply_one]
    simp only [ceΛThree, ceΓThree, scalarGFamily_apply, idxThree2] at h2
    norm_num [inner_ceVec1, hd1] at h2
  · intro hEq
    obtain ⟨Q, hQeq⟩ := areEquivalentGFrames_iff.mp hEq
    obtain ⟨_, _, _, hQcomp⟩ := areQEquivalentGFrames_iff.mp hQeq
    have h2 := DFunLike.congr_fun (hQcomp idxThree2) ceVec1
    have h2' : (1 : ℂ) = 0 := by
      simpa only [symbolComp_apply, u, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, ceΛThree, ceΓThree,
        scalarGFamily_apply, idxThree2, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
        ↓reduceIte, inner_ceVec1, ceVec1_apply_one, inner_zero_left] using h2
    exact one_ne_zero h2'
  · intro hEq
    obtain ⟨Q, hQeq⟩ := areEquivalentGFrames_iff.mp hEq
    obtain ⟨_, _, hQ, hQcomp⟩ := areQEquivalentGFrames_iff.mp hQeq
    have h2 := hQcomp idxThree2
    have hΓ2 : ceΓThree idxThree2 = 0 := by
      ext x; simp [ceΓThree, idxThree2]
    have hQΛ2 : (ceΛThree idxThree2).comp Q = 0 := by
      simpa [symbolComp_def, u, hΓ2] using h2.symm
    obtain ⟨w, rfl⟩ := hQ
    have hΛ2_zero : ceΛThree idxThree2 = 0 := by
      calc ceΛThree idxThree2
          = ((ceΛThree idxThree2).comp (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)).comp
              ((w⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _) := by
              rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, w.mul_inv,
                ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
        _ = 0 := by rw [hQΛ2, ContinuousLinearMap.zero_comp]
    have heval := DFunLike.congr_fun hΛ2_zero ceVec1
    have heval' : (1 : ℂ) = 0 := by
      simpa only [ceΛThree, scalarGFamily_apply, idxThree2, show (2 : ℤ) ≠ 0 by decide,
        show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, zero_apply, inner_ceVec1,
        ceVec1_apply_one] using heval
    exact one_ne_zero heval'

private noncomputable def ceUTwo : IdxTwo → (ℂ →L[ℂ] ℂ) :=
  fun i ↦ if i.1 = 0 then ContinuousLinearMap.id ℂ ℂ else (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ

private noncomputable def ceΓTwo : IdxTwo → (ℂ →L[ℂ] ℂ) :=
  fun _ ↦ ContinuousLinearMap.id ℂ ℂ

private noncomputable def ceΛTwoA : IdxTwo → (ℂ →L[ℂ] ℂ) :=
  fun i ↦ if i.1 = 0 then ContinuousLinearMap.id ℂ ℂ else (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ

private noncomputable def ceΛTwoB : IdxTwo → (ℂ →L[ℂ] ℂ) :=
  fun i ↦ if i.1 = 0 then ContinuousLinearMap.id ℂ ℂ else (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ

private lemma isSemiNormalizedSymbol_ceUTwo : IsSemiNormalizedSymbol ceUTwo := by
  have hub : IsUniformlyBoundedFamily ceUTwo := by
    rw [isUniformlyBoundedFamily_iff]
    refine ⟨2, by norm_num, fun i ↦ ?_⟩
    simp only [ceUTwo]
    split_ifs
    · exact ContinuousLinearMap.norm_id_le.trans (by norm_num)
    · rw [norm_smul, RCLike.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)).trans
        (by norm_num)
  have hunit : ∀ i : IdxTwo, IsUnit (ceUTwo i) := fun i ↦ by
    simp only [ceUTwo]
    split_ifs
    · rw [← ContinuousLinearMap.one_def]; exact isUnit_one
    · refine ⟨⟨(2 : ℂ) • ContinuousLinearMap.id ℂ ℂ, (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ,
        ?_, ?_⟩, rfl⟩ <;> (ext1; simp [smul_smul])
  have hinv_ub : IsUniformlyBoundedFamily (invSymbolFamily ceUTwo) := by
    rw [isUniformlyBoundedFamily_iff]
    refine ⟨1, zero_le_one, fun i ↦ ?_⟩
    rw [invSymbolFamily_def]
    simp only [ceUTwo]
    split_ifs
    · rw [← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    · let w : (ℂ →L[ℂ] ℂ)ˣ := ⟨(2 : ℂ) • ContinuousLinearMap.id ℂ ℂ,
        (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ,
        by ext1; simp [smul_smul], by ext1; simp [smul_smul]⟩
      rw [show (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ = (w : ℂ →L[ℂ] ℂ) from rfl,
        Ring.inverse_unit w]
      change ‖(2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 1
      rw [norm_smul, norm_inv, RCLike.norm_ofNat]
      have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := ℂ)
      linarith
  exact isSemiNormalizedSymbol_iff.mpr ⟨hub, hunit, hinv_ub⟩

private lemma isTightGFrameWithBound_ceΓTwo : IsTightGFrameWithBound ceΓTwo 2 := by
  rw [isTightGFrameWithBound_iff, isGFrameWithBounds_iff]
  refine ⟨by norm_num, le_rfl, fun z ↦ ?_⟩
  have hs : (∑' i : IdxTwo, ‖ceΓTwo i z‖ ^ 2) = 2 * ‖z‖ ^ 2 := by
    rw [tsum_fintype, sum_idxTwo]; simp [ceΓTwo]; ring
  exact ⟨Summable.of_finite, hs.ge, hs.le⟩

private lemma isTightGFrameWithBound_ceΛTwoA : IsTightGFrameWithBound ceΛTwoA 5 := by
  rw [isTightGFrameWithBound_iff, isGFrameWithBounds_iff]
  refine ⟨by norm_num, le_rfl, fun z ↦ ?_⟩
  have hs : (∑' i : IdxTwo, ‖ceΛTwoA i z‖ ^ 2) = 5 * ‖z‖ ^ 2 := by
    rw [tsum_fintype, sum_idxTwo]
    simp only [ceΛTwoA, idxTwo0, idxTwo1]
    norm_num [norm_smul, mul_pow]
    ring
  exact ⟨Summable.of_finite, hs.ge, hs.le⟩

private lemma isTightGFrameWithBound_ceΛTwoB : IsTightGFrameWithBound ceΛTwoB (5 / 4) := by
  rw [isTightGFrameWithBound_iff, isGFrameWithBounds_iff]
  refine ⟨by norm_num, le_rfl, fun z ↦ ?_⟩
  have hs : (∑' i : IdxTwo, ‖ceΛTwoB i z‖ ^ 2) = (5 / 4 : ℝ) * ‖z‖ ^ 2 := by
    rw [tsum_fintype, sum_idxTwo]
    simp only [ceΛTwoB, idxTwo0, idxTwo1]
    norm_num [norm_smul, mul_pow]
    ring
  exact ⟨Summable.of_finite, hs.ge, hs.le⟩

private lemma adjoint_ceUTwo (i : IdxTwo) : (ceUTwo i).adjoint = ceUTwo i := by
  simp only [ceUTwo]
  split_ifs
  · exact ContinuousLinearMap.adjoint_id
  · rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id, RCLike.star_def, map_ofNat]

/-- Counterexamples on `ℂ` indexed by `{0, 1} ⊆ ℤ` with `K _ = ℂ` showing that equivalence of
`symbolComp u Γ` with `Λ` is independent of `multiplierDualGFrame u Λ Γ = canonicalDualGFrame Γ`
for non-scalar symbols: with the semi-normalized symbol `u = (1, 2)` and tight g-frame `Γ = (1, 1)`,
1. for `Λ₁ = (1, 2)`, `symbolComp u Γ` and `Λ₁` are `Q`-equivalent via `Q = 1`, yet
   `multiplierDualGFrame u Λ₁ Γ ≠ canonicalDualGFrame Γ`,
   `optimalUpperGFrameBound (multiplierDualGFrame u Λ₁ Γ) ≠ (optimalLowerGFrameBound Γ)⁻¹`, and
   `‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2` differs from
   `(optimalLowerGFrameBound Γ * ‖Ring.inverse (1 : ℂ →L[ℂ] ℂ)‖ ^ 2)⁻¹`;
2. for `Λ₂ = (1, 2⁻¹)`, `multiplierDualGFrame u Λ₂ Γ = canonicalDualGFrame Γ` and
   `optimalUpperGFrameBound (multiplierDualGFrame u Λ₂ Γ) = (optimalLowerGFrameBound Γ)⁻¹`, yet
   `¬ AreEquivalentGFrames (symbolComp u Γ) Λ₂`. -/
theorem exists_counterexample_thm26_three_swap :
    ∃ (u : {z : ℤ // z ∈ ({0, 1} : Finset ℤ)} → (ℂ →L[ℂ] ℂ))
      (Λ₁ Λ₂ Γ : {z : ℤ // z ∈ ({0, 1} : Finset ℤ)} → (ℂ →L[ℂ] ℂ)),
      IsSemiNormalizedSymbol u ∧ IsGFrame Λ₁ ∧ IsGFrame Λ₂ ∧ IsTightGFrame Γ ∧
      (IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ₁ Γ) ∧
        AreQEquivalentGFrames (symbolComp u Γ) Λ₁ 1 ∧
        multiplierDualGFrame u Λ₁ Γ ≠ canonicalDualGFrame Γ ∧
        optimalUpperGFrameBound (multiplierDualGFrame u Λ₁ Γ) ≠ (optimalLowerGFrameBound Γ)⁻¹ ∧
        ‖gAnalysisCLM (symbolComp u Γ)‖ ^ 2 ≠
          (optimalLowerGFrameBound Γ * ‖Ring.inverse (1 : ℂ →L[ℂ] ℂ)‖ ^ 2)⁻¹) ∧
      (IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ₂ Γ) ∧
        multiplierDualGFrame u Λ₂ Γ = canonicalDualGFrame Γ ∧
        optimalUpperGFrameBound (multiplierDualGFrame u Λ₂ Γ) = (optimalLowerGFrameBound Γ)⁻¹ ∧
        ¬ AreEquivalentGFrames (symbolComp u Γ) Λ₂) := by
  have hu := isSemiNormalizedSymbol_ceUTwo
  have hΓ := isTightGFrameWithBound_ceΓTwo
  have hΛ₁ := isTightGFrameWithBound_ceΛTwoA
  have hΛ₂ := isTightGFrameWithBound_ceΛTwoB
  have hM₁_eq : gMultiplierCLM (diagSymbolCLM ceUTwo) ceΛTwoA ceΓTwo =
      (5 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hs := hasSum_gMultiplierCLM_diagSymbolCLM hu.isUniformlyBoundedFamily
      hΛ₁.isGFrame.isGBessel hΓ.isGFrame.isGBessel z
    rw [hs.unique (hasSum_fintype _), sum_idxTwo]
    have hadjA : ∀ i : IdxTwo, (ceΛTwoA i).adjoint = ceUTwo i := adjoint_ceUTwo
    rw [hadjA idxTwo0, hadjA idxTwo1]
    simp only [ceUTwo, ceΓTwo, idxTwo0, idxTwo1]
    norm_num [smul_apply, smul_eq_mul]
    ring
  have hM₁_unit : IsUnit (gMultiplierCLM (diagSymbolCLM ceUTwo) ceΛTwoA ceΓTwo) := by
    rw [hM₁_eq]
    exact ⟨⟨(5 : ℂ) • ContinuousLinearMap.id ℂ ℂ, (5⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ,
      by ext1; simp [smul_smul], by ext1; simp [smul_smul]⟩, rfl⟩
  have hM₂_eq : gMultiplierCLM (diagSymbolCLM ceUTwo) ceΛTwoB ceΓTwo =
      (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hs := hasSum_gMultiplierCLM_diagSymbolCLM hu.isUniformlyBoundedFamily
      hΛ₂.isGFrame.isGBessel hΓ.isGFrame.isGBessel z
    rw [hs.unique (hasSum_fintype _), sum_idxTwo]
    have hadjB0 : (ceΛTwoB idxTwo0).adjoint = ContinuousLinearMap.id ℂ ℂ := by
      simp [ceΛTwoB, idxTwo0, ContinuousLinearMap.adjoint_id]
    have hadjB1 : (ceΛTwoB idxTwo1).adjoint = (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      change ((2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ).adjoint = _
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_id, RCLike.star_def, map_inv₀, map_ofNat]
    rw [hadjB0, hadjB1]
    simp only [ceUTwo, ceΓTwo, idxTwo0, idxTwo1]
    norm_num [smul_apply, smul_eq_mul]
    ring
  have hM₂_unit : IsUnit (gMultiplierCLM (diagSymbolCLM ceUTwo) ceΛTwoB ceΓTwo) := by
    rw [hM₂_eq]
    exact ⟨⟨(2 : ℂ) • ContinuousLinearMap.id ℂ ℂ, (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ,
      by ext1; simp [smul_smul], by ext1; simp [smul_smul]⟩, rfl⟩
  have hUΓ_eq : symbolComp ceUTwo ceΓTwo = ceΛTwoA := by
    funext i; refine ContinuousLinearMap.ext fun z ↦ ?_
    simp [symbolComp_apply, ceUTwo, ceΓTwo, ceΛTwoA]
  have hcanΓ : ∀ i : IdxTwo, canonicalDualGFrame ceΓTwo i =
      (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := fun i ↦ by
    rw [canonicalDualGFrame_def, ringInverse_gFrameCLM_of_isTightGFrameWithBound hΓ]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp [ceΓTwo]
  have hdag₁_ne : multiplierDualGFrame ceUTwo ceΛTwoA ceΓTwo ≠ canonicalDualGFrame ceΓTwo := by
    intro heq
    have h0 := DFunLike.congr_fun (congr_fun heq idxTwo0) 1
    rw [hcanΓ idxTwo0] at h0
    let w5 : (ℂ →L[ℂ] ℂ)ˣ := ⟨(5 : ℂ) • ContinuousLinearMap.id ℂ ℂ,
      (5⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ,
      by ext1; simp [smul_smul], by ext1; simp [smul_smul]⟩
    have hinv5 : Ring.inverse ((5 : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
        (5⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := Ring.inverse_unit w5
    have hadj5 : ((5⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ).adjoint =
        (5⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_id, RCLike.star_def, map_inv₀, map_ofNat]
    simp only [multiplierDualGFrame_apply, hM₁_eq, hinv5, hadj5, ceUTwo, ceΛTwoA, idxTwo0,
      ↓reduceIte, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one] at h0
    norm_num at h0
  have hopt₁_ne : optimalUpperGFrameBound (multiplierDualGFrame ceUTwo ceΛTwoA ceΓTwo) ≠
      (optimalLowerGFrameBound ceΓTwo)⁻¹ := by
    intro hopt
    exact hdag₁_ne ((multiplierDualGFrame_eq_canonicalDual_iff_optimalUpper_of_isTight
      hΛ₁.isGFrame hΓ.isTightGFrame hu hM₁_unit).mpr hopt)
  have hnorm_cond4_ne : ‖gAnalysisCLM (symbolComp ceUTwo ceΓTwo)‖ ^ 2 ≠
      (optimalLowerGFrameBound ceΓTwo * ‖Ring.inverse (1 : ℂ →L[ℂ] ℂ)‖ ^ 2)⁻¹ := by
    rw [hUΓ_eq, ← optimalUpperGFrameBound_eq_opNorm_gAnalysisCLM_sq hΛ₁.isGFrame.isGBessel]
    have hupp5 : optimalUpperGFrameBound ceΛTwoA = 5 := by
      rw [optimalUpperGFrameBound_eq_opNorm_gFrameCLM hΛ₁.isGFrame.isGBessel,
        gFrameCLM_eq_smul_id_of_isTightGFrameWithBound hΛ₁, norm_smul, norm_id, mul_one]
      norm_num
    have hlow2 : optimalLowerGFrameBound ceΓTwo = 2 :=
      optimalLowerGFrameBound_of_isTightGFrameWithBound hΓ
    rw [hupp5, hlow2, Ring.inverse_one, ContinuousLinearMap.one_def, norm_id]
    norm_num
  have hdag₂_eq : multiplierDualGFrame ceUTwo ceΛTwoB ceΓTwo = canonicalDualGFrame ceΓTwo := by
    have htfae := (canonicalDual_inverse_tfae hΛ₂.isGFrame hΓ.isGFrame hu).out 3 1
    refine (htfae.mp ?_).2
    refine areEquivalentGFrames_iff.mpr ⟨1, areQEquivalentGFrames_iff.mpr
      ⟨(hu.adjoint.isGFrame_symbolComp_iff).mpr hΛ₂.isGFrame, hΓ.isGFrame, isUnit_one,
        fun i ↦ ?_⟩⟩
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [symbolComp_apply, adjoint_ceUTwo, ContinuousLinearMap.comp_apply, one_apply_eq_self]
    simp only [ceUTwo, ceΛTwoB, ceΓTwo]
    split_ifs <;> simp
  have hnot_equiv₂ : ¬ AreEquivalentGFrames (symbolComp ceUTwo ceΓTwo) ceΛTwoB := by
    rw [hUΓ_eq]
    intro hEq
    obtain ⟨Q, hQeq⟩ := areEquivalentGFrames_iff.mp hEq
    obtain ⟨_, _, _, hQcomp⟩ := areQEquivalentGFrames_iff.mp hQeq
    have h0 := DFunLike.congr_fun (hQcomp idxTwo0) 1
    have h1 := DFunLike.congr_fun (hQcomp idxTwo1) 1
    simp only [ceΛTwoA, ceΛTwoB, idxTwo0, idxTwo1, ContinuousLinearMap.comp_apply] at h0 h1
    norm_num [smul_apply, smul_eq_mul] at h0 h1
    rw [← h0] at h1
    norm_num at h1
  exact ⟨ceUTwo, ceΛTwoA, ceΛTwoB, ceΓTwo, hu, hΛ₁.isGFrame, hΛ₂.isGFrame, hΓ.isTightGFrame,
    ⟨hM₁_unit,
      areQEquivalentGFrames_iff.mpr ⟨hUΓ_eq ▸ hΛ₁.isGFrame, hΛ₁.isGFrame, isUnit_one, fun i ↦ by
        rw [hUΓ_eq, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]⟩,
      hdag₁_ne, hopt₁_ne, hnorm_cond4_ne⟩,
    ⟨hM₂_unit, hdag₂_eq,
      optimalUpperGFrameBound_multiplierDualGFrame_eq_of_eq_canonicalDual hΓ.isGFrame hdag₂_eq,
      hnot_equiv₂⟩⟩

end Counterexamples

end Papers.arxiv_1906_07065
