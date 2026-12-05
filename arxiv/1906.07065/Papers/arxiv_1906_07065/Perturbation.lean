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

public import Papers.arxiv_1906_07065.Preliminaries

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Perturbation and Construction of Invertible Generalized g-Frame Multipliers

Operator-norm perturbation theory for generalized g-frames and block-diagonal generalized g-frame
multipliers in Hilbert spaces under standard Lean axioms, formalizing Section 3 of Abolghasemi,
Tolooei, and Moosavianfard (`arXiv:1906.07065v1`).

Given a Hilbert space `H` over an `RCLike` scalar field `𝕜` and dependent Hilbert spaces
`K : ι → Type*`, we formalize:

1. Operator-norm $\mu$-perturbations of g-Bessel sequences (`IsGPerturbation`), their equivalence
   with g-analysis operator perturbations, square-summable fiberwise operator-norm criteria, and
   the Najati–Faroughi–Rahimi g-frame stability theorem (`IsGPerturbation.isGFrameWithBounds`).
2. Multiplier-preserving partner perturbations (`perturbedPartnerGFrame`) for semi-normalized
   block-diagonal symbols, establishing quantitative perturbation bounds, multiplier invariance,
   and best-approximation optimality in synthesis-operator norm among all g-Bessel and g-frame
   partners (`exists_isGPerturbation_gMultiplierCLM_eq`,
   `perturbedPartnerGFrame_isBestApproximation`), together with finite-dimensional counterexamples
   on `{0, 1} ⊂ ℤ` illustrating the necessity of the adjoint-symbol and primed-frame conventions
   (`exists_counterexample_thm33_display_typos`).
3. Dual-pair series-perturbation criteria (`isGFrameWithBounds_and_isUnit_of_dual_perturbation`)
   ensuring that a perturbed operator sequence `Γ` is a g-frame with explicit lower and upper
   bounds and that the multiplier $M_{U, \Gamma, \Lambda^d}$ is invertible with two-sided
   pointwise norm estimates on its inverse.
4. An explicit infinite-dimensional witness (`exists_infiniteDim_multiplier_perturbation_witness`)
   on $\ell^2(\mathbb{N}, \mathbb{C})$ with redundant (non-g-Riesz) g-frames, a non-identity
   semi-normalized symbol, and nontrivial perturbations simultaneously inhabiting all hypotheses
   of Section 3.

## Main declarations

- Synthesis-operator perturbations and g-frame stability (`Papers.arxiv_1906_07065`):
  `IsGPerturbation`, `isGPerturbation_iff_opNorm_gAnalysisCLM_sub_le`,
  `IsGPerturbation.isGBesselWithBound`, `isGBessel_of_summable_opNorm_sq_sub`,
  `isGPerturbation_of_summable_opNorm_sq_sub`, `IsGPerturbation.isGFrameWithBounds`,
  `IsGPerturbation.isGFrame`.
- Partner construction, multiplier invariance, and best approximation
  (`Papers.arxiv_1906_07065`): `perturbedPartnerGFrame`, `isGBessel_perturbedPartnerGFrame`,
  `gAnalysisCLM_perturbedPartnerGFrame`, `gSynthesisCLM_perturbedPartnerGFrame`,
  `gSynthesisCLM_perturbedPartnerGFrame_sub`, `gMultiplierCLM_perturbedPartnerGFrame`,
  `isGPerturbation_perturbedPartnerGFrame_of_bounds`, `exists_isGPerturbation_gMultiplierCLM_eq`,
  `exists_isGPerturbation_gMultiplierCLM_eq_of_optimalLowerGFrameBound`,
  `opNorm_gSynthesisCLM_perturbedPartnerGFrame_sub_le`, `isGFrame_perturbedPartnerGFrame`,
  `perturbedPartnerGFrame_isBestApproximation`, `exists_counterexample_thm33_display_typos`.
- Dual-perturbation invertibility criterion (`Papers.arxiv_1906_07065`):
  `opNorm_one_sub_gMultiplierCLM_le_of_dual_perturbation`,
  `isGFrameWithBounds_and_isUnit_of_dual_perturbation`,
  `isGFrame_and_isUnit_of_dual_perturbation`.
- Infinite-dimensional joint non-vacuity witness (`Papers.arxiv_1906_07065`):
  `exists_infiniteDim_multiplier_perturbation_witness`.

## Source correspondence

From `main.tex` (`arXiv:1906.07065v1`):

- Section 3, Definition 3.1 (lines 563–566) and cited Theorem 3.5 of Najati, Faroughi, and Rahimi
  (line 579): `IsGPerturbation`, `IsGPerturbation.isGFrameWithBounds`, `IsGPerturbation.isGFrame`.
- Section 3, Theorem 3.2 (, lines 575–616, Eq. ):
  `perturbedPartnerGFrame`, `gSynthesisCLM_perturbedPartnerGFrame_sub`,
  `isGPerturbation_perturbedPartnerGFrame_of_bounds`, `exists_isGPerturbation_gMultiplierCLM_eq`,
  `exists_isGPerturbation_gMultiplierCLM_eq_of_optimalLowerGFrameBound`.
- Section 3, Theorem 3.3 (lines 630–698, Eq. ):
  `opNorm_gSynthesisCLM_perturbedPartnerGFrame_sub_le`,
  `perturbedPartnerGFrame_isBestApproximation`.
- Section 3, Theorem 3.4 (lines 719–764):
  `opNorm_one_sub_gMultiplierCLM_le_of_dual_perturbation`,
  `isGFrameWithBounds_and_isUnit_of_dual_perturbation`,
  `isGFrame_and_isUnit_of_dual_perturbation`.

## Formalization Notes

In `arXiv:1906.07065v1`, Section 3 (lines 586, 633, and 635), the displayed formula for the
perturbed partner sequence $\Gamma'$ in the proof of Theorem 3.2 and the statement of Theorem 3.3
writes $u_j^{-1}\Lambda'_i S_{U\Lambda}^{-1} M_{U, \Lambda, \Gamma} +
\pi_i P_{\ker(T_{U\Lambda})} T_\Gamma^*$ (with unprimed $U\Lambda$ and fiberwise inverse
$u_i^{-1}$), and line 635 omits the parentheses in $\lambda =
\frac{b\sqrt{B_\Gamma}}{a\sqrt{A_\Lambda}-\mu}$ that appear in line 608 as
$\frac{b\sqrt{B_\Gamma}}{a(\sqrt{A_\Lambda}-\mu)}$. In the paper's notation
$U\Lambda' := \{u_i^* \Lambda'_i\}_{i \in I}$ (line 211), the canonical-dual first term
$\widetilde{U\Lambda'}_i M_{U, \Lambda, \Gamma} =
u_i^* \Lambda'_i S_{U\Lambda'}^{-1} M_{U, \Lambda, \Gamma}$ combined with
$\pi_i P_{\ker(T_{U\Lambda'})} T_\Gamma^*$ (`perturbedPartnerGFrame`) satisfies the synthesis
difference identity, multiplier preservation $M_{U, \Lambda', \Gamma'} = M_{U, \Lambda, \Gamma}$,
the quantitative perturbation bound with denominator $a(\sqrt{A_\Lambda} - \mu)$, and best
approximation in Theorem 3.3 for every semi-normalized symbol $U$. Counterexamples on `H = ℂ`
indexed by $\{0, 1\} \subset \mathbb{Z}$ showing that the unedited display formulas do not preserve
$M_{U, \Lambda, \Gamma}$ or nonnegativity of the perturbation bound are formalized in
`exists_counterexample_thm33_display_typos`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_1906_07065

/-! ### 1. Synthesis-Operator Perturbations and Stability of g-Frames -/

section GPerturbation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]

private lemma isGBesselWithBound_of_summable_opNorm_sq {Δ : ∀ i : ι, H →L[𝕜] K i}
    (hsum : Summable (fun i : ι ↦ ‖Δ i‖ ^ 2)) :
    IsGBesselWithBound Δ (∑' i : ι, ‖Δ i‖ ^ 2) := by
  rw [isGBesselWithBound_iff]
  refine ⟨tsum_nonneg fun _ ↦ sq_nonneg _, fun f ↦ ?_⟩
  have hle : ∀ i : ι, ‖Δ i f‖ ^ 2 ≤ ‖Δ i‖ ^ 2 * ‖f‖ ^ 2 := fun i ↦
    (pow_le_pow_left₀ (norm_nonneg _) ((Δ i).le_opNorm f) 2).trans_eq (mul_pow _ _ 2)
  have hdom : Summable (fun i : ι ↦ ‖Δ i‖ ^ 2 * ‖f‖ ^ 2) := hsum.mul_right (‖f‖ ^ 2)
  have hsf : Summable (fun i : ι ↦ ‖Δ i f‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom
  exact ⟨hsf, (hsf.tsum_le_tsum hle hdom).trans_eq tsum_mul_right⟩

/-- If `Λ` is g-Bessel and `∑' i, ‖Λ i - Λ' i‖ ^ 2` converges, then `Λ'` is also g-Bessel. -/
theorem isGBessel_of_summable_opNorm_sq_sub {Λ' Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGBessel Λ) (hsum : Summable (fun i : ι ↦ ‖Λ i - Λ' i‖ ^ 2)) :
    IsGBessel Λ' := by
  obtain ⟨B, hB⟩ := isGBessel_iff.mp hΛ
  let Δ : ∀ i : ι, H →L[𝕜] K i := fun i ↦ Λ i - Λ' i
  have hΔ : IsGBesselWithBound Δ (∑' i : ι, ‖Δ i‖ ^ 2) :=
    isGBesselWithBound_of_summable_opNorm_sq hsum
  refine isGBessel_iff.mpr ⟨2 * (B + ∑' i : ι, ‖Δ i‖ ^ 2), isGBesselWithBound_iff.mpr
    ⟨mul_nonneg zero_le_two (add_nonneg hB.nonneg hΔ.nonneg), fun f ↦ ?_⟩⟩
  have hle : ∀ i : ι, ‖Λ' i f‖ ^ 2 ≤ 2 * ‖Λ i f‖ ^ 2 + 2 * ‖Δ i f‖ ^ 2 := fun i ↦ by
    have htri : ‖Λ' i f‖ ≤ ‖Λ i f‖ + ‖Δ i f‖ := by
      calc ‖Λ' i f‖ = ‖Λ i f - Δ i f‖ := by simp [Δ]
        _ ≤ ‖Λ i f‖ + ‖Δ i f‖ := norm_sub_le _ _
    have hsq : ‖Λ' i f‖ ^ 2 ≤ (‖Λ i f‖ + ‖Δ i f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖Λ i f‖ - ‖Δ i f‖)]
  have hdom : Summable (fun i : ι ↦ 2 * ‖Λ i f‖ ^ 2 + 2 * ‖Δ i f‖ ^ 2) :=
    ((hB.summable f).mul_left 2).add ((hΔ.summable f).mul_left 2)
  have hsf : Summable (fun i : ι ↦ ‖Λ' i f‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom
  refine ⟨hsf, ?_⟩
  calc (∑' i : ι, ‖Λ' i f‖ ^ 2)
      ≤ ∑' i : ι, (2 * ‖Λ i f‖ ^ 2 + 2 * ‖Δ i f‖ ^ 2) := hsf.tsum_le_tsum hle hdom
    _ = 2 * (∑' i : ι, ‖Λ i f‖ ^ 2) + 2 * (∑' i : ι, ‖Δ i f‖ ^ 2) := by
          rw [((hB.summable f).mul_left 2).tsum_add ((hΔ.summable f).mul_left 2),
            tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * (B * ‖f‖ ^ 2) + 2 * ((∑' i : ι, ‖Δ i‖ ^ 2) * ‖f‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hB.tsum_le f) zero_le_two)
            (mul_le_mul_of_nonneg_left (hΔ.tsum_le f) zero_le_two)
    _ = 2 * (B + ∑' i : ι, ‖Δ i‖ ^ 2) * ‖f‖ ^ 2 := by ring

variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- A g-Bessel family `Λ'` is a `μ`-perturbation of a g-Bessel family `Λ` if the synthesis-operator
difference satisfies `‖gSynthesisCLM Λ - gSynthesisCLM Λ'‖ ≤ μ`. Both families are required to be
g-Bessel so that `gSynthesisCLM` represents their genuine synthesis operators rather than the zero
fallback outside the g-Bessel regime. -/
def IsGPerturbation (Λ' Λ : ∀ i : ι, H →L[𝕜] K i) (μ : ℝ) : Prop :=
  IsGBessel Λ' ∧ IsGBessel Λ ∧ ‖gSynthesisCLM Λ - gSynthesisCLM Λ'‖ ≤ μ

/-- Definitional equation for `IsGPerturbation`. -/
theorem isGPerturbation_def (Λ' Λ : ∀ i : ι, H →L[𝕜] K i) (μ : ℝ) : IsGPerturbation Λ' Λ μ =
    (IsGBessel Λ' ∧ IsGBessel Λ ∧ ‖gSynthesisCLM Λ - gSynthesisCLM Λ'‖ ≤ μ) := by rfl

/-- Characterization of `IsGPerturbation`. -/
@[simp, grind =] theorem isGPerturbation_iff {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ} :
    IsGPerturbation Λ' Λ μ ↔
      IsGBessel Λ' ∧ IsGBessel Λ ∧ ‖gSynthesisCLM Λ - gSynthesisCLM Λ'‖ ≤ μ := by rfl

/-- The perturbed family `Λ'` in `IsGPerturbation Λ' Λ μ` is g-Bessel. -/
theorem IsGPerturbation.isGBessel_left {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ}
    (h : IsGPerturbation Λ' Λ μ) : IsGBessel Λ' := h.1

/-- The reference family `Λ` in `IsGPerturbation Λ' Λ μ` is g-Bessel. -/
theorem IsGPerturbation.isGBessel_right {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ}
    (h : IsGPerturbation Λ' Λ μ) : IsGBessel Λ := h.2.1

/-- Synthesis-operator norm bound `‖gSynthesisCLM Λ - gSynthesisCLM Λ'‖ ≤ μ`. -/
theorem IsGPerturbation.opNorm_sub_le {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ}
    (h : IsGPerturbation Λ' Λ μ) : ‖gSynthesisCLM Λ - gSynthesisCLM Λ'‖ ≤ μ := h.2.2

/-- Nonnegativity `0 ≤ μ` of any perturbation constant `μ`. -/
theorem IsGPerturbation.nonneg {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ}
    (h : IsGPerturbation Λ' Λ μ) : 0 ≤ μ := (norm_nonneg _).trans h.opNorm_sub_le

/-- Every g-Bessel family is a `0`-perturbation of itself. -/
theorem IsGPerturbation.refl {Λ : ∀ i : ι, H →L[𝕜] K i} (hΛ : IsGBessel Λ) :
    IsGPerturbation Λ Λ 0 := ⟨hΛ, hΛ, by simp⟩

/-- Symmetry of `IsGPerturbation`. -/
theorem IsGPerturbation.symm {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ}
    (h : IsGPerturbation Λ' Λ μ) : IsGPerturbation Λ Λ' μ :=
  ⟨h.isGBessel_right, h.isGBessel_left, (norm_sub_rev _ _).le.trans h.opNorm_sub_le⟩

/-- Monotonicity of `IsGPerturbation` in the perturbation bound `μ`. -/
theorem IsGPerturbation.mono {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ μ' : ℝ}
    (h : IsGPerturbation Λ' Λ μ) (hμμ' : μ ≤ μ') : IsGPerturbation Λ' Λ μ' :=
  ⟨h.isGBessel_left, h.isGBessel_right, h.opNorm_sub_le.trans hμμ'⟩

/-- Triangle-inequality transitivity of `IsGPerturbation`. -/
theorem IsGPerturbation.trans {Λ'' Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ₁ μ₂ : ℝ}
    (h₁ : IsGPerturbation Λ'' Λ' μ₁) (h₂ : IsGPerturbation Λ' Λ μ₂) :
    IsGPerturbation Λ'' Λ (μ₁ + μ₂) :=
  ⟨h₁.isGBessel_left, h₂.isGBessel_right,
    ((congr_arg norm (by abel : gSynthesisCLM Λ - gSynthesisCLM Λ'' =
      (gSynthesisCLM Λ' - gSynthesisCLM Λ'') + (gSynthesisCLM Λ - gSynthesisCLM Λ'))).le.trans
      (norm_add_le _ _)).trans (add_le_add h₁.opNorm_sub_le h₂.opNorm_sub_le)⟩

/-- Characterization of `IsGPerturbation` via the g-analysis operator difference
`‖gAnalysisCLM Λ - gAnalysisCLM Λ'‖ ≤ μ`. -/
theorem isGPerturbation_iff_opNorm_gAnalysisCLM_sub_le {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ} :
    IsGPerturbation Λ' Λ μ ↔
      IsGBessel Λ' ∧ IsGBessel Λ ∧ ‖gAnalysisCLM Λ - gAnalysisCLM Λ'‖ ≤ μ := by
  rw [isGPerturbation_iff, gSynthesisCLM_def, gSynthesisCLM_def, ← map_sub,
    LinearIsometryEquiv.norm_map]

/-- Analysis-operator norm bound `‖gAnalysisCLM Λ - gAnalysisCLM Λ'‖ ≤ μ` for a `μ`-perturbation. -/
theorem IsGPerturbation.opNorm_gAnalysisCLM_sub_le {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ}
    (h : IsGPerturbation Λ' Λ μ) : ‖gAnalysisCLM Λ - gAnalysisCLM Λ'‖ ≤ μ :=
  (isGPerturbation_iff_opNorm_gAnalysisCLM_sub_le.mp h).2.2

/-- Quantitative transfer of the upper g-Bessel bound: if `Λ` is `B`-g-Bessel and `Λ'` is a
`μ`-perturbation of `Λ`, then `Λ'` is `((√B + μ) ^ 2)`-g-Bessel. -/
theorem IsGPerturbation.isGBesselWithBound {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {B μ : ℝ}
    (hΛ : IsGBesselWithBound Λ B) (hpert : IsGPerturbation Λ' Λ μ) :
    IsGBesselWithBound Λ' ((Real.sqrt B + μ) ^ 2) := by
  rw [isGBesselWithBound_iff]
  refine ⟨sq_nonneg _, fun f ↦ ⟨hpert.isGBessel_left.summable f, ?_⟩⟩
  rw [← norm_gAnalysisCLM_apply_sq hpert.isGBessel_left]
  have hnorm : ‖gAnalysisCLM Λ' f‖ ≤ (Real.sqrt B + μ) * ‖f‖ := by
    calc ‖gAnalysisCLM Λ' f‖
        ≤ ‖gAnalysisCLM Λ f‖ + ‖(gAnalysisCLM Λ - gAnalysisCLM Λ') f‖ := by
          simpa using norm_sub_le (gAnalysisCLM Λ f) ((gAnalysisCLM Λ - gAnalysisCLM Λ') f)
      _ ≤ Real.sqrt B * ‖f‖ + μ * ‖f‖ := add_le_add
          (((gAnalysisCLM Λ).le_opNorm f).trans
            (mul_le_mul_of_nonneg_right hΛ.opNorm_gAnalysisCLM_le (norm_nonneg f)))
          (((gAnalysisCLM Λ - gAnalysisCLM Λ').le_opNorm f).trans
            (mul_le_mul_of_nonneg_right hpert.opNorm_gAnalysisCLM_sub_le (norm_nonneg f)))
      _ = (Real.sqrt B + μ) * ‖f‖ := by ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ 2)

/-- Square-summable operator-norm perturbation criterion: if `Λ` is g-Bessel and
`∑' i, ‖Λ i - Λ' i‖ ^ 2` converges, then `Λ'` is g-Bessel and is a
`√(∑' i, ‖Λ i - Λ' i‖ ^ 2)`-perturbation of `Λ`. -/
theorem isGPerturbation_of_summable_opNorm_sq_sub {Λ' Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGBessel Λ) (hsum : Summable (fun i : ι ↦ ‖Λ i - Λ' i‖ ^ 2)) :
    IsGBessel Λ' ∧ IsGPerturbation Λ' Λ (Real.sqrt (∑' i : ι, ‖Λ i - Λ' i‖ ^ 2)) := by
  have hΛ' : IsGBessel Λ' := isGBessel_of_summable_opNorm_sq_sub hΛ hsum
  refine ⟨hΛ', isGPerturbation_iff_opNorm_gAnalysisCLM_sub_le.mpr ⟨hΛ', hΛ, ?_⟩⟩
  let Δ : ∀ i : ι, H →L[𝕜] K i := fun i ↦ Λ i - Λ' i
  have hΔ := isGBesselWithBound_of_summable_opNorm_sq hsum
  have heq : gAnalysisCLM Λ - gAnalysisCLM Λ' = gAnalysisCLM Δ := by
    ext f i
    simp [Δ, gAnalysisCLM_apply hΛ, gAnalysisCLM_apply hΛ', gAnalysisCLM_apply hΔ.isGBessel]
  exact heq ▸ hΔ.opNorm_gAnalysisCLM_le

/-- Stability of g-frames under small synthesis-operator perturbations (Najati, Faroughi, and
Rahimi): if `Λ` is an `(A, B)`-g-frame and `Λ'` is a `μ`-perturbation of `Λ` with `μ < √A`, then
`Λ'` is a g-frame with lower bound `(√A - μ) ^ 2` and upper bound `(√B + μ) ^ 2`. -/
theorem IsGPerturbation.isGFrameWithBounds {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {A B μ : ℝ}
    (hpert : IsGPerturbation Λ' Λ μ) (hΛ : IsGFrameWithBounds Λ A B) (hμ : μ < Real.sqrt A) :
    IsGFrameWithBounds Λ' ((Real.sqrt A - μ) ^ 2) ((Real.sqrt B + μ) ^ 2) := by
  have hBess' : IsGBesselWithBound Λ' ((Real.sqrt B + μ) ^ 2) :=
    hpert.isGBesselWithBound hΛ.isGBesselWithBound
  have hpos : 0 < Real.sqrt A - μ := sub_pos.mpr hμ
  rw [isGFrameWithBounds_iff]
  refine ⟨sq_pos_of_pos hpos, pow_le_pow_left₀ hpos.le
    (by linarith [Real.sqrt_le_sqrt hΛ.le, hpert.nonneg]) 2,
    fun f ↦ ⟨hBess'.summable f, ?_, hBess'.tsum_le f⟩⟩
  rw [← norm_gAnalysisCLM_apply_sq hpert.isGBessel_left, ← mul_pow]
  have hlow_Λ : Real.sqrt A * ‖f‖ ≤ ‖gAnalysisCLM Λ f‖ := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg A) (norm_nonneg f)),
      ← Real.sqrt_sq (norm_nonneg (gAnalysisCLM Λ f))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hΛ.lower_pos.le, norm_gAnalysisCLM_apply_sq hΛ.isGBessel]
    exact hΛ.lower_le f
  have htri : ‖gAnalysisCLM Λ f‖ ≤ ‖gAnalysisCLM Λ' f‖ + μ * ‖f‖ :=
    ((by simpa using norm_add_le (gAnalysisCLM Λ' f) ((gAnalysisCLM Λ - gAnalysisCLM Λ') f) :
      ‖gAnalysisCLM Λ f‖ ≤ _)).trans (add_le_add le_rfl
        (((gAnalysisCLM Λ - gAnalysisCLM Λ').le_opNorm f).trans
          (mul_le_mul_of_nonneg_right hpert.opNorm_gAnalysisCLM_sub_le (norm_nonneg f))))
  exact pow_le_pow_left₀ (mul_nonneg hpos.le (norm_nonneg f)) (by linarith) 2

/-- If `Λ` is an `(A, B)`-g-frame and `Λ'` is a `μ`-perturbation of `Λ` with `μ < √A`, then `Λ'`
is a g-frame. -/
theorem IsGPerturbation.isGFrame {Λ' Λ : ∀ i : ι, H →L[𝕜] K i} {A B μ : ℝ}
    (hpert : IsGPerturbation Λ' Λ μ) (hΛ : IsGFrameWithBounds Λ A B) (hμ : μ < Real.sqrt A) :
    IsGFrame Λ' := (hpert.isGFrameWithBounds hΛ hμ).isGFrame

end GPerturbation

/-! ### 2. Multiplier-Preserving Partner Perturbations and Best Approximation -/

section PerturbedPartner

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]

private lemma isGBessel_and_gAnalysisCLM_of_evalCLM_comp (Ψ : H →L[𝕜] lp K 2) :
    IsGBessel (fun i : ι ↦ (lp.evalCLM 𝕜 K 2 i).comp Ψ) ∧
      gAnalysisCLM (fun i : ι ↦ (lp.evalCLM 𝕜 K 2 i).comp Ψ) = Ψ := by
  let Ξ : ∀ i : ι, H →L[𝕜] K i := fun i ↦ (lp.evalCLM 𝕜 K 2 i).comp Ψ
  have hBess : IsGBesselWithBound Ξ (‖Ψ‖ ^ 2) := by
    rw [isGBesselWithBound_iff]
    refine ⟨sq_nonneg _, fun f ↦ ?_⟩
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : HasSum (fun i : ι ↦ ‖(Ψ f : ∀ i, K i) i‖ ^ 2) (‖Ψ f‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (Ψ f)
    have hle : ‖Ψ f‖ ^ 2 ≤ ‖Ψ‖ ^ 2 * ‖f‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (Ψ.le_opNorm f) 2).trans_eq (mul_pow _ _ 2)
    exact ⟨hsum.summable, hsum.tsum_eq.trans_le hle⟩
  refine ⟨hBess.isGBessel, ?_⟩
  ext f i
  exact gAnalysisCLM_apply hBess.isGBessel f i

variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

private lemma completeSpace_ker_clm_pert {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    CompleteSpace (LinearMap.ker T.toLinearMap) :=
  T.isClosed_ker.completeSpace_coe

/-- Orthogonal projection instance on the synthesis kernel `ker(T_Θ)` in `lp K 2`. -/
scoped instance hasOrthogonalProjection_ker_gSynthesisCLM_pert (Θ : ∀ i : ι, H →L[𝕜] K i) :
    (LinearMap.ker (gSynthesisCLM Θ).toLinearMap).HasOrthogonalProjection :=
  have := completeSpace_ker_clm_pert (gSynthesisCLM Θ)
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The canonical perturbed partner family
$\Gamma'_i = \widetilde{(U\Lambda')}_i M_{U, \Lambda, \Gamma} +
\pi_i P_{\ker(T_{U\Lambda'})} T_\Gamma^*$, where $U\Lambda' = \{u_j^* \Lambda'_j\}_{j \in I}$. -/
noncomputable def perturbedPartnerGFrame (u : ∀ i : ι, K i →L[𝕜] K i)
    (Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) : H →L[𝕜] K i :=
  (canonicalDualGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ') i).comp
    (gMultiplierCLM (diagSymbolCLM u) Λ Γ) +
  (lp.evalCLM 𝕜 K 2 i).comp
    ((LinearMap.ker
      (gSynthesisCLM (symbolComp (fun j ↦ (u j).adjoint) Λ')).toLinearMap).starProjection.comp
        (gAnalysisCLM Γ))

/-- Definitional equation for `perturbedPartnerGFrame`. -/
theorem perturbedPartnerGFrame_def (u : ∀ i : ι, K i →L[𝕜] K i)
    (Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) :
    perturbedPartnerGFrame u Λ Λ' Γ i =
      (canonicalDualGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ') i).comp
        (gMultiplierCLM (diagSymbolCLM u) Λ Γ) +
      (lp.evalCLM 𝕜 K 2 i).comp
        ((LinearMap.ker
          (gSynthesisCLM (symbolComp (fun j ↦ (u j).adjoint) Λ')).toLinearMap).starProjection.comp
            (gAnalysisCLM Γ)) := by rfl

/-- Pointwise evaluation of `perturbedPartnerGFrame`. -/
@[simp, grind =] theorem perturbedPartnerGFrame_apply (u : ∀ i : ι, K i →L[𝕜] K i)
    (Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i) (i : ι) (x : H) :
    perturbedPartnerGFrame u Λ Λ' Γ i x =
      canonicalDualGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ') i
        (gMultiplierCLM (diagSymbolCLM u) Λ Γ x) +
      ((LinearMap.ker
        (gSynthesisCLM (symbolComp (fun j ↦ (u j).adjoint) Λ')).toLinearMap).starProjection
          (gAnalysisCLM Γ x)) i := by rfl

private lemma gSynthesisCLM_canonicalDualGFrame_eq {Θ : ∀ i : ι, H →L[𝕜] K i} (hΘ : IsGFrame Θ) :
    gSynthesisCLM (canonicalDualGFrame Θ) =
      (Ring.inverse (gFrameCLM Θ)).comp (gSynthesisCLM Θ) := by
  rw [gSynthesisCLM_def, gAnalysisCLM_canonicalDualGFrame hΘ, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_ringInverse_gFrameCLM Θ).star_eq,
    ← gSynthesisCLM_def]

private lemma starProjection_ker_orthogonal_gSynthesisCLM {Θ : ∀ i : ι, H →L[𝕜] K i}
    (hΘ : IsGFrame Θ) :
    (LinearMap.ker (gSynthesisCLM Θ).toLinearMap)ᗮ.starProjection =
      (gAnalysisCLM Θ).comp (gSynthesisCLM (canonicalDualGFrame Θ)) := by
  let Kker : Submodule 𝕜 (lp K 2) := LinearMap.ker (gSynthesisCLM Θ).toLinearMap
  let Q : lp K 2 →L[𝕜] lp K 2 := (gAnalysisCLM Θ).comp (gSynthesisCLM (canonicalDualGFrame Θ))
  ext1 c
  have hQc_orth : Q c ∈ Kkerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    have hk0 : gSynthesisCLM Θ k = 0 := hk
    change ⟪k, gAnalysisCLM Θ (gSynthesisCLM (canonicalDualGFrame Θ) c)⟫_𝕜 = 0
    rw [← inner_gSynthesisCLM_left, hk0, inner_zero_left]
  have hsub_ker : c - Q c ∈ Kker := by
    change gSynthesisCLM Θ (c - Q c) = 0
    have h1 : gSynthesisCLM Θ (Q c) = gSynthesisCLM Θ c := by
      dsimp only [Q]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← gFrameCLM_def,
        gSynthesisCLM_canonicalDualGFrame_eq hΘ, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hΘ, one_apply_eq_self]
    rw [map_sub, h1, sub_self]
  have hdecomp : c = (c - Q c) + Q c := (sub_add_cancel c (Q c)).symm
  have hzero : Kkerᗮ.starProjection (c - Q c) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Kkerᗮ).mpr
      (Submodule.le_orthogonal_orthogonal Kker hsub_ker)
  have hself : Kkerᗮ.starProjection (Q c) = Q c :=
    Submodule.starProjection_eq_self_iff.mpr hQc_orth
  calc Kkerᗮ.starProjection c
      = Kkerᗮ.starProjection ((c - Q c) + Q c) := congr_arg _ hdecomp
    _ = Kkerᗮ.starProjection (c - Q c) + Kkerᗮ.starProjection (Q c) := map_add _ _ _
    _ = Q c := by rw [hzero, hself, zero_add]

private lemma adjoint_starProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (S : Submodule 𝕜 E) [S.HasOrthogonalProjection] :
    (S.starProjection).adjoint = S.starProjection :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr S.starProjection_isSymmetric).star_eq

private lemma isGFrame_symbolComp_adjoint_of_perturbation {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    IsGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ') :=
  hu.adjoint.isGFrame_symbolComp_iff.mpr (hpert.isGFrame hΛ hμ)

private lemma perturbedPartnerGFrame_eq_evalCLM_comp {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    let Θ' := symbolComp (fun j ↦ (u j).adjoint) Λ'
    perturbedPartnerGFrame u Λ Λ' Γ = fun i ↦ (lp.evalCLM 𝕜 K 2 i).comp
      ((gAnalysisCLM (canonicalDualGFrame Θ')).comp (gMultiplierCLM (diagSymbolCLM u) Λ Γ) +
        (LinearMap.ker (gSynthesisCLM Θ').toLinearMap).starProjection.comp (gAnalysisCLM Γ)) := by
  intro Θ'
  have hΘ' : IsGFrame Θ' := isGFrame_symbolComp_adjoint_of_perturbation hΛ hu hpert hμ
  funext i; ext x
  change canonicalDualGFrame Θ' i (gMultiplierCLM (diagSymbolCLM u) Λ Γ x) +
      ((LinearMap.ker (gSynthesisCLM Θ').toLinearMap).starProjection (gAnalysisCLM Γ x)) i =
    (((gAnalysisCLM (canonicalDualGFrame Θ')).comp (gMultiplierCLM (diagSymbolCLM u) Λ Γ) +
      (LinearMap.ker (gSynthesisCLM Θ').toLinearMap).starProjection.comp (gAnalysisCLM Γ)) x :
      ∀ j, K j) i
  simp only [add_apply, ContinuousLinearMap.comp_apply, lp.coeFn_add, Pi.add_apply,
    gAnalysisCLM_apply hΘ'.canonicalDualGFrame.isGBessel]

/-- Under a small perturbation `μ < √AΛ` and a semi-normalized symbol `u`, the partner family
`perturbedPartnerGFrame u Λ Λ' Γ` is g-Bessel. -/
theorem isGBessel_perturbedPartnerGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    IsGBessel (perturbedPartnerGFrame u Λ Λ' Γ) := by
  rw [perturbedPartnerGFrame_eq_evalCLM_comp hΛ hu hpert hμ]
  exact (isGBessel_and_gAnalysisCLM_of_evalCLM_comp _).1

/-- Explicit operator formula for `gAnalysisCLM (perturbedPartnerGFrame u Λ Λ' Γ)`. -/
theorem gAnalysisCLM_perturbedPartnerGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    gAnalysisCLM (perturbedPartnerGFrame u Λ Λ' Γ) =
      (gAnalysisCLM (canonicalDualGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ'))).comp
        (gMultiplierCLM (diagSymbolCLM u) Λ Γ) +
      (LinearMap.ker
        (gSynthesisCLM (symbolComp (fun j ↦ (u j).adjoint) Λ')).toLinearMap).starProjection.comp
          (gAnalysisCLM Γ) := by
  rw [perturbedPartnerGFrame_eq_evalCLM_comp hΛ hu hpert hμ]
  exact (isGBessel_and_gAnalysisCLM_of_evalCLM_comp _).2

/-- Explicit operator formula for `gSynthesisCLM (perturbedPartnerGFrame u Λ Λ' Γ)`. -/
theorem gSynthesisCLM_perturbedPartnerGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    gSynthesisCLM (perturbedPartnerGFrame u Λ Λ' Γ) =
      (gSynthesisCLM Γ).comp ((diagSymbolCLM u).adjoint.comp ((gAnalysisCLM Λ).comp
        (gSynthesisCLM (canonicalDualGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ'))))) +
      (gSynthesisCLM Γ).comp
        (LinearMap.ker
          (gSynthesisCLM (symbolComp (fun j ↦ (u j).adjoint) Λ')).toLinearMap).starProjection := by
  rw [gSynthesisCLM_def, gAnalysisCLM_perturbedPartnerGFrame hΛ hu hpert hμ, map_add,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_gMultiplierCLM,
    gMultiplierCLM_def, adjoint_starProjection, ← gSynthesisCLM_def, ← gSynthesisCLM_def,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

/-- Exact synthesis-operator difference identity
$T_{\Gamma'} - T_\Gamma = T_\Gamma U^* (T_\Lambda^* - T_{\Lambda'}^*) T_{\widetilde{U\Lambda'}}$
for `perturbedPartnerGFrame`. -/
theorem gSynthesisCLM_perturbedPartnerGFrame_sub {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    gSynthesisCLM (perturbedPartnerGFrame u Λ Λ' Γ) - gSynthesisCLM Γ =
      (gSynthesisCLM Γ).comp ((diagSymbolCLM u).adjoint.comp
        ((gAnalysisCLM Λ - gAnalysisCLM Λ').comp
          (gSynthesisCLM (canonicalDualGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ'))))) := by
  let Θ' : ∀ i : ι, H →L[𝕜] K i := symbolComp (fun j ↦ (u j).adjoint) Λ'
  have hΘ' : IsGFrame Θ' := isGFrame_symbolComp_adjoint_of_perturbation hΛ hu hpert hμ
  let Kker : Submodule 𝕜 (lp K 2) := LinearMap.ker (gSynthesisCLM Θ').toLinearMap
  have hid : gSynthesisCLM Γ =
      (gSynthesisCLM Γ).comp Kkerᗮ.starProjection + (gSynthesisCLM Γ).comp Kker.starProjection := by
    conv_lhs =>
      rw [← ContinuousLinearMap.comp_id (gSynthesisCLM Γ),
        Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := Kker),
        ContinuousLinearMap.comp_add, add_comm]
  have hPorth : Kkerᗮ.starProjection =
      (diagSymbolCLM u).adjoint.comp
        ((gAnalysisCLM Λ').comp (gSynthesisCLM (canonicalDualGFrame Θ'))) := by
    rw [starProjection_ker_orthogonal_gSynthesisCLM hΘ',
      gAnalysisCLM_symbolComp hu.isUniformlyBoundedFamily.adjoint hpert.isGBessel_left,
      ← adjoint_diagSymbolCLM, ContinuousLinearMap.comp_assoc]
  let A : lp K 2 →L[𝕜] H := (gSynthesisCLM Γ).comp ((diagSymbolCLM u).adjoint.comp
    ((gAnalysisCLM Λ).comp (gSynthesisCLM (canonicalDualGFrame Θ'))))
  let B : lp K 2 →L[𝕜] H := (gSynthesisCLM Γ).comp Kker.starProjection
  calc gSynthesisCLM (perturbedPartnerGFrame u Λ Λ' Γ) - gSynthesisCLM Γ
      = (A + B) - gSynthesisCLM Γ := by
          rw [gSynthesisCLM_perturbedPartnerGFrame hΛ hu hpert hμ]
    _ = (A + B) - ((gSynthesisCLM Γ).comp Kkerᗮ.starProjection + B) := by rw [← hid]
    _ = A - (gSynthesisCLM Γ).comp Kkerᗮ.starProjection := add_sub_add_right_eq_sub _ _ _
    _ = (gSynthesisCLM Γ).comp ((diagSymbolCLM u).adjoint.comp
          ((gAnalysisCLM Λ - gAnalysisCLM Λ').comp
            (gSynthesisCLM (canonicalDualGFrame Θ')))) := by
          dsimp only [A]
          rw [hPorth, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_sub,
            ← ContinuousLinearMap.sub_comp]

/-- Multiplier preservation identity
`gMultiplierCLM (diagSymbolCLM u) Λ' (perturbedPartnerGFrame u Λ Λ' Γ) =
gMultiplierCLM (diagSymbolCLM u) Λ Γ`. -/
theorem gMultiplierCLM_perturbedPartnerGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    gMultiplierCLM (diagSymbolCLM u) Λ' (perturbedPartnerGFrame u Λ Λ' Γ) =
      gMultiplierCLM (diagSymbolCLM u) Λ Γ := by
  let Θ' : ∀ i : ι, H →L[𝕜] K i := symbolComp (fun j ↦ (u j).adjoint) Λ'
  have hΘ' : IsGFrame Θ' := isGFrame_symbolComp_adjoint_of_perturbation hΛ hu hpert hμ
  rw [gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_left hu.isUniformlyBoundedFamily
      hpert.isGBessel_left,
    gMixedFrameCLM_def, gAnalysisCLM_perturbedPartnerGFrame hΛ hu hpert hμ,
    ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, ← gMixedFrameCLM_def,
    gMixedFrameCLM_canonicalDualGFrame_right hΘ', ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]
  have hker : (gSynthesisCLM Θ').comp
      ((LinearMap.ker (gSynthesisCLM Θ').toLinearMap).starProjection.comp
        (gAnalysisCLM Γ)) = 0 := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    exact Submodule.starProjection_apply_mem
      (LinearMap.ker (gSynthesisCLM Θ').toLinearMap) (gAnalysisCLM Γ x)
  rw [hker, add_zero]

private lemma lower_bound_adjoint_diagSymbolCLM {u : ∀ i : ι, K i →L[𝕜] K i} {a : ℝ}
    (hu : IsSemiNormalizedSymbol u) (ha : 0 < a)
    (hlow : ∀ c : lp K 2, a * ‖c‖ ≤ ‖diagSymbolCLM u c‖) (c : lp K 2) :
    a * ‖c‖ ≤ ‖diagSymbolCLM (fun j ↦ (u j).adjoint) c‖ := by
  have hinv_norm : ‖diagSymbolCLM (invSymbolFamily u)‖ ≤ a⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le) fun d ↦ ?_
    have hd : diagSymbolCLM u (diagSymbolCLM (invSymbolFamily u) d) = d :=
      DFunLike.congr_fun (diagSymbolCLM_comp_invSymbolFamily hu) d
    have h1 := hlow (diagSymbolCLM (invSymbolFamily u) d); rw [hd] at h1
    exact (le_inv_mul_iff₀ ha).mpr h1
  have hcomp_adj : ((diagSymbolCLM (invSymbolFamily u)).adjoint).comp
      (diagSymbolCLM (fun j ↦ (u j).adjoint)) = 1 := by
    rw [← adjoint_diagSymbolCLM, ← ContinuousLinearMap.adjoint_comp,
      diagSymbolCLM_comp_invSymbolFamily hu, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id]
  refine (le_inv_mul_iff₀ ha).mp ?_
  calc ‖c‖ = ‖(diagSymbolCLM (invSymbolFamily u)).adjoint
        (diagSymbolCLM (fun j ↦ (u j).adjoint) c)‖ :=
        congr_arg norm (DFunLike.congr_fun hcomp_adj c).symm
    _ ≤ ‖(diagSymbolCLM (invSymbolFamily u)).adjoint‖ *
        ‖diagSymbolCLM (fun j ↦ (u j).adjoint) c‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ a⁻¹ * ‖diagSymbolCLM (fun j ↦ (u j).adjoint) c‖ := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg _)

/-- Quantitative perturbation bound and multiplier preservation for `perturbedPartnerGFrame` when
`diagSymbolCLM u` satisfies `a * ‖c‖ ≤ ‖diagSymbolCLM u c‖` and `‖diagSymbolCLM u‖ ≤ b`
(`0 < a ≤ b`). -/
theorem isGPerturbation_perturbedPartnerGFrame_of_bounds {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ AΓ BΓ μ a b : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hΓ : IsGFrameWithBounds Γ AΓ BΓ)
    (hu : IsSemiNormalizedSymbol u) (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ)
    (ha : 0 < a) (hab : a ≤ b) (hlow : ∀ c : lp K 2, a * ‖c‖ ≤ ‖diagSymbolCLM u c‖)
    (hupp : ‖diagSymbolCLM u‖ ≤ b) :
    let lam := b * Real.sqrt BΓ / (a * (Real.sqrt AΛ - μ))
    0 < lam ∧ IsGPerturbation (perturbedPartnerGFrame u Λ Λ' Γ) Γ (lam * μ) ∧
      gMultiplierCLM (diagSymbolCLM u) Λ' (perturbedPartnerGFrame u Λ Λ' Γ) =
        gMultiplierCLM (diagSymbolCLM u) Λ Γ := by
  intro lam
  have hb_pos : 0 < b := ha.trans_le hab
  have hden_pos : 0 < a * (Real.sqrt AΛ - μ) := mul_pos ha (sub_pos.mpr hμ)
  have hlam_pos : 0 < lam := div_pos (mul_pos hb_pos (Real.sqrt_pos.mpr hΓ.upper_pos)) hden_pos
  have hupp_adj : ‖diagSymbolCLM (fun j ↦ (u j).adjoint)‖ ≤ b := by
    rw [← adjoint_diagSymbolCLM, LinearIsometryEquiv.norm_map]; exact hupp
  have hΘ'_bounds := isGFrameWithBounds_symbolComp hu.isUniformlyBoundedFamily.adjoint
    (hpert.isGFrameWithBounds hΛ hμ) ha hab (lower_bound_adjoint_diagSymbolCLM hu ha hlow) hupp_adj
  have hdual_opNorm :
      ‖gSynthesisCLM (canonicalDualGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ'))‖ ≤
        (a * (Real.sqrt AΛ - μ))⁻¹ :=
    hΘ'_bounds.canonicalDualGFrame.isGBesselWithBound.opNorm_gSynthesisCLM_le.trans_eq
      (by rw [← mul_pow, Real.sqrt_inv, Real.sqrt_sq hden_pos.le])
  have hop : ‖gSynthesisCLM Γ - gSynthesisCLM (perturbedPartnerGFrame u Λ Λ' Γ)‖ ≤ lam * μ := by
    rw [norm_sub_rev, gSynthesisCLM_perturbedPartnerGFrame_sub hΛ hu hpert hμ]
    let D := gSynthesisCLM (canonicalDualGFrame (symbolComp (fun j ↦ (u j).adjoint) Λ'))
    have hcomp3 : ‖(gSynthesisCLM Γ).comp ((diagSymbolCLM u).adjoint.comp
        ((gAnalysisCLM Λ - gAnalysisCLM Λ').comp D))‖ ≤
        ‖gSynthesisCLM Γ‖ * (‖(diagSymbolCLM u).adjoint‖ *
          (‖gAnalysisCLM Λ - gAnalysisCLM Λ'‖ * ‖D‖)) :=
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)) (norm_nonneg _))
    have hA1 : ‖(diagSymbolCLM u).adjoint‖ ≤ b := by rw [LinearIsometryEquiv.norm_map]; exact hupp
    have hprod : ‖gSynthesisCLM Γ‖ * (‖(diagSymbolCLM u).adjoint‖ *
        (‖gAnalysisCLM Λ - gAnalysisCLM Λ'‖ * ‖D‖)) ≤
        Real.sqrt BΓ * (b * (μ * (a * (Real.sqrt AΛ - μ))⁻¹)) :=
      mul_le_mul hΓ.isGBesselWithBound.opNorm_gSynthesisCLM_le
        (mul_le_mul hA1 (mul_le_mul hpert.opNorm_gAnalysisCLM_sub_le hdual_opNorm
          (norm_nonneg _) hpert.nonneg) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb_pos.le)
        (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (Real.sqrt_nonneg BΓ)
    exact (hcomp3.trans hprod).trans_eq (by dsimp [lam]; ring)
  exact ⟨hlam_pos, ⟨isGBessel_perturbedPartnerGFrame hΛ hu hpert hμ, hΓ.isGBessel, hop⟩,
    gMultiplierCLM_perturbedPartnerGFrame hΛ hu hpert hμ⟩

/-- Existence of a multiplier-preserving g-Bessel partner perturbation: if `Λ` is an `(AΛ, BΛ)`-
g-frame, `Γ` is a g-frame, `u` is semi-normalized, and `Λ'` is a `μ`-perturbation of `Λ` with
`μ < √AΛ`, then there exist a g-Bessel family `Γ'` and `lam > 0` such that `Γ'` is a `(lam * μ)`-
perturbation of `Γ` and `gMultiplierCLM (diagSymbolCLM u) Λ' Γ' =
gMultiplierCLM (diagSymbolCLM u) Λ Γ`. -/
theorem exists_isGPerturbation_gMultiplierCLM_eq {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hΓ : IsGFrame Γ)
    (hu : IsSemiNormalizedSymbol u) (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    ∃ (Γ' : ∀ i : ι, H →L[𝕜] K i) (lam : ℝ),
      0 < lam ∧ IsGBessel Γ' ∧ IsGPerturbation Γ' Γ (lam * μ) ∧
        gMultiplierCLM (diagSymbolCLM u) Λ' Γ' = gMultiplierCLM (diagSymbolCLM u) Λ Γ := by
  obtain ⟨AΓ, BΓ, hΓb⟩ := isGFrame_iff.mp hΓ
  let M : ℝ := max ‖diagSymbolCLM (invSymbolFamily u)‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hab : M⁻¹ ≤ max ‖diagSymbolCLM u‖ 1 :=
    (inv_le_one_of_one_le₀ (le_max_right _ _)).trans (le_max_right _ _)
  have hlow : ∀ c : lp K 2, M⁻¹ * ‖c‖ ≤ ‖diagSymbolCLM u c‖ := fun c ↦ by
    have hc : diagSymbolCLM (invSymbolFamily u) (diagSymbolCLM u c) = c :=
      DFunLike.congr_fun (diagSymbolCLM_invSymbolFamily_comp hu) c
    exact (inv_mul_le_iff₀ hM_pos).mpr <| (congr_arg norm hc.symm).le.trans <|
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨hlam_pos, hpertΓ, hMeq⟩ := isGPerturbation_perturbedPartnerGFrame_of_bounds hΛ hΓb hu
    hpert hμ (inv_pos.mpr hM_pos) hab hlow (le_max_left _ _)
  exact ⟨perturbedPartnerGFrame u Λ Λ' Γ, _, hlam_pos, hpertΓ.isGBessel_left, hpertΓ, hMeq⟩

/-- Optimal-bound specialization of `exists_isGPerturbation_gMultiplierCLM_eq` on a nontrivial
Hilbert space `H` assuming only `IsGFrame Λ` and `μ < √(optimalLowerGFrameBound Λ)`. -/
theorem exists_isGPerturbation_gMultiplierCLM_eq_of_optimalLowerGFrameBound [Nontrivial H]
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {μ : ℝ}
    (hΛ : IsGFrame Λ) (hΓ : IsGFrame Γ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt (optimalLowerGFrameBound Λ)) :
    ∃ (Γ' : ∀ i : ι, H →L[𝕜] K i) (lam : ℝ),
      0 < lam ∧ IsGBessel Γ' ∧ IsGPerturbation Γ' Γ (lam * μ) ∧
        gMultiplierCLM (diagSymbolCLM u) Λ' Γ' = gMultiplierCLM (diagSymbolCLM u) Λ Γ :=
  exists_isGPerturbation_gMultiplierCLM_eq (isGFrameWithBounds_optimalBounds hΛ) hΓ hu hpert hμ

/-- Best-approximation inequality in synthesis-operator norm: for every family `Γ''` satisfying
`gMultiplierCLM (diagSymbolCLM u) Λ' Γ'' = gMultiplierCLM (diagSymbolCLM u) Λ Γ`,
`perturbedPartnerGFrame u Λ Λ' Γ` minimizes `‖gSynthesisCLM Γ'' - gSynthesisCLM Γ‖`. -/
theorem opNorm_gSynthesisCLM_perturbedPartnerGFrame_sub_le {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ Γ'' : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ)
    (hMeq : gMultiplierCLM (diagSymbolCLM u) Λ' Γ'' = gMultiplierCLM (diagSymbolCLM u) Λ Γ) :
    ‖gSynthesisCLM (perturbedPartnerGFrame u Λ Λ' Γ) - gSynthesisCLM Γ‖ ≤
      ‖gSynthesisCLM Γ'' - gSynthesisCLM Γ‖ := by
  let Θ' : ∀ i : ι, H →L[𝕜] K i := symbolComp (fun j ↦ (u j).adjoint) Λ'
  have hΘ' : IsGFrame Θ' := isGFrame_symbolComp_adjoint_of_perturbation hΛ hu hpert hμ
  let Porth : lp K 2 →L[𝕜] lp K 2 :=
    (LinearMap.ker (gSynthesisCLM Θ').toLinearMap)ᗮ.starProjection
  have hPorth : Porth = (gAnalysisCLM Θ').comp (gSynthesisCLM (canonicalDualGFrame Θ')) :=
    starProjection_ker_orthogonal_gSynthesisCLM hΘ'
  have h1 : (gSynthesisCLM Γ'').comp Porth =
      (gSynthesisCLM Γ).comp ((diagSymbolCLM u).adjoint.comp
        ((gAnalysisCLM Λ).comp (gSynthesisCLM (canonicalDualGFrame Θ')))) := by
    have hmix : (gSynthesisCLM Γ'').comp (gAnalysisCLM Θ') =
        (gMultiplierCLM (diagSymbolCLM u) Λ Γ).adjoint := by
      have hleft : gMixedFrameCLM Θ' Γ'' = gMultiplierCLM (diagSymbolCLM u) Λ Γ := by
        rw [← gMultiplierCLM_diagSymbolCLM_eq_gMixedFrameCLM_left hu.isUniformlyBoundedFamily
          hpert.isGBessel_left Γ'', hMeq]
      have hadj := congr_arg ContinuousLinearMap.adjoint hleft
      rwa [adjoint_gMixedFrameCLM, gMixedFrameCLM_def] at hadj
    rw [hPorth, ← ContinuousLinearMap.comp_assoc, hmix, adjoint_gMultiplierCLM, gMultiplierCLM_def,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  have h2 : (gSynthesisCLM Γ).comp Porth =
      (gSynthesisCLM Γ).comp ((diagSymbolCLM u).adjoint.comp
        ((gAnalysisCLM Λ').comp (gSynthesisCLM (canonicalDualGFrame Θ')))) := by
    rw [hPorth, gAnalysisCLM_symbolComp hu.isUniformlyBoundedFamily.adjoint hpert.isGBessel_left,
      ← adjoint_diagSymbolCLM, ContinuousLinearMap.comp_assoc]
  have hproj : (gSynthesisCLM Γ'' - gSynthesisCLM Γ).comp Porth =
      gSynthesisCLM (perturbedPartnerGFrame u Λ Λ' Γ) - gSynthesisCLM Γ := by
    rw [ContinuousLinearMap.sub_comp, h1, h2, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
      ← gSynthesisCLM_perturbedPartnerGFrame_sub hΛ hu hpert hμ]
  rw [← hproj]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c ↦ ?_
  calc ‖(gSynthesisCLM Γ'' - gSynthesisCLM Γ) (Porth c)‖
      ≤ ‖gSynthesisCLM Γ'' - gSynthesisCLM Γ‖ * ‖Porth c‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖gSynthesisCLM Γ'' - gSynthesisCLM Γ‖ * ‖c‖ :=
          mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ c) (norm_nonneg _)

/-- When `gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible, `perturbedPartnerGFrame u Λ Λ' Γ` is
a g-frame. -/
theorem isGFrame_perturbedPartnerGFrame {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hu : IsSemiNormalizedSymbol u)
    (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ))
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    IsGFrame (perturbedPartnerGFrame u Λ Λ' Γ) := by
  have hMeq := gMultiplierCLM_perturbedPartnerGFrame (Γ := Γ) hΛ hu hpert hμ
  exact (isGFrame_of_isUnit_gMultiplierCLM hpert.isGBessel_left
    (isGBessel_perturbedPartnerGFrame hΛ hu hpert hμ) (hMeq.symm ▸ hM)).2

/-- Full best-approximation theorem for `perturbedPartnerGFrame`: when `Λ` and `Γ` are g-frames,
`u` is semi-normalized, `gMultiplierCLM (diagSymbolCLM u) Λ Γ` is invertible, and `Λ'` is a
`μ`-perturbation of `Λ` with `μ < √AΛ`, `perturbedPartnerGFrame u Λ Λ' Γ` is a g-frame preserving
the multiplier, satisfies the explicit `(lam * μ)`-perturbation bound for any symbol bounds
`0 < a ≤ b`, and minimizes `‖gSynthesisCLM Γ'' - gSynthesisCLM Γ‖` over all g-Bessel (and hence all
g-frame) partners `Γ''` preserving the multiplier. -/
theorem perturbedPartnerGFrame_isBestApproximation {u : ∀ i : ι, K i →L[𝕜] K i}
    {Λ Λ' Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ AΓ BΓ μ : ℝ}
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hΓ : IsGFrameWithBounds Γ AΓ BΓ)
    (hu : IsSemiNormalizedSymbol u) (hM : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ))
    (hpert : IsGPerturbation Λ' Λ μ) (hμ : μ < Real.sqrt AΛ) :
    IsGFrame (perturbedPartnerGFrame u Λ Λ' Γ) ∧
      gMultiplierCLM (diagSymbolCLM u) Λ' (perturbedPartnerGFrame u Λ Λ' Γ) =
        gMultiplierCLM (diagSymbolCLM u) Λ Γ ∧
      (∀ {a b : ℝ}, 0 < a → a ≤ b →
        (∀ c : lp K 2, a * ‖c‖ ≤ ‖diagSymbolCLM u c‖) → ‖diagSymbolCLM u‖ ≤ b →
        IsGPerturbation (perturbedPartnerGFrame u Λ Λ' Γ) Γ
          ((b * Real.sqrt BΓ / (a * (Real.sqrt AΛ - μ))) * μ)) ∧
      (∀ Γ'' : ∀ i : ι, H →L[𝕜] K i, IsGBessel Γ'' →
        gMultiplierCLM (diagSymbolCLM u) Λ' Γ'' = gMultiplierCLM (diagSymbolCLM u) Λ Γ →
        ‖gSynthesisCLM (perturbedPartnerGFrame u Λ Λ' Γ) - gSynthesisCLM Γ‖ ≤
          ‖gSynthesisCLM Γ'' - gSynthesisCLM Γ‖) :=
  ⟨isGFrame_perturbedPartnerGFrame hΛ hu hM hpert hμ,
    gMultiplierCLM_perturbedPartnerGFrame hΛ hu hpert hμ,
    fun ha hab hlow hupp ↦
      (isGPerturbation_perturbedPartnerGFrame_of_bounds hΛ hΓ hu hpert hμ ha hab hlow hupp).2.1,
    fun _ _ hMeq ↦
      opNorm_gSynthesisCLM_perturbedPartnerGFrame_sub_le hΛ hu hpert hμ hMeq⟩

end PerturbedPartner

/-! ### 2b. Counterexamples on `{0, 1} ⊂ ℤ` to Unedited Partner Display Formulas -/

section DisplayCounterexamples

private noncomputable def scalarEndoUnits {c : ℂ} (hc : c ≠ 0) : (ℂ →L[ℂ] ℂ)ˣ where
  val := c • ContinuousLinearMap.id ℂ ℂ
  inv := c⁻¹ • ContinuousLinearMap.id ℂ ℂ
  val_inv := by
    ext; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, one_apply_eq_self, mul_one]
    exact mul_inv_cancel₀ hc
  inv_val := by
    ext; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, one_apply_eq_self, mul_one]
    exact inv_mul_cancel₀ hc

private lemma adjoint_ofReal_smul_id (r : ℝ) :
    ((r : ℂ) • ContinuousLinearMap.id ℂ ℂ).adjoint = (r : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_id, RCLike.star_def, Complex.conj_ofReal]

private lemma isSemiNormalizedSymbol_const_smul {ι : Type*} {c : ℂ} (hc : c ≠ 0) :
    IsSemiNormalizedSymbol (fun _ : ι ↦ c • ContinuousLinearMap.id ℂ ℂ) := by
  have hub : IsUniformlyBoundedFamily (fun _ : ι ↦ c • ContinuousLinearMap.id ℂ ℂ) :=
    isUniformlyBoundedFamily_id.smul c
  rw [isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM hub]
  have hdiag : diagSymbolCLM (fun _ : ι ↦ c • ContinuousLinearMap.id ℂ ℂ) =
      c • ContinuousLinearMap.id ℂ (lp (fun _ : ι ↦ ℂ) 2) := by
    ext v i; rw [diagSymbolCLM_apply hub]; simp
  rw [hdiag]
  refine ⟨⟨c • ContinuousLinearMap.id ℂ _, c⁻¹ • ContinuousLinearMap.id ℂ _, ?_, ?_⟩, rfl⟩
  · ext v i; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · ext v i; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private abbrev TwoIntIdx : Type := {z : ℤ // z ∈ ({0, 1} : Finset ℤ)}

private def twoIntZero : TwoIntIdx := ⟨0, by decide⟩
private def twoIntOne : TwoIntIdx := ⟨1, by decide⟩
private lemma twoIntZero_ne_one : twoIntZero ≠ twoIntOne := by decide
private lemma twoIntIdx_cases (i : TwoIntIdx) : i = twoIntZero ∨ i = twoIntOne := by
  revert i; decide

private lemma tsum_twoIntIdx {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : TwoIntIdx → α) : (∑' i : TwoIntIdx, f i) = f twoIntZero + f twoIntOne := by
  have huniv : (Finset.univ : Finset TwoIntIdx) = {twoIntZero, twoIntOne} := by decide
  rw [tsum_fintype, huniv, Finset.sum_pair twoIntZero_ne_one]

private noncomputable def twoIntScalarGFamily (c₀ c₁ : ℂ) : TwoIntIdx → (ℂ →L[ℂ] ℂ) :=
  scalarGFamily ℂ (fun i ↦ if i = twoIntZero then c₀ else c₁)

private lemma isGBessel_twoIntScalarGFamily (c₀ c₁ : ℂ) :
    IsGBessel (twoIntScalarGFamily c₀ c₁) :=
  isGBessel_iff.mpr ⟨‖c₀‖ ^ 2 + ‖c₁‖ ^ 2, isGBesselWithBound_iff.mpr
    ⟨by positivity, fun x ↦ ⟨Summable.of_finite, by
      rw [tsum_twoIntIdx]
      simp only [twoIntScalarGFamily, scalarGFamily_apply, ↓reduceIte, twoIntZero_ne_one.symm,
        RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_pow]
      linarith⟩⟩⟩

private lemma isGFrameWithBounds_twoIntScalarGFamily {c₀ c₁ : ℂ} {A : ℝ}
    (hA : A = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) (hpos : 0 < A) :
    IsGFrameWithBounds (twoIntScalarGFamily c₀ c₁) A A := by
  rw [isGFrameWithBounds_iff]
  refine ⟨hpos, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩ <;> {
    rw [tsum_twoIntIdx]
    simp only [twoIntScalarGFamily, scalarGFamily_apply, ↓reduceIte, twoIntZero_ne_one.symm,
      RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_pow]
    rw [hA]; linarith }

private lemma gFrameCLM_twoIntScalarGFamily_zero {c₀ : ℂ} {A : ℂ}
    (hA : ((‖c₀‖ ^ 2 : ℝ) : ℂ) = A) :
    gFrameCLM (twoIntScalarGFamily c₀ 0) = A • ContinuousLinearMap.id ℂ ℂ := by
  ext
  have hs := hasSum_gFrameCLM (isGBessel_twoIntScalarGFamily c₀ 0) 1
  rw [← hs.tsum_eq, tsum_twoIntIdx]
  simp only [twoIntScalarGFamily, scalarGFamily_apply, adjoint_scalarGFamily_apply, ↓reduceIte,
    twoIntZero_ne_one.symm, RCLike.inner_apply, smul_eq_mul, map_zero, mul_zero, add_zero, one_mul]
  rw [mul_comm, Complex.mul_conj', ← hA, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_one]
  norm_cast

private lemma gMultiplierCLM_twoInt_const_smul (a c₀ c₁ d₀ d₁ : ℂ) :
    gMultiplierCLM (diagSymbolCLM (fun _ : TwoIntIdx ↦ a • ContinuousLinearMap.id ℂ ℂ))
      (twoIntScalarGFamily c₀ c₁) (twoIntScalarGFamily d₀ d₁) =
      (a * star d₀ * c₀ + a * star d₁ * c₁) • ContinuousLinearMap.id ℂ ℂ := by
  ext
  have hs := hasSum_gMultiplierCLM_diagSymbolCLM (isUniformlyBoundedFamily_id.smul a)
    (isGBessel_twoIntScalarGFamily c₀ c₁) (isGBessel_twoIntScalarGFamily d₀ d₁) 1
  rw [← hs.tsum_eq, tsum_twoIntIdx]
  simp [twoIntScalarGFamily, twoIntZero_ne_one.symm, RCLike.star_def, mul_assoc]

private lemma starProjection_ker_twoInt_zero {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (d₁ : ℂ) :
    (LinearMap.ker (gSynthesisCLM (twoIntScalarGFamily c₀ 0)).toLinearMap).starProjection
      (gAnalysisCLM (twoIntScalarGFamily d₁ 0) 1) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff]
  have heq : gAnalysisCLM (twoIntScalarGFamily d₁ 0) 1 =
      (star d₁ / star c₀) • gAnalysisCLM (twoIntScalarGFamily c₀ 0) 1 := by
    ext i
    rw [lp.coeFn_smul, Pi.smul_apply, gAnalysisCLM_apply (isGBessel_twoIntScalarGFamily d₁ 0),
      gAnalysisCLM_apply (isGBessel_twoIntScalarGFamily c₀ 0)]
    rcases twoIntIdx_cases i with rfl | rfl
    · simp only [twoIntScalarGFamily, scalarGFamily_apply, ↓reduceIte, RCLike.inner_apply,
        one_mul, RCLike.star_def, smul_eq_mul]
      exact (div_mul_cancel₀ _ (star_ne_zero.mpr hc₀)).symm
    · simp [twoIntScalarGFamily, twoIntZero_ne_one.symm]
  rw [heq, Submodule.mem_orthogonal]
  intro k hk
  have hk0 : gSynthesisCLM (twoIntScalarGFamily c₀ 0) k = 0 := hk
  rw [inner_smul_right, ← inner_gSynthesisCLM_left, hk0, inner_zero_left, mul_zero]

private lemma isGPerturbation_twoInt_second_coord (c₀ c₁ : ℂ) :
    IsGPerturbation (twoIntScalarGFamily c₀ c₁) (twoIntScalarGFamily c₀ 0) ‖c₁‖ := by
  let Λ := twoIntScalarGFamily c₀ 0
  let Λ' := twoIntScalarGFamily c₀ c₁
  have hsum : Summable (fun i : TwoIntIdx ↦ ‖Λ i - Λ' i‖ ^ 2) := Summable.of_finite
  have htsum : (∑' i : TwoIntIdx, ‖Λ i - Λ' i‖ ^ 2) ≤ ‖c₁‖ ^ 2 := by
    rw [tsum_twoIntIdx]
    have h0 : Λ twoIntZero - Λ' twoIntZero = 0 := by ext; simp [Λ, Λ', twoIntScalarGFamily]
    have h1 : ‖Λ twoIntOne - Λ' twoIntOne‖ ≤ ‖c₁‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c₁) fun x ↦ ?_
      simp [Λ, Λ', twoIntScalarGFamily, twoIntZero_ne_one.symm, mul_comm]
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_add]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact (isGPerturbation_of_summable_opNorm_sq_sub (isGBessel_twoIntScalarGFamily c₀ 0)
    hsum).2.mono ((Real.sqrt_le_sqrt htsum).trans_eq (Real.sqrt_sq (norm_nonneg c₁)))

/-- Concrete counterexamples on `H = ℂ` indexed by `{0, 1} ⊂ ℤ` with fiber `K i = ℂ` satisfying
all standing and local g-frame perturbation assumptions:
1. Using unprimed $U\Lambda$ in place of $U\Lambda'$ (even when $u_i = \mathrm{id}$) yields
   $M_{U, \Lambda', \Gamma'_{\mathrm{unprimed}}} \neq M_{U, \Lambda, \Gamma}$.
2. Using $u_i^{-1}$ in place of $u_i^*$ (even when $\Lambda' = \Lambda$ and $\mu = 0$) yields
   $M_{U, \Lambda', \Gamma'_{\mathrm{inv}}} \neq M_{U, \Lambda, \Gamma}$ and fails
   `IsGPerturbation Γ'_inv Γ 0`.
3. Omitting parentheses in $b\sqrt{B_\Gamma} / (a\sqrt{A_\Lambda} - \mu)$ produces a negative
   denominator $a\sqrt{A_\Lambda} - \mu < 0$ for valid symbol and frame bounds, violating
   nonnegativity of `IsGPerturbation`, whereas $a(\sqrt{A_\Lambda} - \mu) > 0$ yields a valid
   perturbation bound. -/
theorem exists_counterexample_thm33_display_typos :
    let ι := {z : ℤ // z ∈ ({0, 1} : Finset ℤ)}
    (∃ (u : ι → (ℂ →L[ℂ] ℂ)) (Λ Λ' Γ : ι → (ℂ →L[ℂ] ℂ)),
      IsSemiNormalizedSymbol u ∧ IsGFrameWithBounds Λ 4 4 ∧ IsGFrameWithBounds Γ 1 1 ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
      IsGPerturbation Λ' Λ 1 ∧ (1 : ℝ) < Real.sqrt 4 ∧
      let Θ := symbolComp (fun j ↦ (u j).adjoint) Λ
      let Γ'_unprimed : ι → (ℂ →L[ℂ] ℂ) := fun i ↦
        (invSymbolFamily u i).comp ((Λ' i).comp ((Ring.inverse (gFrameCLM Θ)).comp
          (gMultiplierCLM (diagSymbolCLM u) Λ Γ))) +
        (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i).comp
          ((LinearMap.ker (gSynthesisCLM Θ).toLinearMap).starProjection.comp (gAnalysisCLM Γ))
      gMultiplierCLM (diagSymbolCLM u) Λ' Γ'_unprimed ≠
        gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
    (∃ (u : ι → (ℂ →L[ℂ] ℂ)) (Λ Γ : ι → (ℂ →L[ℂ] ℂ)),
      IsSemiNormalizedSymbol u ∧ IsGFrameWithBounds Λ 1 1 ∧ IsGFrameWithBounds Γ 1 1 ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
      IsGPerturbation Λ Λ 0 ∧ (0 : ℝ) < Real.sqrt 1 ∧
      let Θ' := symbolComp (fun j ↦ (u j).adjoint) Λ
      let Γ'_inv : ι → (ℂ →L[ℂ] ℂ) := fun i ↦
        (invSymbolFamily u i).comp ((Λ i).comp ((Ring.inverse (gFrameCLM Θ')).comp
          (gMultiplierCLM (diagSymbolCLM u) Λ Γ))) +
        (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i).comp
          ((LinearMap.ker (gSynthesisCLM Θ').toLinearMap).starProjection.comp (gAnalysisCLM Γ))
      gMultiplierCLM (diagSymbolCLM u) Λ Γ'_inv ≠ gMultiplierCLM (diagSymbolCLM u) Λ Γ ∧
        ¬ IsGPerturbation Γ'_inv Γ 0) ∧
    (∃ (u : ι → (ℂ →L[ℂ] ℂ)) (Λ Λ' Γ : ι → (ℂ →L[ℂ] ℂ)) (a b AΛ BΓ μ : ℝ),
      0 < a ∧ a ≤ b ∧ (∀ c : lp (fun _ : ι ↦ ℂ) 2, a * ‖c‖ ≤ ‖diagSymbolCLM u c‖) ∧
      ‖diagSymbolCLM u‖ ≤ b ∧ IsSemiNormalizedSymbol u ∧
      IsGFrameWithBounds Λ AΛ AΛ ∧ IsGFrameWithBounds Γ BΓ BΓ ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧
      IsGPerturbation Λ' Λ μ ∧ μ < Real.sqrt AΛ ∧
      a * Real.sqrt AΛ - μ < 0 ∧ 0 < a * (Real.sqrt AΛ - μ) ∧
      ¬ IsGPerturbation (perturbedPartnerGFrame u Λ Λ' Γ) Γ
          ((b * Real.sqrt BΓ / (a * Real.sqrt AΛ - μ)) * μ) ∧
      IsGPerturbation (perturbedPartnerGFrame u Λ Λ' Γ) Γ
        ((b * Real.sqrt BΓ / (a * (Real.sqrt AΛ - μ))) * μ)) := by
  refine ⟨?_, ?_, ?_⟩
  · let u : TwoIntIdx → (ℂ →L[ℂ] ℂ) := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let Λ : TwoIntIdx → (ℂ →L[ℂ] ℂ) := twoIntScalarGFamily 2 0
    let Γ : TwoIntIdx → (ℂ →L[ℂ] ℂ) := twoIntScalarGFamily 1 0
    let Λ' : TwoIntIdx → (ℂ →L[ℂ] ℂ) := twoIntScalarGFamily 2 1
    have hu : IsSemiNormalizedSymbol u := by
      simpa [u] using isSemiNormalizedSymbol_const_smul (ι := TwoIntIdx) one_ne_zero
    have hΛ : IsGFrameWithBounds Λ 4 4 := isGFrameWithBounds_twoIntScalarGFamily (by norm_num)
      (by norm_num)
    have hΓ : IsGFrameWithBounds Γ 1 1 := isGFrameWithBounds_twoIntScalarGFamily (by norm_num)
      (by norm_num)
    have hM_eq : gMultiplierCLM (diagSymbolCLM u) Λ Γ = (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      simpa [u, Λ, Γ] using gMultiplierCLM_twoInt_const_smul 1 2 0 1 0
    have hM_unit : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) :=
      hM_eq ▸ ⟨scalarEndoUnits (by norm_num), rfl⟩
    have hpert : IsGPerturbation Λ' Λ 1 := by
      simpa [Λ, Λ'] using isGPerturbation_twoInt_second_coord 2 1
    have hsqrt4 : (1 : ℝ) < Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    refine ⟨u, Λ, Λ', Γ, hu, hΛ, hΓ, hM_unit, hpert, hsqrt4, ?_⟩
    intro Θ Γ'_unprimed hcontra
    have hΘ_eq : Θ = Λ := by funext i; ext; simp [Θ, u, ContinuousLinearMap.adjoint_id]
    have hSΛ_inv : Ring.inverse (gFrameCLM Λ) = (4⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      rw [gFrameCLM_twoIntScalarGFamily_zero (A := 4) (by norm_num)]
      exact Ring.inverse_unit (scalarEndoUnits (by norm_num))
    have hinv_u : ∀ i : TwoIntIdx, invSymbolFamily u i = ContinuousLinearMap.id ℂ ℂ := fun i ↦ by
      rw [invSymbolFamily_def]; exact Ring.inverse_one _
    have hΓ'_eq : Γ'_unprimed = twoIntScalarGFamily 1 (2⁻¹ : ℂ) := by
      funext i; ext; dsimp [Γ'_unprimed]
      rw [hΘ_eq, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, starProjection_ker_twoInt_zero (by norm_num) 1,
        map_zero, add_zero, hinv_u i, hM_eq, hSΛ_inv]
      rcases twoIntIdx_cases i with rfl | rfl <;>
        simp [Λ', twoIntScalarGFamily, twoIntZero_ne_one.symm, map_ofNat] <;> norm_num
    have hval1 : gMultiplierCLM (diagSymbolCLM u) Λ' Γ'_unprimed =
        (5 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      rw [hΓ'_eq]; simpa [u, Λ'] using (gMultiplierCLM_twoInt_const_smul 1 2 1 1 (2⁻¹ : ℂ)).trans
        (by congr 1; simp; norm_num)
    have heq1 := DFunLike.congr_fun hcontra 1
    rw [hval1, hM_eq] at heq1; simp at heq1; norm_num at heq1
  · let u : TwoIntIdx → (ℂ →L[ℂ] ℂ) := fun _ ↦ (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
    let Λ : TwoIntIdx → (ℂ →L[ℂ] ℂ) := twoIntScalarGFamily 1 0
    have hu : IsSemiNormalizedSymbol u := isSemiNormalizedSymbol_const_smul (by norm_num)
    have hΛ : IsGFrameWithBounds Λ 1 1 :=
      isGFrameWithBounds_twoIntScalarGFamily (by norm_num) (by norm_num)
    have hM_eq : gMultiplierCLM (diagSymbolCLM u) Λ Λ = (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      simpa [u, Λ] using gMultiplierCLM_twoInt_const_smul 2 1 0 1 0
    have hM_unit : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Λ) := by
      rw [hM_eq]; exact ⟨scalarEndoUnits (by norm_num), rfl⟩
    refine ⟨u, Λ, Λ, hu, hΛ, hΛ, hM_unit, IsGPerturbation.refl hΛ.isGBessel,
      by rw [Real.sqrt_one]; norm_num, ?_⟩
    intro Θ' Γ'_inv
    have hΘ'_eq : Θ' = twoIntScalarGFamily 2 0 := by
      funext i; ext
      have hadj2 : (u i).adjoint = (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
        simpa [u] using adjoint_ofReal_smul_id 2
      rcases twoIntIdx_cases i with rfl | rfl <;>
        simp [Θ', hadj2, Λ, twoIntScalarGFamily, twoIntZero_ne_one.symm, map_ofNat]
    have hSΘ' : Ring.inverse (gFrameCLM Θ') = (4⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      rw [hΘ'_eq, gFrameCLM_twoIntScalarGFamily_zero (A := 4) (by norm_num)]
      exact Ring.inverse_unit (scalarEndoUnits (by norm_num))
    have hinv_u : ∀ i : TwoIntIdx,
        invSymbolFamily u i = (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := fun i ↦ by
      rw [invSymbolFamily_def]; exact Ring.inverse_unit (scalarEndoUnits (c := 2) (by norm_num))
    have hΓ'_eq : Γ'_inv = twoIntScalarGFamily (4⁻¹ : ℂ) 0 := by
      funext i; ext; dsimp [Γ'_inv]
      rw [hΘ'_eq, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, starProjection_ker_twoInt_zero (by norm_num) 1,
        map_zero, add_zero, ← hΘ'_eq, hinv_u i, hM_eq, hSΘ']
      rcases twoIntIdx_cases i with rfl | rfl <;>
        simp [Λ, twoIntScalarGFamily, twoIntZero_ne_one.symm, map_ofNat]; norm_num
    refine ⟨?_, ?_⟩
    · intro hcontra
      have hval1 : gMultiplierCLM (diagSymbolCLM u) Λ Γ'_inv =
          (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
        rw [hΓ'_eq]; simpa [u, Λ] using (gMultiplierCLM_twoInt_const_smul 2 1 0 (4⁻¹ : ℂ) 0).trans
          (by congr 1; simp; norm_num)
      have heq1 := DFunLike.congr_fun hcontra 1
      rw [hval1, hM_eq] at heq1; simp at heq1; norm_num at heq1
    · intro hp0
      have hzero_op : gAnalysisCLM Λ - gAnalysisCLM Γ'_inv = 0 :=
        norm_le_zero_iff.mp hp0.opNorm_gAnalysisCLM_sub_le
      have hcoord := congr_arg (fun c : lp (fun _ : TwoIntIdx ↦ ℂ) 2 ↦ c twoIntZero)
        (DFunLike.congr_fun hzero_op 1)
      have hB_inv : IsGBessel Γ'_inv := hp0.isGBessel_left
      simp only [sub_apply, zero_apply, lp.coeFn_sub, lp.coeFn_zero, Pi.sub_apply, Pi.zero_apply,
        gAnalysisCLM_apply hΛ.isGBessel, gAnalysisCLM_apply hB_inv, sub_eq_zero] at hcoord
      rw [hΓ'_eq] at hcoord
      simp [Λ, twoIntScalarGFamily, map_ofNat] at hcoord
  · -- Part 3: parenthesization a * (√AΛ - μ) vs a * √AΛ - μ (a = 1/4, b = AΛ = BΓ = 1, μ = 1/2)
    let u : TwoIntIdx → (ℂ →L[ℂ] ℂ) := fun _ ↦ (4⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ
    let Λ : TwoIntIdx → (ℂ →L[ℂ] ℂ) := twoIntScalarGFamily 1 0
    let Λ' : TwoIntIdx → (ℂ →L[ℂ] ℂ) := twoIntScalarGFamily 1 (2⁻¹ : ℂ)
    have hu_ub : IsUniformlyBoundedFamily u := isUniformlyBoundedFamily_id.smul (4⁻¹ : ℂ)
    have hdiag_u : diagSymbolCLM u = (4⁻¹ : ℂ) • ContinuousLinearMap.id ℂ _ := by
      ext c i; rw [diagSymbolCLM_apply hu_ub]; simp [u]
    have hu : IsSemiNormalizedSymbol u := isSemiNormalizedSymbol_const_smul (by norm_num)
    have hlow : ∀ c : lp (fun _ : TwoIntIdx ↦ ℂ) 2, (1 / 4 : ℝ) * ‖c‖ ≤ ‖diagSymbolCLM u c‖ := by
      intro c; rw [hdiag_u]; simp [norm_smul]
    have hupp : ‖diagSymbolCLM u‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
      rw [hdiag_u, smul_apply, ContinuousLinearMap.id_apply, norm_smul]
      norm_num; linarith [norm_nonneg c]
    have hΛ : IsGFrameWithBounds Λ 1 1 :=
      isGFrameWithBounds_twoIntScalarGFamily (by norm_num) (by norm_num)
    have hM_unit : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Λ) := by
      have hM_eq : gMultiplierCLM (diagSymbolCLM u) Λ Λ =
          (4⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
        simpa [u, Λ] using gMultiplierCLM_twoInt_const_smul (4⁻¹ : ℂ) 1 0 1 0
      rw [hM_eq]; exact ⟨scalarEndoUnits (by norm_num), rfl⟩
    have hpert : IsGPerturbation Λ' Λ (1 / 2) := by
      simpa [Λ, Λ'] using isGPerturbation_twoInt_second_coord 1 (2⁻¹ : ℂ)
    have hμ_lt : (1 / 2 : ℝ) < Real.sqrt 1 := by rw [Real.sqrt_one]; norm_num
    refine ⟨u, Λ, Λ', Λ, 1 / 4, 1, 1, 1, 1 / 2, by norm_num, by norm_num, hlow, hupp, hu, hΛ, hΛ,
      hM_unit, hpert, hμ_lt, by rw [Real.sqrt_one]; norm_num, by rw [Real.sqrt_one]; norm_num,
      ?_, ?_⟩
    · intro hbad; have hnn := hbad.nonneg; rw [Real.sqrt_one] at hnn; norm_num at hnn
    · exact (isGPerturbation_perturbedPartnerGFrame_of_bounds hΛ hΛ hu hpert hμ_lt
        (by norm_num) (by norm_num) hlow hupp).2.1

end DisplayCounterexamples

/-! ### 3. Dual-Perturbation Multiplier Invertibility Criterion -/

section DualPerturbation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]

/-- Operator-norm proximity bound `‖1 - gMultiplierCLM (diagSymbolCLM u) Γ Λd‖ ≤ μ` for a dual
g-frame pair `(Λ, Λd)`, a g-Bessel sequence `Γ`, and a uniformly bounded symbol `u` when
`μ = ∑' i, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖` converges. -/
theorem opNorm_one_sub_gMultiplierCLM_le_of_dual_perturbation
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Λd Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hdual : IsDualGFramePair Λ Λd)
    (hΓ : IsGBessel Γ)
    (hsum : Summable (fun i : ι ↦ ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖)) :
    ‖(1 : H →L[𝕜] H) - gMultiplierCLM (diagSymbolCLM u) Γ Λd‖ ≤
      ∑' i : ι, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖ := by
  let μ : ℝ := ∑' i : ι, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖
  have hμ_nonneg : 0 ≤ μ := tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hμ_nonneg fun x ↦ ?_
  have hs_id : HasSum (fun i : ι ↦ (Λ i).adjoint (Λd i x)) x := hdual.hasSum_right x
  have hs_M : HasSum (fun i : ι ↦ (Γ i).adjoint (u i (Λd i x)))
      (gMultiplierCLM (diagSymbolCLM u) Γ Λd x) :=
    hasSum_gMultiplierCLM_diagSymbolCLM hu hΓ hdual.isGFrame_right.isGBessel x
  have hs_sub : HasSum
      (fun i : ι ↦ (Λ i - (u i).adjoint.comp (Γ i)).adjoint (Λd i x))
      (((1 : H →L[𝕜] H) - gMultiplierCLM (diagSymbolCLM u) Γ Λd) x) := by
    have hterm : (fun i : ι ↦ (Λ i).adjoint (Λd i x) - (Γ i).adjoint (u i (Λd i x))) =
        fun i : ι ↦ (Λ i - (u i).adjoint.comp (Γ i)).adjoint (Λd i x) := by
      funext i
      rw [map_sub, sub_apply, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply]
    simpa [hterm] using hs_id.sub hs_M
  have hs_maj : HasSum (fun i : ι ↦ (‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) * ‖x‖)
      (μ * ‖x‖) := hsum.hasSum.mul_right ‖x‖
  have hterm_le : ∀ i : ι, ‖(Λ i - (u i).adjoint.comp (Γ i)).adjoint (Λd i x)‖ ≤
      (‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) * ‖x‖ := fun i ↦ by
    calc ‖(Λ i - (u i).adjoint.comp (Γ i)).adjoint (Λd i x)‖
        ≤ ‖(Λ i - (u i).adjoint.comp (Γ i)).adjoint‖ * ‖Λd i x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i x‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ (‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) * ‖x‖ :=
        (mul_le_mul_of_nonneg_left ((Λd i).le_opNorm x) (norm_nonneg _)).trans_eq (by ring)
  exact le_of_tendsto_of_tendsto hs_sub.norm hs_maj
    (Eventually.of_forall fun s ↦ (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ ↦ hterm_le i))

/-- Dual-perturbation g-frame and multiplier invertibility theorem: on a nontrivial Hilbert space
`H`, if `(Λ, Λd)` is a dual g-frame pair with bounds `(AΛ, BΛ)` and `(AΛd, BΛd)`, `u` is uniformly
bounded, `lam := ∑' i, ‖Λ i - Γ i‖ ^ 2` converges, and
`μ := ∑' i, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖ < 1` converges, then `0 < ‖diagSymbolCLM u‖`,
`Γ` is a g-frame with lower bound `(1 - μ) ^ 2 / (‖diagSymbolCLM u‖ ^ 2 * BΛd)` and upper bound
`BΛ * (1 + √lam / √BΛ) ^ 2`, `M = gMultiplierCLM (diagSymbolCLM u) Γ Λd` is invertible, and
`(1 + μ)⁻¹ * ‖x‖ ≤ ‖Ring.inverse M x‖ ≤ (1 - μ)⁻¹ * ‖x‖` for every `x : H`. -/
theorem isGFrameWithBounds_and_isUnit_of_dual_perturbation [Nontrivial H]
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Λd Γ : ∀ i : ι, H →L[𝕜] K i} {AΛ BΛ AΛd BΛd : ℝ}
    (hu : IsUniformlyBoundedFamily u)
    (hΛ : IsGFrameWithBounds Λ AΛ BΛ) (hΛd_bounds : IsGFrameWithBounds Λd AΛd BΛd)
    (hdual : IsDualGFramePair Λ Λd) (h1 : Summable (fun i : ι ↦ ‖Λ i - Γ i‖ ^ 2))
    (h2_sum : Summable (fun i : ι ↦ ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖))
    (h2_lt : (∑' i : ι, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) < 1) :
    let lam := ∑' i : ι, ‖Λ i - Γ i‖ ^ 2
    let μ := ∑' i : ι, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖
    0 < ‖diagSymbolCLM u‖ ∧
      IsGFrameWithBounds Γ ((1 - μ) ^ 2 / (‖diagSymbolCLM u‖ ^ 2 * BΛd))
        (BΛ * (1 + Real.sqrt lam / Real.sqrt BΛ) ^ 2) ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Γ Λd) ∧
      ∀ x : H, (1 + μ)⁻¹ * ‖x‖ ≤ ‖Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Γ Λd) x‖ ∧
        ‖Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Γ Λd) x‖ ≤ (1 - μ)⁻¹ * ‖x‖ := by
  intro lam μ
  have hμ_nonneg : 0 ≤ μ := tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1_sub_pos : 0 < 1 - μ := sub_pos.mpr h2_lt
  have h1_add_pos : 0 < 1 + μ := by linarith
  have hpertΓ : IsGPerturbation Γ Λ (Real.sqrt lam) :=
    (isGPerturbation_of_summable_opNorm_sq_sub hΛ.isGBessel h1).2
  have hupp_eq : (Real.sqrt BΛ + Real.sqrt lam) ^ 2 =
      BΛ * (1 + Real.sqrt lam / Real.sqrt BΛ) ^ 2 := by
    have hsqrt_ne : Real.sqrt BΛ ≠ 0 := (Real.sqrt_pos.mpr hΛ.upper_pos).ne'
    calc (Real.sqrt BΛ + Real.sqrt lam) ^ 2
        = (Real.sqrt BΛ * (1 + Real.sqrt lam / Real.sqrt BΛ)) ^ 2 := by congr 1; field_simp
      _ = BΛ * (1 + Real.sqrt lam / Real.sqrt BΛ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hΛ.upper_pos.le]
  have hΓ_bess : IsGBesselWithBound Γ (BΛ * (1 + Real.sqrt lam / Real.sqrt BΛ) ^ 2) :=
    hupp_eq ▸ hpertΓ.isGBesselWithBound hΛ.isGBesselWithBound
  let M : H →L[𝕜] H := gMultiplierCLM (diagSymbolCLM u) Γ Λd
  let E : H →L[𝕜] H := 1 - M
  have hE_le : ‖E‖ ≤ μ :=
    opNorm_one_sub_gMultiplierCLM_le_of_dual_perturbation hu hdual hΓ_bess.isGBessel h2_sum
  have hM_unit : IsUnit M := by
    rw [← sub_sub_cancel 1 M]; exact isUnit_one_sub_of_norm_lt_one (hE_le.trans_lt h2_lt)
  let Minv : H →L[𝕜] H := Ring.inverse M
  have hM_Minv : ∀ x : H, M (Minv x) = x := fun x ↦
    DFunLike.congr_fun (Ring.mul_inverse_cancel M hM_unit) x
  have hMinv_bounds : ∀ x : H, (1 + μ)⁻¹ * ‖x‖ ≤ ‖Minv x‖ ∧ ‖Minv x‖ ≤ (1 - μ)⁻¹ * ‖x‖ := fun x ↦ by
    have hEy : ‖E (Minv x)‖ ≤ μ * ‖Minv x‖ :=
      (E.le_opNorm (Minv x)).trans (mul_le_mul_of_nonneg_right hE_le (norm_nonneg _))
    have hy_eq : Minv x = x + E (Minv x) := by simp [E, hM_Minv x]
    have hx_eq : x = Minv x - E (Minv x) := by simp [E, hM_Minv x]
    have htri1 : ‖Minv x‖ ≤ ‖x‖ + μ * ‖Minv x‖ :=
      ((congr_arg norm hy_eq).le.trans (norm_add_le _ _)).trans (add_le_add le_rfl hEy)
    have htri2 : ‖x‖ ≤ ‖Minv x‖ + μ * ‖Minv x‖ :=
      ((congr_arg norm hx_eq).le.trans (norm_sub_le _ _)).trans (add_le_add le_rfl hEy)
    exact ⟨(inv_mul_le_iff₀ h1_add_pos).mpr (by linarith),
      (le_inv_mul_iff₀ h1_sub_pos).mpr (by linarith)⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hU_pos : 0 < ‖diagSymbolCLM u‖ := norm_pos_iff.mpr fun hU0 ↦ hx₀ <| by
    have hM0 : M = 0 := by simp [M, gMultiplierCLM_def, hU0]
    have hx0' := hM_Minv x₀; rw [hM0, zero_apply] at hx0'; exact hx0'.symm
  have hden_pos : 0 < ‖diagSymbolCLM u‖ ^ 2 * BΛd :=
    mul_pos (sq_pos_of_pos hU_pos) hΛd_bounds.upper_pos
  have hAΓ_pos : 0 < (1 - μ) ^ 2 / (‖diagSymbolCLM u‖ ^ 2 * BΛd) :=
    div_pos (sq_pos_of_pos h1_sub_pos) hden_pos
  have hlow_Γ : ∀ f : H,
      ((1 - μ) ^ 2 / (‖diagSymbolCLM u‖ ^ 2 * BΛd)) * ‖f‖ ^ 2 ≤ ∑' i : ι, ‖Γ i f‖ ^ 2 := by
    intro f
    by_cases hf : f = 0
    · simp [hf]
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    rw [← norm_gAnalysisCLM_apply_sq hΓ_bess.isGBessel]
    have hre : ‖f‖ ^ 2 =
        RCLike.re ⟪gAnalysisCLM Λd (Minv f), (diagSymbolCLM u).adjoint (gAnalysisCLM Γ f)⟫_𝕜 := by
      calc ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq f).symm
        _ = RCLike.re ⟪M (Minv f), f⟫_𝕜 := by rw [hM_Minv f]
        _ = RCLike.re
              ⟪gAnalysisCLM Λd (Minv f), (diagSymbolCLM u).adjoint (gAnalysisCLM Γ f)⟫_𝕜 := by
              dsimp only [M]
              rw [gMultiplierCLM_apply, inner_gSynthesisCLM_left,
                ContinuousLinearMap.adjoint_inner_right]
    have hf1 : ‖gAnalysisCLM Λd (Minv f)‖ ≤ Real.sqrt BΛd * ((1 - μ)⁻¹ * ‖f‖) :=
      ((gAnalysisCLM Λd).le_opNorm _).trans
        (mul_le_mul hΛd_bounds.isGBesselWithBound.opNorm_gAnalysisCLM_le
          (hMinv_bounds f).2 (norm_nonneg _) (Real.sqrt_nonneg BΛd))
    have hf2 : ‖(diagSymbolCLM u).adjoint (gAnalysisCLM Γ f)‖ ≤
        ‖diagSymbolCLM u‖ * ‖gAnalysisCLM Γ f‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    have hinner : ‖f‖ ^ 2 ≤
        (Real.sqrt BΛd * ((1 - μ)⁻¹ * ‖f‖)) * (‖diagSymbolCLM u‖ * ‖gAnalysisCLM Γ f‖) :=
      (hre ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (mul_le_mul hf1 hf2 (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg BΛd)
          (mul_nonneg (inv_nonneg.mpr h1_sub_pos.le) hf_pos.le)))
    have hcancel : ‖f‖ ≤
        (Real.sqrt BΛd * (1 - μ)⁻¹ * ‖diagSymbolCLM u‖) * ‖gAnalysisCLM Γ f‖ :=
      le_of_mul_le_mul_right ((sq ‖f‖).symm.le.trans (hinner.trans_eq (by ring))) hf_pos
    have hlin : (1 - μ) * ‖f‖ ≤ (‖diagSymbolCLM u‖ * Real.sqrt BΛd) * ‖gAnalysisCLM Γ f‖ :=
      (mul_le_mul_of_nonneg_left hcancel h1_sub_pos.le).trans_eq <| by
        calc (1 - μ) * ((Real.sqrt BΛd * (1 - μ)⁻¹ * ‖diagSymbolCLM u‖) * ‖gAnalysisCLM Γ f‖)
            = ((1 - μ) * (1 - μ)⁻¹) * (‖diagSymbolCLM u‖ * Real.sqrt BΛd) *
                ‖gAnalysisCLM Γ f‖ := by ring
          _ = (‖diagSymbolCLM u‖ * Real.sqrt BΛd) * ‖gAnalysisCLM Γ f‖ := by
                rw [mul_inv_cancel₀ h1_sub_pos.ne', one_mul]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos, ← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg h1_sub_pos.le hf_pos.le) hlin 2).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hΛd_bounds.upper_pos.le]; ring)
  have hAB_Γ : (1 - μ) ^ 2 / (‖diagSymbolCLM u‖ ^ 2 * BΛd) ≤
      BΛ * (1 + Real.sqrt lam / Real.sqrt BΛ) ^ 2 :=
    le_of_mul_le_mul_right ((hlow_Γ x₀).trans (hΓ_bess.tsum_le x₀))
      (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
  exact ⟨hU_pos, isGFrameWithBounds_iff.mpr
      ⟨hAΓ_pos, hAB_Γ, fun f ↦ ⟨hΓ_bess.summable f, hlow_Γ f, hΓ_bess.tsum_le f⟩⟩,
    hM_unit, hMinv_bounds⟩

/-- Bound-free corollary of `isGFrameWithBounds_and_isUnit_of_dual_perturbation` assuming only
`IsDualGFramePair Λ Λd` and `IsUniformlyBoundedFamily u`. -/
theorem isGFrame_and_isUnit_of_dual_perturbation [Nontrivial H]
    {u : ∀ i : ι, K i →L[𝕜] K i} {Λ Λd Γ : ∀ i : ι, H →L[𝕜] K i}
    (hu : IsUniformlyBoundedFamily u) (hdual : IsDualGFramePair Λ Λd)
    (h1 : Summable (fun i : ι ↦ ‖Λ i - Γ i‖ ^ 2))
    (h2_sum : Summable (fun i : ι ↦ ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖))
    (h2_lt : (∑' i : ι, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) < 1) :
    let μ := ∑' i : ι, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖
    IsGFrame Γ ∧ IsUnit (gMultiplierCLM (diagSymbolCLM u) Γ Λd) ∧
      ∀ x : H, (1 + μ)⁻¹ * ‖x‖ ≤ ‖Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Γ Λd) x‖ ∧
        ‖Ring.inverse (gMultiplierCLM (diagSymbolCLM u) Γ Λd) x‖ ≤ (1 - μ)⁻¹ * ‖x‖ := by
  obtain ⟨AΛ, BΛ, hΛ⟩ := isGFrame_iff.mp hdual.isGFrame_left
  obtain ⟨AΛd, BΛd, hΛd⟩ := isGFrame_iff.mp hdual.isGFrame_right
  obtain ⟨_, hΓ, hM, hinv⟩ :=
    isGFrameWithBounds_and_isUnit_of_dual_perturbation hu hΛ hΛd hdual h1 h2_sum h2_lt
  exact ⟨hΓ.isGFrame, hM, hinv⟩

end DualPerturbation

/-! ### 4. Infinite-Dimensional Intended-Domain Joint Non-Vacuity Witness -/

section InfiniteDimWitness

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def seqBasisVec (n : ℕ) : SeqHilbert :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

private lemma orthonormal_seqBasisVec : Orthonormal ℂ seqBasisVec := by
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  refine ⟨fun n ↦ by simp [seqBasisVec, lp.norm_single hp], fun m n hmn ↦ ?_⟩
  change ⟪seqBasisVec m, seqBasisVec n⟫_ℂ = 0
  rw [seqBasisVec, seqBasisVec, lp.inner_single_left]
  simp [Pi.single_eq_of_ne hmn]

private lemma not_finiteDimensional_seqHilbert : ¬ FiniteDimensional ℂ SeqHilbert := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite seqBasisVec
    orthonormal_seqBasisVec.linearIndependent

private noncomputable def coordFunc (n : ℕ) : SeqHilbert →L[ℂ] ℂ :=
  scalarGFamily ℂ seqBasisVec n

private lemma coordFunc_apply (n : ℕ) (x : SeqHilbert) : coordFunc n x = x n := by
  rw [coordFunc, scalarGFamily_apply, seqBasisVec, lp.inner_single_left]; simp

private lemma adjoint_coordFunc (n : ℕ) (c : ℂ) : (coordFunc n).adjoint c = c • seqBasisVec n :=
  adjoint_scalarGFamily_apply seqBasisVec n c

private lemma norm_coordFunc_zero : ‖coordFunc 0‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [coordFunc_apply, one_mul]; exact lp.norm_apply_le_norm (by norm_num) x 0
  · have hv : ‖seqBasisVec 0‖ = 1 := orthonormal_seqBasisVec.1 0
    have hval : ‖coordFunc 0 (seqBasisVec 0)‖ = 1 := by rw [coordFunc_apply]; simp [seqBasisVec]
    have hle := (coordFunc 0).le_opNorm (seqBasisVec 0)
    rwa [hv, mul_one, hval] at hle

private noncomputable def redundantCoordGFrame (c₀ : ℂ) : ℕ → (SeqHilbert →L[ℂ] ℂ)
  | 0 => c₀ • coordFunc 0
  | n + 1 => coordFunc n

private lemma redundantCoordGFrame_ne {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    redundantCoordGFrame c₁ ≠ redundantCoordGFrame c₂ := fun heq ↦ hc <| by
  have h0 := DFunLike.congr_fun (congr_fun heq 0) (seqBasisVec 0)
  simpa [redundantCoordGFrame, coordFunc_apply, seqBasisVec] using h0

private lemma hasSum_redundantCoordGFrame_sub_sq {c₁ c₂ : ℂ} {s : ℝ}
    (hs : ‖c₁ - c₂‖ ^ 2 = s) :
    HasSum (fun i : ℕ ↦ ‖redundantCoordGFrame c₁ i - redundantCoordGFrame c₂ i‖ ^ 2) s := by
  have h0 : ‖redundantCoordGFrame c₁ 0 - redundantCoordGFrame c₂ 0‖ ^ 2 = s := by
    have hsub : redundantCoordGFrame c₁ 0 - redundantCoordGFrame c₂ 0 =
        (c₁ - c₂) • coordFunc 0 := by ext x; simp [redundantCoordGFrame, sub_mul]
    rw [hsub, norm_smul, norm_coordFunc_zero, mul_one, hs]
  rw [← h0]
  refine hasSum_single 0 fun n hn ↦ ?_
  cases n with
  | zero => exact (hn rfl).elim
  | succ _ => simp [redundantCoordGFrame]

private lemma isGFrameWithBounds_redundantCoordGFrame {c₀ : ℂ} {B : ℝ} (hB : B = 1 + ‖c₀‖ ^ 2) :
    IsGFrameWithBounds (redundantCoordGFrame c₀) 1 B := by
  rw [isGFrameWithBounds_iff]
  refine ⟨zero_lt_one, by rw [hB]; linarith [sq_nonneg ‖c₀‖], fun x ↦ ?_⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have htail : HasSum (fun n : ℕ ↦ ‖(x : ℕ → ℂ) n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) x
  have hshift : HasSum (fun i : ℕ ↦ ‖redundantCoordGFrame c₀ i x‖ ^ 2)
      (‖c₀‖ ^ 2 * ‖x 0‖ ^ 2 + ‖x‖ ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, redundantCoordGFrame, smul_apply, coordFunc_apply,
      smul_eq_mul, norm_mul, mul_pow]
    simpa [add_comm] using htail
  have hx0 : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) x 0) 2
  refine ⟨hshift.summable, ?_, ?_⟩
  · rw [hshift.tsum_eq]; nlinarith [sq_nonneg ‖c₀‖, sq_nonneg ‖x 0‖]
  · rw [hshift.tsum_eq, hB]; nlinarith [sq_nonneg ‖c₀‖]

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional separable Hilbert space
`H = lp (fun _ : ℕ ↦ ℂ) 2` (`ℓ²(ℕ, ℂ)`) with `ι = ℕ` and `K i = ℂ`: there exist redundant
(non-g-Riesz) g-frames `Λ` and `Γ` (`Γ ≠ Λ`), canonical dual `Λd`, a non-identity semi-normalized
symbol `u`, and a nontrivial perturbation `Λ' ≠ Λ` simultaneously inhabiting all perturbation and
dual-perturbation hypotheses and conclusions (`IsGPerturbation.isGFrameWithBounds`,
`exists_isGPerturbation_gMultiplierCLM_eq`, `perturbedPartnerGFrame_isBestApproximation`, and
`isGFrameWithBounds_and_isUnit_of_dual_perturbation`) with strictly positive perturbation
parameters. -/
theorem exists_infiniteDim_multiplier_perturbation_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ¬ FiniteDimensional ℂ H ∧
    ∃ (u : ℕ → (ℂ →L[ℂ] ℂ)) (Λ Λd Λ' Γ : ℕ → (H →L[ℂ] ℂ)),
      IsSemiNormalizedSymbol u ∧ (u ≠ fun _ ↦ ContinuousLinearMap.id ℂ ℂ) ∧
      IsGFrameWithBounds Λ 1 2 ∧ LinearMap.ker (gSynthesisCLM Λ).toLinearMap ≠ ⊥ ∧
      ¬ IsGRieszBasis Λ ∧ IsGFrameWithBounds Λd (1 / 2) 1 ∧ IsDualGFramePair Λ Λd ∧
      IsGFrameWithBounds Γ 1 (25 / 16) ∧ Γ ≠ Λ ∧
      LinearMap.ker (gSynthesisCLM Γ).toLinearMap ≠ ⊥ ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) ∧ Λ' ≠ Λ ∧
      IsGPerturbation Λ' Λ (1 / 2) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < Real.sqrt 1 ∧
      IsGFrame (perturbedPartnerGFrame u Λ Λ' Γ) ∧
      gMultiplierCLM (diagSymbolCLM u) Λ' (perturbedPartnerGFrame u Λ Λ' Γ) =
        gMultiplierCLM (diagSymbolCLM u) Λ Γ ∧
      Summable (fun i : ℕ ↦ ‖Λ i - Γ i‖ ^ 2) ∧ 0 < (∑' i : ℕ, ‖Λ i - Γ i‖ ^ 2) ∧
      Summable (fun i : ℕ ↦ ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) ∧
      0 < (∑' i : ℕ, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) ∧
      (∑' i : ℕ, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) < 1 ∧
      IsUnit (gMultiplierCLM (diagSymbolCLM u) Γ Λd) := by
  refine ⟨not_finiteDimensional_seqHilbert, ?_⟩
  let u : ℕ → (ℂ →L[ℂ] ℂ)
    | 0 => (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
    | _ + 1 => ContinuousLinearMap.id ℂ ℂ
  let Λ : ℕ → (SeqHilbert →L[ℂ] ℂ) := redundantCoordGFrame 1
  let Λd : ℕ → (SeqHilbert →L[ℂ] ℂ) := canonicalDualGFrame Λ
  let Λ' : ℕ → (SeqHilbert →L[ℂ] ℂ) := redundantCoordGFrame (1 / 2 : ℂ)
  let Γ : ℕ → (SeqHilbert →L[ℂ] ℂ) := redundantCoordGFrame (3 / 4 : ℂ)
  have hu_ub : IsUniformlyBoundedFamily u := isUniformlyBoundedFamily_iff.mpr
    ⟨2, by norm_num, fun i ↦ by
      cases i with
      | zero =>
        rw [norm_smul]
        exact (mul_le_mul (by norm_num) ContinuousLinearMap.norm_id_le (norm_nonneg _)
          (by norm_num)).trans_eq (mul_one 2)
      | succ _ => exact ContinuousLinearMap.norm_id_le.trans (by norm_num)⟩
  have hu_unit : ∀ i : ℕ, IsUnit (u i) := fun i ↦ by
    cases i with
    | zero => exact ⟨scalarEndoUnits (by norm_num), rfl⟩
    | succ _ => exact isUnit_one
  have hu_inv_ub : IsUniformlyBoundedFamily (invSymbolFamily u) :=
    isUniformlyBoundedFamily_iff.mpr ⟨1, zero_le_one, fun i ↦ by
      cases i with
      | zero =>
        have hw : invSymbolFamily u 0 = (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
          rw [invSymbolFamily_def]; exact Ring.inverse_unit (scalarEndoUnits (c := 2) (by norm_num))
        rw [hw, norm_smul]
        exact (mul_le_mul (by norm_num : ‖(2⁻¹ : ℂ)‖ ≤ 1 / 2) ContinuousLinearMap.norm_id_le
          (norm_nonneg _) (by norm_num)).trans (by norm_num)
      | succ k =>
        have hw : invSymbolFamily u (k + 1) = ContinuousLinearMap.id ℂ ℂ := by
          rw [invSymbolFamily_def]; exact Ring.inverse_one _
        rw [hw]; exact ContinuousLinearMap.norm_id_le⟩
  have hu : IsSemiNormalizedSymbol u := isSemiNormalizedSymbol_iff.mpr ⟨hu_ub, hu_unit, hu_inv_ub⟩
  have hu_ne : u ≠ fun _ ↦ ContinuousLinearMap.id ℂ ℂ := fun heq ↦ by
    have h0 := DFunLike.congr_fun (congr_fun heq 0) 1; simp [u] at h0
  have hΛ : IsGFrameWithBounds Λ 1 2 := isGFrameWithBounds_redundantCoordGFrame (by norm_num)
  have hΛd : IsGFrameWithBounds Λd (1 / 2) 1 := by simpa [Λd] using hΛ.canonicalDualGFrame
  have hdual : IsDualGFramePair Λ Λd := hΛ.isGFrame.isDualGFramePair_canonicalDualGFrame
  have hΓ : IsGFrameWithBounds Γ 1 (25 / 16) :=
    isGFrameWithBounds_redundantCoordGFrame (by norm_num)
  have hkerΛ : LinearMap.ker (gSynthesisCLM Λ).toLinearMap ≠ ⊥ := fun hbot ↦ by
    let v : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1 - lp.single 2 1 1
    have hv_ker : v ∈ LinearMap.ker (gSynthesisCLM Λ).toLinearMap := by
      change gSynthesisCLM Λ v = 0
      rw [map_sub, gSynthesisCLM_single hΛ.isGBessel, gSynthesisCLM_single hΛ.isGBessel]
      simp [Λ, redundantCoordGFrame]
    have hcoord := congr_arg (fun c : lp (fun _ : ℕ ↦ ℂ) 2 ↦ c 0)
      ((Submodule.eq_bot_iff _).mp hbot v hv_ker)
    simp [v] at hcoord
  have hnot_riesz : ¬ IsGRieszBasis Λ := fun hr ↦
    hkerΛ (LinearMap.ker_eq_bot.mpr hr.bijective_gSynthesisCLM.1)
  have hkerΓ : LinearMap.ker (gSynthesisCLM Γ).toLinearMap ≠ ⊥ := fun hbot ↦ by
    let v : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 4 - lp.single 2 1 3
    have hv_ker : v ∈ LinearMap.ker (gSynthesisCLM Γ).toLinearMap := by
      change gSynthesisCLM Γ v = 0
      rw [map_sub, gSynthesisCLM_single hΓ.isGBessel, gSynthesisCLM_single hΓ.isGBessel]
      have hadj0 : (Γ 0).adjoint 4 = (3 : ℂ) • seqBasisVec 0 := by
        refine ext_inner_right ℂ fun y ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, seqBasisVec,
          lp.inner_single_left]
        simp [Γ, redundantCoordGFrame, coordFunc_apply, map_ofNat]; ring
      rw [hadj0, show (Γ 1).adjoint 3 = (3 : ℂ) • seqBasisVec 0 from adjoint_coordFunc 0 3,
        sub_self]
    have hcoord := congr_arg (fun c : lp (fun _ : ℕ ↦ ℂ) 2 ↦ c 0)
      ((Submodule.eq_bot_iff _).mp hbot v hv_ker)
    simp [v] at hcoord
  have hM_unit : IsUnit (gMultiplierCLM (diagSymbolCLM u) Λ Γ) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
      (gMultiplierCLM (diagSymbolCLM u) Λ Γ) (c := 1) zero_lt_one fun x ↦ ?_
    have hs := hasSum_gMultiplierCLM_diagSymbolCLM hu_ub hΛ.isGBessel hΓ.isGBessel x
    have hre : HasSum (fun i : ℕ ↦ RCLike.re ⟪x, (Λ i).adjoint (u i (Γ i x))⟫_ℂ)
        (RCLike.re ⟪x, gMultiplierCLM (diagSymbolCLM u) Λ Γ x⟫_ℂ) :=
      (RCLike.reCLM (K := ℂ)).hasSum ((innerSL ℂ x).hasSum hs)
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have htail : HasSum (fun n : ℕ ↦ ‖(x : ℕ → ℂ) n‖ ^ 2) (‖x‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) x
    have hshift : HasSum (fun i : ℕ ↦ RCLike.re ⟪x, (Λ i).adjoint (u i (Γ i x))⟫_ℂ)
        ((3 / 2 : ℝ) * ‖x 0‖ ^ 2 + ‖x‖ ^ 2) := by
      rw [← hasSum_nat_add_iff' 1]
      have hsucc : (fun n : ℕ ↦ RCLike.re ⟪x, (Λ (n + 1)).adjoint (u (n + 1) (Γ (n + 1) x))⟫_ℂ) =
          fun n : ℕ ↦ ‖(x : ℕ → ℂ) n‖ ^ 2 := by
        funext n; rw [ContinuousLinearMap.adjoint_inner_right]
        simp [Λ, Γ, u, redundantCoordGFrame, coordFunc_apply]; norm_cast
      have hzero : RCLike.re ⟪x, (Λ 0).adjoint (u 0 (Γ 0 x))⟫_ℂ = (3 / 2 : ℝ) * ‖x 0‖ ^ 2 := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        simp only [Λ, Γ, u, redundantCoordGFrame, one_smul, smul_apply,
          ContinuousLinearMap.id_apply, coordFunc_apply, RCLike.inner_apply, smul_eq_mul]
        rw [show (2 : ℂ) * (3 / 4 * x 0) * starRingEnd ℂ (x 0) =
            (3 / 2 : ℂ) * (x 0 * starRingEnd ℂ (x 0)) by ring, Complex.mul_conj']
        norm_num; norm_cast
      rw [Finset.sum_range_one, hzero, hsucc]; simpa [add_comm] using htail
    have hre_eq := hre.unique hshift
    calc ‖x‖ ^ 2 * (1 : ℝ≥0) = ‖x‖ ^ 2 := by simp
      _ ≤ (3 / 2 : ℝ) * ‖x 0‖ ^ 2 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x 0‖]
      _ = RCLike.re ⟪x, gMultiplierCLM (diagSymbolCLM u) Λ Γ x⟫_ℂ := hre_eq.symm
      _ ≤ ‖⟪x, gMultiplierCLM (diagSymbolCLM u) Λ Γ x⟫_ℂ‖ := RCLike.re_le_norm _
      _ = ‖⟪gMultiplierCLM (diagSymbolCLM u) Λ Γ x, x⟫_ℂ‖ := norm_inner_symm _ _
  have hsum_Λ' : HasSum (fun i : ℕ ↦ ‖Λ i - Λ' i‖ ^ 2) ((1 / 2 : ℝ) ^ 2) :=
    hasSum_redundantCoordGFrame_sub_sq (by norm_num)
  have hpert_Λ' : IsGPerturbation Λ' Λ (1 / 2) := by
    have hp := (isGPerturbation_of_summable_opNorm_sq_sub hΛ.isGBessel hsum_Λ'.summable).2
    rwa [hsum_Λ'.tsum_eq, Real.sqrt_sq (by norm_num)] at hp
  have h1_hasSum : HasSum (fun i : ℕ ↦ ‖Λ i - Γ i‖ ^ 2) (1 / 16 : ℝ) :=
    hasSum_redundantCoordGFrame_sub_sq (by norm_num)
  have h2_hasSum : HasSum (fun i : ℕ ↦ ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖)
      ((1 / 2 : ℝ) * ‖Λd 0‖) := by
    have h0 : ‖Λ 0 - (u 0).adjoint.comp (Γ 0)‖ = 1 / 2 := by
      have hadj2 : (u 0).adjoint = (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
        simpa [u] using adjoint_ofReal_smul_id 2
      have hsub : Λ 0 - (u 0).adjoint.comp (Γ 0) = (-1 / 2 : ℂ) • coordFunc 0 := by
        ext x; rw [hadj2]; simp [Λ, Γ, redundantCoordGFrame]; ring
      rw [hsub, norm_smul, norm_coordFunc_zero]; norm_num
    have hsingle := hasSum_single (f := fun i : ℕ ↦ ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) 0
      fun n hn ↦ by
        cases n with
        | zero => exact (hn rfl).elim
        | succ _ => simp [Λ, Γ, u, redundantCoordGFrame, ContinuousLinearMap.adjoint_id]
    rwa [h0] at hsingle
  have hΛd0_pos : 0 < ‖Λd 0‖ := norm_pos_iff.mpr fun h0 ↦ zero_ne_one <| by
    have h1 : Λd 0 (gFrameCLM Λ (seqBasisVec 0)) = 1 := by
      dsimp [Λd]
      rw [canonicalDualGFrame_apply,
        ← ContinuousLinearMap.comp_apply (Ring.inverse (gFrameCLM Λ)),
        ringInverse_comp_gFrameCLM hΛ.isGFrame, one_apply_eq_self]
      simp [Λ, redundantCoordGFrame, coordFunc_apply, seqBasisVec]
    rwa [h0, zero_apply] at h1
  have hΛd0_le : ‖Λd 0‖ ≤ 1 := by simpa [Λd] using hΛ.opNorm_canonicalDualGFrame_le 0
  have h2_pos : 0 < (∑' i : ℕ, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) := by
    rw [h2_hasSum.tsum_eq]; positivity
  have h2_lt : (∑' i : ℕ, ‖Λ i - (u i).adjoint.comp (Γ i)‖ * ‖Λd i‖) < 1 := by
    rw [h2_hasSum.tsum_eq]; linarith
  have : Nontrivial SeqHilbert := ⟨⟨seqBasisVec 0, 0, fun h ↦ by
    have hc := congr_arg (fun c : SeqHilbert ↦ c 0) h; simp [seqBasisVec] at hc⟩⟩
  have h34 := isGFrameWithBounds_and_isUnit_of_dual_perturbation hu_ub hΛ hΛd hdual
    h1_hasSum.summable h2_hasSum.summable h2_lt
  have hμ_lt : (1 / 2 : ℝ) < Real.sqrt 1 := by rw [Real.sqrt_one]; norm_num
  exact ⟨u, Λ, Λd, Λ', Γ, hu, hu_ne, hΛ, hkerΛ, hnot_riesz, hΛd, hdual, hΓ,
    redundantCoordGFrame_ne (by norm_num), hkerΓ, hM_unit,
    redundantCoordGFrame_ne (by norm_num), hpert_Λ', by norm_num, hμ_lt,
    isGFrame_perturbedPartnerGFrame hΛ hu hM_unit hpert_Λ' hμ_lt,
    gMultiplierCLM_perturbedPartnerGFrame hΛ hu hpert_Λ' hμ_lt,
    h1_hasSum.summable, by rw [h1_hasSum.tsum_eq]; norm_num,
    h2_hasSum.summable, h2_pos, h2_lt, h34.2.2.1⟩

end InfiniteDimWitness

end Papers.arxiv_1906_07065
