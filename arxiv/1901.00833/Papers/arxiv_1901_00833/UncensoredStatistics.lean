module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_1901_00833.EnergyAndKernels

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Support

/-!
# Uncensored Sample Energy-Distance and Kernel MMD $V$- and $U$-Statistics

Sample $V$-statistics and $U$-statistics for Euclidean $\alpha$-energy distance and kernel maximum
mean discrepancy (MMD), empirical-measure plug-in and sample Sejdinovic equivalence, finite-sample
nonnegativity and positive bias of $V$-statistics, exact unbiasedness and negative-value witnesses
for $U$-statistics, and standing-assumption-compliant errata witnesses in Section 4 of Marcos
Matabuena, *"Energy distance and kernel mean embedding for two sample survival test"*,
`arXiv:1901.00833v1`, proved in Lean under standard Lean axioms. Strong almost-sure consistency
along `atTop ×ˢ atTop` builds on this file in `Papers.arxiv_1901_00833.UncensoredConsistency`.

## Main declarations

- `uncensoredEnergyVStat`, `realUncensoredEnergyVStat`, `uncensoredMmdVStat`,
  `uncensoredEnergyUStat`, `realUncensoredEnergyUStat`, `uncensoredMmdUStat`: two-sample
  uncensored $V$- and $U$-statistics on `EuclideanSpace ℝ (Fin d)`, `ℝ`, and general spaces `V`,
  with 1D `euclideanFinOneEquiv` bridges, symmetry, and `@[simp]` self-vanishing.
- `sampleEmpiricalMeasure`, `uncensoredEnergyVStat_eq_alphaEnergyDist_sampleEmpiricalMeasure`,
  `realUncensoredEnergyVStat_eq_realAlphaEnergyDist_sampleEmpiricalMeasure`,
  `uncensoredMmdVStat_eq_mmdSq_sampleEmpiricalMeasure`,
  `uncensoredEnergyVStat_eq_two_mul_uncensoredMmdVStat_distKernel`,
  `uncensoredEnergyUStat_eq_two_mul_uncensoredMmdUStat_distKernel`: empirical-measure plug-in
  identities and sample Sejdinovic equivalence for both $V$- and $U$-statistics.
- `uncensoredMmdVStat_nonneg`, `uncensoredEnergyVStat_nonneg`,
  `realUncensoredEnergyVStat_nonneg`, `integral_uncensoredEnergyVStat`,
  `integral_realUncensoredEnergyVStat`, `alphaEnergyDist_lt_integral_uncensoredEnergyVStat`,
  `integral_uncensoredMmdVStat`, `integral_uncensoredEnergyUStat`,
  `integral_realUncensoredEnergyUStat`, `integral_uncensoredMmdUStat`: finite-sample nonnegativity
  and exact positive $O(1 / n_0 + 1 / n_1)$ bias of $V$-statistics alongside exact unbiasedness of
  $U$-statistics.
- `realUncensoredEnergyUStat_neg_of_mem_Ioo`, `uncensoredMmdUStat_laplacianKernel_neg_of_mem_Ioo`,
  `exists_posProb_expMeasure_uncensoredUStat_neg`, `literalEq14MmdVStat`, `literalEq15EnergyUStat`,
  `exists_posProb_expMeasure_literalEq14MmdVStat_discrepancy`,
  `exists_posProb_expMeasure_literalEq15EnergyUStat_discrepancy`: deterministic and continuous-law
  negative-value witnesses for $U$-statistics and standing-assumption-compliant errata witnesses
  under `expMeasure 1`.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 4,
lines 754--835):
- Empirical plug-in and Equations (13)--(16) (lines 754--785, noting also the subscript typo
  $n_{0i} - 1$ for $n_0 - 1$ in Equation (16)): `sampleEmpiricalMeasure`, `uncensoredEnergyVStat`,
  `realUncensoredEnergyVStat`, `uncensoredMmdVStat`, `uncensoredEnergyUStat`,
  `realUncensoredEnergyUStat`, `uncensoredMmdUStat`,
  `uncensoredEnergyVStat_eq_alphaEnergyDist_sampleEmpiricalMeasure`,
  `uncensoredMmdVStat_eq_mmdSq_sampleEmpiricalMeasure`,
  `uncensoredEnergyVStat_eq_two_mul_uncensoredMmdVStat_distKernel`,
  `uncensoredEnergyUStat_eq_two_mul_uncensoredMmdUStat_distKernel`.
- Finite-sample nonnegativity and positive bias of $V$-statistics vs unbiasedness and possible
  negative values of $U$-statistics (line 818): `uncensoredEnergyVStat_nonneg`,
  `realUncensoredEnergyVStat_nonneg`, `uncensoredMmdVStat_nonneg`,
  `integral_uncensoredEnergyVStat`, `integral_realUncensoredEnergyVStat`,
  `alphaEnergyDist_lt_integral_uncensoredEnergyVStat`, `integral_uncensoredMmdVStat`,
  `integral_uncensoredEnergyUStat`, `integral_realUncensoredEnergyUStat`,
  `integral_uncensoredMmdUStat`, `exists_posProb_expMeasure_uncensoredUStat_neg`.

## Formalization notes

In `document.tex` (`arXiv:1901.00833v1`, Section 4):
1. Equations (13) and (15) (lines 760--762 and 777--779) omit the exponent $\alpha$ on the pairwise
   norms $\|X_{0i} - X_{1j}\|$, $\|X_{0i} - X_{0j}\|$, and $\|X_{1i} - X_{1j}\|$ when defining
   $\hat{\epsilon}_\alpha(P_0, P_1)$ (whereas Equations (7) and (19) include $\alpha$).
   `uncensoredEnergyVStat` and `uncensoredEnergyUStat` restore the exponent $\alpha$.
2. Equation (14) (lines 768--770) prints the MMD $V$-statistic with signs
   $\frac{2}{n_0 n_1}\sum K(X_{0i}, X_{1j}) - \frac{1}{n_0^2}\sum K(X_{0i}, X_{0j}) +
   \frac{1}{n_1^2}\sum K(X_{1i}, X_{1j})$ instead of
   $\frac{1}{n_0^2}\sum K(X_{0i}, X_{0j}) + \frac{1}{n_1^2}\sum K(X_{1i}, X_{1j}) -
   \frac{2}{n_0 n_1}\sum K(X_{0i}, X_{1j})$ (compare Equations (11) and (20)). Under $P_0 = P_1 =
   \mathrm{Exp}(1)$ on `Fin 2` with `laplacianKernel 1`, `literalEq14MmdVStat` differs from
   `uncensoredMmdVStat` with positive probability and has strictly positive expectation
   (`exists_posProb_expMeasure_literalEq14MmdVStat_discrepancy`).
3. Equation (15) (lines 777--779) prints the energy $U$-statistic with signs
   $\frac{1}{n_0(n_0-1)}\text{group}_0 - \frac{1}{n_1(n_1-1)}\text{group}_1 -
   \frac{2}{n_0 n_1}\text{cross}$ instead of
   $\frac{2}{n_0 n_1}\text{cross} - \frac{1}{n_0(n_0-1)}\text{group}_0 -
   \frac{1}{n_1(n_1-1)}\text{group}_1$. Under $P_0 = P_1 = \mathrm{Exp}(1)$ on `Fin 2`,
   `literalEq15EnergyUStat` differs from `realUncensoredEnergyUStat 1` with positive probability
   and has strictly negative expectation
   (`exists_posProb_expMeasure_literalEq15EnergyUStat_discrepancy`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_1901_00833

/-! ### 1. Sample $V$- and $U$-Statistics, Plug-In Representation, and Sample Sejdinovic Bridge -/

/-- Two-sample uncensored $V$-statistic for Euclidean $\alpha$-energy distance on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uncensoredEnergyVStat {d n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, ‖X₀ i - X₁ j‖ ^ α) -
    (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, ‖X₀ i - X₀ j‖ ^ α) -
    (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, ‖X₁ i - X₁ j‖ ^ α)
lemma uncensoredEnergyVStat_def {d n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    uncensoredEnergyVStat α X₀ X₁ =
      (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, ‖X₀ i - X₁ j‖ ^ α) -
        (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, ‖X₀ i - X₀ j‖ ^ α) -
        (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, ‖X₁ i - X₁ j‖ ^ α) := by rfl

/-- One-dimensional uncensored $V$-statistic for real $\alpha$-energy distance on `ℝ`. -/
noncomputable def realUncensoredEnergyVStat {n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) : ℝ :=
  (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, |X₀ i - X₁ j| ^ α) -
    (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, |X₀ i - X₀ j| ^ α) -
    (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, |X₁ i - X₁ j| ^ α)
lemma realUncensoredEnergyVStat_def {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    realUncensoredEnergyVStat α X₀ X₁ =
      (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, |X₀ i - X₁ j| ^ α) -
        (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, |X₀ i - X₀ j| ^ α) -
        (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, |X₁ i - X₁ j| ^ α) := by rfl

/-- Two-sample uncensored $V$-statistic for quadratic kernel maximum mean discrepancy. -/
noncomputable def uncensoredMmdVStat {V : Type*} {n₀ n₁ : ℕ} (K : V → V → ℝ)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) : ℝ :=
  (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₀ i) (X₀ j)) +
    (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₁ i) (X₁ j)) -
    (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, K (X₀ i) (X₁ j))
lemma uncensoredMmdVStat_def {V : Type*} {n₀ n₁ : ℕ} (K : V → V → ℝ)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    uncensoredMmdVStat K X₀ X₁ =
      (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₀ i) (X₀ j)) +
        (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₁ i) (X₁ j)) -
        (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, K (X₀ i) (X₁ j)) := by rfl

/-- Two-sample uncensored $U$-statistic for Euclidean $\alpha$-energy distance on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uncensoredEnergyUStat {d n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, ‖X₀ i - X₁ j‖ ^ α) -
    (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, ‖X₀ i - X₀ j‖ ^ α) -
    (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, ‖X₁ i - X₁ j‖ ^ α)
lemma uncensoredEnergyUStat_def {d n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    uncensoredEnergyUStat α X₀ X₁ =
      (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, ‖X₀ i - X₁ j‖ ^ α) -
        (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, ‖X₀ i - X₀ j‖ ^ α) -
        (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) *
          (∑ i, ∑ j ∈ Finset.univ.erase i, ‖X₁ i - X₁ j‖ ^ α) := by rfl

/-- One-dimensional uncensored $U$-statistic for real $\alpha$-energy distance on `ℝ`. -/
noncomputable def realUncensoredEnergyUStat {n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) : ℝ :=
  (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, |X₀ i - X₁ j| ^ α) -
    (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, |X₀ i - X₀ j| ^ α) -
    (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, |X₁ i - X₁ j| ^ α)
lemma realUncensoredEnergyUStat_def {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    realUncensoredEnergyUStat α X₀ X₁ =
      (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, |X₀ i - X₁ j| ^ α) -
        (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, |X₀ i - X₀ j| ^ α) -
        (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) *
          (∑ i, ∑ j ∈ Finset.univ.erase i, |X₁ i - X₁ j| ^ α) := by rfl

/-- Two-sample uncensored $U$-statistic for quadratic kernel maximum mean discrepancy. -/
noncomputable def uncensoredMmdUStat {V : Type*} {n₀ n₁ : ℕ} (K : V → V → ℝ)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) : ℝ :=
  (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, K (X₀ i) (X₀ j)) +
    (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, K (X₁ i) (X₁ j)) -
    (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, K (X₀ i) (X₁ j))
lemma uncensoredMmdUStat_def {V : Type*} {n₀ n₁ : ℕ} (K : V → V → ℝ)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    uncensoredMmdUStat K X₀ X₁ =
      (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, K (X₀ i) (X₀ j)) +
        (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, K (X₁ i) (X₁ j)) -
        (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, K (X₀ i) (X₁ j)) := by rfl

private lemma norm_sub_fin_one_eq_abs (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖x - y‖ = |euclideanFinOneEquiv x - euclideanFinOneEquiv y| := by
  rw [← Real.norm_eq_abs, ← map_sub, euclideanFinOneEquiv.norm_map]

/-- 1D bridge from `realUncensoredEnergyVStat` composed with `euclideanFinOneEquiv` to
`uncensoredEnergyVStat` on `EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =] theorem realUncensoredEnergyVStat_comp_euclideanFinOneEquiv {n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin 1)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin 1)) :
    realUncensoredEnergyVStat α (euclideanFinOneEquiv ∘ X₀) (euclideanFinOneEquiv ∘ X₁) =
      uncensoredEnergyVStat α X₀ X₁ := by
  simp only [realUncensoredEnergyVStat_def, uncensoredEnergyVStat_def, Function.comp_apply,
    norm_sub_fin_one_eq_abs]

/-- 1D bridge from `uncensoredEnergyVStat` composed with `euclideanFinOneEquiv.symm` to
`realUncensoredEnergyVStat` on `ℝ`. -/
@[simp, grind =] theorem uncensoredEnergyVStat_comp_euclideanFinOneEquiv_symm {n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    uncensoredEnergyVStat α (euclideanFinOneEquiv.symm ∘ X₀) (euclideanFinOneEquiv.symm ∘ X₁) =
      realUncensoredEnergyVStat α X₀ X₁ := by
  rw [← realUncensoredEnergyVStat_comp_euclideanFinOneEquiv]; congr 1 <;> ext i <;> simp

/-- 1D bridge from `realUncensoredEnergyUStat` composed with `euclideanFinOneEquiv` to
`uncensoredEnergyUStat` on `EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =] theorem realUncensoredEnergyUStat_comp_euclideanFinOneEquiv {n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin 1)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin 1)) :
    realUncensoredEnergyUStat α (euclideanFinOneEquiv ∘ X₀) (euclideanFinOneEquiv ∘ X₁) =
      uncensoredEnergyUStat α X₀ X₁ := by
  simp only [realUncensoredEnergyUStat_def, uncensoredEnergyUStat_def, Function.comp_apply,
    norm_sub_fin_one_eq_abs]

/-- 1D bridge from `uncensoredEnergyUStat` composed with `euclideanFinOneEquiv.symm` to
`realUncensoredEnergyUStat` on `ℝ`. -/
@[simp, grind =] theorem uncensoredEnergyUStat_comp_euclideanFinOneEquiv_symm {n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    uncensoredEnergyUStat α (euclideanFinOneEquiv.symm ∘ X₀) (euclideanFinOneEquiv.symm ∘ X₁) =
      realUncensoredEnergyUStat α X₀ X₁ := by
  rw [← realUncensoredEnergyUStat_comp_euclideanFinOneEquiv]; congr 1 <;> ext i <;> simp

/-- Symmetry of `uncensoredEnergyVStat` upon swapping the two samples. -/
theorem uncensoredEnergyVStat_symm {d n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    uncensoredEnergyVStat α X₀ X₁ = uncensoredEnergyVStat α X₁ X₀ := by
  have hcross : (∑ i, ∑ j, ‖X₀ i - X₁ j‖ ^ α) = ∑ j, ∑ i, ‖X₁ j - X₀ i‖ ^ α := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
  rw [uncensoredEnergyVStat_def, uncensoredEnergyVStat_def, hcross, mul_comm (n₀ : ℝ) (n₁ : ℝ)]
  ring

/-- Symmetry of `realUncensoredEnergyVStat` upon swapping the two samples. -/
theorem realUncensoredEnergyVStat_symm {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    realUncensoredEnergyVStat α X₀ X₁ = realUncensoredEnergyVStat α X₁ X₀ := by
  rw [← uncensoredEnergyVStat_comp_euclideanFinOneEquiv_symm,
    ← uncensoredEnergyVStat_comp_euclideanFinOneEquiv_symm, uncensoredEnergyVStat_symm]

/-- Symmetry of `uncensoredMmdVStat` for a symmetric kernel `K`. -/
theorem uncensoredMmdVStat_symm {V : Type*} {n₀ n₁ : ℕ} {K : V → V → ℝ}
    (hK : ∀ x y, K x y = K y x) (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    uncensoredMmdVStat K X₀ X₁ = uncensoredMmdVStat K X₁ X₀ := by
  have hcross : (∑ i, ∑ j, K (X₀ i) (X₁ j)) = ∑ j, ∑ i, K (X₁ j) (X₀ i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hK _ _
  rw [uncensoredMmdVStat_def, uncensoredMmdVStat_def, hcross, mul_comm (n₀ : ℝ) (n₁ : ℝ)]; ring

/-- Symmetry of `uncensoredEnergyUStat` upon swapping the two samples. -/
theorem uncensoredEnergyUStat_symm {d n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    uncensoredEnergyUStat α X₀ X₁ = uncensoredEnergyUStat α X₁ X₀ := by
  have hcross : (∑ i, ∑ j, ‖X₀ i - X₁ j‖ ^ α) = ∑ j, ∑ i, ‖X₁ j - X₀ i‖ ^ α := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
  rw [uncensoredEnergyUStat_def, uncensoredEnergyUStat_def, hcross, mul_comm (n₀ : ℝ) (n₁ : ℝ)]
  ring

/-- Symmetry of `realUncensoredEnergyUStat` upon swapping the two samples. -/
theorem realUncensoredEnergyUStat_symm {n₀ n₁ : ℕ} (α : ℝ) (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    realUncensoredEnergyUStat α X₀ X₁ = realUncensoredEnergyUStat α X₁ X₀ := by
  rw [← uncensoredEnergyUStat_comp_euclideanFinOneEquiv_symm,
    ← uncensoredEnergyUStat_comp_euclideanFinOneEquiv_symm, uncensoredEnergyUStat_symm]

/-- Symmetry of `uncensoredMmdUStat` for a symmetric kernel `K`. -/
theorem uncensoredMmdUStat_symm {V : Type*} {n₀ n₁ : ℕ} {K : V → V → ℝ}
    (hK : ∀ x y, K x y = K y x) (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    uncensoredMmdUStat K X₀ X₁ = uncensoredMmdUStat K X₁ X₀ := by
  have hcross : (∑ i, ∑ j, K (X₀ i) (X₁ j)) = ∑ j, ∑ i, K (X₁ j) (X₀ i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hK _ _
  rw [uncensoredMmdUStat_def, uncensoredMmdUStat_def, hcross, mul_comm (n₀ : ℝ) (n₁ : ℝ)]; ring

/-- Self-vanishing of `uncensoredEnergyVStat` on identical samples. -/
@[simp, grind =] theorem uncensoredEnergyVStat_self {d n : ℕ} (α : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : uncensoredEnergyVStat α X X = 0 := by
  rw [uncensoredEnergyVStat_def, ← sq]; ring

/-- Self-vanishing of `realUncensoredEnergyVStat` on identical samples. -/
@[simp, grind =] theorem realUncensoredEnergyVStat_self {n : ℕ} (α : ℝ) (X : Fin n → ℝ) :
    realUncensoredEnergyVStat α X X = 0 := by rw [realUncensoredEnergyVStat_def, ← sq]; ring

/-- Self-vanishing of `uncensoredMmdVStat` on identical samples for any kernel `K`. -/
@[simp, grind =] theorem uncensoredMmdVStat_self {V : Type*} {n : ℕ} (K : V → V → ℝ)
    (X : Fin n → V) : uncensoredMmdVStat K X X = 0 := by rw [uncensoredMmdVStat_def, ← sq]; ring

/-- Empirical probability distribution $\hat{P}_n = \frac{1}{n}\sum_{i=1}^n \delta_{X_i}$ of a
finite sample `X : Fin n → V`. -/
noncomputable def sampleEmpiricalMeasure {V : Type*} [MeasurableSpace V] {n : ℕ}
    (X : Fin n → V) : Measure V :=
  ((n : ℝ≥0∞)⁻¹) • ∑ i : Fin n, Measure.dirac (X i)
lemma sampleEmpiricalMeasure_def {V : Type*} [MeasurableSpace V] {n : ℕ} (X : Fin n → V) :
    sampleEmpiricalMeasure X = ((n : ℝ≥0∞)⁻¹) • ∑ i : Fin n, Measure.dirac (X i) := by rfl

/-- For `0 < n`, `sampleEmpiricalMeasure X` is a probability measure. -/
theorem isProbabilityMeasure_sampleEmpiricalMeasure {V : Type*} [MeasurableSpace V] {n : ℕ}
    (hn : 0 < n) (X : Fin n → V) : IsProbabilityMeasure (sampleEmpiricalMeasure X) := ⟨by
  rw [sampleEmpiricalMeasure_def, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)⟩

private lemma integral_sampleEmpiricalMeasure {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {n : ℕ} (X : Fin n → V) (f : V → ℝ) :
    ∫ x, f x ∂(sampleEmpiricalMeasure X) = (1 / (n : ℝ)) * ∑ i : Fin n, f (X i) := by
  rw [sampleEmpiricalMeasure_def, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
  simp [ENNReal.toReal_inv, one_div]

private lemma double_integral_sampleEmpiricalMeasure {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {n₀ n₁ : ℕ} (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V)
    (h : V → V → ℝ) :
    (∫ x, ∫ y, h x y ∂(sampleEmpiricalMeasure X₁) ∂(sampleEmpiricalMeasure X₀)) =
      (1 / ((n₀ : ℝ) * (n₁ : ℝ))) * ∑ i : Fin n₀, ∑ j : Fin n₁, h (X₀ i) (X₁ j) := by
  simp_rw [integral_sampleEmpiricalMeasure, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring

/-- Empirical-measure plug-in bridge: `uncensoredEnergyVStat` equals `alphaEnergyDist` evaluated on
the empirical distributions `sampleEmpiricalMeasure X₀` and `sampleEmpiricalMeasure X₁`. -/
theorem uncensoredEnergyVStat_eq_alphaEnergyDist_sampleEmpiricalMeasure {d n₀ n₁ : ℕ} (α : ℝ)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    uncensoredEnergyVStat α X₀ X₁ =
      alphaEnergyDist α (sampleEmpiricalMeasure X₀) (sampleEmpiricalMeasure X₁) := by
  rw [alphaEnergyDist_def, uncensoredEnergyVStat_def,
    double_integral_sampleEmpiricalMeasure, double_integral_sampleEmpiricalMeasure,
    double_integral_sampleEmpiricalMeasure, ← sq, ← sq]; ring

/-- 1D empirical-measure plug-in bridge: `realUncensoredEnergyVStat` equals `realAlphaEnergyDist`
evaluated on `sampleEmpiricalMeasure X₀` and `sampleEmpiricalMeasure X₁`. -/
theorem realUncensoredEnergyVStat_eq_realAlphaEnergyDist_sampleEmpiricalMeasure {n₀ n₁ : ℕ}
    (α : ℝ) (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    realUncensoredEnergyVStat α X₀ X₁ =
      realAlphaEnergyDist α (sampleEmpiricalMeasure X₀) (sampleEmpiricalMeasure X₁) := by
  rw [realAlphaEnergyDist_def, realUncensoredEnergyVStat_def,
    double_integral_sampleEmpiricalMeasure, double_integral_sampleEmpiricalMeasure,
    double_integral_sampleEmpiricalMeasure, ← sq, ← sq]; ring

/-- Empirical-measure plug-in bridge: `uncensoredMmdVStat` equals `mmdSq` evaluated on
`sampleEmpiricalMeasure X₀` and `sampleEmpiricalMeasure X₁`. -/
theorem uncensoredMmdVStat_eq_mmdSq_sampleEmpiricalMeasure {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {n₀ n₁ : ℕ} (K : V → V → ℝ)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    uncensoredMmdVStat K X₀ X₁ =
      mmdSq K (sampleEmpiricalMeasure X₀) (sampleEmpiricalMeasure X₁) := by
  rw [mmdSq_def, uncensoredMmdVStat_def,
    double_integral_sampleEmpiricalMeasure, double_integral_sampleEmpiricalMeasure,
    double_integral_sampleEmpiricalMeasure, ← sq, ← sq]; ring

private lemma two_mul_double_avg_distKernel {V : Type*} {m₀ m₁ : ℕ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (ρ : V → V → ℝ) (x₀ : V) (Y₀ : Fin m₀ → V) (Y₁ : Fin m₁ → V) :
    2 * ((1 / ((m₀ : ℝ) * (m₁ : ℝ))) * ∑ i : Fin m₀, ∑ j : Fin m₁,
        distKernel ρ x₀ (Y₀ i) (Y₁ j)) =
      (1 / (m₀ : ℝ)) * (∑ i : Fin m₀, ρ (Y₀ i) x₀) +
        (1 / (m₁ : ℝ)) * (∑ j : Fin m₁, ρ (Y₁ j) x₀) -
        (1 / ((m₀ : ℝ) * (m₁ : ℝ))) * ∑ i : Fin m₀, ∑ j : Fin m₁, ρ (Y₀ i) (Y₁ j) := by
  have hm₀' : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀.ne'
  have hm₁' : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
  have hsum : (∑ i : Fin m₀, ∑ j : Fin m₁, 2 * distKernel ρ x₀ (Y₀ i) (Y₁ j)) =
      (m₁ : ℝ) * (∑ i : Fin m₀, ρ (Y₀ i) x₀) + (m₀ : ℝ) * (∑ j : Fin m₁, ρ (Y₁ j) x₀) -
        ∑ i : Fin m₀, ∑ j : Fin m₁, ρ (Y₀ i) (Y₁ j) := by
    have hexp : ∀ i j, 2 * distKernel ρ x₀ (Y₀ i) (Y₁ j) =
        (ρ (Y₀ i) x₀ + ρ (Y₁ j) x₀) - ρ (Y₀ i) (Y₁ j) := fun i j ↦ by
      rw [distKernel_def]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  calc 2 * ((1 / ((m₀ : ℝ) * (m₁ : ℝ))) * ∑ i : Fin m₀, ∑ j : Fin m₁,
          distKernel ρ x₀ (Y₀ i) (Y₁ j))
      = (1 / ((m₀ : ℝ) * (m₁ : ℝ))) *
          ∑ i : Fin m₀, ∑ j : Fin m₁, 2 * distKernel ρ x₀ (Y₀ i) (Y₁ j) := by
        simp_rw [← Finset.mul_sum]; ring
    _ = _ := by rw [hsum]; field_simp [hm₀', hm₁']

private lemma two_mul_offDiag_avg_distKernel {V : Type*} {m : ℕ} (hm : 2 ≤ m)
    (ρ : V → V → ℝ) (x₀ : V) (Y : Fin m → V) :
    2 * ((1 / ((m : ℝ) * ((m : ℝ) - 1))) *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, distKernel ρ x₀ (Y i) (Y j)) =
      (2 / (m : ℝ)) * (∑ i : Fin m, ρ (Y i) x₀) -
        (1 / ((m : ℝ) * ((m : ℝ) - 1))) *
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ρ (Y i) (Y j) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcard : ∀ i : Fin m, ((Finset.univ.erase i).card : ℝ) = (m : ℝ) - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hsnd : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ρ (Y j) x₀) =
      ((m : ℝ) - 1) * ∑ j : Fin m, ρ (Y j) x₀ := by
    have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ρ (Y j) x₀) =
        ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j, ρ (Y j) x₀ := by
      simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_sub_distrib]
    rw [hswap]
    simp_rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [← Finset.mul_sum]
  have hfst : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ρ (Y i) x₀) =
      ((m : ℝ) - 1) * ∑ i : Fin m, ρ (Y i) x₀ := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [← Finset.mul_sum]
  have hsum : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, 2 * distKernel ρ x₀ (Y i) (Y j)) =
      2 * ((m : ℝ) - 1) * (∑ i : Fin m, ρ (Y i) x₀) -
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ρ (Y i) (Y j) := by
    have hexp : ∀ i j, 2 * distKernel ρ x₀ (Y i) (Y j) =
        (ρ (Y i) x₀ + ρ (Y j) x₀) - ρ (Y i) (Y j) := fun i j ↦ by
      rw [distKernel_def]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hfst, hsnd]; ring
  calc 2 * ((1 / ((m : ℝ) * ((m : ℝ) - 1))) *
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, distKernel ρ x₀ (Y i) (Y j))
      = (1 / ((m : ℝ) * ((m : ℝ) - 1))) *
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, 2 * distKernel ρ x₀ (Y i) (Y j) := by
        simp_rw [← Finset.mul_sum]; ring
    _ = _ := by rw [hsum]; field_simp [hm0, hm1]

/-- **Sample Sejdinovic equivalence for $V$-statistics**: for `0 < n₀`, `0 < n₁`, and any anchor
`x₀`, `uncensoredEnergyVStat α X₀ X₁ = 2 * uncensoredMmdVStat (distKernel ...) X₀ X₁`. -/
theorem uncensoredEnergyVStat_eq_two_mul_uncensoredMmdVStat_distKernel {d n₀ n₁ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    uncensoredEnergyVStat α X₀ X₁ =
      2 * uncensoredMmdVStat (distKernel (fun x y ↦ ‖x - y‖ ^ α) x₀) X₀ X₁ := by
  let ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦ ‖x - y‖ ^ α
  have h00 := two_mul_double_avg_distKernel hn₀ hn₀ ρ x₀ X₀ X₀
  have h11 := two_mul_double_avg_distKernel hn₁ hn₁ ρ x₀ X₁ X₁
  have h01 := two_mul_double_avg_distKernel hn₀ hn₁ ρ x₀ X₀ X₁
  rw [← sq] at h00 h11
  rw [uncensoredEnergyVStat_def, uncensoredMmdVStat_def]
  calc (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, ρ (X₀ i) (X₁ j)) -
        (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, ρ (X₀ i) (X₀ j)) -
        (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, ρ (X₁ i) (X₁ j))
      = (2 * ((1 / (n₀ : ℝ) ^ 2) * ∑ i, ∑ j, distKernel ρ x₀ (X₀ i) (X₀ j)) +
          2 * ((1 / (n₁ : ℝ) ^ 2) * ∑ i, ∑ j, distKernel ρ x₀ (X₁ i) (X₁ j))) -
          2 * (2 * ((1 / ((n₀ : ℝ) * (n₁ : ℝ))) *
            ∑ i, ∑ j, distKernel ρ x₀ (X₀ i) (X₁ j))) := by
        rw [h00, h11, h01]; ring
    _ = _ := by ring

/-- **Sample Sejdinovic equivalence for $U$-statistics**: for `2 ≤ n₀`, `2 ≤ n₁`, and any anchor
`x₀`, `uncensoredEnergyUStat α X₀ X₁ = 2 * uncensoredMmdUStat (distKernel ...) X₀ X₁`. -/
theorem uncensoredEnergyUStat_eq_two_mul_uncensoredMmdUStat_distKernel {d n₀ n₁ : ℕ}
    (hn₀ : 2 ≤ n₀) (hn₁ : 2 ≤ n₁) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    uncensoredEnergyUStat α X₀ X₁ =
      2 * uncensoredMmdUStat (distKernel (fun x y ↦ ‖x - y‖ ^ α) x₀) X₀ X₁ := by
  let ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦ ‖x - y‖ ^ α
  have h00 := two_mul_offDiag_avg_distKernel hn₀ ρ x₀ X₀
  have h11 := two_mul_offDiag_avg_distKernel hn₁ ρ x₀ X₁
  have h01 := two_mul_double_avg_distKernel (by omega : 0 < n₀) (by omega : 0 < n₁) ρ x₀ X₀ X₁
  rw [uncensoredEnergyUStat_def, uncensoredMmdUStat_def]
  calc (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, ρ (X₀ i) (X₁ j)) -
        (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) *
          (∑ i, ∑ j ∈ Finset.univ.erase i, ρ (X₀ i) (X₀ j)) -
        (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) *
          (∑ i, ∑ j ∈ Finset.univ.erase i, ρ (X₁ i) (X₁ j))
      = (2 * ((1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) *
            ∑ i, ∑ j ∈ Finset.univ.erase i, distKernel ρ x₀ (X₀ i) (X₀ j)) +
          2 * ((1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) *
            ∑ i, ∑ j ∈ Finset.univ.erase i, distKernel ρ x₀ (X₁ i) (X₁ j))) -
          2 * (2 * ((1 / ((n₀ : ℝ) * (n₁ : ℝ))) *
            ∑ i, ∑ j, distKernel ρ x₀ (X₀ i) (X₁ j))) := by
        rw [h00, h11, h01]; ring
    _ = _ := by ring

/-! ### 2. Nonnegativity, Finite-Sample Bias, Unbiasedness, and Discrepancy Witnesses -/

/-- Nonnegativity of `uncensoredMmdVStat K X₀ X₁` for every positive-semidefinite kernel `K`. -/
theorem uncensoredMmdVStat_nonneg.{u} {V : Type u} {n₀ n₁ : ℕ} {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    0 ≤ uncensoredMmdVStat K X₀ X₁ := by
  obtain ⟨hHerm, hpsd⟩ := TauCeti.posSemidef_iff_finite_sum.{0, u, 0}.mp hK
  have hsymm : ∀ x y, K x y = K y x := fun x y ↦ by simpa using hHerm x y
  let z : Fin n₀ ⊕ Fin n₁ → V := Sum.elim X₀ X₁
  let c : Fin n₀ ⊕ Fin n₁ → ℝ := Sum.elim (fun _ ↦ 1 / (n₀ : ℝ)) (fun _ ↦ -(1 / (n₁ : ℝ)))
  have hq := hpsd z c
  have hexp : (∑ a : Fin n₀ ⊕ Fin n₁, ∑ b : Fin n₀ ⊕ Fin n₁, star (c a) * K (z a) (z b) * c b) =
      uncensoredMmdVStat K X₀ X₁ := by
    simp only [Fintype.sum_sum_type, z, c, Sum.elim_inl, Sum.elim_inr, star_trivial,
      Finset.sum_add_distrib]
    have h00 : (∑ i : Fin n₀, ∑ j : Fin n₀,
        1 / (n₀ : ℝ) * K (X₀ i) (X₀ j) * (1 / (n₀ : ℝ))) =
        (1 / (n₀ : ℝ) ^ 2) * ∑ i : Fin n₀, ∑ j : Fin n₀, K (X₀ i) (X₀ j) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have h11 : (∑ i : Fin n₁, ∑ j : Fin n₁,
        -(1 / (n₁ : ℝ)) * K (X₁ i) (X₁ j) * -(1 / (n₁ : ℝ))) =
        (1 / (n₁ : ℝ) ^ 2) * ∑ i : Fin n₁, ∑ j : Fin n₁, K (X₁ i) (X₁ j) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have h01 : (∑ i : Fin n₀, ∑ j : Fin n₁,
        1 / (n₀ : ℝ) * K (X₀ i) (X₁ j) * -(1 / (n₁ : ℝ))) =
        -(1 / ((n₀ : ℝ) * (n₁ : ℝ))) * ∑ i : Fin n₀, ∑ j : Fin n₁, K (X₀ i) (X₁ j) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have h10 : (∑ j : Fin n₁, ∑ i : Fin n₀,
        -(1 / (n₁ : ℝ)) * K (X₁ j) (X₀ i) * (1 / (n₀ : ℝ))) =
        -(1 / ((n₀ : ℝ) * (n₁ : ℝ))) * ∑ i : Fin n₀, ∑ j : Fin n₁, K (X₀ i) (X₁ j) := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hsymm (X₁ j) (X₀ i)]; ring
    rw [h00, h11, h01, h10, uncensoredMmdVStat_def]; ring
  rwa [hexp] at hq

/-- Nonnegativity of `uncensoredEnergyVStat α X₀ X₁` for `0 < α ≤ 2` and `0 < n₀`, `0 < n₁`. -/
theorem uncensoredEnergyVStat_nonneg {d n₀ n₁ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)) (X₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ uncensoredEnergyVStat α X₀ X₁ := by
  have hρ := isNegTypeSemimetric_norm_sub_rpow (d := d) hα0 hα2
  rw [isNegTypeSemimetric_iff] at hρ
  have hpsd : Matrix.PosSemidef
      (distKernel (fun x y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ α) 0) :=
    (posSemidef_distKernel_iff hρ.1 (TauCeti.isConditionallyNegDef_iff.mp hρ.2.2).1 0).mpr hρ.2.2
  rw [uncensoredEnergyVStat_eq_two_mul_uncensoredMmdVStat_distKernel hn₀ hn₁ α 0 X₀ X₁]
  exact mul_nonneg zero_le_two (uncensoredMmdVStat_nonneg hpsd X₀ X₁)

/-- Nonnegativity of 1D `realUncensoredEnergyVStat α X₀ X₁` for `0 < α ≤ 2` and `0 < n₀`,
`0 < n₁`. -/
theorem realUncensoredEnergyVStat_nonneg {n₀ n₁ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    0 ≤ realUncensoredEnergyVStat α X₀ X₁ := by
  rw [← uncensoredEnergyVStat_comp_euclideanFinOneEquiv_symm]
  exact uncensoredEnergyVStat_nonneg hα0 hα2 hn₀ hn₁ _ _

private lemma integral_cross_sum {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {P₀ P₁ : Measure V} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {n₀ n₁ : ℕ} {X₀ : Fin n₀ → Ω → V} {X₁ : Fin n₁ → Ω → V}
    (hX₀ : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₁ : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₀₁ : ∀ i j, IndepFun (X₀ i) (X₁ j) μ) (h : V → V → ℝ)
    (hh : Integrable (Function.uncurry h) (P₀.prod P₁)) :
    Integrable (fun ω ↦ ∑ i : Fin n₀, ∑ j : Fin n₁, h (X₀ i ω) (X₁ j ω)) μ ∧
      (∫ ω, (∑ i : Fin n₀, ∑ j : Fin n₁, h (X₀ i ω) (X₁ j ω)) ∂μ) =
        ((n₀ : ℝ) * (n₁ : ℝ)) * ∫ x, ∫ y, h x y ∂P₁ ∂P₀ := by
  cases n₀ with
  | zero => simp
  | succ m₀ =>
    have _ : IsProbabilityMeasure μ := (hX₀ 0).isProbabilityMeasure
    have hpair : ∀ (i : Fin (m₀ + 1)) (j : Fin n₁),
        HasLaw (fun ω ↦ (X₀ i ω, X₁ j ω)) (P₀.prod P₁) μ :=
      fun i j ↦ (hX₀₁ i j).hasLaw_prod (hX₀ i) (hX₁ j)
    have hint_ij : ∀ (i : Fin (m₀ + 1)) (j : Fin n₁),
        Integrable (fun ω ↦ h (X₀ i ω) (X₁ j ω)) μ :=
      fun i j ↦ (hpair i j).integrable_comp hh
    have heq_ij : ∀ (i : Fin (m₀ + 1)) (j : Fin n₁),
        (∫ ω, h (X₀ i ω) (X₁ j ω) ∂μ) = ∫ x, ∫ y, h x y ∂P₁ ∂P₀ := fun i j ↦
      ((hpair i j).integral_comp hh.aestronglyMeasurable).trans
        (integral_prod (Function.uncurry h) hh)
    refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hint_ij _ j, heq_ij, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integral_offDiag_sum {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {P : Measure V} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → V}
    (hX : ∀ i, HasLaw (X i) P μ) (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (h : V → V → ℝ) (hh : Integrable (Function.uncurry h) (P.prod P)) :
    Integrable (fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, h (X i ω) (X j ω)) μ ∧
      (∫ ω, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, h (X i ω) (X j ω)) ∂μ) =
        ((n : ℝ) * ((n : ℝ) - 1)) * ∫ x, ∫ x', h x x' ∂P ∂P := by
  cases n with
  | zero => simp
  | succ m =>
    have _ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure
    have hpair : ∀ (i j : Fin (m + 1)), i ≠ j →
        HasLaw (fun ω ↦ (X i ω, X j ω)) (P.prod P) μ :=
      fun i j hij ↦ (hIndep hij).hasLaw_prod (hX i) (hX j)
    have hint_ij : ∀ (i j : Fin (m + 1)), i ≠ j →
        Integrable (fun ω ↦ h (X i ω) (X j ω)) μ :=
      fun i j hij ↦ (hpair i j hij).integrable_comp hh
    have heq_ij : ∀ (i j : Fin (m + 1)), i ≠ j →
        (∫ ω, h (X i ω) (X j ω) ∂μ) = ∫ x, ∫ x', h x x' ∂P ∂P := fun i j hij ↦
      ((hpair i j hij).integral_comp hh.aestronglyMeasurable).trans
        (integral_prod (Function.uncurry h) hh)
    refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _
      fun j hj ↦ hint_ij i j (Finset.ne_of_mem_erase hj).symm, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _
      fun j hj ↦ hint_ij i j (Finset.ne_of_mem_erase hj).symm]
    have hinner : ∀ i : Fin (m + 1),
        (∫ ω, (∑ j ∈ Finset.univ.erase i, h (X i ω) (X j ω)) ∂μ) =
          (m : ℝ) * ∫ x, ∫ x', h x x' ∂P ∂P := fun i ↦ by
      rw [integral_finsetSum _ fun j hj ↦ hint_ij i j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_congr rfl fun j hj ↦ heq_ij i j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

private lemma integral_full_sq_sum {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {P : Measure V} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → V}
    (hX : ∀ i, HasLaw (X i) P μ) (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (h : V → V → ℝ) (hdiag : Integrable (fun x ↦ h x x) P)
    (hh : Integrable (Function.uncurry h) (P.prod P)) :
    Integrable (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, h (X i ω) (X j ω)) μ ∧
      (∫ ω, (∑ i : Fin n, ∑ j : Fin n, h (X i ω) (X j ω)) ∂μ) =
        (n : ℝ) * (∫ x, h x x ∂P) + ((n : ℝ) * ((n : ℝ) - 1)) * ∫ x, ∫ x', h x x' ∂P ∂P := by
  cases n with
  | zero => simp
  | succ m =>
    have _ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure
    obtain ⟨hoff_int, hoff_eq⟩ := integral_offDiag_sum hX hIndep h hh
    have hd_int : ∀ i : Fin (m + 1), Integrable (fun ω ↦ h (X i ω) (X i ω)) μ :=
      fun i ↦ (hX i).integrable_comp hdiag
    have hd_sum_int : Integrable (fun ω ↦ ∑ i : Fin (m + 1), h (X i ω) (X i ω)) μ :=
      integrable_finsetSum _ fun i _ ↦ hd_int i
    have hsplit : (fun ω ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), h (X i ω) (X j ω)) =
        fun ω ↦ (∑ i : Fin (m + 1), h (X i ω) (X i ω)) +
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, h (X i ω) (X j ω) := funext fun ω ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        (Finset.add_sum_erase Finset.univ (fun j ↦ h (X i ω) (X j ω)) (Finset.mem_univ i)).symm
    rw [hsplit]
    refine ⟨hd_sum_int.add hoff_int, ?_⟩
    rw [integral_add hd_sum_int hoff_int, hoff_eq, integral_finsetSum _ fun i _ ↦ hd_int i]
    have hd_eq : ∀ i : Fin (m + 1), (∫ ω, h (X i ω) (X i ω) ∂μ) = ∫ x, h x x ∂P :=
      fun i ↦ (hX i).integral_comp hdiag.aestronglyMeasurable
    simp_rw [hd_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact finite-sample expectation of `uncensoredEnergyVStat`, exhibiting the positive
$O(1 / n_0 + 1 / n_1)$ finite-sample bias over `alphaEnergyDist α P₀ P₁`. -/
theorem integral_uncensoredEnergyVStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n₀ n₁ : ℕ} {α : ℝ} (hα : 0 < α) (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP₀ : Integrable (fun x ↦ ‖x‖ ^ α) P₀)
    (hP₁ : Integrable (fun y ↦ ‖y‖ ^ α) P₁)
    {X₀ : Fin n₀ → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ : Fin n₁ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₁ : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (hX₀₁_indep : ∀ i j, IndepFun (X₀ i) (X₁ j) μ) :
    (∫ ω, uncensoredEnergyVStat α (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω) ∂μ) =
      alphaEnergyDist α P₀ P₁ +
        (1 / (n₀ : ℝ)) * (∫ x, ∫ x', ‖x - x'‖ ^ α ∂P₀ ∂P₀) +
        (1 / (n₁ : ℝ)) * (∫ y, ∫ y', ‖y - y'‖ ^ α ∂P₁ ∂P₁) := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have hn₁' : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  let ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦ ‖x - y‖ ^ α
  have hdiag : ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun x ↦ ρ x x) ν ∧ (∫ x, ρ x x ∂ν) = 0 := fun ν ↦ by
    simp [ρ, Real.zero_rpow hα.ne']
  obtain ⟨hc_int, hc_eq⟩ := integral_cross_sum hX₀ hX₁ hX₀₁_indep ρ
    (integrable_norm_sub_rpow_prod hα hP₀ hP₁)
  obtain ⟨h0_int, h0_eq⟩ := integral_full_sq_sum hX₀ hX₀_indep ρ (hdiag P₀).1
    (integrable_norm_sub_rpow_prod hα hP₀ hP₀)
  obtain ⟨h1_int, h1_eq⟩ := integral_full_sq_sum hX₁ hX₁_indep ρ (hdiag P₁).1
    (integrable_norm_sub_rpow_prod hα hP₁ hP₁)
  simp_rw [uncensoredEnergyVStat_def]
  have h12 : Integrable (fun ω ↦
      (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, ‖X₀ i ω - X₁ j ω‖ ^ α) -
        (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, ‖X₀ i ω - X₀ j ω‖ ^ α)) μ :=
    (hc_int.const_mul _).sub (h0_int.const_mul _)
  rw [integral_sub h12 (h1_int.const_mul _),
    integral_sub (hc_int.const_mul _) (h0_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hc_eq, h0_eq, h1_eq, (hdiag P₀).2, (hdiag P₁).2, alphaEnergyDist_def]
  field_simp [hn₀', hn₁']; ring

/-- Exact finite-sample expectation of 1D `realUncensoredEnergyVStat`. -/
theorem integral_realUncensoredEnergyVStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n₀ n₁ : ℕ} {α : ℝ} (hα : 0 < α) (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP₀ : Integrable (fun x ↦ |x| ^ α) P₀) (hP₁ : Integrable (fun y ↦ |y| ^ α) P₁)
    {X₀ : Fin n₀ → Ω → ℝ} {X₁ : Fin n₁ → Ω → ℝ}
    (hX₀ : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₁ : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (hX₀₁_indep : ∀ i j, IndepFun (X₀ i) (X₁ j) μ) :
    (∫ ω, realUncensoredEnergyVStat α (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω) ∂μ) =
      realAlphaEnergyDist α P₀ P₁ +
        (1 / (n₀ : ℝ)) * (∫ x, ∫ x', |x - x'| ^ α ∂P₀ ∂P₀) +
        (1 / (n₁ : ℝ)) * (∫ y, ∫ y', |y - y'| ^ α ∂P₁ ∂P₁) := by
  let e := euclideanFinOneEquiv.symm
  have he_meas : Measurable e := e.continuous.measurable
  have _ : IsProbabilityMeasure (P₀.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P₁.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have hQ₀_int : Integrable (fun z ↦ ‖z‖ ^ α) (P₀.map e) :=
    e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP₀.congr (ae_of_all _ fun _ ↦ by dsimp; rw [e.norm_map, Real.norm_eq_abs]))
  have hQ₁_int : Integrable (fun z ↦ ‖z‖ ^ α) (P₁.map e) :=
    e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP₁.congr (ae_of_all _ fun _ ↦ by dsimp; rw [e.norm_map, Real.norm_eq_abs]))
  have hp : ∀ (ν : Measure ℝ),
      (∫ z, ∫ z', ‖z - z'‖ ^ α ∂(ν.map e) ∂(ν.map e)) = ∫ x, ∫ x', |x - x'| ^ α ∂ν ∂ν := fun ν ↦ by
    have hm := e.isometry.isClosedEmbedding.measurableEmbedding
    rw [hm.integral_map]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; rw [hm.integral_map]
    exact integral_congr_ae (ae_of_all _ fun x' ↦ by
      dsimp only; rw [← map_sub, e.norm_map, Real.norm_eq_abs])
  have hcongr : (fun ω ↦ realUncensoredEnergyVStat α (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω)) =
      fun ω ↦ uncensoredEnergyVStat α (fun i ↦ (e ∘ X₀ i) ω) (fun j ↦ (e ∘ X₁ j) ω) :=
    funext fun ω ↦ (uncensoredEnergyVStat_comp_euclideanFinOneEquiv_symm α _ _).symm
  rw [hcongr, integral_uncensoredEnergyVStat hα hn₀ hn₁ hQ₀_int hQ₁_int
      (fun i ↦ (hasLaw_map he_meas.aemeasurable).comp (hX₀ i))
      (fun j ↦ (hasLaw_map he_meas.aemeasurable).comp (hX₁ j))
      (fun _ _ hij ↦ (hX₀_indep hij).comp he_meas he_meas)
      (fun _ _ hij ↦ (hX₁_indep hij).comp he_meas he_meas)
      (fun i j ↦ (hX₀₁_indep i j).comp he_meas he_meas),
    ← realAlphaEnergyDist_eq_alphaEnergyDist_fin_one, hp P₀, hp P₁]

private lemma double_integral_norm_sub_rpow_pos_of_ne_dirac {d : ℕ} {α : ℝ} (hα : 0 < α)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP : Integrable (fun x ↦ ‖x‖ ^ α) P)
    (hne : ∀ c : EuclideanSpace ℝ (Fin d), P ≠ Measure.dirac c) :
    0 < ∫ x, ∫ x', ‖x - x'‖ ^ α ∂P ∂P := by
  have hint := integrable_norm_sub_rpow_prod hα hP hP
  rw [← integral_prod _ hint]
  have hnn : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ ‖p.1 - p.2‖ ^ α := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) α
  refine lt_of_le_of_ne (integral_nonneg hnn) (fun hzero ↦ ?_)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero.symm
  have hae2 : ∀ᵐ x ∂P, ∀ᵐ x' ∂P, ‖x - x'‖ ^ α = 0 := Measure.ae_ae_of_ae_prod hae
  obtain ⟨c, hc⟩ := hae2.exists
  have hc_eq : ∀ᵐ x' ∂P, x' = c := hc.mono fun x' hx' ↦ by
    have h0 : ‖c - x'‖ = 0 := by
      by_contra hne0
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)) α).ne' hx'
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have hcompl : P {c}ᶜ = 0 := by rwa [ae_iff] at hc_eq
  refine hne c (Measure.ext fun s hs ↦ ?_)
  by_cases hcs : c ∈ s
  · have huniv : P s = 1 := by
      have h1 : P Set.univ = 1 := measure_univ
      have hsub : Set.univ \ s ⊆ {c}ᶜ := fun y hy hyc ↦ hy.2 (hyc ▸ hcs)
      have hdiff0 : P (Set.univ \ s) = 0 := measure_mono_null hsub hcompl
      have had := measure_sdiff (Set.subset_univ s) hs.nullMeasurableSet (measure_ne_top P s)
      rw [hdiff0, h1] at had
      have hle1 : 1 ≤ P s := tsub_eq_zero_iff_le.mp had.symm
      exact le_antisymm prob_le_one hle1
    rw [huniv, Measure.dirac_apply' c hs, Set.indicator_of_mem hcs, Pi.one_apply]
  · have hsub : s ⊆ {c}ᶜ := fun y hys hyc ↦ hcs (hyc ▸ hys)
    rw [measure_mono_null hsub hcompl, Measure.dirac_apply' c hs, Set.indicator_of_notMem hcs]

/-- Strict positive finite-sample bias of `uncensoredEnergyVStat` whenever at least one sample law
`P₀` is non-degenerate (`∀ c, P₀ ≠ Measure.dirac c`). -/
theorem alphaEnergyDist_lt_integral_uncensoredEnergyVStat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d n₀ n₁ : ℕ} {α : ℝ} (hα : 0 < α) (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP₀ : Integrable (fun x ↦ ‖x‖ ^ α) P₀)
    (hP₁ : Integrable (fun y ↦ ‖y‖ ^ α) P₁)
    (hne : ∀ c : EuclideanSpace ℝ (Fin d), P₀ ≠ Measure.dirac c)
    {X₀ : Fin n₀ → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ : Fin n₁ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₁ : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (hX₀₁_indep : ∀ i j, IndepFun (X₀ i) (X₁ j) μ) :
    alphaEnergyDist α P₀ P₁ <
      ∫ ω, uncensoredEnergyVStat α (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω) ∂μ := by
  rw [integral_uncensoredEnergyVStat hα hn₀ hn₁ hP₀ hP₁ hX₀ hX₁ hX₀_indep hX₁_indep hX₀₁_indep]
  have hpos₀ : 0 < (1 / (n₀ : ℝ)) * ∫ x, ∫ x', ‖x - x'‖ ^ α ∂P₀ ∂P₀ :=
    mul_pos (by positivity) (double_integral_norm_sub_rpow_pos_of_ne_dirac hα hP₀ hne)
  have hnn₁ : 0 ≤ (1 / (n₁ : ℝ)) * ∫ y, ∫ y', ‖y - y'‖ ^ α ∂P₁ ∂P₁ :=
    mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) α)
  linarith

/-- Exact finite-sample expectation of `uncensoredMmdVStat`, exhibiting the $O(1 / n_0 + 1 / n_1)$
diagonal bias over `mmdSq K P₀ P₁`. -/
theorem integral_uncensoredMmdVStat {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    {K : V → V → ℝ} {P₀ P₁ : Measure V} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hK_d0 : Integrable (fun x ↦ K x x) P₀) (hK_d1 : Integrable (fun y ↦ K y y) P₁)
    (hK_00 : Integrable (Function.uncurry K) (P₀.prod P₀))
    (hK_11 : Integrable (Function.uncurry K) (P₁.prod P₁))
    (hK_01 : Integrable (Function.uncurry K) (P₀.prod P₁))
    {X₀ : Fin n₀ → Ω → V} {X₁ : Fin n₁ → Ω → V}
    (hX₀ : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₁ : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (hX₀₁_indep : ∀ i j, IndepFun (X₀ i) (X₁ j) μ) :
    (∫ ω, uncensoredMmdVStat K (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω) ∂μ) =
      mmdSq K P₀ P₁ +
        (1 / (n₀ : ℝ)) * ((∫ x, K x x ∂P₀) - ∫ x, ∫ x', K x x' ∂P₀ ∂P₀) +
        (1 / (n₁ : ℝ)) * ((∫ y, K y y ∂P₁) - ∫ y, ∫ y', K y y' ∂P₁ ∂P₁) := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have hn₁' : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  obtain ⟨h0_int, h0_eq⟩ := integral_full_sq_sum hX₀ hX₀_indep K hK_d0 hK_00
  obtain ⟨h1_int, h1_eq⟩ := integral_full_sq_sum hX₁ hX₁_indep K hK_d1 hK_11
  obtain ⟨hc_int, hc_eq⟩ := integral_cross_sum hX₀ hX₁ hX₀₁_indep K hK_01
  simp_rw [uncensoredMmdVStat_def]
  have h01_int : Integrable (fun ω ↦
      (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₀ i ω) (X₀ j ω)) +
        (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₁ i ω) (X₁ j ω))) μ :=
    (h0_int.const_mul _).add (h1_int.const_mul _)
  rw [integral_sub h01_int (hc_int.const_mul _),
    integral_add (h0_int.const_mul _) (h1_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    h0_eq, h1_eq, hc_eq, mmdSq_def]
  field_simp [hn₀', hn₁']; ring

/-- **Exact unbiasedness of `uncensoredEnergyUStat`**: for `2 ≤ n₀` and `2 ≤ n₁`,
`𝔼[uncensoredEnergyUStat α X₀ X₁] = alphaEnergyDist α P₀ P₁`. -/
theorem integral_uncensoredEnergyUStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n₀ n₁ : ℕ} {α : ℝ} (hα : 0 < α) (hn₀ : 2 ≤ n₀) (hn₁ : 2 ≤ n₁)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP₀ : Integrable (fun x ↦ ‖x‖ ^ α) P₀)
    (hP₁ : Integrable (fun y ↦ ‖y‖ ^ α) P₁)
    {X₀ : Fin n₀ → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ : Fin n₁ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₁ : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (hX₀₁_indep : ∀ i j, IndepFun (X₀ i) (X₁ j) μ) :
    (∫ ω, uncensoredEnergyUStat α (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω) ∂μ) =
      alphaEnergyDist α P₀ P₁ := by
  have hn₀_pos : (n₀ : ℝ) ≠ 0 := by positivity
  have hn₁_pos : (n₁ : ℝ) ≠ 0 := by positivity
  have hn₀_sub : (n₀ : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    linarith
  have hn₁_sub : (n₁ : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    linarith
  let ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦ ‖x - y‖ ^ α
  obtain ⟨hc_int, hc_eq⟩ := integral_cross_sum hX₀ hX₁ hX₀₁_indep ρ
    (integrable_norm_sub_rpow_prod hα hP₀ hP₁)
  obtain ⟨h0_int, h0_eq⟩ := integral_offDiag_sum hX₀ hX₀_indep ρ
    (integrable_norm_sub_rpow_prod hα hP₀ hP₀)
  obtain ⟨h1_int, h1_eq⟩ := integral_offDiag_sum hX₁ hX₁_indep ρ
    (integrable_norm_sub_rpow_prod hα hP₁ hP₁)
  simp_rw [uncensoredEnergyUStat_def]
  have h12 : Integrable (fun ω ↦
      (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, ‖X₀ i ω - X₁ j ω‖ ^ α) -
        (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) *
          (∑ i, ∑ j ∈ Finset.univ.erase i, ‖X₀ i ω - X₀ j ω‖ ^ α)) μ :=
    (hc_int.const_mul _).sub (h0_int.const_mul _)
  rw [integral_sub h12 (h1_int.const_mul _),
    integral_sub (hc_int.const_mul _) (h0_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hc_eq, h0_eq, h1_eq, alphaEnergyDist_def]
  change 2 / ((n₀ : ℝ) * (n₁ : ℝ)) *
        ((n₀ : ℝ) * (n₁ : ℝ) * ∫ x, ∫ y, ρ x y ∂P₁ ∂P₀) -
      1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1)) *
        ((n₀ : ℝ) * ((n₀ : ℝ) - 1) * ∫ x, ∫ x', ρ x x' ∂P₀ ∂P₀) -
      1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1)) *
        ((n₁ : ℝ) * ((n₁ : ℝ) - 1) * ∫ y, ∫ y', ρ y y' ∂P₁ ∂P₁) =
    2 * ∫ x, ∫ y, ρ x y ∂P₁ ∂P₀ - ∫ x, ∫ x', ρ x x' ∂P₀ ∂P₀ -
      ∫ y, ∫ y', ρ y y' ∂P₁ ∂P₁
  field_simp [hn₀_pos, hn₁_pos, hn₀_sub, hn₁_sub]

/-- **Exact unbiasedness of 1D `realUncensoredEnergyUStat`**: for `2 ≤ n₀` and `2 ≤ n₁`,
`𝔼[realUncensoredEnergyUStat α X₀ X₁] = realAlphaEnergyDist α P₀ P₁`. -/
theorem integral_realUncensoredEnergyUStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n₀ n₁ : ℕ} {α : ℝ} (hα : 0 < α) (hn₀ : 2 ≤ n₀) (hn₁ : 2 ≤ n₁)
    {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP₀ : Integrable (fun x ↦ |x| ^ α) P₀) (hP₁ : Integrable (fun y ↦ |y| ^ α) P₁)
    {X₀ : Fin n₀ → Ω → ℝ} {X₁ : Fin n₁ → Ω → ℝ}
    (hX₀ : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₁ : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (hX₀₁_indep : ∀ i j, IndepFun (X₀ i) (X₁ j) μ) :
    (∫ ω, realUncensoredEnergyUStat α (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω) ∂μ) =
      realAlphaEnergyDist α P₀ P₁ := by
  let e := euclideanFinOneEquiv.symm
  have he_meas : Measurable e := e.continuous.measurable
  have _ : IsProbabilityMeasure (P₀.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P₁.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have hQ₀_int : Integrable (fun z ↦ ‖z‖ ^ α) (P₀.map e) :=
    e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP₀.congr (ae_of_all _ fun _ ↦ by dsimp; rw [e.norm_map, Real.norm_eq_abs]))
  have hQ₁_int : Integrable (fun z ↦ ‖z‖ ^ α) (P₁.map e) :=
    e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP₁.congr (ae_of_all _ fun _ ↦ by dsimp; rw [e.norm_map, Real.norm_eq_abs]))
  have hcongr : (fun ω ↦ realUncensoredEnergyUStat α (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω)) =
      fun ω ↦ uncensoredEnergyUStat α (fun i ↦ (e ∘ X₀ i) ω) (fun j ↦ (e ∘ X₁ j) ω) :=
    funext fun ω ↦ (uncensoredEnergyUStat_comp_euclideanFinOneEquiv_symm α _ _).symm
  rw [hcongr, integral_uncensoredEnergyUStat hα hn₀ hn₁ hQ₀_int hQ₁_int
      (fun i ↦ (hasLaw_map he_meas.aemeasurable).comp (hX₀ i))
      (fun j ↦ (hasLaw_map he_meas.aemeasurable).comp (hX₁ j))
      (fun _ _ hij ↦ (hX₀_indep hij).comp he_meas he_meas)
      (fun _ _ hij ↦ (hX₁_indep hij).comp he_meas he_meas)
      (fun i j ↦ (hX₀₁_indep i j).comp he_meas he_meas),
    ← realAlphaEnergyDist_eq_alphaEnergyDist_fin_one]

/-- **Exact unbiasedness of `uncensoredMmdUStat`**: for `2 ≤ n₀` and `2 ≤ n₁`,
`𝔼[uncensoredMmdUStat K X₀ X₁] = mmdSq K P₀ P₁`. -/
theorem integral_uncensoredMmdUStat {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {n₀ n₁ : ℕ} (hn₀ : 2 ≤ n₀) (hn₁ : 2 ≤ n₁)
    {K : V → V → ℝ} {P₀ P₁ : Measure V} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hK_00 : Integrable (Function.uncurry K) (P₀.prod P₀))
    (hK_11 : Integrable (Function.uncurry K) (P₁.prod P₁))
    (hK_01 : Integrable (Function.uncurry K) (P₀.prod P₁))
    {X₀ : Fin n₀ → Ω → V} {X₁ : Fin n₁ → Ω → V}
    (hX₀ : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₁ : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (hX₀₁_indep : ∀ i j, IndepFun (X₀ i) (X₁ j) μ) :
    (∫ ω, uncensoredMmdUStat K (fun i ↦ X₀ i ω) (fun j ↦ X₁ j ω) ∂μ) = mmdSq K P₀ P₁ := by
  have hn₀_pos : (n₀ : ℝ) ≠ 0 := by positivity
  have hn₁_pos : (n₁ : ℝ) ≠ 0 := by positivity
  have hn₀_sub : (n₀ : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    linarith
  have hn₁_sub : (n₁ : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    linarith
  obtain ⟨h0_int, h0_eq⟩ := integral_offDiag_sum hX₀ hX₀_indep K hK_00
  obtain ⟨h1_int, h1_eq⟩ := integral_offDiag_sum hX₁ hX₁_indep K hK_11
  obtain ⟨hc_int, hc_eq⟩ := integral_cross_sum hX₀ hX₁ hX₀₁_indep K hK_01
  simp_rw [uncensoredMmdUStat_def]
  have h01_int : Integrable (fun ω ↦
      (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) *
          (∑ i, ∑ j ∈ Finset.univ.erase i, K (X₀ i ω) (X₀ j ω)) +
        (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) *
          (∑ i, ∑ j ∈ Finset.univ.erase i, K (X₁ i ω) (X₁ j ω))) μ :=
    (h0_int.const_mul _).add (h1_int.const_mul _)
  rw [integral_sub h01_int (hc_int.const_mul _),
    integral_add (h0_int.const_mul _) (h1_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    h0_eq, h1_eq, hc_eq, mmdSq_def]
  field_simp [hn₀_pos, hn₁_pos, hn₀_sub, hn₁_sub]

private lemma sum_offDiag_fin_two {α : Type*} [AddCommMonoid α] (f : Fin 2 → Fin 2 → α) :
    (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, f i j) = f 0 1 + f 1 0 := by
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Finset.sum_singleton]

private lemma expMeasure_one_standing_props :
    IsProbabilityMeasure (expMeasure 1) ∧ NullSingletonClass (expMeasure 1) ∧
      expMeasure 1 (Set.Iic 0) = 0 ∧ Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure 1) := by
  refine ⟨isProbabilityMeasure_expMeasure zero_lt_one, inferInstance, ?_,
    TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2⟩
  have hae : ∀ᵐ x ∂(expMeasure 1), x ∉ Set.Iic (0 : ℝ) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx hmem ↦
      not_lt_of_ge (Set.mem_Iic.mp hmem) hx
  exact measure_mono_null (fun x hx ↦ not_not_intro hx) (ae_iff.mp hae)

private lemma expMeasure_one_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < expMeasure 1 (Set.Ioo a b) := by
  have hmem : (a + b) / 2 ∈ (expMeasure 1).support := by
    rw [TauCeti.Probability.support_expMeasure zero_lt_one]
    exact Set.mem_Ici.mpr (by linarith)
  exact (Measure.mem_support_iff_forall ((a + b) / 2)).mp hmem (Set.Ioo a b)
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)

private lemma twoSample_finTwo_box_pos {a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁)
    (hc₀ : 0 ≤ c₀) (hcd₀ : c₀ < d₀) (hc₁ : 0 ≤ c₁) (hcd₁ : c₁ < d₁) :
    0 < ((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin 2 ↦ expMeasure 1))
        ({x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} ×ˢ
          {y : Fin 2 → ℝ | y 0 ∈ Set.Ioo c₀ d₀ ∧ y 1 ∈ Set.Ioo c₁ d₁}) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ expMeasure 1) :=
    Measure.pi.instIsProbabilityMeasure _
  have hset : ∀ (u₀ v₀ u₁ v₁ : ℝ),
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo u₀ v₀ ∧ x 1 ∈ Set.Ioo u₁ v₁} =
        Set.univ.pi ![Set.Ioo u₀ v₀, Set.Ioo u₁ v₁] := fun u₀ v₀ u₁ v₁ ↦ by
    ext x; simp [Fin.forall_fin_two]
  rw [Measure.prod_prod, hset, hset, Measure.pi_pi, Measure.pi_pi,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ENNReal.mul_pos
    ((ENNReal.mul_pos (expMeasure_one_Ioo_pos ha₀ hab₀).ne'
      (expMeasure_one_Ioo_pos ha₁ hab₁).ne').ne')
    ((ENNReal.mul_pos (expMeasure_one_Ioo_pos hc₀ hcd₀).ne'
      (expMeasure_one_Ioo_pos hc₁ hcd₁).ne').ne')

/-- Deterministic negative-value witness for `realUncensoredEnergyUStat 1`: when `X₀ 0, X₁ 0 ∈
(1, 2)` and `X₀ 1, X₁ 1 ∈ (4, 5)`, `realUncensoredEnergyUStat 1 X₀ X₁ < 0`. -/
theorem realUncensoredEnergyUStat_neg_of_mem_Ioo {X₀ X₁ : Fin 2 → ℝ}
    (hX₀0 : X₀ 0 ∈ Set.Ioo 1 2) (hX₀1 : X₀ 1 ∈ Set.Ioo 4 5)
    (hX₁0 : X₁ 0 ∈ Set.Ioo 1 2) (hX₁1 : X₁ 1 ∈ Set.Ioo 4 5) :
    realUncensoredEnergyUStat 1 X₀ X₁ < 0 := by
  rw [realUncensoredEnergyUStat_def, sum_offDiag_fin_two, sum_offDiag_fin_two,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.rpow_one]
  have ha0 : |X₀ 0 - X₀ 1| = X₀ 1 - X₀ 0 := by
    rw [abs_of_neg (by linarith [hX₀0.2, hX₀1.1])]
    ring
  have ha1 : |X₀ 1 - X₀ 0| = X₀ 1 - X₀ 0 := abs_of_pos (by linarith [hX₀0.2, hX₀1.1])
  have hb0 : |X₁ 0 - X₁ 1| = X₁ 1 - X₁ 0 := by
    rw [abs_of_neg (by linarith [hX₁0.2, hX₁1.1])]
    ring
  have hb1 : |X₁ 1 - X₁ 0| = X₁ 1 - X₁ 0 := abs_of_pos (by linarith [hX₁0.2, hX₁1.1])
  have hc01 : |X₀ 0 - X₁ 1| = X₁ 1 - X₀ 0 := by
    rw [abs_of_neg (by linarith [hX₀0.2, hX₁1.1])]
    ring
  have hc10 : |X₀ 1 - X₁ 0| = X₀ 1 - X₁ 0 := abs_of_pos (by linarith [hX₀1.1, hX₁0.2])
  have hc00 : |X₀ 0 - X₁ 0| < 1 := abs_lt.mpr ⟨by linarith [hX₀0.1, hX₁0.2],
    by linarith [hX₀0.2, hX₁0.1]⟩
  have hc11 : |X₀ 1 - X₁ 1| < 1 := abs_lt.mpr ⟨by linarith [hX₀1.1, hX₁1.2],
    by linarith [hX₀1.2, hX₁1.1]⟩
  rw [ha0, ha1, hb0, hb1, hc01, hc10]
  norm_num only
  have h1 : 1 / 2 * (|X₀ 0 - X₁ 0| + (X₁ 1 - X₀ 0) + (X₀ 1 - X₁ 0 + |X₀ 1 - X₁ 1|)) -
      1 / 2 * (X₀ 1 - X₀ 0 + (X₀ 1 - X₀ 0)) - 1 / 2 * (X₁ 1 - X₁ 0 + (X₁ 1 - X₁ 0)) =
      (|X₀ 0 - X₁ 0| + |X₀ 1 - X₁ 1| - (X₀ 1 - X₀ 0) - (X₁ 1 - X₁ 0)) / 2 := by ring
  rw [h1]
  linarith [hc00, hc11, hX₀0.2, hX₀1.1, hX₁0.2, hX₁1.1]

/-- Deterministic negative-value witness for `uncensoredMmdUStat (laplacianKernel 1)` on `Fin 2`. -/
theorem uncensoredMmdUStat_laplacianKernel_neg_of_mem_Ioo {X₀ X₁ : Fin 2 → ℝ}
    (hX₀0 : X₀ 0 ∈ Set.Ioo 1 2) (hX₀1 : X₀ 1 ∈ Set.Ioo 4 5)
    (hX₁0 : X₁ 0 ∈ Set.Ioo 1 2) (hX₁1 : X₁ 1 ∈ Set.Ioo 4 5) :
    uncensoredMmdUStat (laplacianKernel 1) X₀ X₁ < 0 := by
  rw [uncensoredMmdUStat_def, sum_offDiag_fin_two, sum_offDiag_fin_two,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsym0 : laplacianKernel 1 (X₀ 1) (X₀ 0) = laplacianKernel 1 (X₀ 0) (X₀ 1) :=
    laplacianKernel_symm 1 _ _
  have hsym1 : laplacianKernel 1 (X₁ 1) (X₁ 0) = laplacianKernel 1 (X₁ 0) (X₁ 1) :=
    laplacianKernel_symm 1 _ _
  have hg0 : laplacianKernel 1 (X₀ 0) (X₀ 1) < Real.exp (-2) := by
    rw [laplacianKernel_def, Real.exp_lt_exp]
    have : 2 < |X₀ 0 - X₀ 1| := by
      rw [abs_of_neg (by linarith [hX₀0.2, hX₀1.1])]; linarith [hX₀0.2, hX₀1.1]
    linarith
  have hg1 : laplacianKernel 1 (X₁ 0) (X₁ 1) < Real.exp (-2) := by
    rw [laplacianKernel_def, Real.exp_lt_exp]
    have : 2 < |X₁ 0 - X₁ 1| := by
      rw [abs_of_neg (by linarith [hX₁0.2, hX₁1.1])]; linarith [hX₁0.2, hX₁1.1]
    linarith
  have hc00 : Real.exp (-1) < laplacianKernel 1 (X₀ 0) (X₁ 0) := by
    rw [laplacianKernel_def, Real.exp_lt_exp]
    have : |X₀ 0 - X₁ 0| < 1 := abs_lt.mpr ⟨by linarith [hX₀0.1, hX₁0.2],
      by linarith [hX₀0.2, hX₁0.1]⟩
    linarith
  have hc11 : Real.exp (-1) < laplacianKernel 1 (X₀ 1) (X₁ 1) := by
    rw [laplacianKernel_def, Real.exp_lt_exp]
    have : |X₀ 1 - X₁ 1| < 1 := abs_lt.mpr ⟨by linarith [hX₀1.1, hX₁1.2],
      by linarith [hX₀1.2, hX₁1.1]⟩
    linarith
  have hc01 : 0 < laplacianKernel 1 (X₀ 0) (X₁ 1) := by rw [laplacianKernel_def]; positivity
  have hc10 : 0 < laplacianKernel 1 (X₀ 1) (X₁ 0) := by rw [laplacianKernel_def]; positivity
  have hexp_two : 2 * Real.exp (-2) < Real.exp (-1) := by
    have hehalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have he1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      calc (9 / 4 : ℝ) = (3 / 2) * (3 / 2) := by norm_num
        _ ≤ Real.exp (1 / 2) * Real.exp (1 / 2) := by nlinarith
        _ = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he2_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
    calc 2 * Real.exp (-2) < Real.exp 1 * Real.exp (-2) := by nlinarith
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [hsym0, hsym1]; norm_num; linarith

private lemma expMeasure_finTwo_posProb_of_box (a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁ : ℝ)
    (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁)
    (hc₀ : 0 ≤ c₀) (hcd₀ : c₀ < d₀) (hc₁ : 0 ≤ c₁) (hcd₁ : c₁ < d₁)
    {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    (hsub : ({x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} ×ˢ
        {y : Fin 2 → ℝ | y 0 ∈ Set.Ioo c₀ d₀ ∧ y 1 ∈ Set.Ioo c₁ d₁}) ⊆ S) :
    0 < ((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin 2 ↦ expMeasure 1)) S :=
  lt_of_lt_of_le (twoSample_finTwo_box_pos ha₀ hab₀ ha₁ hab₁ hc₀ hcd₀ hc₁ hcd₁)
    (measure_mono hsub)

private lemma expMeasure_finTwo_props :
    IsProbabilityMeasure (expMeasure 1) ∧ NullSingletonClass (expMeasure 1) ∧
      expMeasure 1 (Set.Iic 0) = 0 ∧ Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure 1) ∧
      IsProbabilityMeasure
        ((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin 2 ↦ expMeasure 1)) := by
  obtain ⟨hP_prob, hP_null, hP_supp, hP_int⟩ := expMeasure_one_standing_props
  have _ : IsProbabilityMeasure (expMeasure 1) := hP_prob
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ expMeasure 1) :=
    Measure.pi.instIsProbabilityMeasure _
  exact ⟨hP_prob, hP_null, hP_supp, hP_int, inferInstance⟩

private lemma expMeasure_finTwo_witness (a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁ : ℝ)
    (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁)
    (hc₀ : 0 ≤ c₀) (hcd₀ : c₀ < d₀) (hc₁ : 0 ≤ c₁) (hcd₁ : c₁ < d₁)
    (S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (hsub : ({x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} ×ˢ
        {y : Fin 2 → ℝ | y 0 ∈ Set.Ioo c₀ d₀ ∧ y 1 ∈ Set.Ioo c₁ d₁}) ⊆ S) :
    let P := expMeasure 1
    let μ := (Measure.pi fun _ : Fin 2 ↦ P).prod (Measure.pi fun _ : Fin 2 ↦ P)
    IsProbabilityMeasure P ∧ NullSingletonClass P ∧ P (Set.Iic 0) = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ 2) P ∧ IsProbabilityMeasure μ ∧ 0 < μ S := by
  obtain ⟨hP_prob, hP_null, hP_supp, hP_int, hμ_prob⟩ := expMeasure_finTwo_props
  exact ⟨hP_prob, hP_null, hP_supp, hP_int, hμ_prob,
    expMeasure_finTwo_posProb_of_box a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁
      ha₀ hab₀ ha₁ hab₁ hc₀ hcd₀ hc₁ hcd₁ hsub⟩

/-- Continuous-law positive-probability witness under `expMeasure 1` on `(0, ∞)` with finite second
moments where both `realUncensoredEnergyUStat 1` and `uncensoredMmdUStat (laplacianKernel 1)` are
strictly negative on `Fin 2`. -/
theorem exists_posProb_expMeasure_uncensoredUStat_neg :
    IsProbabilityMeasure (expMeasure 1) ∧ NullSingletonClass (expMeasure 1) ∧
      expMeasure 1 (Set.Iic 0) = 0 ∧ Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure 1) ∧
      IsProbabilityMeasure
        ((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin 2 ↦ expMeasure 1)) ∧
      0 < ((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod
            (Measure.pi fun _ : Fin 2 ↦ expMeasure 1))
          {ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
            realUncensoredEnergyUStat 1 ω.1 ω.2 < 0 ∧
              uncensoredMmdUStat (laplacianKernel 1) ω.1 ω.2 < 0} :=
  expMeasure_finTwo_witness 1 2 4 5 1 2 4 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
    fun _ hω ↦ ⟨realUncensoredEnergyUStat_neg_of_mem_Ioo hω.1.1 hω.1.2 hω.2.1 hω.2.2,
      uncensoredMmdUStat_laplacianKernel_neg_of_mem_Ioo hω.1.1 hω.1.2 hω.2.1 hω.2.2⟩

/-- Literal formula printed for the MMD $V$-statistic in the source text, with signs
`2/(n₀ n₁) cross - 1/n₀^2 group0 + 1/n₁^2 group1`. -/
noncomputable def literalEq14MmdVStat {V : Type*} {n₀ n₁ : ℕ} (K : V → V → ℝ)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) : ℝ :=
  (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, K (X₀ i) (X₁ j)) -
    (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₀ i) (X₀ j)) +
    (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₁ i) (X₁ j))
lemma literalEq14MmdVStat_def {V : Type*} {n₀ n₁ : ℕ} (K : V → V → ℝ)
    (X₀ : Fin n₀ → V) (X₁ : Fin n₁ → V) :
    literalEq14MmdVStat K X₀ X₁ =
      (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, K (X₀ i) (X₁ j)) -
        (1 / (n₀ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₀ i) (X₀ j)) +
        (1 / (n₁ : ℝ) ^ 2) * (∑ i, ∑ j, K (X₁ i) (X₁ j)) := by rfl

/-- Literal formula printed for the energy $U$-statistic in the source text, with signs
`1/(n₀(n₀-1)) group0 - 1/(n₁(n₁-1)) group1 - 2/(n₀ n₁) cross` and omitted exponent $\alpha$. -/
noncomputable def literalEq15EnergyUStat {n₀ n₁ : ℕ} (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) : ℝ :=
  (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, |X₀ i - X₀ j|) -
    (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, |X₁ i - X₁ j|) -
    (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, |X₀ i - X₁ j|)
lemma literalEq15EnergyUStat_def {n₀ n₁ : ℕ} (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    literalEq15EnergyUStat X₀ X₁ =
      (1 / ((n₀ : ℝ) * ((n₀ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, |X₀ i - X₀ j|) -
        (1 / ((n₁ : ℝ) * ((n₁ : ℝ) - 1))) * (∑ i, ∑ j ∈ Finset.univ.erase i, |X₁ i - X₁ j|) -
        (2 / ((n₀ : ℝ) * (n₁ : ℝ))) * (∑ i, ∑ j, |X₀ i - X₁ j|) := by rfl

private lemma prod_finTwo_indep_laws {P : Measure ℝ} [IsProbabilityMeasure P] :
    let μ := (Measure.pi fun _ : Fin 2 ↦ P).prod (Measure.pi fun _ : Fin 2 ↦ P)
    let X₀ : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω.1 i
    let X₁ : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω.2 j
    (∀ i, HasLaw (X₀ i) P μ) ∧ (∀ j, HasLaw (X₁ j) P μ) ∧
      (Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ) ∧
      (Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) ∧
      (∀ i j, IndepFun (X₀ i) (X₁ j) μ) := by
  dsimp only
  let ν := Measure.pi fun _ : Fin 2 ↦ P
  have hfst : MeasurePreserving Prod.fst (ν.prod ν) ν := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (ν.prod ν) ν := measurePreserving_snd
  have heval : ∀ i : Fin 2, MeasurePreserving (Function.eval i) ν P :=
    fun i ↦ measurePreserving_eval (fun _ : Fin 2 ↦ P) i
  have hpi_indep : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) ν :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hindep_fst_snd : IndepFun Prod.fst Prod.snd (ν.prod ν) :=
    (indepFun_iff_hasLaw_prodMk_prod hfst.hasLaw hsnd.hasLaw).mpr HasLaw.id
  refine ⟨fun i ↦ ((heval i).comp hfst).hasLaw, fun j ↦ ((heval j).comp hsnd).hasLaw,
    fun i i' hii' ↦ ?_, fun j j' hjj' ↦ ?_,
    fun i j ↦ hindep_fst_snd.comp (measurable_pi_apply i) (measurable_pi_apply j)⟩
  · have hpi := hpi_indep.indepFun hii'
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply i').aemeasurable] at hpi
    change IndepFun ((fun x : Fin 2 → ℝ ↦ x i) ∘ Prod.fst)
      ((fun x : Fin 2 → ℝ ↦ x i') ∘ Prod.fst) (ν.prod ν)
    rw [indepFun_iff_map_prod_eq_prod_map_map
      ((measurable_pi_apply i).comp measurable_fst).aemeasurable
      ((measurable_pi_apply i').comp measurable_fst).aemeasurable]
    change (ν.prod ν).map ((fun x : Fin 2 → ℝ ↦ (x i, x i')) ∘ Prod.fst) =
      ((ν.prod ν).map ((fun x : Fin 2 → ℝ ↦ x i) ∘ Prod.fst)).prod
        ((ν.prod ν).map ((fun x : Fin 2 → ℝ ↦ x i') ∘ Prod.fst))
    rw [← Measure.map_map (by fun_prop) measurable_fst, hfst.map_eq,
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, hfst.map_eq,
      ← Measure.map_map (measurable_pi_apply i') measurable_fst, hfst.map_eq]
    exact hpi
  · have hpi := hpi_indep.indepFun hjj'
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable
      (measurable_pi_apply j').aemeasurable] at hpi
    change IndepFun ((fun x : Fin 2 → ℝ ↦ x j) ∘ Prod.snd)
      ((fun x : Fin 2 → ℝ ↦ x j') ∘ Prod.snd) (ν.prod ν)
    rw [indepFun_iff_map_prod_eq_prod_map_map
      ((measurable_pi_apply j).comp measurable_snd).aemeasurable
      ((measurable_pi_apply j').comp measurable_snd).aemeasurable]
    change (ν.prod ν).map ((fun x : Fin 2 → ℝ ↦ (x j, x j')) ∘ Prod.snd) =
      ((ν.prod ν).map ((fun x : Fin 2 → ℝ ↦ x j) ∘ Prod.snd)).prod
        ((ν.prod ν).map ((fun x : Fin 2 → ℝ ↦ x j') ∘ Prod.snd))
    rw [← Measure.map_map (by fun_prop) measurable_snd, hsnd.map_eq,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, hsnd.map_eq,
      ← Measure.map_map (measurable_pi_apply j') measurable_snd, hsnd.map_eq]
    exact hpi

/-- Standing-assumption-compliant errata witness for `literalEq14MmdVStat`: under i.i.d.
`P₀ = P₁ = expMeasure 1` on `Fin 2`, `literalEq14MmdVStat (laplacianKernel 1)` differs from
`uncensoredMmdVStat (laplacianKernel 1)` with positive probability and has strictly positive
(nonzero) expectation even though `P₀ = P₁`. -/
theorem exists_posProb_expMeasure_literalEq14MmdVStat_discrepancy :
    let P := expMeasure 1
    let μ := (Measure.pi fun _ : Fin 2 ↦ P).prod (Measure.pi fun _ : Fin 2 ↦ P)
    IsProbabilityMeasure P ∧ NullSingletonClass P ∧ P (Set.Iic 0) = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ 2) P ∧ IsProbabilityMeasure μ ∧
      0 < μ {ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        literalEq14MmdVStat (laplacianKernel 1) ω.1 ω.2 ≠
          uncensoredMmdVStat (laplacianKernel 1) ω.1 ω.2} ∧
      0 < ∫ ω, literalEq14MmdVStat (laplacianKernel 1) ω.1 ω.2 ∂μ := by
  dsimp only
  let P := expMeasure 1
  let μ := (Measure.pi fun _ : Fin 2 ↦ P).prod (Measure.pi fun _ : Fin 2 ↦ P)
  have hsub : {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 1 (3 / 2) ∧ x 1 ∈ Set.Ioo 1 (3 / 2)} ×ˢ
      {y : Fin 2 → ℝ | y 0 ∈ Set.Ioo 1 (3 / 2) ∧ y 1 ∈ Set.Ioo 1 (3 / 2)} ⊆
      {ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        literalEq14MmdVStat (laplacianKernel 1) ω.1 ω.2 ≠
          uncensoredMmdVStat (laplacianKernel 1) ω.1 ω.2} := fun ω hω hEq ↦ by
    have hdiff : literalEq14MmdVStat (laplacianKernel 1) ω.1 ω.2 -
        uncensoredMmdVStat (laplacianKernel 1) ω.1 ω.2 =
        (∑ i : Fin 2, ∑ j : Fin 2, laplacianKernel 1 (ω.1 i) (ω.2 j)) -
          (1 / 2) * (∑ i : Fin 2, ∑ j : Fin 2, laplacianKernel 1 (ω.1 i) (ω.1 j)) := by
      rw [literalEq14MmdVStat_def, uncensoredMmdVStat_def]; norm_num; ring
    have hx : ∀ i : Fin 2, ω.1 i ∈ Set.Ioo (1 : ℝ) (3 / 2) := by
      intro i; fin_cases i <;> [exact hω.1.1; exact hω.1.2]
    have hy : ∀ j : Fin 2, ω.2 j ∈ Set.Ioo (1 : ℝ) (3 / 2) := by
      intro j; fin_cases j <;> [exact hω.2.1; exact hω.2.2]
    have hlow : ∀ (i j : Fin 2), (1 / 2 : ℝ) < laplacianKernel 1 (ω.1 i) (ω.2 j) := fun i j ↦ by
      have habs : |ω.1 i - ω.2 j| < 1 / 2 := abs_lt.mpr
        ⟨by linarith [(hx i).1, (hy j).2], by linarith [(hx i).2, (hy j).1]⟩
      have hexp12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hlt : Real.exp (-1 / 2) < laplacianKernel 1 (ω.1 i) (ω.2 j) := by
        rw [laplacianKernel_def, Real.exp_lt_exp]; linarith
      linarith
    have hcross_gt : 2 < ∑ i : Fin 2, ∑ j : Fin 2, laplacianKernel 1 (ω.1 i) (ω.2 j) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [hlow 0 0, hlow 0 1, hlow 1 0, hlow 1 1]
    have hg0_le : (∑ i : Fin 2, ∑ j : Fin 2, laplacianKernel 1 (ω.1 i) (ω.1 j)) ≤ 4 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [laplacianKernel_le_one zero_le_one (ω.1 0) (ω.1 0),
        laplacianKernel_le_one zero_le_one (ω.1 0) (ω.1 1),
        laplacianKernel_le_one zero_le_one (ω.1 1) (ω.1 0),
        laplacianKernel_le_one zero_le_one (ω.1 1) (ω.1 1)]
    have hsub0 : literalEq14MmdVStat (laplacianKernel 1) ω.1 ω.2 -
        uncensoredMmdVStat (laplacianKernel 1) ω.1 ω.2 = 0 := sub_eq_zero.mpr hEq
    linarith
  obtain ⟨hP_prob, hP_null, hP_supp, hP_int, hμ_prob, hbox⟩ :=
    expMeasure_finTwo_witness 1 (3 / 2) 1 (3 / 2) 1 (3 / 2) 1 (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ hsub
  refine ⟨hP_prob, hP_null, hP_supp, hP_int, hμ_prob, hbox, ?_⟩
  · obtain ⟨hX₀, hX₁, hX₀_ind, hX₁_ind, hX₀₁_ind⟩ := prod_finTwo_indep_laws (P := P)
    have hK_prod : Integrable (Function.uncurry (laplacianKernel 1)) (P.prod P) :=
      Integrable.of_bound (continuous_laplacianKernel 1).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by
          dsimp [Function.uncurry]
          rw [abs_of_nonneg (laplacianKernel_nonneg 1 p.1 p.2)]
          exact laplacianKernel_le_one zero_le_one p.1 p.2)
    have hK_diag : Integrable (fun x : ℝ ↦ laplacianKernel 1 x x) P := by
      simp [laplacianKernel_self]
    obtain ⟨hc_int, hc_eq⟩ := integral_cross_sum hX₀ hX₁ hX₀₁_ind (laplacianKernel 1) hK_prod
    obtain ⟨h0_int, h0_eq⟩ := integral_full_sq_sum hX₀ hX₀_ind (laplacianKernel 1) hK_diag hK_prod
    obtain ⟨h1_int, h1_eq⟩ := integral_full_sq_sum hX₁ hX₁_ind (laplacianKernel 1) hK_diag hK_prod
    have hexp_eq : (∫ ω, literalEq14MmdVStat (laplacianKernel 1) ω.1 ω.2 ∂μ) =
        2 * ∫ x, ∫ y, laplacianKernel 1 x y ∂P ∂P := by
      simp_rw [literalEq14MmdVStat_def]
      have hsub_int : Integrable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (2 / ((2 : ℝ) * (2 : ℝ))) * (∑ i, ∑ j, laplacianKernel 1 (ω.1 i) (ω.2 j)) -
            (1 / (2 : ℝ) ^ 2) * (∑ i, ∑ j, laplacianKernel 1 (ω.1 i) (ω.1 j))) μ :=
        (hc_int.const_mul _).sub (h0_int.const_mul _)
      rw [Nat.cast_ofNat, integral_add hsub_int (h1_int.const_mul _),
        integral_sub (hc_int.const_mul _) (h0_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hc_eq, h0_eq, h1_eq]
      norm_num only
      ring
    have hprod_eq : (∫ x, ∫ y, laplacianKernel 1 x y ∂P ∂P) =
        ∫ p : ℝ × ℝ, laplacianKernel 1 p.1 p.2 ∂(P.prod P) :=
      (integral_prod (Function.uncurry (laplacianKernel 1)) hK_prod).symm
    have hpos_int : 0 < ∫ p : ℝ × ℝ, laplacianKernel 1 p.1 p.2 ∂(P.prod P) := by
      refine lt_of_le_of_ne
        (integral_nonneg fun p ↦ laplacianKernel_nonneg 1 p.1 p.2) (fun h0 ↦ ?_)
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun p : ℝ × ℝ ↦ laplacianKernel_nonneg 1 p.1 p.2) hK_prod).mp h0.symm
      obtain ⟨p, hp⟩ := hae.exists
      rw [Pi.zero_apply] at hp
      dsimp only at hp
      rw [laplacianKernel_def] at hp
      exact (Real.exp_pos _).ne' hp
    rw [hexp_eq, hprod_eq]; linarith

/-- Standing-assumption-compliant errata witness for `literalEq15EnergyUStat`: under i.i.d.
`P₀ = P₁ = expMeasure 1` on `Fin 2`, `literalEq15EnergyUStat` differs from
`realUncensoredEnergyUStat 1` with positive probability and has strictly negative expectation even
though `P₀ = P₁`. -/
theorem exists_posProb_expMeasure_literalEq15EnergyUStat_discrepancy :
    IsProbabilityMeasure (expMeasure 1) ∧ NullSingletonClass (expMeasure 1) ∧
      expMeasure 1 (Set.Iic 0) = 0 ∧ Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure 1) ∧
      IsProbabilityMeasure
        ((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin 2 ↦ expMeasure 1)) ∧
      0 < ((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod
            (Measure.pi fun _ : Fin 2 ↦ expMeasure 1))
          {ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
            literalEq15EnergyUStat ω.1 ω.2 ≠ realUncensoredEnergyUStat 1 ω.1 ω.2} ∧
      (∫ ω, literalEq15EnergyUStat ω.1 ω.2
        ∂((Measure.pi fun _ : Fin 2 ↦ expMeasure 1).prod
            (Measure.pi fun _ : Fin 2 ↦ expMeasure 1))) < 0 := by
  let P := expMeasure 1
  let μ := (Measure.pi fun _ : Fin 2 ↦ P).prod (Measure.pi fun _ : Fin 2 ↦ P)
  have hsub : {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 1 2 ∧ x 1 ∈ Set.Ioo 1 2} ×ˢ
      {y : Fin 2 → ℝ | y 0 ∈ Set.Ioo 4 5 ∧ y 1 ∈ Set.Ioo 4 5} ⊆
      {ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        literalEq15EnergyUStat ω.1 ω.2 ≠ realUncensoredEnergyUStat 1 ω.1 ω.2} := fun ω hω hEq ↦ by
    have hdiff : realUncensoredEnergyUStat 1 ω.1 ω.2 - literalEq15EnergyUStat ω.1 ω.2 =
        (∑ i : Fin 2, ∑ j : Fin 2, |ω.1 i - ω.2 j|) -
          (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, |ω.1 i - ω.1 j|) := by
      rw [realUncensoredEnergyUStat_def, literalEq15EnergyUStat_def]
      simp only [Real.rpow_one]; norm_num; ring
    have hg0 : (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, |ω.1 i - ω.1 j|) < 2 := by
      rw [sum_offDiag_fin_two, abs_sub_comm (ω.1 1) (ω.1 0)]
      have : |ω.1 0 - ω.1 1| < 1 := abs_lt.mpr
        ⟨by linarith [hω.1.1.1, hω.1.2.2], by linarith [hω.1.1.2, hω.1.2.1]⟩
      linarith
    have hcross : 8 < ∑ i : Fin 2, ∑ j : Fin 2, |ω.1 i - ω.2 j| := by
      have hx : ∀ i : Fin 2, ω.1 i ∈ Set.Ioo (1 : ℝ) 2 := by
        intro i; fin_cases i <;> [exact hω.1.1; exact hω.1.2]
      have hy : ∀ j : Fin 2, ω.2 j ∈ Set.Ioo (4 : ℝ) 5 := by
        intro j; fin_cases j <;> [exact hω.2.1; exact hω.2.2]
      have hij : ∀ (i j : Fin 2), 2 < |ω.1 i - ω.2 j| := fun i j ↦ by
        rw [abs_of_neg (by linarith [(hx i).2, (hy j).1])]
        linarith [(hx i).2, (hy j).1]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [hij 0 0, hij 0 1, hij 1 0, hij 1 1]
    have hsub0 : realUncensoredEnergyUStat 1 ω.1 ω.2 - literalEq15EnergyUStat ω.1 ω.2 = 0 :=
      sub_eq_zero.mpr (Eq.symm hEq)
    linarith
  obtain ⟨hP_prob, hP_null, hP_supp, hP_int, hμ_prob, hbox⟩ :=
    expMeasure_finTwo_witness 1 2 1 2 4 5 4 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ hsub
  refine ⟨hP_prob, hP_null, hP_supp, hP_int, hμ_prob, hbox, ?_⟩
  · obtain ⟨hX₀, hX₁, hX₀_ind, hX₁_ind, hX₀₁_ind⟩ := prod_finTwo_indep_laws (P := P)
    have hP_abs : Integrable (fun x : ℝ ↦ |x|) P := by
      refine ((integrable_const (1 : ℝ)).add hP_int).mono'
        continuous_abs.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
    let d_abs : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
    have h_abs_prod : Integrable (Function.uncurry d_abs) (P.prod P) := by
      refine ((hP_abs.comp_fst P).add (hP_abs.comp_snd P)).mono'
        (continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      simp only [Function.uncurry, d_abs, Real.norm_eq_abs, abs_abs, Pi.add_apply]
      exact abs_sub p.1 p.2
    obtain ⟨h0_int, h0_eq⟩ := integral_offDiag_sum hX₀ hX₀_ind d_abs h_abs_prod
    obtain ⟨h1_int, h1_eq⟩ := integral_offDiag_sum hX₁ hX₁_ind d_abs h_abs_prod
    obtain ⟨hc_int, hc_eq⟩ := integral_cross_sum hX₀ hX₁ hX₀₁_ind d_abs h_abs_prod
    have hexp_eq : (∫ ω, literalEq15EnergyUStat ω.1 ω.2 ∂μ) =
        -2 * ∫ x, ∫ y, d_abs x y ∂P ∂P := by
      simp_rw [literalEq15EnergyUStat_def]
      have h01_int : Integrable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (1 / ((2 : ℝ) * ((2 : ℝ) - 1))) *
              (∑ i, ∑ j ∈ Finset.univ.erase i, d_abs (ω.1 i) (ω.1 j)) -
            (1 / ((2 : ℝ) * ((2 : ℝ) - 1))) *
              (∑ i, ∑ j ∈ Finset.univ.erase i, d_abs (ω.2 i) (ω.2 j))) μ :=
        (h0_int.const_mul _).sub (h1_int.const_mul _)
      change (∫ ω : (Fin 2 → ℝ) × (Fin 2 → ℝ),
          ((1 / ((2 : ℝ) * ((2 : ℝ) - 1))) *
              (∑ i, ∑ j ∈ Finset.univ.erase i, d_abs (ω.1 i) (ω.1 j)) -
            (1 / ((2 : ℝ) * ((2 : ℝ) - 1))) *
              (∑ i, ∑ j ∈ Finset.univ.erase i, d_abs (ω.2 i) (ω.2 j))) -
          (2 / ((2 : ℝ) * (2 : ℝ))) * (∑ i, ∑ j, d_abs (ω.1 i) (ω.2 j)) ∂μ) = _
      rw [integral_sub h01_int (hc_int.const_mul _),
        integral_sub (h0_int.const_mul _) (h1_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, h0_eq, h1_eq, hc_eq]
      norm_num only
      ring
    have hprod_eq : (∫ x, ∫ y, d_abs x y ∂P ∂P) = ∫ p : ℝ × ℝ, d_abs p.1 p.2 ∂(P.prod P) :=
      (integral_prod (Function.uncurry d_abs) h_abs_prod).symm
    let B : Set (ℝ × ℝ) := Set.Ioo 1 2 ×ˢ Set.Ioo 3 4
    have hB_meas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
    have hB_pos : 0 < (P.prod P).real B := by
      rw [measureReal_def, Measure.prod_prod]
      exact ENNReal.toReal_pos
        ((ENNReal.mul_pos (expMeasure_one_Ioo_pos (by norm_num) (by norm_num)).ne'
          (expMeasure_one_Ioo_pos (by norm_num) (by norm_num)).ne').ne')
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    have hpos_int : 0 < ∫ p : ℝ × ℝ, d_abs p.1 p.2 ∂(P.prod P) := by
      have hge : (P.prod P).real B ≤ ∫ p in B, d_abs p.1 p.2 ∂(P.prod P) := by
        have hc_on : ∫ _ in B, (1 : ℝ) ∂(P.prod P) = (P.prod P).real B := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [← hc_on]
        exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) h_abs_prod.integrableOn
          hB_meas fun p hp ↦ by
            change (1 : ℝ) ≤ |p.1 - p.2|
            rw [abs_of_neg (by linarith [hp.1.2, hp.2.1])]; linarith [hp.1.2, hp.2.1]
      have hle_tot : ∫ p in B, d_abs p.1 p.2 ∂(P.prod P) ≤ ∫ p, d_abs p.1 p.2 ∂(P.prod P) :=
        setIntegral_le_integral h_abs_prod (ae_of_all _ fun _ ↦ abs_nonneg _)
      linarith
    rw [hexp_eq, hprod_eq]; linarith

end Papers.arxiv_1901_00833
