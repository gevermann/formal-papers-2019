/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
César A. Uribe, Hoi-To Wai, and Mahnoosh Alizadeh, "Resilient Distributed Optimization Algorithms
for Resource Allocation", arXiv:1904.02638v2, https://arxiv.org/abs/1904.02638v2. Original paper
copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Robust.CovarianceTrimming
public import PaperLib.Statistics.Robust.MedianTrimmedMean
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Robust Mean Estimation Subroutines for Resilient Resource Allocation

Formalization of Section 4 (Proposition 1, Algorithm 2, and Proposition 2) and Appendix B of
Uribe, Wai, and Alizadeh, "Resilient Distributed Optimization Algorithms for Resource Allocation"
(`arXiv:1904.02638v2`, `cdc_final_arxiv.tex`):

1. **Median-anchored nearest-neighbor trimmed mean** (Eq. (17)):
   `medianTrimmedEstimator` instantiates `ProbabilityTheory.coordMedianTrimmedMean` at level
   `k = Nat.ceil ((1 - α) * N)` (with general `k` satisfying `(1 - α) * N ≤ k ≤ H.card` also
   supported), proving:
   - the sharp bound `prop1_median_error_bound_sharp` (`(4 * α / (1 - α)) * r * √d`);
   - the corrected radical bound `prop1_median_error_bound_radical`
     (`(α / (1 - α)) * (2 + 2 * √((1 - α)^2 / (1 - 2α))) * r * √d`, repairing the missing factor
     of `2` on the square root in Proposition 1, Eq. (18) / Appendix B, Eq. (34));
   - the compact-domain bound `prop1_median_error_bound_diam` (`r = 2 * R` when `0 ∈ C i` and
     `diam(C i) ≤ R`).
2. **Dimension-free bounded-covariance robust mean estimation** (Proposition 2):
   `covTrimmedEstimator` instantiates `ProbabilityTheory.covTrimmedMean` (a deterministic
   combinatorial minimum-top-eigenvalue subset search), proving:
   - the sharp bound `prop2_cov_error_bound` (`(2 * √α / (1 - 2α)) * σ` for `0 ≤ α < 1 / 2`);
   - the quarter-fraction `O(σ √α)` bound `prop2_cov_error_bound_quarter` (`4 * σ * √α` for
     `0 ≤ α < 1 / 4`);
   - the compact-domain bound `prop2_cov_error_bound_diam` (`σ = 2 * R`).
3. **Algorithm 2 saddle-point objects** (Algorithm 2, Line 3):
   `algo2WeightSet`, `algo2SaddleObj`, and `algo2Residual` formalizing the literal matrix
   constraints `0 ≤ W i j ≤ (4 - α) / (α * (2 + α) * N)` and `∑ j, W j i = 1` used to exhibit
   the Algorithm 2 breakdown counterexample in `ErrataWitnesses.lean`.

## Main declarations

- `Papers.arxiv_1904_02638.medianTrimmedEstimator`, `honestSampleMean`,
  `prop1_median_error_bound_sharp`, `prop1_median_error_bound_radical`,
  `prop1_median_error_bound_diam`.
- `Papers.arxiv_1904_02638.covTrimmedEstimator`, `prop2_cov_error_bound`,
  `prop2_cov_error_bound_quarter`, `prop2_cov_error_bound_diam`.
- `Papers.arxiv_1904_02638.algo2WeightSet`, `algo2SaddleObj`, `algo2Residual`.

## Source correspondence

From `cdc_final_arxiv.tex` (`arXiv:1904.02638v2`):

- Eq. (17): `medianTrimmedEstimator`.
- Proposition 1 (Eq. (18)) & Appendix B (Eqs. (30)–(34)):
  `prop1_median_error_bound_sharp`, `prop1_median_error_bound_radical`,
  `prop1_median_error_bound_diam`.
- Proposition 2: `covTrimmedEstimator`, `prop2_cov_error_bound`,
  `prop2_cov_error_bound_quarter`, `prop2_cov_error_bound_diam`.
- Algorithm 2 (Line 3): `algo2WeightSet`, `algo2SaddleObj`, `algo2Residual`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `ErrataWitnesses.lean` for:
- the missing factor of `2` on the radical in Proposition 1 (Eq. (18)) / Appendix B (Eq. (34));
- the upper bound `W_{ij} ≤ (4 - α) / (α (2 + α) n)` in Algorithm 2 (Line 3).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1904_02638

section MedianEstimator

/-- Honest-agent sample mean `\overline{θ}_H = (1 / |H|) • ∑ i ∈ H, θ i` (`\eqref{eq:truemean}`).
-/
@[expose] noncomputable def honestSampleMean {N d : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (H : Finset (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  ProbabilityTheory.subsetVecMean r H

/-- Definitional unfolding of `honestSampleMean`. -/
lemma honestSampleMean_def {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d)) (H : Finset (Fin N)) :
    honestSampleMean r H = ProbabilityTheory.subsetVecMean r H :=
  rfl

/-- Median-anchored nearest-neighbor trimmed mean `\eqref{eq:median}` with neighbor count
`k = Nat.ceil ((1 - α) * N)`. When `(1 - α) * N` is an integer, `k = (1 - α) * N`. -/
@[expose] noncomputable def medianTrimmedEstimator {N d : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ProbabilityTheory.coordMedianTrimmedMean r (Nat.ceil ((1 - α) * (N : ℝ)))

/-- Definitional unfolding of `medianTrimmedEstimator`. -/
lemma medianTrimmedEstimator_def {N d : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    medianTrimmedEstimator r α =
      ProbabilityTheory.coordMedianTrimmedMean r (Nat.ceil ((1 - α) * (N : ℝ))) :=
  rfl

/-- **Sharp Repaired Proposition 1:** under
`max_{i ∈ H} ‖r i - \overline{r}_H‖_∞ ≤ r_bd` and `|H| ≥ (1 - α) * N` for `0 ≤ α < 1 / 2`,
`‖medianTrimmedEstimator r α - honestSampleMean r H‖ ≤ (4 * α / (1 - α)) * r_bd * √d`. -/
theorem prop1_median_error_bound_sharp {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {α ρ : ℝ}
    (hα : α < 1 / 2) (hρ : 0 ≤ ρ) (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ))
    (hH : ∀ i ∈ H, ∀ j : Fin d, |r i j - honestSampleMean r H j| ≤ ρ) :
    ‖medianTrimmedEstimator r α - honestSampleMean r H‖ ≤
      (4 * α / (1 - α)) * ρ * Real.sqrt d := by
  have hk_lo : (1 - α) * (N : ℝ) ≤ ((Nat.ceil ((1 - α) * (N : ℝ)) : ℕ) : ℝ) :=
    Nat.le_ceil _
  have hk_hi : Nat.ceil ((1 - α) * (N : ℝ)) ≤ H.card := Nat.ceil_le.mpr hHcard
  rw [medianTrimmedEstimator_def, honestSampleMean_def, ProbabilityTheory.subsetVecMean_def]
  exact ProbabilityTheory.norm_coordMedianTrimmedMean_sub_mean_le hα hρ hk_lo hk_hi hH

/-- **Radical-factor Repaired Proposition 1:** under the same hypotheses
with `0 ≤ α < 1 / 2`,
`‖medianTrimmedEstimator r α - honestSampleMean r H‖ ≤`
`(α / (1 - α)) * (2 + 2 * √((1 - α)^2 / (1 - 2α))) * ρ * √d`. -/
theorem prop1_median_error_bound_radical {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {α ρ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) (hρ : 0 ≤ ρ) (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ))
    (hH : ∀ i ∈ H, ∀ j : Fin d, |r i j - honestSampleMean r H j| ≤ ρ) :
    ‖medianTrimmedEstimator r α - honestSampleMean r H‖ ≤
      (α / (1 - α)) * (2 + 2 * Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) * ρ * Real.sqrt d := by
  have hk_lo : (1 - α) * (N : ℝ) ≤ ((Nat.ceil ((1 - α) * (N : ℝ)) : ℕ) : ℝ) :=
    Nat.le_ceil _
  have hk_hi : Nat.ceil ((1 - α) * (N : ℝ)) ≤ H.card := Nat.ceil_le.mpr hHcard
  rw [medianTrimmedEstimator_def, honestSampleMean_def, ProbabilityTheory.subsetVecMean_def]
  exact ProbabilityTheory.norm_coordMedianTrimmedMean_sub_mean_le_two_add_two_sqrt
    hα₀ hα₁ hρ hk_lo hk_hi hH

/-- Compact-domain specialization (`r_bd = 2 * R`) of Repaired Proposition 1: if `‖r i‖ ≤ R` for all
`i ∈ H` (`0 ≤ R`), then `‖medianTrimmedEstimator r α - honestSampleMean r H‖ ≤`
`(8 * α / (1 - α)) * R * √d`. -/
theorem prop1_median_error_bound_diam {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {α R : ℝ}
    (hα₁ : α < 1 / 2) (hR : 0 ≤ R) (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ))
    (hH_norm : ∀ i ∈ H, ‖r i‖ ≤ R) :
    ‖medianTrimmedEstimator r α - honestSampleMean r H‖ ≤
      (8 * α / (1 - α)) * R * Real.sqrt d := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1α_pos : 0 < 1 - α := by linarith
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (mul_pos h1α_pos hN_pos) hHcard
  have hHne : H.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hH_pos)
  have hmean_norm : ‖honestSampleMean r H‖ ≤ R := by
    rw [honestSampleMean_def]
    simpa only [sub_zero] using ProbabilityTheory.norm_subsetVecMean_sub_le_of_mem_le
      (c := 0) hHne fun i hi ↦ by simpa only [sub_zero] using hH_norm i hi
  have hcoord_bd : ∀ i ∈ H, ∀ j : Fin d, |r i j - honestSampleMean r H j| ≤ 2 * R := by
    intro i hi j
    have hnorm_diff : ‖r i - honestSampleMean r H‖ ≤ 2 * R := by
      calc
        ‖r i - honestSampleMean r H‖ ≤ ‖r i‖ + ‖honestSampleMean r H‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hH_norm i hi) hmean_norm
        _ = 2 * R := by ring
    have hcoord_le : |(r i - honestSampleMean r H) j| ≤ ‖r i - honestSampleMean r H‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (r i - honestSampleMean r H) j
    simpa only [PiLp.sub_apply] using hcoord_le.trans hnorm_diff
  have hbd := prop1_median_error_bound_sharp hα₁ (by positivity : 0 ≤ 2 * R) hHcard hcoord_bd
  have heq : (4 * α / (1 - α)) * (2 * R) * Real.sqrt d = (8 * α / (1 - α)) * R * Real.sqrt d := by
    ring
  exact hbd.trans_eq heq

end MedianEstimator

section BoundedCovarianceEstimator

/-- Deterministic dimension-free bounded-covariance robust mean estimator implementing the
statistical recovery guarantee of Proposition 2. -/
@[expose] noncomputable def covTrimmedEstimator {N d : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ProbabilityTheory.covTrimmedMean r α

/-- Definitional unfolding of `covTrimmedEstimator`. -/
lemma covTrimmedEstimator_def {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    covTrimmedEstimator r α = ProbabilityTheory.covTrimmedMean r α :=
  rfl

/-- **Repaired Proposition 2 for all `0 ≤ α < 1 / 2`:** under the bounded
sample covariance assumption `λ_max(empCovMatrix r H) ≤ σ ^ 2`,
`‖covTrimmedEstimator r α - honestSampleMean r H‖ ≤ (2 * √α / (1 - 2 * α)) * σ`. -/
theorem prop2_cov_error_bound {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {α σ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) (hσ : 0 ≤ σ) (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ))
    (hcov : ∀ hd : 0 < d,
      (ProbabilityTheory.isHermitian_empCovMatrix r H).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ σ ^ 2) :
    ‖covTrimmedEstimator r α - honestSampleMean r H‖ ≤
      (2 * Real.sqrt α / (1 - 2 * α)) * σ :=
  ProbabilityTheory.norm_covTrimmedMean_sub_mean_le hα₀ hα₁ hσ hHcard hcov

/-- **Quarter-fraction Repaired Proposition 2:** for `0 ≤ α < 1 / 4`,
`‖covTrimmedEstimator r α - honestSampleMean r H‖ ≤ 4 * σ * √α`. -/
theorem prop2_cov_error_bound_quarter {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {α σ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 4) (hσ : 0 ≤ σ) (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ))
    (hcov : ∀ hd : 0 < d,
      (ProbabilityTheory.isHermitian_empCovMatrix r H).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ σ ^ 2) :
    ‖covTrimmedEstimator r α - honestSampleMean r H‖ ≤ 4 * σ * Real.sqrt α :=
  ProbabilityTheory.norm_covTrimmedMean_sub_mean_le_four hα₀ hα₁ hσ hHcard hcov

/-- Compact-domain specialization (`σ = 2 * R`) of Repaired Proposition 2 for `0 ≤ α < 1 / 4`:
if `‖r i‖ ≤ R` for all `i ∈ H`, then `‖covTrimmedEstimator r α - honestSampleMean r H‖ ≤`
`8 * R * √α`. -/
theorem prop2_cov_error_bound_diam {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {α R : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 4) (hR : 0 ≤ R) (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ))
    (hH_norm : ∀ i ∈ H, ‖r i‖ ≤ R) :
    ‖covTrimmedEstimator r α - honestSampleMean r H‖ ≤ 8 * R * Real.sqrt α := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1α_pos : 0 < 1 - α := by linarith
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (mul_pos h1α_pos hN_pos) hHcard
  have hHne : H.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hH_pos)
  have hmean_norm : ‖honestSampleMean r H‖ ≤ R := by
    rw [honestSampleMean_def]
    simpa only [sub_zero] using ProbabilityTheory.norm_subsetVecMean_sub_le_of_mem_le
      (c := 0) hHne fun i hi ↦ by simpa only [sub_zero] using hH_norm i hi
  have hcov : ∀ hd : 0 < d,
      (ProbabilityTheory.isHermitian_empCovMatrix r H).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤
        (2 * R) ^ 2 := fun hd ↦ by
    refine ProbabilityTheory.eigenvalues₀_zero_empCovMatrix_le_of_norm_sub_le hd fun i hi ↦ ?_
    calc
      ‖r i - ProbabilityTheory.subsetVecMean r H‖
        ≤ ‖r i‖ + ‖ProbabilityTheory.subsetVecMean r H‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hH_norm i hi) hmean_norm
      _ = 2 * R := by ring
  have hbd := prop2_cov_error_bound_quarter hα₀ hα₁ (by positivity : 0 ≤ 2 * R) hHcard hcov
  exact hbd.trans_eq (by ring)

end BoundedCovarianceEstimator

section Algorithm2Objects

/-- Matrix constraint set in Line 3 of Algorithm 2: column-stochastic matrices
`W : Matrix (Fin N) (Fin N) ℝ` with `0 ≤ W i j ≤ (4 - α) / (α * (2 + α) * N)` and
`∑ j, W j i = 1`. -/
@[expose] def algo2WeightSet (N : ℕ) (α : ℝ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {W | (∀ i j, 0 ≤ W i j ∧ W i j ≤ (4 - α) / (α * (2 + α) * (N : ℝ))) ∧
    ∀ i, ∑ j : Fin N, W j i = 1}

/-- Reconstruction residual vector `r i - ∑ j, W j i • r j` in Line 3–4 of Algorithm 2. -/
@[expose] noncomputable def algo2Residual {N d : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  r i - ∑ j : Fin N, W j i • r j

/-- Saddle-point objective
`∑ i, c i * ⟪algo2Residual r W i, Y.toEuclideanLin (algo2Residual r W i)⟫` in Line 3 of Alg. 2. -/
@[expose] noncomputable def algo2SaddleObj {N d : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ)
    (Y : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, c i * ⟪algo2Residual r W i, Y.toEuclideanLin (algo2Residual r W i)⟫_ℝ

/-- On the identity matrix `W = 1`, every `algo2Residual r 1 i` vanishes, so `algo2SaddleObj`
vanishes identically for every `Y` and `c`. -/
@[simp]
theorem algo2SaddleObj_one {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ)
    (Y : Matrix (Fin d) (Fin d) ℝ) : algo2SaddleObj r c Y 1 = 0 := by
  have hres : ∀ i : Fin N, algo2Residual r 1 i = 0 := fun i ↦ by
    simp [algo2Residual, Matrix.one_apply]
  simp [algo2SaddleObj, hres]

end Algorithm2Objects

end Papers.arxiv_1904_02638
