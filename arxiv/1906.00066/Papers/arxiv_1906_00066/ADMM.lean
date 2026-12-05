module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.ProbSetup
public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Empirical Dual Problem, ADMM Splitting, Derivatives, and Pre-Processing

This module formalizes the finite-sample FairScoreTransformer (FST) procedure of
`20-1143.tex`: the empirical dual optimization problem (`eqn:dualSpecF`), scaled ADMM
splitting (`eq:iter-mu`–`eq:iter-c`) bridged directly to `ADMM.IsAdmmXMin`, `ADMM.IsAdmmZMin`, and
`ADMM.admmDualUpdate`, the step-2 quadratic matrix reduction (`eqn:step2`), exact first and second
derivatives for step 1 and Appendix B Newton updates (`eqn:df(tlambda)`–`eqn:hesstlambda`),
alternative ADMM decompositions (`eqn:tlambda_a`–`eqn:dualMEO2`), and the pre-processing weighted
dataset construction (`sec:proc:pre`).

## Main declarations

- `Papers.arxiv_1906_00066.empiricalDualObj`,
  `Papers.arxiv_1906_00066.mspEmpiricalFeature`,
  `Papers.arxiv_1906_00066.mspEmpiricalFeatureKnownA`,
  `Papers.arxiv_1906_00066.geoEmpiricalFeature`,
  `Papers.arxiv_1906_00066.geoEmpiricalFeatureKnownA`: empirical dual objective and MSP/GEO
  feature matrices (`eqn:dualSpecF`).
- `Papers.arxiv_1906_00066.featureMapCLM`,
  `Papers.arxiv_1906_00066.isAdmmXMin_empiricalDual_iff`,
  `Papers.arxiv_1906_00066.isAdmmZMin_empiricalDual_iff`,
  `Papers.arxiv_1906_00066.admmDualUpdate_scaled_eq`,
  `Papers.arxiv_1906_00066.step2_obj_eq_quadratic`: scaled ADMM updates and step-2 quadratic form.
- `Papers.arxiv_1906_00066.step1Obj`, `Papers.arxiv_1906_00066.hasDerivAt_step1Obj`,
  `Papers.arxiv_1906_00066.hasDerivAt_step1Obj_deriv`,
  `Papers.arxiv_1906_00066.hasDerivAt_tildeLamLine`,
  `Papers.arxiv_1906_00066.hasDerivAt_tildeLamLine_deriv`: exact step-1 and Newton derivatives.
- `Papers.arxiv_1906_00066.mspTildeLam`, `Papers.arxiv_1906_00066.mspCouplingCLM`,
  `Papers.arxiv_1906_00066.isAdmmXMin_altMSP_iff`,
  `Papers.arxiv_1906_00066.isAdmmZMin_altMSP_iff`,
  `Papers.arxiv_1906_00066.admmDualUpdate_altMSP_eq`,
  `Papers.arxiv_1906_00066.geoTildeLam`, `Papers.arxiv_1906_00066.geoAltMat`,
  `Papers.arxiv_1906_00066.geoCouplingCLM`,
  `Papers.arxiv_1906_00066.isAdmmXMin_altGEO_iff`,
  `Papers.arxiv_1906_00066.isAdmmZMin_altGEO_iff`,
  `Papers.arxiv_1906_00066.isMinOn_altGEO_iff_separable`,
  `Papers.arxiv_1906_00066.isAdmmZMin_altGEO_iff_altMSP`,
  `Papers.arxiv_1906_00066.admmDualUpdate_altGEO_eq`,
  `Papers.arxiv_1906_00066.preprocessedWeight`:
  Appendix B alternative ADMM parameterizations, update/separability equivalences, and
  pre-processing weighted dataset.

## Source correspondence

Corresponds to `arXiv:1906.00066v3` (`20-1143.tex` Section 4.2–4.3 Eqs. `(eqn:dualSpecF)`–
`(eqn:step2)`, and Appendix Eqs. `(eqn:tlambda_a)`–`(eqn:ADMMlambdaMEO)`).

## Formalization notes

Exact first and second derivatives of `step1Obj` match `20-1143.tex:502-509` (with `step1Obj`
using the `1/n`-weighted `eq:iter-mu` objective).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped InnerProductSpace Topology

section EmpiricalDual

variable {n : ℕ} {ι 𝒳 𝒜 : Type*} [Fintype ι]

/-- Empirical dual objective (`eqn:dualSpecF`, `20-1143.tex:360-362`):
$\frac{1}{n} \sum_{i=1}^n g(\lambda^T \hat{\mathbf{f}}(x_i); \hat{r}(x_i)) +
\varepsilon \|\lambda\|_1$.
-/
noncomputable def empiricalDualObj (rVec : Fin n → ℝ) (fMat : Fin n → ι → ℝ) (ε : ℝ)
    (lam : ι → ℝ) : ℝ :=
  ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ i)
      (fun i ↦ dualSurrogate (∑ j : ι, lam j * fMat i j) (rVec i)) +
    ε * ∑ j : ι, |lam j|

/-- Definitional expansion of `empiricalDualObj`. -/
lemma empiricalDualObj_def (rVec : Fin n → ℝ) (fMat : Fin n → ι → ℝ) (ε : ℝ) (lam : ι → ℝ) :
    empiricalDualObj rVec fMat ε lam =
      ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ i)
          (fun i ↦ dualSurrogate (∑ j : ι, lam j * fMat i j) (rVec i)) +
        ε * ∑ j : ι, |lam j| := by
  unfold empiricalDualObj; rfl

/-- Sum form of `empiricalDualObj` with factor `(n : ℝ)⁻¹`. -/
theorem empiricalDualObj_eq_sum (rVec : Fin n → ℝ) (fMat : Fin n → ι → ℝ) (ε : ℝ)
    (lam : ι → ℝ) :
    empiricalDualObj rVec fMat ε lam =
      (n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam j * fMat i j) (rVec i) +
        ε * ∑ j : ι, |lam j| := by
  simp [empiricalDualObj_def, ProbabilityTheory.empiricalExpectation_def]

/-- Empirical dual MSP feature vector (`20-1143.tex:301`, `357`):
$\hat{f}_a(x) = \hat{p}_{A \mid X}(a \mid x) / \hat{p}_A(a) - 1$. -/
noncomputable def mspEmpiricalFeature (pHatA : 𝒜 → ℝ) (pHatAGivenX : 𝒳 → 𝒜 → ℝ) (x : 𝒳)
    (a : 𝒜) : ℝ :=
  pHatAGivenX x a / pHatA a - 1

/-- Known-$A$ empirical MSP feature vector (`eqn:muMSPAtrue`, `eqn:fMSP`):
$\hat{f}_a(a_{\mathrm{true}}) = \mathbf{1}(a_{\mathrm{true}} = a) / \hat{p}_A(a) - 1$. -/
noncomputable def mspEmpiricalFeatureKnownA [DecidableEq 𝒜] (pHatA : 𝒜 → ℝ) (aTrue a : 𝒜) : ℝ :=
  (if aTrue = a then (1 : ℝ) else 0) / pHatA a - 1

/-- Empirical dual GEO feature vector (`20-1143.tex:308`, `357`). -/
noncomputable def geoEmpiricalFeature (pHatY : Fin 2 → ℝ) (pHatAGivenY : 𝒜 → Fin 2 → ℝ)
    (rHat : 𝒳 → ℝ) (pHatAGivenXY : 𝒳 → 𝒜 → Fin 2 → ℝ) (x : 𝒳) (ay : 𝒜 × Fin 2) : ℝ :=
  (condProbY rHat ay.2 x / pHatY ay.2) * (pHatAGivenXY x ay.1 ay.2 / pHatAGivenY ay.1 ay.2 - 1)

/-- Known-$A$ empirical GEO feature vector (`eqn:muMEOAtrue`, `eqn:fMEO`). -/
noncomputable def geoEmpiricalFeatureKnownA [DecidableEq 𝒜] (pHatY : Fin 2 → ℝ)
    (pHatAGivenY : 𝒜 → Fin 2 → ℝ) (aTrue : 𝒜) (rVal : ℝ) (ay : 𝒜 × Fin 2) : ℝ :=
  ((if ay.2 = 1 then rVal else 1 - rVal) / pHatY ay.2) *
    ((if aTrue = ay.1 then (1 : ℝ) else 0) / pHatAGivenY ay.1 ay.2 - 1)

/-- Known-$A$ MSP dot product recovers the empirical version of `mspMuKnownA` when
$\hat{p}_A(a) \neq 0$ for all $a$. -/
theorem sum_mul_mspEmpiricalFeatureKnownA [Fintype 𝒜] [DecidableEq 𝒜] (pHatA : 𝒜 → ℝ)
    (hpHatA : ∀ a, pHatA a ≠ 0) (lam : 𝒜 → ℝ) (aTrue : 𝒜) :
    ∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA aTrue a =
      lam aTrue / pHatA aTrue - ∑ a : 𝒜, lam a := by
  have hterm : ∀ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA aTrue a =
      (if a = aTrue then lam a / pHatA a else 0) - lam a := fun a ↦ by
    simp only [mspEmpiricalFeatureKnownA]
    by_cases h : a = aTrue
    · simp only [← h, ↓reduceIte]
      field_simp [hpHatA a]
    · simp [h, ne_comm.mp h]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp

/-- Known-$A$ GEO dot product recovers the empirical version of `geoMuKnownA` when
$\hat{p}_Y(y) \neq 0$ and $\hat{p}_{A \mid Y}(a \mid y) \neq 0$. -/
theorem sum_mul_geoEmpiricalFeatureKnownA [Fintype 𝒜] [DecidableEq 𝒜] (pHatY : Fin 2 → ℝ)
    (pHatAGivenY : 𝒜 → Fin 2 → ℝ) (hpHatY : ∀ y, pHatY y ≠ 0)
    (hpHatAGivenY : ∀ a y, pHatAGivenY a y ≠ 0) (lam : 𝒜 × Fin 2 → ℝ) (aTrue : 𝒜) (rVal : ℝ) :
    ∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA pHatY pHatAGivenY aTrue rVal ay =
      ∑ y : Fin 2, ((if y = 1 then rVal else 1 - rVal) / pHatY y) *
        (lam (aTrue, y) / pHatAGivenY aTrue y - ∑ a : 𝒜, lam (a, y)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hterm : ∀ a : 𝒜, lam (a, y) * geoEmpiricalFeatureKnownA pHatY pHatAGivenY aTrue rVal (a, y) =
      ((if y = 1 then rVal else 1 - rVal) / pHatY y) *
        ((if a = aTrue then lam (a, y) / pHatAGivenY a y else 0) - lam (a, y)) := fun a ↦ by
    simp only [geoEmpiricalFeatureKnownA]
    by_cases h : a = aTrue
    · simp only [← h, ↓reduceIte]
      field_simp [hpHatY y, hpHatAGivenY a y]
    · simp only [h, ne_comm.mp h, ↓reduceIte]
      field_simp [hpHatY y]
      ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

/-- Convexity of `empiricalDualObj` when `rVec i ∈ [0, 1]` and `0 ≤ ε`. -/
theorem convexOn_empiricalDualObj (rVec : Fin n → ℝ) (hr : ∀ i, rVec i ∈ Icc 0 1)
    (fMat : Fin n → ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (empiricalDualObj rVec fMat ε) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  simp only [empiricalDualObj_eq_sum, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hpt : ∀ i : Fin n,
      dualSurrogate (∑ j : ι, (a₁ * lam₁ j + a₂ * lam₂ j) * fMat i j) (rVec i) ≤
        a₁ * dualSurrogate (∑ j : ι, lam₁ j * fMat i j) (rVec i) +
          a₂ * dualSurrogate (∑ j : ι, lam₂ j * fMat i j) (rVec i) := fun i ↦ by
    have hlin : ∑ j : ι, (a₁ * lam₁ j + a₂ * lam₂ j) * fMat i j =
        a₁ * (∑ j : ι, lam₁ j * fMat i j) + a₂ * (∑ j : ι, lam₂ j * fMat i j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hlin]
    simpa [smul_eq_mul] using (convexOn_dualSurrogate (hr i)).2 trivial trivial ha₁ ha₂ hsum
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hnorm : ε * ∑ j : ι, |a₁ * lam₁ j + a₂ * lam₂ j| ≤
      a₁ * (ε * ∑ j : ι, |lam₁ j|) + a₂ * (ε * ∑ j : ι, |lam₂ j|) := by
    have htri : ∑ j : ι, |a₁ * lam₁ j + a₂ * lam₂ j| ≤
        a₁ * ∑ j : ι, |lam₁ j| + a₂ * ∑ j : ι, |lam₂ j| := by
      calc ∑ j : ι, |a₁ * lam₁ j + a₂ * lam₂ j|
          ≤ ∑ j : ι, (|a₁ * lam₁ j| + |a₂ * lam₂ j|) :=
            Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
        _ = ∑ j : ι, (a₁ * |lam₁ j| + a₂ * |lam₂ j|) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
        _ = a₁ * ∑ j : ι, |lam₁ j| + a₂ * ∑ j : ι, |lam₂ j| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left htri hε]
  linarith

/-- Lipschitz continuity of `empiricalDualObj` with respect to `∑ j, |lam₁ j - lam₂ j|`. -/
theorem abs_empiricalDualObj_sub_le (rVec : Fin n → ℝ) (hr : ∀ i, rVec i ∈ Icc 0 1)
    (fMat : Fin n → ι → ℝ) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ i j, |fMat i j| ≤ M)
    (ε : ℝ) (lam₁ lam₂ : ι → ℝ) :
    |empiricalDualObj rVec fMat ε lam₁ - empiricalDualObj rVec fMat ε lam₂| ≤
      (M + |ε|) * ∑ j : ι, |lam₁ j - lam₂ j| := by
  rw [empiricalDualObj_eq_sum, empiricalDualObj_eq_sum]
  have hsurr : |(n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam₁ j * fMat i j) (rVec i) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam₂ j * fMat i j) (rVec i)| ≤
      M * ∑ j : ι, |lam₁ j - lam₂ j| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      ← Finset.sum_sub_distrib]
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, abs_zero,
        mul_zero]
      exact mul_nonneg hM_nn (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hterm : ∀ i : Fin n,
          |dualSurrogate (∑ j : ι, lam₁ j * fMat i j) (rVec i) -
            dualSurrogate (∑ j : ι, lam₂ j * fMat i j) (rVec i)| ≤
            M * ∑ j : ι, |lam₁ j - lam₂ j| := fun i ↦ by
        refine (abs_dualSurrogate_sub_le _ _ (hr i)).trans ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [← sub_mul, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM i j) (abs_nonneg _)
      have hsum_le : |∑ i : Fin n, (dualSurrogate (∑ j : ι, lam₁ j * fMat i j) (rVec i) -
          dualSurrogate (∑ j : ι, lam₂ j * fMat i j) (rVec i))| ≤
          (n : ℝ) * (M * ∑ j : ι, |lam₁ j - lam₂ j|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin n, |dualSurrogate (∑ j : ι, lam₁ j * fMat i j) (rVec i) -
              dualSurrogate (∑ j : ι, lam₂ j * fMat i j) (rVec i)|
            ≤ ∑ _i : Fin n, (M * ∑ j : ι, |lam₁ j - lam₂ j|) := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (n : ℝ) * (M * ∑ j : ι, |lam₁ j - lam₂ j|) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, (dualSurrogate (∑ j : ι, lam₁ j * fMat i j) (rVec i) -
            dualSurrogate (∑ j : ι, lam₂ j * fMat i j) (rVec i))|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (M * ∑ j : ι, |lam₁ j - lam₂ j|)) := by
            gcongr
        _ = M * ∑ j : ι, |lam₁ j - lam₂ j| := by field_simp [hpos.ne']
  have hpen : |ε * (∑ j : ι, |lam₁ j|) - ε * (∑ j : ι, |lam₂ j|)| ≤
      |ε| * ∑ j : ι, |lam₁ j - lam₂ j| := by
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ abs_abs_sub_abs_le (lam₁ j) (lam₂ j))
  calc |(n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam₁ j * fMat i j) (rVec i) +
        ε * (∑ j : ι, |lam₁ j|) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam₂ j * fMat i j) (rVec i) +
          ε * (∑ j : ι, |lam₂ j|))|
      ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam₁ j * fMat i j) (rVec i) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam₂ j * fMat i j) (rVec i)| +
          |ε * (∑ j : ι, |lam₁ j|) - ε * (∑ j : ι, |lam₂ j|)| := by
        rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring]
        exact abs_add_le _ _
    _ ≤ M * ∑ j : ι, |lam₁ j - lam₂ j| + |ε| * ∑ j : ι, |lam₁ j - lam₂ j| :=
        add_le_add hsurr hpen
    _ = (M + |ε|) * ∑ j : ι, |lam₁ j - lam₂ j| := by ring

/-- Continuity of `empiricalDualObj` on `ι → ℝ` when `rVec i ∈ [0, 1]`. -/
theorem continuous_empiricalDualObj (rVec : Fin n → ℝ) (hr : ∀ i, rVec i ∈ Icc 0 1)
    (fMat : Fin n → ι → ℝ) (ε : ℝ) : Continuous (empiricalDualObj rVec fMat ε) := by
  have hcont_sum : Continuous (fun lam : ι → ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam j * fMat i j) (rVec i)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
    have hlin : Continuous (fun lam : ι → ℝ ↦ ∑ j : ι, lam j * fMat i j) :=
      continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const
    have hds : Continuous (fun μ : ℝ ↦ dualSurrogate μ (rVec i)) :=
      continuousOn_univ.mp <| continuousOn_dualSurrogate.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hr i⟩
    exact hds.comp hlin
  have hcont_pen : Continuous (fun lam : ι → ℝ ↦ ε * ∑ j : ι, |lam j|) :=
    continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ continuous_abs.comp (continuous_apply j))
  have heq : empiricalDualObj rVec fMat ε = fun lam ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ j : ι, lam j * fMat i j) (rVec i)) +
        ε * ∑ j : ι, |lam j| := funext fun lam ↦ empiricalDualObj_eq_sum rVec fMat ε lam
  rw [heq]
  exact hcont_sum.add hcont_pen

end EmpiricalDual

section ScaledADMM

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Bounded linear feature map `λ ↦ (∑ j, λ_j f_{i,j})_i` between `EuclideanSpace ℝ ι` and
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def featureMapCLM (fMat : Fin n → ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun lam ↦ WithLp.toLp 2 fun i ↦ ∑ j : ι, lam j * fMat i j
      map_add' := fun x y ↦ by
        ext i; simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum] }

@[simp] theorem featureMapCLM_apply (fMat : Fin n → ι → ℝ) (lam : EuclideanSpace ℝ ι)
    (i : Fin n) : featureMapCLM fMat lam i = ∑ j : ι, lam j * fMat i j := by
  simp [featureMapCLM]

/-- Primal $x$-block objective `(1/n) ∑_i g(μ_i; r_i)` for scaled ADMM (`(eq:iter-mu)`). -/
noncomputable def admmXObj (rVec : Fin n → ℝ) (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ i)
    (fun i ↦ dualSurrogate (μ i) (rVec i))

/-- Primal $z$-block $\ell_1$ penalty `ε ∑_j |λ_j|` for scaled ADMM (`(eq:iter-lambda)`). -/
def admmZObj (ε : ℝ) (lam : EuclideanSpace ℝ ι) : ℝ :=
  ε * ∑ j : ι, |lam j|

/-- Equivalence between `ADMM.IsAdmmXMin` with scaled multiplier `ρ • cVec` and the samplewise
scaled ADMM $\mu$-subproblem (`eq:iter-mu`, `20-1143.tex:367`). -/
theorem isAdmmXMin_empiricalDual_iff (rVec : Fin n → ℝ) (fMat : Fin n → ι → ℝ) (ρ : ℝ)
    (lam : EuclideanSpace ℝ ι) (cVec μ' : EuclideanSpace ℝ (Fin n)) :
    ADMM.IsAdmmXMin (admmXObj rVec) (ContinuousLinearMap.id ℝ _) (-featureMapCLM fMat) 0 ρ lam
        (ρ • cVec) μ' ↔
      ∀ (i : Fin n) (t : ℝ),
        (n : ℝ)⁻¹ * dualSurrogate (μ' i) (rVec i) +
            (ρ / 2) * (μ' i - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2 ≤
          (n : ℝ)⁻¹ * dualSurrogate t (rVec i) +
            (ρ / 2) * (t - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2 := by
  have hsum_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      admmXObj rVec y + ⟪ρ • cVec, ContinuousLinearMap.id ℝ _ y⟫_ℝ +
          (ρ / 2) * ‖ContinuousLinearMap.id ℝ _ y + (-featureMapCLM fMat) lam - 0‖ ^ 2 =
        ∑ i : Fin n, ((n : ℝ)⁻¹ * dualSurrogate (y i) (rVec i) +
            (ρ / 2) * (y i - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2) +
          ∑ i : Fin n, (ρ * cVec i * (∑ j : ι, lam j * fMat i j) - (ρ / 2) * cVec i ^ 2) := by
    intro y
    rw [admmXObj, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
      ContinuousLinearMap.id_apply, neg_apply, sub_zero, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, featureMapCLM_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [ADMM.isAdmmXMin_iff]
  simp_rw [hsum_eq, add_le_add_iff_right]
  constructor
  · intro hmin i t
    classical
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (WithLp.ofLp μ') i t)
    have hy := hmin y
    have hsplit_left : ∑ k : Fin n, ((n : ℝ)⁻¹ * dualSurrogate (μ' k) (rVec k) +
        (ρ / 2) * (μ' k - ∑ j : ι, lam j * fMat k j + cVec k) ^ 2) =
        ((n : ℝ)⁻¹ * dualSurrogate (μ' i) (rVec i) +
          (ρ / 2) * (μ' i - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2) +
          ∑ k ∈ Finset.univ.erase i, ((n : ℝ)⁻¹ * dualSurrogate (μ' k) (rVec k) +
            (ρ / 2) * (μ' k - ∑ j : ι, lam j * fMat k j + cVec k) ^ 2) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hsplit_right : ∑ k : Fin n, ((n : ℝ)⁻¹ * dualSurrogate (y k) (rVec k) +
        (ρ / 2) * (y k - ∑ j : ι, lam j * fMat k j + cVec k) ^ 2) =
        ((n : ℝ)⁻¹ * dualSurrogate t (rVec i) +
          (ρ / 2) * (t - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2) +
          ∑ k ∈ Finset.univ.erase i, ((n : ℝ)⁻¹ * dualSurrogate (μ' k) (rVec k) +
            (ρ / 2) * (μ' k - ∑ j : ι, lam j * fMat k j + cVec k) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [y]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.1 hk).1
        simp [y, Function.update_of_ne hki]
    rw [hsplit_left, hsplit_right] at hy
    linarith
  · intro hpt y
    exact Finset.sum_le_sum fun i _ ↦ hpt i (y i)

/-- Equivalence between `ADMM.IsAdmmZMin` with scaled multiplier `ρ • cVec` and the scaled ADMM
$\lambda$-subproblem (`eq:iter-lambda`, `20-1143.tex:368`). -/
theorem isAdmmZMin_empiricalDual_iff (ε ρ : ℝ) (fMat : Fin n → ι → ℝ)
    (μ' cVec : EuclideanSpace ℝ (Fin n)) (lam' : EuclideanSpace ℝ ι) :
    ADMM.IsAdmmZMin (fun lam ↦ (admmZObj ε lam : EReal)) (ContinuousLinearMap.id ℝ _)
        (-featureMapCLM fMat) 0 ρ μ' (ρ • cVec) lam' ↔
      IsMinOn (fun lam : EuclideanSpace ℝ ι ↦
        ε * ∑ j : ι, |lam j| +
          (ρ / 2) * ∑ i : Fin n, (μ' i - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2)
        Set.univ lam' := by
  have hsum_eq : ∀ w : EuclideanSpace ℝ ι,
      admmZObj ε w + (⟪ρ • cVec, (-featureMapCLM fMat) w⟫_ℝ +
          (ρ / 2) * ‖ContinuousLinearMap.id ℝ _ μ' + (-featureMapCLM fMat) w - 0‖ ^ 2) =
        (ε * ∑ j : ι, |w j| +
          (ρ / 2) * ∑ i : Fin n, (μ' i - ∑ j : ι, w j * fMat i j + cVec i) ^ 2) -
          ∑ i : Fin n, (ρ * cVec i * μ' i + (ρ / 2) * cVec i ^ 2) := by
    intro w
    rw [ContinuousLinearMap.id_apply, neg_apply, sub_zero, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq]
    have hinner : ∑ i : Fin n,
        (⟪(ρ • cVec) i, (-featureMapCLM fMat w) i⟫_ℝ +
          (ρ / 2) * (μ' + -featureMapCLM fMat w) i ^ 2) =
        ∑ i : Fin n, ((ρ / 2) * (μ' i - ∑ j : ι, w j * fMat i j + cVec i) ^ 2 -
          (ρ * cVec i * μ' i + (ρ / 2) * cVec i ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, featureMapCLM_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hinner
    rw [admmZObj, hinner, ← Finset.mul_sum]
    ring
  rw [ADMM.isAdmmZMin_iff]
  constructor
  · intro hmin w _
    have hw := hmin w
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsum_eq lam', hsum_eq w] at hw
    exact (sub_le_sub_iff_right _).mp hw
  · intro hmin w
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsum_eq lam', hsum_eq w]
    exact sub_le_sub_right (hmin trivial) _

/-- Scaled dual multiplier update `(eq:iter-c)` (`20-1143.tex:369`) agrees with
`ρ⁻¹ • ADMM.admmDualUpdate`. -/
theorem admmDualUpdate_scaled_eq {ρ : ℝ} (hρ : ρ ≠ 0) (fMat : Fin n → ι → ℝ)
    (μ' cVec : EuclideanSpace ℝ (Fin n)) (lam' : EuclideanSpace ℝ ι) (i : Fin n) :
    (ρ⁻¹ • ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ _) (-featureMapCLM fMat) 0 ρ μ' lam'
        (ρ • cVec)) i =
      cVec i + μ' i - ∑ j : ι, lam' j * fMat i j := by
  rw [ADMM.admmDualUpdate_def]
  simp only [PiLp.smul_apply, PiLp.add_apply, ContinuousLinearMap.id_apply, neg_apply, sub_zero,
    smul_eq_mul]
  rw [PiLp.neg_apply, featureMapCLM_apply]
  field_simp [hρ]
  ring

/-- Step-2 linear term coefficient `v_k = -ρ ∑_i f_{i,k} (μ_i + c_i)` (`20-1143.tex:389`). -/
def step2Vec (ρ : ℝ) (fMat : Fin n → ι → ℝ) (μ cVec : Fin n → ℝ) (k : ι) : ℝ :=
  -ρ * ∑ i : Fin n, fMat i k * (μ i + cVec i)

/-- Step-2 quadratic matrix `F_{k,l} = (ρ / 2) ∑_i f_{i,k} f_{i,l}` (`20-1143.tex:389`). -/
noncomputable def step2Mat (ρ : ℝ) (fMat : Fin n → ι → ℝ) (k l : ι) : ℝ :=
  (ρ / 2) * ∑ i : Fin n, fMat i k * fMat i l

/-- Algebraic expansion reducing step-2 ADMM update `(eq:iter-lambda)` to `(eqn:step2)`
(`20-1143.tex:385-390`). -/
theorem step2_obj_eq_quadratic (ε ρ : ℝ) (fMat : Fin n → ι → ℝ) (μ cVec : Fin n → ℝ)
    (lam : ι → ℝ) :
    ε * ∑ j : ι, |lam j| +
        (ρ / 2) * ∑ i : Fin n, (μ i - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2 =
      (ε * ∑ j : ι, |lam j| + ∑ j : ι, lam j * step2Vec ρ fMat μ cVec j +
          ∑ j : ι, ∑ k : ι, lam j * step2Mat ρ fMat j k * lam k) +
        (ρ / 2) * ∑ i : Fin n, (μ i + cVec i) ^ 2 := by
  have hsq : ∀ i : Fin n, (μ i - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2 =
      ((μ i + cVec i) ^ 2 - 2 * (μ i + cVec i) * (∑ j : ι, lam j * fMat i j)) +
        (∑ j : ι, lam j * fMat i j) * (∑ k : ι, lam k * fMat i k) := fun i ↦ by ring
  have hsum_split : (ρ / 2) * ∑ i : Fin n, (μ i - ∑ j : ι, lam j * fMat i j + cVec i) ^ 2 =
      (ρ / 2) * ∑ i : Fin n, (μ i + cVec i) ^ 2 -
        (ρ / 2) * ∑ i : Fin n, 2 * (μ i + cVec i) * (∑ j : ι, lam j * fMat i j) +
        (ρ / 2) * ∑ i : Fin n, (∑ j : ι, lam j * fMat i j) * (∑ k : ι, lam k * fMat i k) := by
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hlin : (ρ / 2) * ∑ i : Fin n, 2 * (μ i + cVec i) * (∑ j : ι, lam j * fMat i j) =
      -(∑ j : ι, lam j * step2Vec ρ fMat μ cVec j) := by
    simp only [step2Vec]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquad : (ρ / 2) * ∑ i : Fin n, (∑ j : ι, lam j * fMat i j) * (∑ k : ι, lam k * fMat i k) =
      ∑ j : ι, ∑ k : ι, lam j * step2Mat ρ fMat j k * lam k := by
    simp only [step2Mat, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

end ScaledADMM

section Derivatives

/-- Scalar step-1 ADMM subproblem objective
$\mathsf{obj}(\mu) = \frac{1}{n} g(\mu; r) + \frac{\rho}{2}(\mu - a)^2$ (`20-1143.tex:372`). -/
noncomputable def step1Obj (n : ℕ) (ρ r a μ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * dualSurrogate μ r + (ρ / 2) * (μ - a) ^ 2

/-- First derivative of `step1Obj`: `-(n : ℝ)⁻¹ * rStar μ r + ρ * (μ - a)`. -/
theorem hasDerivAt_step1Obj (n : ℕ) (ρ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) (a μ : ℝ) :
    HasDerivAt (step1Obj n ρ r a) (-(n : ℝ)⁻¹ * rStar μ r + ρ * (μ - a)) μ := by
  have hd1 := (hasDerivAt_dualSurrogate μ hr).const_mul (n : ℝ)⁻¹
  have hlin : HasDerivAt (fun t : ℝ ↦ t - a) 1 μ := (hasDerivAt_id μ).sub_const a
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (μ - a) ^ 1 * 1) μ := hlin.fun_pow 2
  have hd2 := hsq.const_mul (ρ / 2)
  exact (hd1.fun_add hd2).congr_deriv (by ring)

/-- Exact second derivative of `step1Obj` for $r \in (0, 1)$, proving that the step-1 Hessian has
positive `+1/n` factor on $g''(\mu; r)$. -/
theorem hasDerivAt_step1Obj_deriv (n : ℕ) (ρ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) (a μ : ℝ) :
    HasDerivAt (fun t ↦ -(n : ℝ)⁻¹ * rStar t r + ρ * (t - a))
      ((n : ℝ)⁻¹ * (if μ = 0 then r * (1 - r)
        else (1 - (1 + (1 - 2 * r) * μ) / √((1 + μ) ^ 2 - 4 * r * μ)) / (2 * μ ^ 2)) + ρ) μ := by
  have hd1 := (hasDerivAt_neg_rStar μ hr).const_mul (n : ℝ)⁻¹
  have hd2 := ((hasDerivAt_id μ).sub_const a).const_mul ρ
  have hcomb := hd1.fun_add hd2
  exact (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv
    (by simp)

/-- Directional first derivative of the Appendix B / Newton objective
$t \mapsto \frac{1}{n} \sum_{i=1}^n g(\langle \tilde{\lambda} + t h, b_i \rangle; r_i)$
(`eqn:gradtlambda`, `20-1143.tex:2394`). -/
theorem hasDerivAt_tildeLamLine {n : ℕ} {ι : Type*} [Fintype ι] (rVec : Fin n → ℝ)
    (hr : ∀ i, rVec i ∈ Icc 0 1) (bMat : Fin n → ι → ℝ) (tlam h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (n : ℝ)⁻¹ *
        ∑ i : Fin n, dualSurrogate (∑ j : ι, (tlam j + s * h j) * bMat i j) (rVec i))
      (-(n : ℝ)⁻¹ * ∑ j : ι, h j * ∑ i : Fin n,
        bMat i j * rStar (∑ k : ι, (tlam k + t * h k) * bMat i k) (rVec i)) t := by
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun s : ℝ ↦ dualSurrogate (∑ j : ι, (tlam j + s * h j) * bMat i j) (rVec i))
      ((-rStar (∑ j : ι, (tlam j + t * h j) * bMat i j) (rVec i)) *
        ∑ j : ι, h j * bMat i j) t := fun i ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ ∑ j : ι, (tlam j + s * h j) * bMat i j)
        (∑ j : ι, h j * bMat i j) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hlin := (((hasDerivAt_id t).mul_const (h j)).const_add (tlam j)).mul_const (bMat i j)
      exact hlin.congr_deriv (by simp)
    exact (hasDerivAt_dualSurrogate _ (hr i)).comp t hinner
  have hsum : HasDerivAt (fun s : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        dualSurrogate (∑ j : ι, (tlam j + s * h j) * bMat i j) (rVec i))
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (-rStar (∑ j : ι, (tlam j + t * h j) * bMat i j) (rVec i)) *
        ∑ j : ι, h j * bMat i j) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹
  refine hsum.congr_deriv ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Directional second derivative of the Appendix B objective along $h$
(`eqn:hesstlambda`, `20-1143.tex:2395`), equaling $(1/n) h^T B^T D B h$. -/
theorem hasDerivAt_tildeLamLine_deriv {n : ℕ} {ι : Type*} [Fintype ι] (rVec : Fin n → ℝ)
    (hr : ∀ i, rVec i ∈ Ioo 0 1) (bMat : Fin n → ι → ℝ) (tlam h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(n : ℝ)⁻¹ * ∑ j : ι, h j * ∑ i : Fin n,
        bMat i j * rStar (∑ k : ι, (tlam k + s * h k) * bMat i k) (rVec i))
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (if ∑ k : ι, (tlam k + t * h k) * bMat i k = 0 then rVec i * (1 - rVec i)
         else (1 - (1 + (1 - 2 * rVec i) * ∑ k : ι, (tlam k + t * h k) * bMat i k) /
           √((1 + ∑ k : ι, (tlam k + t * h k) * bMat i k) ^ 2 -
             4 * rVec i * ∑ k : ι, (tlam k + t * h k) * bMat i k)) /
           (2 * (∑ k : ι, (tlam k + t * h k) * bMat i k) ^ 2)) *
          (∑ j : ι, h j * bMat i j) ^ 2) t := by
  let L : Fin n → ℝ → ℝ := fun i s ↦ ∑ k : ι, (tlam k + s * h k) * bMat i k
  have hL : ∀ i : Fin n, HasDerivAt (L i) (∑ j : ι, h j * bMat i j) t := fun i ↦ by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact ((((hasDerivAt_id t).mul_const (h k)).const_add (tlam k)).mul_const
      (bMat i k)).congr_deriv (by simp)
  have hterm : ∀ i : Fin n, HasDerivAt (fun s : ℝ ↦ -(rStar (L i s) (rVec i)) *
      ∑ j : ι, h j * bMat i j)
      ((if L i t = 0 then rVec i * (1 - rVec i)
        else (1 - (1 + (1 - 2 * rVec i) * L i t) /
          √((1 + L i t) ^ 2 - 4 * rVec i * L i t)) / (2 * (L i t) ^ 2)) *
        (∑ j : ι, h j * bMat i j) ^ 2) t := fun i ↦ by
    have hd := ((hasDerivAt_neg_rStar (L i t) (hr i)).comp t (hL i)).mul_const
      (∑ j : ι, h j * bMat i j)
    exact hd.congr_deriv (by ring)
  have hsum : HasDerivAt (fun s : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        -(rStar (L i s) (rVec i)) * ∑ j : ι, h j * bMat i j)
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (if L i t = 0 then rVec i * (1 - rVec i)
         else (1 - (1 + (1 - 2 * rVec i) * L i t) /
           √((1 + L i t) ^ 2 - 4 * rVec i * L i t)) / (2 * (L i t) ^ 2)) *
          (∑ j : ι, h j * bMat i j) ^ 2) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv rfl
  simp only [L]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end Derivatives

section AlternativeADMM

variable {n : ℕ} {𝒳 𝒜 : Type*} [Fintype 𝒜]

/-- Appendix B reparametrization for MSP (`eqn:tlambda_a`, `20-1143.tex:2367`):
$\tilde{\lambda}_a = \lambda_a / p_A(a) - \sum_{a'} \lambda_{a'}$. -/
noncomputable def mspTildeLam (pA : 𝒜 → ℝ) (lam : 𝒜 → ℝ) (a : 𝒜) : ℝ :=
  lam a / pA a - ∑ a' : 𝒜, lam a'

/-- Appendix B matrix factorization identity (`eqn:dualMSP2`, `20-1143.tex:2371`): when
$p_A(a) \neq 0$ and $\sum_a p_{A \mid X}(a \mid x) = 1$,
$\sum_a p_{A \mid X}(a \mid x) \tilde{\lambda}_a =
\sum_a \lambda_a (p_{A \mid X}(a \mid x)/p_A(a) - 1)$. -/
theorem sum_mspTildeLam_eq (pA : 𝒜 → ℝ) (hpA : ∀ a, pA a ≠ 0) (pAGivenX : 𝒳 → 𝒜 → ℝ) (x : 𝒳)
    (hsum : ∑ a : 𝒜, pAGivenX x a = 1) (lam : 𝒜 → ℝ) :
    ∑ a : 𝒜, pAGivenX x a * mspTildeLam pA lam a =
      ∑ a : 𝒜, lam a * (pAGivenX x a / pA a - 1) := by
  have h2 : ∑ a : 𝒜, pAGivenX x a * ∑ a' : 𝒜, lam a' =
      (∑ a : 𝒜, pAGivenX x a) * ∑ a' : 𝒜, lam a' := (Finset.sum_mul _ _ _).symm
  have h3 : ∑ a : 𝒜, lam a * (1 : ℝ) = ∑ a' : 𝒜, lam a' := by simp
  simp only [mspTildeLam, mul_sub, Finset.sum_sub_distrib, h2, hsum, one_mul, h3]
  refine congrArg (· - ∑ a' : 𝒜, lam a') ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  field_simp [hpA a]

/-- Appendix B reparametrization for GEO (`eqn:tlambda_ay`, `20-1143.tex:2402`):
$\tilde{\lambda}_{a,y} = \lambda_{a,y} / p_{A \mid Y}(a \mid y) - \sum_{a'} \lambda_{a',y}$. -/
noncomputable def geoTildeLam (pAGivenY : 𝒜 → Fin 2 → ℝ) (lam : 𝒜 × Fin 2 → ℝ)
    (ay : 𝒜 × Fin 2) : ℝ :=
  lam ay / pAGivenY ay.1 ay.2 - ∑ a' : 𝒜, lam (a', ay.2)

/-- Appendix B GEO matrix entries $B_{i,(a,y)}$ (`eqn:B`, `20-1143.tex:2406`). -/
noncomputable def geoAltMat (pY : Fin 2 → ℝ) (rHat : 𝒳 → ℝ) (pAGivenXY : 𝒳 → 𝒜 → Fin 2 → ℝ)
    (x : 𝒳) (ay : 𝒜 × Fin 2) : ℝ :=
  condProbY rHat ay.2 x * pAGivenXY x ay.1 ay.2 / pY ay.2

/-- Appendix B GEO matrix factorization identity (`eqn:dualMEO2`, `20-1143.tex:2413`):
when $p_Y(y) \neq 0$, $p_{A \mid Y}(a \mid y) \neq 0$, and
$\sum_a p_{A \mid X, Y}(a \mid x, y) = 1$,
$\sum_{a,y} B_{x,(a,y)} \tilde{\lambda}_{a,y} = \sum_{a,y} \lambda_{a,y} \hat{f}_{a,y}(x)$. -/
theorem sum_geoAltMat_mul_geoTildeLam_eq (pY : Fin 2 → ℝ) (pAGivenY : 𝒜 → Fin 2 → ℝ)
    (hpY : ∀ y, pY y ≠ 0) (hpAGivenY : ∀ a y, pAGivenY a y ≠ 0)
    (rHat : 𝒳 → ℝ) (pAGivenXY : 𝒳 → 𝒜 → Fin 2 → ℝ) (x : 𝒳)
    (hsum : ∀ y : Fin 2, ∑ a : 𝒜, pAGivenXY x a y = 1) (lam : 𝒜 × Fin 2 → ℝ) :
    ∑ ay : 𝒜 × Fin 2, geoAltMat pY rHat pAGivenXY x ay * geoTildeLam pAGivenY lam ay =
      ∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeature pY pAGivenY rHat pAGivenXY x ay := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  nth_rw 2 [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 : ∑ a : 𝒜, geoAltMat pY rHat pAGivenXY x (a, y) * geoTildeLam pAGivenY lam (a, y) =
      (condProbY rHat y x / pY y) *
        ((∑ a : 𝒜, pAGivenXY x a y * (lam (a, y) / pAGivenY a y)) - ∑ a' : 𝒜, lam (a', y)) := by
    have hsplit : ∀ a : 𝒜,
        geoAltMat pY rHat pAGivenXY x (a, y) * geoTildeLam pAGivenY lam (a, y) =
          (condProbY rHat y x / pY y) * (pAGivenXY x a y * (lam (a, y) / pAGivenY a y)) -
          (condProbY rHat y x / pY y) * (pAGivenXY x a y * ∑ a' : 𝒜, lam (a', y)) := fun a ↦ by
      simp only [geoAltMat, geoTildeLam]
      field_simp [hpY y, hpAGivenY a y]
    have hfac : ∑ a : 𝒜, pAGivenXY x a y * ∑ a' : 𝒜, lam (a', y) =
        (∑ a : 𝒜, pAGivenXY x a y) * ∑ a' : 𝒜, lam (a', y) := (Finset.sum_mul _ _ _).symm
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hfac, hsum y, one_mul]
    ring
  have h2 : ∑ a : 𝒜, lam (a, y) * geoEmpiricalFeature pY pAGivenY rHat pAGivenXY x (a, y) =
      (condProbY rHat y x / pY y) *
        ((∑ a : 𝒜, pAGivenXY x a y * (lam (a, y) / pAGivenY a y)) - ∑ a : 𝒜, lam (a, y)) := by
    have hsplit : ∀ a : 𝒜,
        lam (a, y) * geoEmpiricalFeature pY pAGivenY rHat pAGivenXY x (a, y) =
          (condProbY rHat y x / pY y) * (pAGivenXY x a y * (lam (a, y) / pAGivenY a y)) -
          (condProbY rHat y x / pY y) * lam (a, y) := fun a ↦ by
      simp only [geoEmpiricalFeature]
      field_simp [hpY y, hpAGivenY a y]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  exact h1.trans h2.symm

/-- Linear coupling operator `T : λ ↦ \tilde{\lambda}` in `EuclideanSpace` for the Appendix B
MSP ADMM updates (`eqn:tlambda_a`, `20-1143.tex:2367`). -/
noncomputable def mspCouplingCLM (pA : 𝒜 → ℝ) :
    EuclideanSpace ℝ 𝒜 →L[ℝ] EuclideanSpace ℝ 𝒜 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun lam ↦ WithLp.toLp 2 (mspTildeLam pA lam)
      map_add' := fun x y ↦ by
        ext a
        simp only [PiLp.add_apply, mspTildeLam, add_div, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x ↦ by
        ext a
        simp only [PiLp.smul_apply, mspTildeLam, smul_eq_mul, RingHom.id_apply, mul_div_assoc,
          ← Finset.mul_sum]
        ring }

@[simp] theorem mspCouplingCLM_apply (pA : 𝒜 → ℝ) (lam : EuclideanSpace ℝ 𝒜) (a : 𝒜) :
    mspCouplingCLM pA lam a = mspTildeLam pA lam a := by
  simp [mspCouplingCLM]

/-- Equivalence between `ADMM.IsAdmmXMin` for the Appendix B MSP splitting and
`(eqn:ADMMtlambdaMSPS)` (`20-1143.tex:2379`). -/
theorem isAdmmXMin_altMSP_iff (rVec : Fin n → ℝ) (bMat : Fin n → 𝒜 → ℝ)
    (pA : 𝒜 → ℝ) (ρ : ℝ) (lam u tlam' : EuclideanSpace ℝ 𝒜) :
    ADMM.IsAdmmXMin (fun tl : EuclideanSpace ℝ 𝒜 ↦ empiricalDualObj rVec bMat 0 tl)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ 𝒜)) (-mspCouplingCLM pA) 0 ρ lam (ρ • u)
        tlam' ↔
      IsMinOn (fun tl : EuclideanSpace ℝ 𝒜 ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ a : 𝒜, tl a * bMat i a) (rVec i) +
          (ρ / 2) * ‖tl - mspCouplingCLM pA lam + u‖ ^ 2) Set.univ tlam' := by
  have heq : ∀ tl : EuclideanSpace ℝ 𝒜,
      empiricalDualObj rVec bMat 0 tl + ⟪ρ • u, ContinuousLinearMap.id ℝ _ tl⟫_ℝ +
          (ρ / 2) * ‖ContinuousLinearMap.id ℝ _ tl + (-mspCouplingCLM pA) lam - 0‖ ^ 2 =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ a : 𝒜, tl a * bMat i a) (rVec i) +
          (ρ / 2) * ‖tl - mspCouplingCLM pA lam + u‖ ^ 2) -
          ((ρ / 2) * ‖u‖ ^ 2 - ⟪ρ • u, mspCouplingCLM pA lam⟫_ℝ) := by
    intro tl
    rw [empiricalDualObj_eq_sum, zero_mul, add_zero, ContinuousLinearMap.id_apply, neg_apply,
      sub_zero, PiLp.inner_apply, PiLp.inner_apply]
    have hρ1 : (ρ / 2) * ‖tl + -(mspCouplingCLM pA lam)‖ ^ 2 =
        ∑ a : 𝒜, (ρ / 2) * (tl + -(mspCouplingCLM pA lam)) a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hρ2 : (ρ / 2) * ‖tl - mspCouplingCLM pA lam + u‖ ^ 2 =
        ∑ a : 𝒜, (ρ / 2) * (tl - mspCouplingCLM pA lam + u) a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hρu : (ρ / 2) * ‖u‖ ^ 2 = ∑ a : 𝒜, (ρ / 2) * u a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hquad : ∑ a : 𝒜, (⟪(ρ • u) a, tl a⟫_ℝ +
          (ρ / 2) * (tl + -(mspCouplingCLM pA lam)) a ^ 2) =
        ∑ a : 𝒜, ((ρ / 2) * (tl - mspCouplingCLM pA lam + u) a ^ 2 -
          ((ρ / 2) * u a ^ 2 - ⟪(ρ • u) a, (mspCouplingCLM pA lam) a⟫_ℝ)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hquad
    rw [hρ1, hρ2, hρu]
    linarith
  rw [ADMM.isAdmmXMin_iff]
  constructor
  · intro hmin tl _
    have htl := hmin tl
    rw [heq tlam', heq tl] at htl
    exact (sub_le_sub_iff_right _).mp htl
  · intro hmin tl
    rw [heq tlam', heq tl]
    exact sub_le_sub_right (hmin trivial) _

/-- Equivalence between `ADMM.IsAdmmZMin` for the Appendix B MSP splitting and
`(eqn:ADMMlambdaMSPS)` (`20-1143.tex:2380`). -/
theorem isAdmmZMin_altMSP_iff (ε ρ : ℝ) (pA : 𝒜 → ℝ)
    (tlam' u lam' : EuclideanSpace ℝ 𝒜) :
    ADMM.IsAdmmZMin (fun lam : EuclideanSpace ℝ 𝒜 ↦ (admmZObj ε lam : EReal))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ 𝒜)) (-mspCouplingCLM pA) 0 ρ tlam'
        (ρ • u) lam' ↔
      IsMinOn (fun lam : EuclideanSpace ℝ 𝒜 ↦
        ε * ∑ a : 𝒜, |lam a| + (ρ / 2) * ‖mspCouplingCLM pA lam - tlam' - u‖ ^ 2)
        Set.univ lam' := by
  have heq : ∀ w : EuclideanSpace ℝ 𝒜,
      admmZObj ε w + (⟪ρ • u, (-mspCouplingCLM pA) w⟫_ℝ +
          (ρ / 2) * ‖ContinuousLinearMap.id ℝ _ tlam' + (-mspCouplingCLM pA) w - 0‖ ^ 2) =
        (ε * ∑ a : 𝒜, |w a| + (ρ / 2) * ‖mspCouplingCLM pA w - tlam' - u‖ ^ 2) -
          (⟪ρ • u, tlam'⟫_ℝ + (ρ / 2) * ‖u‖ ^ 2) := by
    intro w
    rw [admmZObj, ContinuousLinearMap.id_apply, neg_apply, sub_zero, PiLp.inner_apply,
      PiLp.inner_apply]
    have hρ1 : (ρ / 2) * ‖tlam' + -(mspCouplingCLM pA w)‖ ^ 2 =
        ∑ a : 𝒜, (ρ / 2) * (tlam' + -(mspCouplingCLM pA w)) a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hρ2 : (ρ / 2) * ‖mspCouplingCLM pA w - tlam' - u‖ ^ 2 =
        ∑ a : 𝒜, (ρ / 2) * (mspCouplingCLM pA w - tlam' - u) a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hρu : (ρ / 2) * ‖u‖ ^ 2 = ∑ a : 𝒜, (ρ / 2) * u a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hquad : ∑ a : 𝒜, (⟪(ρ • u) a, (-mspCouplingCLM pA w) a⟫_ℝ +
          (ρ / 2) * (tlam' + -(mspCouplingCLM pA w)) a ^ 2) =
        ∑ a : 𝒜, ((ρ / 2) * (mspCouplingCLM pA w - tlam' - u) a ^ 2 -
          (⟪(ρ • u) a, tlam' a⟫_ℝ + (ρ / 2) * u a ^ 2)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hquad
    rw [hρ1, hρ2, hρu]
    linarith
  rw [ADMM.isAdmmZMin_iff]
  constructor
  · intro hmin w _
    have hw := hmin w
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, heq lam', heq w] at hw
    exact (sub_le_sub_iff_right _).mp hw
  · intro hmin w
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, heq lam', heq w]
    exact sub_le_sub_right (hmin trivial) _

/-- Scaled dual multiplier update for the Appendix B MSP splitting (`20-1143.tex:2381`)
agrees with `ρ⁻¹ • ADMM.admmDualUpdate`. -/
theorem admmDualUpdate_altMSP_eq {ρ : ℝ} (hρ : ρ ≠ 0) (pA : 𝒜 → ℝ) (hpA : ∀ a, pA a ≠ 0)
    (tlam' lam' u : EuclideanSpace ℝ 𝒜) (a : 𝒜) :
    (ρ⁻¹ • ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ 𝒜))
        (-mspCouplingCLM pA) 0 ρ tlam' lam' (ρ • u)) a =
      u a + tlam' a - (lam' a / pA a - ∑ a' : 𝒜, lam' a') := by
  rw [ADMM.admmDualUpdate_def]
  simp only [PiLp.smul_apply, PiLp.add_apply, ContinuousLinearMap.id_apply, neg_apply, sub_zero,
    smul_eq_mul, PiLp.neg_apply, mspCouplingCLM_apply, mspTildeLam]
  field_simp [hρ, hpA a]
  ring

/-- Linear coupling operator `λ ↦ \tilde{\lambda}` in `EuclideanSpace ℝ (𝒜 × Fin 2)` for the
Appendix B GEO ADMM updates (`eqn:tlambda_ay`, `20-1143.tex:2402`). -/
noncomputable def geoCouplingCLM (pAGivenY : 𝒜 → Fin 2 → ℝ) :
    EuclideanSpace ℝ (𝒜 × Fin 2) →L[ℝ] EuclideanSpace ℝ (𝒜 × Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun lam ↦ WithLp.toLp 2 (geoTildeLam pAGivenY lam)
      map_add' := fun x y ↦ by
        ext ⟨a, y'⟩
        simp only [PiLp.add_apply, geoTildeLam, add_div, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x ↦ by
        ext ⟨a, y'⟩
        simp only [PiLp.smul_apply, geoTildeLam, smul_eq_mul, RingHom.id_apply, mul_div_assoc,
          ← Finset.mul_sum]
        ring }

@[simp] theorem geoCouplingCLM_apply (pAGivenY : 𝒜 → Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (𝒜 × Fin 2)) (ay : 𝒜 × Fin 2) :
    geoCouplingCLM pAGivenY lam ay = geoTildeLam pAGivenY lam ay := by
  simp [geoCouplingCLM]

/-- Equivalence between `ADMM.IsAdmmXMin` for the Appendix B GEO splitting and
`(eqn:ADMMtlambdaMEO)` (`20-1143.tex:2418`). -/
theorem isAdmmXMin_altGEO_iff (rVec : Fin n → ℝ) (bMat : Fin n → 𝒜 × Fin 2 → ℝ)
    (pAGivenY : 𝒜 → Fin 2 → ℝ) (ρ : ℝ) (lam u tlam' : EuclideanSpace ℝ (𝒜 × Fin 2)) :
    ADMM.IsAdmmXMin (fun tl : EuclideanSpace ℝ (𝒜 × Fin 2) ↦ empiricalDualObj rVec bMat 0 tl)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (𝒜 × Fin 2))) (-geoCouplingCLM pAGivenY)
        0 ρ lam (ρ • u) tlam' ↔
      IsMinOn (fun tl : EuclideanSpace ℝ (𝒜 × Fin 2) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ ay : 𝒜 × Fin 2, tl ay * bMat i ay) (rVec i) +
          (ρ / 2) * ∑ y : Fin 2,
            ‖WithLp.toLp 2 (fun a : 𝒜 ↦
              tl (a, y) - geoCouplingCLM pAGivenY lam (a, y) + u (a, y))‖ ^ 2)
        Set.univ tlam' := by
  have heq : ∀ tl : EuclideanSpace ℝ (𝒜 × Fin 2),
      empiricalDualObj rVec bMat 0 tl + ⟪ρ • u, ContinuousLinearMap.id ℝ _ tl⟫_ℝ +
          (ρ / 2) * ‖ContinuousLinearMap.id ℝ _ tl + (-geoCouplingCLM pAGivenY) lam - 0‖ ^ 2 =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, dualSurrogate (∑ ay : 𝒜 × Fin 2, tl ay * bMat i ay) (rVec i) +
          (ρ / 2) * ∑ y : Fin 2,
            ‖WithLp.toLp 2 (fun a : 𝒜 ↦
              tl (a, y) - geoCouplingCLM pAGivenY lam (a, y) + u (a, y))‖ ^ 2) -
          ((ρ / 2) * ‖u‖ ^ 2 - ⟪ρ • u, geoCouplingCLM pAGivenY lam⟫_ℝ) := by
    intro tl
    rw [empiricalDualObj_eq_sum, zero_mul, add_zero, ContinuousLinearMap.id_apply, neg_apply,
      sub_zero, PiLp.inner_apply, PiLp.inner_apply]
    have hρ1 : (ρ / 2) * ‖tl + -(geoCouplingCLM pAGivenY lam)‖ ^ 2 =
        ∑ ay : 𝒜 × Fin 2, (ρ / 2) * (tl + -(geoCouplingCLM pAGivenY lam)) ay ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hρ2 : (ρ / 2) * ∑ y : Fin 2,
          ‖WithLp.toLp 2 (fun a : 𝒜 ↦
            tl (a, y) - geoCouplingCLM pAGivenY lam (a, y) + u (a, y))‖ ^ 2 =
        ∑ ay : 𝒜 × Fin 2, (ρ / 2) * (tl ay - geoCouplingCLM pAGivenY lam ay + u ay) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hρu : (ρ / 2) * ‖u‖ ^ 2 = ∑ ay : 𝒜 × Fin 2, (ρ / 2) * u ay ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hquad : ∑ ay : 𝒜 × Fin 2, (⟪(ρ • u) ay, tl ay⟫_ℝ +
          (ρ / 2) * (tl + -(geoCouplingCLM pAGivenY lam)) ay ^ 2) =
        ∑ ay : 𝒜 × Fin 2, ((ρ / 2) * (tl ay - geoCouplingCLM pAGivenY lam ay + u ay) ^ 2 -
          ((ρ / 2) * u ay ^ 2 - ⟪(ρ • u) ay, (geoCouplingCLM pAGivenY lam) ay⟫_ℝ)) := by
      refine Finset.sum_congr rfl fun ay _ ↦ ?_
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial]
      ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hquad
    rw [hρ1, hρ2, hρu]
    linarith
  rw [ADMM.isAdmmXMin_iff]
  constructor
  · intro hmin tl _
    have htl := hmin tl
    rw [heq tlam', heq tl] at htl
    exact (sub_le_sub_iff_right _).mp htl
  · intro hmin tl
    rw [heq tlam', heq tl]
    exact sub_le_sub_right (hmin trivial) _

/-- Equivalence between `ADMM.IsAdmmZMin` for the Appendix B GEO splitting and the full-vector
form of `(eqn:ADMMlambdaMEO)` (`20-1143.tex:2419`). -/
theorem isAdmmZMin_altGEO_iff (ε ρ : ℝ) (pAGivenY : 𝒜 → Fin 2 → ℝ)
    (tlam' u lam' : EuclideanSpace ℝ (𝒜 × Fin 2)) :
    ADMM.IsAdmmZMin (fun lam : EuclideanSpace ℝ (𝒜 × Fin 2) ↦ (admmZObj ε lam : EReal))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (𝒜 × Fin 2))) (-geoCouplingCLM pAGivenY)
        0 ρ tlam' (ρ • u) lam' ↔
      IsMinOn (fun lam : EuclideanSpace ℝ (𝒜 × Fin 2) ↦
        ε * ∑ ay : 𝒜 × Fin 2, |lam ay| +
          (ρ / 2) * ‖geoCouplingCLM pAGivenY lam - tlam' - u‖ ^ 2)
        Set.univ lam' := by
  have heq : ∀ w : EuclideanSpace ℝ (𝒜 × Fin 2),
      admmZObj ε w + (⟪ρ • u, (-geoCouplingCLM pAGivenY) w⟫_ℝ +
          (ρ / 2) * ‖ContinuousLinearMap.id ℝ _ tlam' + (-geoCouplingCLM pAGivenY) w - 0‖ ^ 2) =
        (ε * ∑ ay : 𝒜 × Fin 2, |w ay| +
          (ρ / 2) * ‖geoCouplingCLM pAGivenY w - tlam' - u‖ ^ 2) -
          (⟪ρ • u, tlam'⟫_ℝ + (ρ / 2) * ‖u‖ ^ 2) := by
    intro w
    rw [admmZObj, ContinuousLinearMap.id_apply, neg_apply, sub_zero, PiLp.inner_apply,
      PiLp.inner_apply]
    have hρ1 : (ρ / 2) * ‖tlam' + -(geoCouplingCLM pAGivenY w)‖ ^ 2 =
        ∑ ay : 𝒜 × Fin 2, (ρ / 2) * (tlam' + -(geoCouplingCLM pAGivenY w)) ay ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hρ2 : (ρ / 2) * ‖geoCouplingCLM pAGivenY w - tlam' - u‖ ^ 2 =
        ∑ ay : 𝒜 × Fin 2, (ρ / 2) * (geoCouplingCLM pAGivenY w - tlam' - u) ay ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hρu : (ρ / 2) * ‖u‖ ^ 2 = ∑ ay : 𝒜 × Fin 2, (ρ / 2) * u ay ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hquad : ∑ ay : 𝒜 × Fin 2, (⟪(ρ • u) ay, (-geoCouplingCLM pAGivenY w) ay⟫_ℝ +
          (ρ / 2) * (tlam' + -(geoCouplingCLM pAGivenY w)) ay ^ 2) =
        ∑ ay : 𝒜 × Fin 2, ((ρ / 2) * (geoCouplingCLM pAGivenY w - tlam' - u) ay ^ 2 -
          (⟪(ρ • u) ay, tlam' ay⟫_ℝ + (ρ / 2) * u ay ^ 2)) := by
      refine Finset.sum_congr rfl fun ay _ ↦ ?_
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hquad
    rw [hρ1, hρ2, hρu]
    linarith
  rw [ADMM.isAdmmZMin_iff]
  constructor
  · intro hmin w _
    have hw := hmin w
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, heq lam', heq w] at hw
    exact (sub_le_sub_iff_right _).mp hw
  · intro hmin w
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, heq lam', heq w]
    exact sub_le_sub_right (hmin trivial) _

private lemma geo_altZObj_eq_sum_slices (ε ρ : ℝ) (pAGivenY : 𝒜 → Fin 2 → ℝ)
    (tlam' u lam : EuclideanSpace ℝ (𝒜 × Fin 2)) :
    ε * ∑ ay : 𝒜 × Fin 2, |lam ay| +
        (ρ / 2) * ‖geoCouplingCLM pAGivenY lam - tlam' - u‖ ^ 2 =
      ∑ y : Fin 2, (ε * ∑ a : 𝒜, |(WithLp.toLp 2 (fun a ↦ lam (a, y))) a| +
        (ρ / 2) * ‖mspCouplingCLM (fun a ↦ pAGivenY a y)
            (WithLp.toLp 2 (fun a ↦ lam (a, y))) -
          WithLp.toLp 2 (fun a ↦ tlam' (a, y)) - WithLp.toLp 2 (fun a ↦ u (a, y))‖ ^ 2) := by
  have h1 : ε * ∑ ay : 𝒜 × Fin 2, |lam ay| =
      ∑ y : Fin 2, ε * ∑ a : 𝒜, |(WithLp.toLp 2 (fun a ↦ lam (a, y))) a| := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  have h2 : (ρ / 2) * ‖geoCouplingCLM pAGivenY lam - tlam' - u‖ ^ 2 =
      ∑ y : Fin 2, (ρ / 2) * ‖mspCouplingCLM (fun a ↦ pAGivenY a y)
          (WithLp.toLp 2 (fun a ↦ lam (a, y))) -
        WithLp.toLp 2 (fun a ↦ tlam' (a, y)) - WithLp.toLp 2 (fun a ↦ u (a, y))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [geoTildeLam, mspTildeLam]
  rw [Finset.sum_add_distrib, ← h1, ← h2]

/-- Separability of the Appendix B GEO $\lambda$-subproblem `(eqn:ADMMlambdaMEO)` across
`y : Fin 2` (`20-1143.tex:2419`). -/
theorem isMinOn_altGEO_iff_separable (ε ρ : ℝ) (pAGivenY : 𝒜 → Fin 2 → ℝ)
    (tlam' u lam' : EuclideanSpace ℝ (𝒜 × Fin 2)) :
    IsMinOn (fun lam : EuclideanSpace ℝ (𝒜 × Fin 2) ↦
        ε * ∑ ay : 𝒜 × Fin 2, |lam ay| +
          (ρ / 2) * ‖geoCouplingCLM pAGivenY lam - tlam' - u‖ ^ 2) Set.univ lam' ↔
      ∀ y : Fin 2, IsMinOn (fun lamY : EuclideanSpace ℝ 𝒜 ↦
        ε * ∑ a : 𝒜, |lamY a| +
          (ρ / 2) * ‖mspCouplingCLM (fun a ↦ pAGivenY a y) lamY -
            WithLp.toLp 2 (fun a ↦ tlam' (a, y)) - WithLp.toLp 2 (fun a ↦ u (a, y))‖ ^ 2)
        Set.univ (WithLp.toLp 2 (fun a ↦ lam' (a, y))) := by
  change (∀ lam : EuclideanSpace ℝ (𝒜 × Fin 2), lam ∈ Set.univ →
        ε * ∑ ay : 𝒜 × Fin 2, |lam' ay| +
            (ρ / 2) * ‖geoCouplingCLM pAGivenY lam' - tlam' - u‖ ^ 2 ≤
          ε * ∑ ay : 𝒜 × Fin 2, |lam ay| +
            (ρ / 2) * ‖geoCouplingCLM pAGivenY lam - tlam' - u‖ ^ 2) ↔
      ∀ y : Fin 2, ∀ lamY : EuclideanSpace ℝ 𝒜, lamY ∈ Set.univ →
        ε * ∑ a : 𝒜, |(WithLp.toLp 2 (fun a ↦ lam' (a, y))) a| +
            (ρ / 2) * ‖mspCouplingCLM (fun a ↦ pAGivenY a y)
                (WithLp.toLp 2 (fun a ↦ lam' (a, y))) -
              WithLp.toLp 2 (fun a ↦ tlam' (a, y)) - WithLp.toLp 2 (fun a ↦ u (a, y))‖ ^ 2 ≤
          ε * ∑ a : 𝒜, |lamY a| +
            (ρ / 2) * ‖mspCouplingCLM (fun a ↦ pAGivenY a y) lamY -
              WithLp.toLp 2 (fun a ↦ tlam' (a, y)) - WithLp.toLp 2 (fun a ↦ u (a, y))‖ ^ 2
  constructor
  · intro hmin y lamY _
    let lam : EuclideanSpace ℝ (𝒜 × Fin 2) :=
      WithLp.toLp 2 (fun ay : 𝒜 × Fin 2 ↦ if ay.2 = y then lamY ay.1 else lam' ay)
    have hle := hmin lam trivial
    rw [geo_altZObj_eq_sum_slices, geo_altZObj_eq_sum_slices,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hle
    have hrest : ∑ y' ∈ Finset.univ.erase y,
          (ε * ∑ a : 𝒜, |(WithLp.toLp 2 (fun a ↦ lam (a, y'))) a| +
            (ρ / 2) * ‖mspCouplingCLM (fun a ↦ pAGivenY a y')
                (WithLp.toLp 2 (fun a ↦ lam (a, y'))) -
              WithLp.toLp 2 (fun a ↦ tlam' (a, y')) - WithLp.toLp 2 (fun a ↦ u (a, y'))‖ ^ 2) =
        ∑ y' ∈ Finset.univ.erase y,
          (ε * ∑ a : 𝒜, |(WithLp.toLp 2 (fun a ↦ lam' (a, y'))) a| +
            (ρ / 2) * ‖mspCouplingCLM (fun a ↦ pAGivenY a y')
                (WithLp.toLp 2 (fun a ↦ lam' (a, y'))) -
              WithLp.toLp 2 (fun a ↦ tlam' (a, y')) - WithLp.toLp 2 (fun a ↦ u (a, y'))‖ ^ 2) := by
      refine Finset.sum_congr rfl fun y' hy' ↦ ?_
      have hne : y' ≠ y := (Finset.mem_erase.mp hy').1
      have hsl : (WithLp.toLp 2 (fun a : 𝒜 ↦ lam (a, y'))) =
          WithLp.toLp 2 (fun a : 𝒜 ↦ lam' (a, y')) := by
        ext a; simp [lam, hne]
      rw [hsl]
    have hsl_y : (WithLp.toLp 2 (fun a : 𝒜 ↦ lam (a, y))) = lamY := by
      ext a; simp [lam]
    rw [hrest, hsl_y] at hle
    exact le_of_add_le_add_right hle
  · intro hsep lam _
    rw [geo_altZObj_eq_sum_slices, geo_altZObj_eq_sum_slices]
    exact Finset.sum_le_sum fun y _ ↦ hsep y (WithLp.toLp 2 (fun a ↦ lam (a, y))) trivial

/-- Equivalence between `ADMM.IsAdmmZMin` for the Appendix B GEO splitting and two independent
`y : Fin 2` MSP-form `ADMM.IsAdmmZMin` subproblems (`(eqn:ADMMlambdaMEO)`,
`20-1143.tex:2419`). -/
theorem isAdmmZMin_altGEO_iff_altMSP (ε ρ : ℝ) (pAGivenY : 𝒜 → Fin 2 → ℝ)
    (tlam' u lam' : EuclideanSpace ℝ (𝒜 × Fin 2)) :
    ADMM.IsAdmmZMin (fun lam : EuclideanSpace ℝ (𝒜 × Fin 2) ↦ (admmZObj ε lam : EReal))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (𝒜 × Fin 2))) (-geoCouplingCLM pAGivenY)
        0 ρ tlam' (ρ • u) lam' ↔
      ∀ y : Fin 2, ADMM.IsAdmmZMin (fun lamY : EuclideanSpace ℝ 𝒜 ↦ (admmZObj ε lamY : EReal))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ 𝒜)) (-mspCouplingCLM (fun a ↦ pAGivenY a y))
        0 ρ (WithLp.toLp 2 (fun a ↦ tlam' (a, y))) (ρ • WithLp.toLp 2 (fun a ↦ u (a, y)))
        (WithLp.toLp 2 (fun a ↦ lam' (a, y))) := by
  rw [isAdmmZMin_altGEO_iff, isMinOn_altGEO_iff_separable]
  refine forall_congr' fun y ↦ ?_
  exact (isAdmmZMin_altMSP_iff ε ρ (fun a ↦ pAGivenY a y)
    (WithLp.toLp 2 (fun a ↦ tlam' (a, y))) (WithLp.toLp 2 (fun a ↦ u (a, y)))
    (WithLp.toLp 2 (fun a ↦ lam' (a, y)))).symm

/-- Scaled dual multiplier update for the Appendix B GEO splitting (`20-1143.tex:2420`)
agrees with `ρ⁻¹ • ADMM.admmDualUpdate`. -/
theorem admmDualUpdate_altGEO_eq {ρ : ℝ} (hρ : ρ ≠ 0) (pAGivenY : 𝒜 → Fin 2 → ℝ)
    (hpAGivenY : ∀ a y, pAGivenY a y ≠ 0) (tlam' lam' u : EuclideanSpace ℝ (𝒜 × Fin 2))
    (a : 𝒜) (y : Fin 2) :
    (ρ⁻¹ • ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (𝒜 × Fin 2)))
        (-geoCouplingCLM pAGivenY) 0 ρ tlam' lam' (ρ • u)) (a, y) =
      u (a, y) + tlam' (a, y) - (lam' (a, y) / pAGivenY a y - ∑ a' : 𝒜, lam' (a', y)) := by
  rw [ADMM.admmDualUpdate_def]
  simp only [PiLp.smul_apply, PiLp.add_apply, ContinuousLinearMap.id_apply, neg_apply, sub_zero,
    smul_eq_mul, PiLp.neg_apply, geoCouplingCLM_apply, geoTildeLam]
  field_simp [hρ, hpAGivenY a y]
  ring

end AlternativeADMM

section PreProcessing

variable {𝒳 : Type*}

/-- Pre-processing sample weight (`sec:proc:pre`, `20-1143.tex:401`): for each sample $x_i$ and
candidate binary label $y' \in \{0, 1\}$, weight $w_{i, y'} = r'(x_i)$ if $y' = 1$ and
$1 - r'(x_i)$ if $y' = 0$, matching `condProbY r' y' x`. -/
def preprocessedWeight (r' : 𝒳 → ℝ) (y' : Fin 2) (x : 𝒳) : ℝ :=
  condProbY r' y' x

/-- Total pre-processing weight per sample $x$ equals $1$, preserving total sample mass $n$. -/
theorem sum_preprocessedWeight_eq_one (r' : 𝒳 → ℝ) (x : 𝒳) :
    ∑ y' : Fin 2, preprocessedWeight r' y' x = 1 := by
  simp [preprocessedWeight, Fin.sum_univ_two]

/-- Total weight across the $2n$-sized pre-processed dataset `(x i, y')` equals `n`. -/
theorem sum_preprocessedDataset_weights {n : ℕ} (x : Fin n → 𝒳) (r' : 𝒳 → ℝ) :
    ∑ i : Fin n, ∑ y' : Fin 2, preprocessedWeight r' y' (x i) = (n : ℝ) := by
  simp_rw [sum_preprocessedWeight_eq_one]; simp

/-- The positive-class pre-processed weight recovers the transformed score $r'(x)$. -/
@[simp] theorem preprocessedWeight_one (r' : 𝒳 → ℝ) (x : 𝒳) :
    preprocessedWeight r' 1 x = r' x :=
  condProbY_one r' x

/-- The negative-class pre-processed weight equals $1 - r'(x)$. -/
@[simp] theorem preprocessedWeight_zero (r' : 𝒳 → ℝ) (x : 𝒳) :
    preprocessedWeight r' 0 x = 1 - r' x :=
  condProbY_zero r' x

end PreProcessing

end Papers.arxiv_1906_00066
