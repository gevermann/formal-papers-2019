module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "Bounds to the Normal
   Approximation for Linear Recursions with Two Effects", arXiv:1911.06444v1,
   https://arxiv.org/abs/1911.06444. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.ZeroBias.Wasserstein
public import Mathlib.Probability.CDF
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Definitions, Recursion Hypotheses, and Basic Moment Identities

Core definitions for approximately linear hierarchical recursions and two-effect linear models
(`arXiv:1911.06444v1`), Conditions 1.1 and 1.2, normalized random variables, auxiliary ratios
`r_{X,n}`, `r_{Y,n}`, Stein comparison terms `U_{X,n}`, `U_{Y,n}`, `U_n`, `Γ_n`, `β_n`, and basic
variance/moment APIs.

## Main declarations

* `Papers.arxiv_1911_06444.lambdaSq`, `Papers.arxiv_1911_06444.lambda`,
  `Papers.arxiv_1911_06444.phiCoeff`, `Papers.arxiv_1911_06444.stdize`: coefficient norms,
  cubic weight sums, and standardization of square-integrable random variables.
* `Papers.arxiv_1911_06444.IsApproxLinearRecursion`,
  `Papers.arxiv_1911_06444.HasLinearLimit`,
  `Papers.arxiv_1911_06444.LinearRecursionCond1`,
  `Papers.arxiv_1911_06444.LinearRecursionCond2`,
  `Papers.arxiv_1911_06444.IndepTwoRecursions`: recursion structure and Conditions 1.1–1.2.
* `Papers.arxiv_1911_06444.twoEffectSum`, `Papers.arxiv_1911_06444.rRatioX`,
  `Papers.arxiv_1911_06444.rRatioY`, `Papers.arxiv_1911_06444.uTermX`,
  `Papers.arxiv_1911_06444.uTermY`, `Papers.arxiv_1911_06444.uNext`,
  `Papers.arxiv_1911_06444.uSeq`, `Papers.arxiv_1911_06444.gammaTermX`,
  `Papers.arxiv_1911_06444.gammaTermY`, `Papers.arxiv_1911_06444.gammaSum`,
  `Papers.arxiv_1911_06444.betaTerm`: two-effect decomposition quantities.

## Source correspondence

* Section 1 (`arXiv:1911.06444v1`): linear recursion equation, Condition 1.1, Condition 1.2,
  `λ_{a,n}`, `φ_{a,n}`, `\widetilde{X}_n`, `Z_n`, `λ_n`, `σ_n`, `\widetilde{Z}_n`, `ψ_{X,Y,Λ}`,
  `ψ_{Y,X,Δ}`.
* Section 2 (`arXiv:1911.06444v1`): `r_{X,n}`, `r_{Y,n}`, `U_{X,n}`, `U_{Y,n}`, `U_n`.
* Section 3 (`arXiv:1911.06444v1`): Equation (3.3), `Γ_{X,Δ,n}`, `Γ_{Y,Λ,n}`, `Γ_n`.

## Formalization notes

* Line 836 in the proof of Theorem 1.4 writes `Δ_n - E Δ_n` in the formula for `Γ_{Y,Λ,n}` where
  `Λ_n - E Λ_n` is intended from the decomposition on line 821; `gammaTermY` defines the
  mathematically intended `Λ_n` perturbation term (see `README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_06444

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

section CoefficientDefs

/-- Squared Euclidean norm `λ_v^2 = ∑ i, v_i^2` of a coefficient vector `v : Fin k → ℝ`. -/
def lambdaSq {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ i, v i ^ 2

/-- Definitional equation for `lambdaSq`. -/
lemma lambdaSq_def {k : ℕ} (v : Fin k → ℝ) : lambdaSq v = ∑ i, v i ^ 2 := by
  unfold lambdaSq; rfl

/-- Euclidean norm `λ_v = √(∑ i, v_i^2)` of a coefficient vector `v : Fin k → ℝ`. -/
def lambda {k : ℕ} (v : Fin k → ℝ) : ℝ := √(lambdaSq v)

/-- Definitional equation for `lambda`. -/
lemma lambda_def {k : ℕ} (v : Fin k → ℝ) : lambda v = √(lambdaSq v) := by
  unfold lambda; rfl

@[simp] lemma lambdaSq_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ lambdaSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] lemma lambda_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ lambda v := sqrt_nonneg _

@[simp] lemma lambda_sq {k : ℕ} (v : Fin k → ℝ) : lambda v ^ 2 = lambdaSq v := by
  rw [lambda_def, sq_sqrt (lambdaSq_nonneg v)]

lemma lambda_pow_two_mul {k : ℕ} (v : Fin k → ℝ) (n : ℕ) :
    lambda v ^ (2 * n) = lambdaSq v ^ n := by
  rw [pow_mul, lambda_sq]

lemma lambda_pow_four_mul {k : ℕ} (v : Fin k → ℝ) (n : ℕ) :
    lambda v ^ (4 * n) = lambdaSq v ^ (2 * n) := by
  rw [show 4 * n = 2 * (2 * n) by ring, lambda_pow_two_mul]

/-- Normalized cubic weight sum `φ_v = ∑ i, |v_i|^3 / λ_v^3`. -/
def phiCoeff {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ i, |v i| ^ 3 / lambda v ^ 3

/-- Definitional equation for `phiCoeff`. -/
lemma phiCoeff_def {k : ℕ} (v : Fin k → ℝ) :
    phiCoeff v = ∑ i, |v i| ^ 3 / lambda v ^ 3 := by
  unfold phiCoeff; rfl

/-- Combined squared coefficient norm `λ_n^2 = λ_{a,n}^2 + λ_{b,n}^2`. -/
def twoEffectLambdaSq {k l : ℕ} (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) : ℝ :=
  lambdaSq (a n) + lambdaSq (b n)

/-- Definitional equation for `twoEffectLambdaSq`. -/
lemma twoEffectLambdaSq_def {k l : ℕ} (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) :
    twoEffectLambdaSq a b n = lambdaSq (a n) + lambdaSq (b n) := by
  unfold twoEffectLambdaSq; rfl

/-- Combined coefficient norm `λ_n = √(λ_{a,n}^2 + λ_{b,n}^2)`. -/
def twoEffectLambda {k l : ℕ} (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) : ℝ :=
  √(twoEffectLambdaSq a b n)

/-- Definitional equation for `twoEffectLambda`. -/
lemma twoEffectLambda_def {k l : ℕ} (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) :
    twoEffectLambda a b n = √(twoEffectLambdaSq a b n) := by
  unfold twoEffectLambda; rfl

@[simp] lemma twoEffectLambdaSq_nonneg {k l : ℕ} (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ)
    (n : ℕ) : 0 ≤ twoEffectLambdaSq a b n := by
  rw [twoEffectLambdaSq_def]; exact add_nonneg (lambdaSq_nonneg _) (lambdaSq_nonneg _)

@[simp] lemma twoEffectLambda_nonneg {k l : ℕ} (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ)
    (n : ℕ) : 0 ≤ twoEffectLambda a b n := sqrt_nonneg _

@[simp] lemma twoEffectLambda_sq {k l : ℕ} (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) :
    twoEffectLambda a b n ^ 2 = twoEffectLambdaSq a b n := by
  rw [twoEffectLambda_def, sq_sqrt (twoEffectLambdaSq_nonneg a b n)]

/-- Decay rate `φ_{X,Δ,2} = (1 - δ_{Δ,2}) (1 + δ_{X,4})^3 / (1 - δ_{X,2})^4`. -/
def phi2 (δX2 δΔ2 δX4 : ℝ) : ℝ :=
  ((1 - δΔ2) * (1 + δX4) ^ 3) / (1 - δX2) ^ 4

/-- Definitional equation for `phi2`. -/
lemma phi2_def (δX2 δΔ2 δX4 : ℝ) :
    phi2 δX2 δΔ2 δX4 = ((1 - δΔ2) * (1 + δX4) ^ 3) / (1 - δX2) ^ 4 := by
  unfold phi2; rfl

/-- Decay rate `φ_{X,Δ,4} = ((1 - δ_{Δ,4}) / (1 - δ_{X,2}))^2`. -/
def phi4 (δX2 δΔ4 : ℝ) : ℝ := ((1 - δΔ4) / (1 - δX2)) ^ 2

/-- Definitional equation for `phi4`. -/
lemma phi4_def (δX2 δΔ4 : ℝ) : phi4 δX2 δΔ4 = ((1 - δΔ4) / (1 - δX2)) ^ 2 := by
  unfold phi4; rfl

/-- Cross-effect decay rate
`ψ_{X,Y,Λ} = (1 - δ_{Λ,2}) (1 + δ_{X,4})^3 / ((1 - δ_{Y,2}) (1 - δ_{X,2})^3)`. -/
def psiCoeff (δY2 δX2 δX4 δΛ2 : ℝ) : ℝ :=
  ((1 - δΛ2) * (1 + δX4) ^ 3) / ((1 - δY2) * (1 - δX2) ^ 3)

/-- Definitional equation for `psiCoeff`. -/
lemma psiCoeff_def (δY2 δX2 δX4 δΛ2 : ℝ) :
    psiCoeff δY2 δX2 δX4 δΛ2 = ((1 - δΛ2) * (1 + δX4) ^ 3) / ((1 - δY2) * (1 - δX2) ^ 3) := by
  unfold psiCoeff; rfl

end CoefficientDefs

section RecursionPredicates

/-- Standardization `(W - E[W]) / √(Var[W])` of a real random variable `W` under `P`. -/
def stdize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → ℝ) (ω : Ω) : ℝ :=
  (W ω - ∫ ω', W ω' ∂P) / √(variance W P)

/-- Definitional equation for `stdize`. -/
lemma stdize_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → ℝ) (ω : Ω) :
    stdize P W ω = (W ω - ∫ ω', W ω' ∂P) / √(variance W P) := by
  unfold stdize; rfl

/-- An approximately linear hierarchical recursion `X_{n+1} = ∑ i, a_{n,i} X_{n,i} + Δ_n` with
`k ≥ 2` and i.i.d. copies `X_{n,1}, …, X_{n,k}` independent of `X_n`. -/
def IsApproxLinearRecursion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X : ℕ → Ω → ℝ) (Xcopy : ℕ → Fin k → Ω → ℝ) (a : ℕ → Fin k → ℝ) (Δ : ℕ → Ω → ℝ) : Prop :=
  2 ≤ k ∧
    (∀ n, AEMeasurable (X n) P) ∧
    (∀ n i, AEMeasurable (Xcopy n i) P) ∧
    (∀ n, AEMeasurable (Δ n) P) ∧
    (∀ n ω, X (n + 1) ω = (∑ i : Fin k, a n i * Xcopy n i ω) + Δ n ω) ∧
    (∀ n, iIndepFun (Option.elim · (X n) (Xcopy n)) P) ∧
    (∀ n (i : Fin k), IdentDistrib (Xcopy n i) (X n) P P)

/-- Definitional equation for `IsApproxLinearRecursion`. -/
lemma isApproxLinearRecursion_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X : ℕ → Ω → ℝ) (Xcopy : ℕ → Fin k → Ω → ℝ) (a : ℕ → Fin k → ℝ) (Δ : ℕ → Ω → ℝ) :
    IsApproxLinearRecursion P X Xcopy a Δ =
      (2 ≤ k ∧ (∀ n, AEMeasurable (X n) P) ∧ (∀ n i, AEMeasurable (Xcopy n i) P) ∧
        (∀ n, AEMeasurable (Δ n) P) ∧
        (∀ n ω, X (n + 1) ω = (∑ i : Fin k, a n i * Xcopy n i ω) + Δ n ω) ∧
        (∀ n, iIndepFun (Option.elim · (X n) (Xcopy n)) P) ∧
        (∀ n (i : Fin k), IdentDistrib (Xcopy n i) (X n) P P)) := by
  unfold IsApproxLinearRecursion; rfl

@[simp] theorem isApproxLinearRecursion_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ} {a : ℕ → Fin k → ℝ}
    {Δ : ℕ → Ω → ℝ} :
    IsApproxLinearRecursion P X Xcopy a Δ ↔
      2 ≤ k ∧ (∀ n, AEMeasurable (X n) P) ∧ (∀ n i, AEMeasurable (Xcopy n i) P) ∧
        (∀ n, AEMeasurable (Δ n) P) ∧
        (∀ n ω, X (n + 1) ω = (∑ i : Fin k, a n i * Xcopy n i ω) + Δ n ω) ∧
        (∀ n, iIndepFun (Option.elim · (X n) (Xcopy n)) P) ∧
        (∀ n (i : Fin k), IdentDistrib (Xcopy n i) (X n) P P) := by
  rw [isApproxLinearRecursion_def]

/-- Convergence of the linear weights `a_{n,i} → a_i` to a limit vector having at least two
nonzero coordinates. -/
def HasLinearLimit {k : ℕ} (a : ℕ → Fin k → ℝ) (aLim : Fin k → ℝ) : Prop :=
  (∀ i : Fin k, Tendsto (fun n ↦ a n i) atTop (𝓝 (aLim i))) ∧
    ∃ i j : Fin k, i ≠ j ∧ aLim i ≠ 0 ∧ aLim j ≠ 0

/-- Definitional equation for `HasLinearLimit`. -/
lemma hasLinearLimit_def {k : ℕ} (a : ℕ → Fin k → ℝ) (aLim : Fin k → ℝ) :
    HasLinearLimit a aLim =
      ((∀ i : Fin k, Tendsto (fun n ↦ a n i) atTop (𝓝 (aLim i))) ∧
        ∃ i j : Fin k, i ≠ j ∧ aLim i ≠ 0 ∧ aLim j ≠ 0) := by
  unfold HasLinearLimit; rfl

@[simp] theorem hasLinearLimit_iff {k : ℕ} {a : ℕ → Fin k → ℝ} {aLim : Fin k → ℝ} :
    HasLinearLimit a aLim ↔
      (∀ i : Fin k, Tendsto (fun n ↦ a n i) atTop (𝓝 (aLim i))) ∧
        ∃ i j : Fin k, i ≠ j ∧ aLim i ≠ 0 ∧ aLim j ≠ 0 := by
  rw [hasLinearLimit_def]

/-- Condition 1.1: convergent weights with at least two nonzero limit
coordinates, `0 < δ_{X,2} < δ_{Δ,2} < 1`, lower variance bound on `X_n`, and upper variance bound
on `Δ_n`. -/
def LinearRecursionCond1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X : ℕ → Ω → ℝ) (a : ℕ → Fin k → ℝ) (Δ : ℕ → Ω → ℝ) (aLim : Fin k → ℝ)
    (δX2 δΔ2 CX2 CΔ2 : ℝ) : Prop :=
  HasLinearLimit a aLim ∧
    0 < δX2 ∧ δX2 < δΔ2 ∧ δΔ2 < 1 ∧ 0 < CX2 ∧ 0 < CΔ2 ∧
    ∀ n : ℕ, MemLp (X n) 2 P ∧ MemLp (Δ n) 2 P ∧
      CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n) ≤ variance (X n) P ∧
      variance (Δ n) P ≤ CΔ2 ^ 2 * lambdaSq aLim ^ n * (1 - δΔ2) ^ (2 * n)

/-- Definitional equation for `LinearRecursionCond1`. -/
lemma linearRecursionCond1_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X : ℕ → Ω → ℝ) (a : ℕ → Fin k → ℝ) (Δ : ℕ → Ω → ℝ) (aLim : Fin k → ℝ)
    (δX2 δΔ2 CX2 CΔ2 : ℝ) :
    LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2 =
      (HasLinearLimit a aLim ∧ 0 < δX2 ∧ δX2 < δΔ2 ∧ δΔ2 < 1 ∧ 0 < CX2 ∧ 0 < CΔ2 ∧
        ∀ n : ℕ, MemLp (X n) 2 P ∧ MemLp (Δ n) 2 P ∧
          CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n) ≤ variance (X n) P ∧
          variance (Δ n) P ≤ CΔ2 ^ 2 * lambdaSq aLim ^ n * (1 - δΔ2) ^ (2 * n)) := by
  unfold LinearRecursionCond1; rfl

@[simp] theorem linearRecursionCond1_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {X : ℕ → Ω → ℝ} {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 : ℝ} :
    LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2 ↔
      HasLinearLimit a aLim ∧ 0 < δX2 ∧ δX2 < δΔ2 ∧ δΔ2 < 1 ∧ 0 < CX2 ∧ 0 < CΔ2 ∧
        ∀ n : ℕ, MemLp (X n) 2 P ∧ MemLp (Δ n) 2 P ∧
          CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n) ≤ variance (X n) P ∧
          variance (Δ n) P ≤ CΔ2 ^ 2 * lambdaSq aLim ^ n * (1 - δΔ2) ^ (2 * n) := by
  rw [linearRecursionCond1_def]

/-- Condition 1.2: `δ_{X,4}, δ_{Δ,4} ≥ 0` with `φ_{X,Δ,2} < 1`,
`φ_{X,Δ,4} < 1`, and fourth central moment upper bounds on `X_n` and `Δ_n`. -/
def LinearRecursionCond2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X : ℕ → Ω → ℝ) (Δ : ℕ → Ω → ℝ) (aLim : Fin k → ℝ)
    (δX2 δΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ) : Prop :=
  0 ≤ δX4 ∧ 0 ≤ δΔ4 ∧ phi2 δX2 δΔ2 δX4 < 1 ∧ phi4 δX2 δΔ4 < 1 ∧ 0 < CX4 ∧ 0 < CΔ4 ∧
    ∀ n : ℕ, MemLp (X n) 4 P ∧ MemLp (Δ n) 4 P ∧
      (∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 4 ∂P) ≤
        CX4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 + δX4) ^ (4 * n) ∧
      (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) ≤
        CΔ4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δΔ4) ^ (4 * n)

/-- Definitional equation for `LinearRecursionCond2`. -/
lemma linearRecursionCond2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X : ℕ → Ω → ℝ) (Δ : ℕ → Ω → ℝ) (aLim : Fin k → ℝ) (δX2 δΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ) :
    LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4 =
      (0 ≤ δX4 ∧ 0 ≤ δΔ4 ∧ phi2 δX2 δΔ2 δX4 < 1 ∧ phi4 δX2 δΔ4 < 1 ∧ 0 < CX4 ∧ 0 < CΔ4 ∧
        ∀ n : ℕ, MemLp (X n) 4 P ∧ MemLp (Δ n) 4 P ∧
          (∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 4 ∂P) ≤
            CX4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 + δX4) ^ (4 * n) ∧
          (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) ≤
            CΔ4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δΔ4) ^ (4 * n)) := by
  unfold LinearRecursionCond2; rfl

@[simp] theorem linearRecursionCond2_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {X : ℕ → Ω → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ} {δX2 δΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ} :
    LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4 ↔
      0 ≤ δX4 ∧ 0 ≤ δΔ4 ∧ phi2 δX2 δΔ2 δX4 < 1 ∧ phi4 δX2 δΔ4 < 1 ∧ 0 < CX4 ∧ 0 < CΔ4 ∧
        ∀ n : ℕ, MemLp (X n) 4 P ∧ MemLp (Δ n) 4 P ∧
          (∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 4 ∂P) ≤
            CX4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 + δX4) ^ (4 * n) ∧
          (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) ≤
            CΔ4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δΔ4) ^ (4 * n) := by
  rw [linearRecursionCond2_def]

/-- Independence between the two recursion models `(X_n, X_{n,·}, Δ_n)` and
`(Y_n, Y_{n,·}, Λ_n)` for all `n ≥ 0`. -/
def IndepTwoRecursions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (X : ℕ → Ω → ℝ) (Xcopy : ℕ → Fin k → Ω → ℝ) (Δ : ℕ → Ω → ℝ)
    (Y : ℕ → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ) (Λ : ℕ → Ω → ℝ) : Prop :=
  ∀ n : ℕ,
    IndepFun (fun ω ↦ (X n ω, (fun i ↦ Xcopy n i ω), Δ n ω))
      (fun ω ↦ (Y n ω, (fun j ↦ Ycopy n j ω), Λ n ω)) P

/-- Definitional equation for `IndepTwoRecursions`. -/
lemma indepTwoRecursions_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (X : ℕ → Ω → ℝ) (Xcopy : ℕ → Fin k → Ω → ℝ) (Δ : ℕ → Ω → ℝ)
    (Y : ℕ → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ) (Λ : ℕ → Ω → ℝ) :
    IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ =
      (∀ n : ℕ,
        IndepFun (fun ω ↦ (X n ω, (fun i ↦ Xcopy n i ω), Δ n ω))
          (fun ω ↦ (Y n ω, (fun j ↦ Ycopy n j ω), Λ n ω)) P) := by
  unfold IndepTwoRecursions; rfl

@[simp] theorem indepTwoRecursions_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k l : ℕ}
    {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ} {Δ : ℕ → Ω → ℝ}
    {Y : ℕ → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ} {Λ : ℕ → Ω → ℝ} :
    IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ ↔
      ∀ n : ℕ,
        IndepFun (fun ω ↦ (X n ω, (fun i ↦ Xcopy n i ω), Δ n ω))
          (fun ω ↦ (Y n ω, (fun j ↦ Ycopy n j ω), Λ n ω)) P := by
  rw [indepTwoRecursions_def]

end RecursionPredicates

section TwoEffectVariables

/-- Two-effect sum `Z_n = X_n + Y_n`. -/
def twoEffectSum {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := X n ω + Y n ω

/-- Definitional equation for `twoEffectSum`. -/
lemma twoEffectSum_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    twoEffectSum X Y n ω = X n ω + Y n ω := by
  unfold twoEffectSum; rfl

/-- Ratio `r_{X,n} = λ_n σ_{X,n} / σ_{n+1}`. -/
def rRatioX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (X Y : ℕ → Ω → ℝ) (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) : ℝ :=
  twoEffectLambda a b n * √(variance (X n) P) / √(variance (twoEffectSum X Y (n + 1)) P)

/-- Definitional equation for `rRatioX`. -/
lemma rRatioX_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (X Y : ℕ → Ω → ℝ) (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) :
    rRatioX P X Y a b n =
      twoEffectLambda a b n * √(variance (X n) P) / √(variance (twoEffectSum X Y (n + 1)) P) := by
  unfold rRatioX; rfl

/-- Ratio `r_{Y,n} = λ_n σ_{Y,n} / σ_{n+1}`. -/
def rRatioY {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (X Y : ℕ → Ω → ℝ) (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) : ℝ :=
  twoEffectLambda a b n * √(variance (Y n) P) / √(variance (twoEffectSum X Y (n + 1)) P)

/-- Definitional equation for `rRatioY`. -/
lemma rRatioY_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (X Y : ℕ → Ω → ℝ) (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) :
    rRatioY P X Y a b n =
      twoEffectLambda a b n * √(variance (Y n) P) / √(variance (twoEffectSum X Y (n + 1)) P) := by
  unfold rRatioY; rfl

/-- First-effect normalized linear combination `U_{X,n+1} = ∑ i, (a_{n,i} / λ_n) X~_{n,i}`. -/
def uTermX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Xcopy : ℕ → Fin k → Ω → ℝ) (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin k, (a n i / twoEffectLambda a b n) * stdize P (Xcopy n i) ω

/-- Definitional equation for `uTermX`. -/
lemma uTermX_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Xcopy : ℕ → Fin k → Ω → ℝ) (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ)
    (n : ℕ) (ω : Ω) :
    uTermX P Xcopy a b n ω =
      ∑ i : Fin k, (a n i / twoEffectLambda a b n) * stdize P (Xcopy n i) ω := by
  unfold uTermX; rfl

/-- Second-effect normalized linear combination `U_{Y,n+1} = ∑ j, (b_{n,j} / λ_n) Y~_{n,j}`. -/
def uTermY {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Ycopy : ℕ → Fin l → Ω → ℝ) (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin l, (b n j / twoEffectLambda a b n) * stdize P (Ycopy n j) ω

/-- Definitional equation for `uTermY`. -/
lemma uTermY_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Ycopy : ℕ → Fin l → Ω → ℝ) (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ)
    (n : ℕ) (ω : Ω) :
    uTermY P Ycopy a b n ω =
      ∑ j : Fin l, (b n j / twoEffectLambda a b n) * stdize P (Ycopy n j) ω := by
  unfold uTermY; rfl

/-- Combined normalized linear combination `U_{n+1} = U_{X,n+1} + U_{Y,n+1}`. -/
def uNext {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Xcopy : ℕ → Fin k → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
    (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  uTermX P Xcopy a b n ω + uTermY P Ycopy a b n ω

/-- Definitional equation for `uNext`. -/
lemma uNext_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Xcopy : ℕ → Fin k → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
    (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) (ω : Ω) :
    uNext P Xcopy Ycopy a b n ω = uTermX P Xcopy a b n ω + uTermY P Ycopy a b n ω := by
  unfold uNext; rfl

/-- Sequence `U_n` (`U_0 = 0`, `U_{n+1} = U_{X,n+1} + U_{Y,n+1}`) matching Lemma 2.2 indexing. -/
def uSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Xcopy : ℕ → Fin k → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
    (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) : ℕ → Ω → ℝ
  | 0 => 0
  | n + 1 => uNext P Xcopy Ycopy a b n

@[simp] lemma uSeq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Xcopy : ℕ → Fin k → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
    (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) :
    uSeq P Xcopy Ycopy a b 0 = 0 := by
  unfold uSeq; rfl

@[simp] lemma uSeq_succ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (Xcopy : ℕ → Fin k → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
    (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) :
    uSeq P Xcopy Ycopy a b (n + 1) = uNext P Xcopy Ycopy a b n := by
  unfold uSeq; rfl

/-- Perturbation remainder `Γ_{X,Δ,n} = (Δ_n - E[Δ_n]) / σ_{n+1}`. -/
def gammaTermX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Δ n ω - ∫ ω', Δ n ω' ∂P) / √(variance (twoEffectSum X Y (n + 1)) P)

/-- Definitional equation for `gammaTermX`. -/
lemma gammaTermX_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaTermX P X Y Δ n ω =
      (Δ n ω - ∫ ω', Δ n ω' ∂P) / √(variance (twoEffectSum X Y (n + 1)) P) := by
  unfold gammaTermX; rfl

/-- Perturbation remainder `Γ_{Y,Λ,n} = (Λ_n - E[Λ_n]) / σ_{n+1}`. -/
def gammaTermY {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Λ n ω - ∫ ω', Λ n ω' ∂P) / √(variance (twoEffectSum X Y (n + 1)) P)

/-- Definitional equation for `gammaTermY`. -/
lemma gammaTermY_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaTermY P X Y Λ n ω =
      (Λ n ω - ∫ ω', Λ n ω' ∂P) / √(variance (twoEffectSum X Y (n + 1)) P) := by
  unfold gammaTermY; rfl

/-- Total perturbation remainder `Γ_n = Γ_{X,Δ,n} + Γ_{Y,Λ,n}`. -/
def gammaSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Δ Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  gammaTermX P X Y Δ n ω + gammaTermY P X Y Λ n ω

/-- Definitional equation for `gammaSum`. -/
lemma gammaSum_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Δ Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaSum P X Y Δ Λ n ω = gammaTermX P X Y Δ n ω + gammaTermY P X Y Λ n ω := by
  unfold gammaSum; rfl

/-- Stein remainder error `β_n = E|Z~_{n+1} - U_{n+1}| + (1/2) E|Z~_{n+1}^3 - U_{n+1}^3|`. -/
def betaTerm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (X Y : ℕ → Ω → ℝ) (Xcopy : ℕ → Fin k → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
    (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) : ℝ :=
  (∫ ω, |stdize P (twoEffectSum X Y (n + 1)) ω - uNext P Xcopy Ycopy a b n ω| ∂P) +
    (1 / 2 : ℝ) *
      ∫ ω, |stdize P (twoEffectSum X Y (n + 1)) ω ^ 3 - uNext P Xcopy Ycopy a b n ω ^ 3| ∂P

/-- Definitional equation for `betaTerm`. -/
lemma betaTerm_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k l : ℕ}
    (X Y : ℕ → Ω → ℝ) (Xcopy : ℕ → Fin k → Ω → ℝ) (Ycopy : ℕ → Fin l → Ω → ℝ)
    (a : ℕ → Fin k → ℝ) (b : ℕ → Fin l → ℝ) (n : ℕ) :
    betaTerm P X Y Xcopy Ycopy a b n =
      (∫ ω, |stdize P (twoEffectSum X Y (n + 1)) ω - uNext P Xcopy Ycopy a b n ω| ∂P) +
        (1 / 2 : ℝ) *
          ∫ ω, |stdize P (twoEffectSum X Y (n + 1)) ω ^ 3 -
            uNext P Xcopy Ycopy a b n ω ^ 3| ∂P := by
  unfold betaTerm; rfl

end TwoEffectVariables

section BasicAPIs

/-- `stdize P W` is a.e.-strongly measurable whenever `W` is a.e.-measurable. -/
lemma aestronglyMeasurable_stdize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {W : Ω → ℝ} (hW : AEMeasurable W P) : AEStronglyMeasurable (stdize P W) P := by
  have heq : stdize P W = fun ω ↦ (W ω - ∫ ω', W ω' ∂P) / √(variance W P) := funext (stdize_def P W)
  rw [heq]
  exact ((hW.sub aemeasurable_const).div_const _).aestronglyMeasurable

/-- `stdize P W` belongs to `Lp` whenever `W` belongs to `Lp`. -/
lemma memLp_stdize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {W : Ω → ℝ} {p : ℝ≥0∞} (hW : MemLp W p P) : MemLp (stdize P W) p P := by
  have heq : stdize P W = fun ω ↦ (√(variance W P))⁻¹ * (W ω - ∫ ω', W ω' ∂P) := by
    ext ω; rw [stdize_def, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (hW.sub (memLp_const _)).const_mul _

/-- Standardization of a finite-variance random variable has zero expectation. -/
lemma integral_stdize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : MemLp W 2 P) : ∫ ω, stdize P W ω ∂P = 0 := by
  have hint : Integrable W P := hW.integrable one_le_two
  simp only [stdize_def, integral_div, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self, zero_div]

/-- Standardization of a random variable with positive variance has second moment `1`. -/
lemma integral_sq_stdize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {W : Ω → ℝ} (hW : MemLp W 2 P) (hv : 0 < variance W P) :
    ∫ ω, stdize P W ω ^ 2 ∂P = 1 := by
  have hvar : ∫ ω, (W ω - ∫ ω', W ω' ∂P) ^ 2 ∂P = variance W P := by
    rw [variance_eq_integral hW.aemeasurable]
  simp only [stdize_def, div_pow, sq_sqrt hv.le, integral_div, hvar, div_self hv.ne']

/-- Standardization of a random variable with positive variance has variance `1`. -/
lemma variance_stdize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : MemLp W 2 P) (hv : 0 < variance W P) :
    variance (stdize P W) P = 1 := by
  rw [variance_eq_sub (memLp_stdize P hW)]
  change (∫ ω, stdize P W ω ^ 2 ∂P) - (∫ ω, stdize P W ω ∂P) ^ 2 = 1
  rw [integral_sq_stdize P hW hv, integral_stdize P hW]
  norm_num

/-- Variance is the second central moment `∫ (W - E[W])^2`. -/
lemma integral_sub_mean_sq_eq_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {W : Ω → ℝ} (hW : AEMeasurable W P) :
    ∫ ω, (W ω - ∫ ω', W ω' ∂P) ^ 2 ∂P = variance W P :=
  (variance_eq_integral hW).symm

/-- `stdize` commutes in distribution with `IdentDistrib`. -/
lemma IdentDistrib.stdize_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W₁ W₂ : Ω → ℝ} (h : IdentDistrib W₁ W₂ P P) :
    IdentDistrib (stdize P W₁) (stdize P W₂) P P := by
  have hint : ∫ ω, W₁ ω ∂P = ∫ ω, W₂ ω ∂P := h.integral_eq
  have hvar : variance W₁ P = variance W₂ P := h.variance_eq
  have heq : stdize P W₂ = fun ω ↦ (W₂ ω - ∫ ω', W₁ ω' ∂P) / √(variance W₁ P) := by
    ext ω; simp [stdize_def, hint, hvar]
  rw [heq]
  exact h.comp (Measurable.div_const (measurable_id.sub measurable_const) _)

/-- Decomposition of the standardized two-effect sum `Z~_{n+1}` in terms of `r_{X,n}`, `r_{Y,n}`,
`U_{X,n+1}`, `U_{Y,n+1}`, and `Γ_n`. -/
lemma stdize_twoEffectSum_succ_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hXm : ∀ n, MemLp (X n) 2 P) (hYm : ∀ n, MemLp (Y n) 2 P)
    (hΔm : ∀ n, MemLp (Δ n) 2 P) (hΛm : ∀ n, MemLp (Λ n) 2 P)
    {n : ℕ} (hlam : twoEffectLambda a b n ≠ 0)
    (hσX : 0 < variance (X n) P) (hσY : 0 < variance (Y n) P) :
    ∀ ω, stdize P (twoEffectSum X Y (n + 1)) ω =
      rRatioX P X Y a b n * uTermX P Xcopy a b n ω +
        rRatioY P X Y a b n * uTermY P Ycopy a b n ω + gammaSum P X Y Δ Λ n ω := by
  intro ω
  have hXi : ∀ i, Integrable (Xcopy n i) P := fun i ↦
    (((hX.2.2.2.2.2.2 n i).memLp_iff (p := 2)).2 (hXm n)).integrable one_le_two
  have hYi : ∀ j, Integrable (Ycopy n j) P := fun j ↦
    (((hY.2.2.2.2.2.2 n j).memLp_iff (p := 2)).2 (hYm n)).integrable one_le_two
  have hΔi : Integrable (Δ n) P := (hΔm n).integrable one_le_two
  have hΛi : Integrable (Λ n) P := (hΛm n).integrable one_le_two
  have hXmean : ∀ i, ∫ ω', Xcopy n i ω' ∂P = ∫ ω', X n ω' ∂P := fun i ↦
    (hX.2.2.2.2.2.2 n i).integral_eq
  have hYmean : ∀ j, ∫ ω', Ycopy n j ω' ∂P = ∫ ω', Y n ω' ∂P := fun j ↦
    (hY.2.2.2.2.2.2 n j).integral_eq
  have hXvar : ∀ i, variance (Xcopy n i) P = variance (X n) P := fun i ↦
    (hX.2.2.2.2.2.2 n i).variance_eq
  have hYvar : ∀ j, variance (Ycopy n j) P = variance (Y n) P := fun j ↦
    (hY.2.2.2.2.2.2 n j).variance_eq
  have hXint_sum : Integrable (fun ω' ↦ ∑ i : Fin k, a n i * Xcopy n i ω') P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hXi i).const_mul _
  have hYint_sum : Integrable (fun ω' ↦ ∑ j : Fin l, b n j * Ycopy n j ω') P :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hYi j).const_mul _
  have hXsucc_int : ∫ ω', X (n + 1) ω' ∂P =
      (∑ i : Fin k, a n i * ∫ ω', X n ω' ∂P) + ∫ ω', Δ n ω' ∂P := by
    simp_rw [hX.2.2.2.2.1 n]
    rw [integral_add hXint_sum hΔi, integral_finsetSum Finset.univ fun i _ ↦ (hXi i).const_mul _]
    simp_rw [integral_const_mul, hXmean]
  have hYsucc_int : ∫ ω', Y (n + 1) ω' ∂P =
      (∑ j : Fin l, b n j * ∫ ω', Y n ω' ∂P) + ∫ ω', Λ n ω' ∂P := by
    simp_rw [hY.2.2.2.2.1 n]
    rw [integral_add hYint_sum hΛi, integral_finsetSum Finset.univ fun j _ ↦ (hYi j).const_mul _]
    simp_rw [integral_const_mul, hYmean]
  have hZmean : ∫ ω', twoEffectSum X Y (n + 1) ω' ∂P =
      (∫ ω', X (n + 1) ω' ∂P) + ∫ ω', Y (n + 1) ω' ∂P :=
    integral_add ((hXm (n + 1)).integrable one_le_two) ((hYm (n + 1)).integrable one_le_two)
  have hZval : twoEffectSum X Y (n + 1) ω =
      ((∑ i : Fin k, a n i * Xcopy n i ω) + Δ n ω) +
        ((∑ j : Fin l, b n j * Ycopy n j ω) + Λ n ω) := by
    simp [twoEffectSum_def, hX.2.2.2.2.1 n, hY.2.2.2.2.1 n]
  have hσXne : √(variance (X n) P) ≠ 0 := (sqrt_pos.mpr hσX).ne'
  have hσYne : √(variance (Y n) P) ≠ 0 := (sqrt_pos.mpr hσY).ne'
  simp only [stdize_def, rRatioX_def, rRatioY_def, uTermX_def, uTermY_def,
    gammaSum_def, gammaTermX_def, gammaTermY_def, hZval, hZmean, hXsucc_int, hYsucc_int]
  simp_rw [hXmean, hYmean, hXvar, hYvar]
  simp only [div_eq_mul_inv]
  have hS1 : (∑ i : Fin k, a n i * (twoEffectLambda a b n)⁻¹ *
      ((Xcopy n i ω - ∫ ω', X n ω' ∂P) * (√(variance (X n) P))⁻¹)) =
      (twoEffectLambda a b n * √(variance (X n) P))⁻¹ *
        ∑ i : Fin k, a n i * (Xcopy n i ω - ∫ ω', X n ω' ∂P) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hS2 : (∑ j : Fin l, b n j * (twoEffectLambda a b n)⁻¹ *
      ((Ycopy n j ω - ∫ ω', Y n ω' ∂P) * (√(variance (Y n) P))⁻¹)) =
      (twoEffectLambda a b n * √(variance (Y n) P))⁻¹ *
        ∑ j : Fin l, b n j * (Ycopy n j ω - ∫ ω', Y n ω' ∂P) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hS1, hS2]
  have hCX : ∑ i : Fin k, a n i * (Xcopy n i ω - ∫ ω', X n ω' ∂P) =
      (∑ i : Fin k, a n i * Xcopy n i ω) - ∑ i : Fin k, a n i * ∫ ω', X n ω' ∂P := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hCY : ∑ j : Fin l, b n j * (Ycopy n j ω - ∫ ω', Y n ω' ∂P) =
      (∑ j : Fin l, b n j * Ycopy n j ω) - ∑ j : Fin l, b n j * ∫ ω', Y n ω' ∂P := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hCX, hCY]
  set σn1 : ℝ := √(variance (twoEffectSum X Y (n + 1)) P)
  have hcancelX : twoEffectLambda a b n * √(variance (X n) P) * σn1⁻¹ *
      ((twoEffectLambda a b n * √(variance (X n) P))⁻¹ *
        ((∑ i : Fin k, a n i * Xcopy n i ω) - ∑ i : Fin k, a n i * ∫ ω', X n ω' ∂P)) =
      ((∑ i : Fin k, a n i * Xcopy n i ω) - ∑ i : Fin k, a n i * ∫ ω', X n ω' ∂P) * σn1⁻¹ := by
    have hprod : twoEffectLambda a b n * √(variance (X n) P) ≠ 0 := mul_ne_zero hlam hσXne
    field_simp [hprod]
    simp only [mul_comm]
  have hcancelY : twoEffectLambda a b n * √(variance (Y n) P) * σn1⁻¹ *
      ((twoEffectLambda a b n * √(variance (Y n) P))⁻¹ *
        ((∑ j : Fin l, b n j * Ycopy n j ω) - ∑ j : Fin l, b n j * ∫ ω', Y n ω' ∂P)) =
      ((∑ j : Fin l, b n j * Ycopy n j ω) - ∑ j : Fin l, b n j * ∫ ω', Y n ω' ∂P) * σn1⁻¹ := by
    have hprod : twoEffectLambda a b n * √(variance (Y n) P) ≠ 0 := mul_ne_zero hlam hσYne
    field_simp [hprod]
    simp only [mul_comm]
  rw [hcancelX, hcancelY]
  ring

end BasicAPIs

end Papers.arxiv_1911_06444
