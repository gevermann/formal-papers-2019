module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Basic
public import PaperLib.Analysis.SpecialFunctions.HilferFractional.HilferDerivative
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Core Definitions and Preliminaries for Order-$2$ Hilfer Evolution Equations

Shared carriers, exponents, fractional operators, generator constructions, solution predicates,
weighted function spaces, and Hausdorff measure of noncompactness preliminaries for
`arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna, *Study of fractional evolution equations
involving Hilfer fractional derivative of order $1 < \gamma < 2$ and type
$0 \leq \delta \leq 1$*), proved under standard Lean axioms.

## Main declarations

- `hilferParamTwo`, `hilferCosExp`, `hilferSinExp`, `hilferCompExp`, `rlKernel`,
  `one_sub_mul_two_sub_pos`, `Gamma_hilferSinExp_pos`, `Gamma_hilferParamTwo_pos`,
  `Gamma_two_mul_add_pos`, `hilferCompanionIntegral`, `hilferDerivTwo`,
  `hilferDerivTwo_zero_type`, `hilferDerivTwo_one_type`: exponents, kernel, and Hilfer operators.
- `mnc_eq_zero_iff_isCompact_closure`, `mnc_mono`, `mnc_insert_singleton`, `mnc_union_le_max`,
  `mnc_add_le`, `mnc_smul_le`, `evalSlice`, `integralSlice`: noncompactness calculus and slices.
- `IsScalarHilferSolution`, `IsScalarHilferCaratheodorySolution`, `opRLIntegralVal`,
  `IsFractionalCosineFamily`, `HasFractionalCosineGenLimit`, `fractionalCosineGenerator`,
  `IsHilferSolutionOperator`, `IsHomogeneousMildSolution`, `IsHomogeneousStrongSolution`,
  `associatedSineFamilyVal`, `IsFractionalSineFamily`, `IsTwoTermMildSolution`: linear theory.
- `propagatorPVal`, `IsSemilinearMildSolution`, `IsInhomogeneousStrongSolution`,
  `IsInhomogeneousCaratheodorySolution`, `MemHilferWeightedSpace`, `hilferWeightedNorm`,
  `hilferWeightedBall`, `fromContinuousIcc`: semilinear solutions and weighted space $Y$.

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Sections 1–5): Section 2 Defs 1–2 (lines 110–121), Section 2.1 MNC
properties (i)–(vi) & slices (lines 122–157), Section 3 Eqs. (3.1)–(3.2) (lines 189–195), Section 4
Defs 3–8 & sine family (lines 283–539), and Section 5 Eqs. (5.1)–(5.2) & space $Y$ (lines 545–568).

## Formalization notes

Typographical conventions in `arXiv:1907.11470`: line 116 writes $m = [\gamma]$ for ceiling
$m = 2$ when $1 < \gamma < 2$; line 195 writes $(t^\gamma - 1)/\Gamma(\gamma)$ for
$t^{\gamma - 1}/\Gamma(\gamma)$; line 400 (Def 6) omits $x$ after the scalar kernel factor.
-/

@[expose] public section

namespace Papers.arxiv_1907_11470

open Filter MeasureTheory Set
open scoped Pointwise Topology

/-! ### Order-$2$ Hilfer Exponents and Riemann–Liouville Kernel -/

section Exponents

/-- Composite Hilfer parameter $\nu(\gamma, \delta) = \gamma + \delta(2 - \gamma)$. -/
def hilferParamTwo (γ δ : ℝ) : ℝ := γ + δ * (2 - γ)
/-- Singular exponent $\gamma + \delta(2 - \gamma) - 2 = -(1 - \delta)(2 - \gamma)$. -/
def hilferCosExp (γ δ : ℝ) : ℝ := γ + δ * (2 - γ) - 2
/-- Sub-unit exponent $\gamma + \delta(2 - \gamma) - 1$ of the fractional sine kernel. -/
def hilferSinExp (γ δ : ℝ) : ℝ := γ + δ * (2 - γ) - 1
/-- Companion fractional-integral and weight exponent $(1 - \delta)(2 - \gamma)$. -/
def hilferCompExp (γ δ : ℝ) : ℝ := (1 - δ) * (2 - γ)
/-- Standard Riemann–Liouville power kernel $g_\alpha(t) = t^{\alpha - 1} / \Gamma(\alpha)$. -/
noncomputable def rlKernel (α t : ℝ) : ℝ := t ^ (α - 1) / Real.Gamma α

lemma hilferParamTwo_def (γ δ : ℝ) : hilferParamTwo γ δ = γ + δ * (2 - γ) := rfl
lemma hilferCosExp_def (γ δ : ℝ) : hilferCosExp γ δ = γ + δ * (2 - γ) - 2 := rfl
lemma hilferSinExp_def (γ δ : ℝ) : hilferSinExp γ δ = γ + δ * (2 - γ) - 1 := rfl
lemma hilferCompExp_def (γ δ : ℝ) : hilferCompExp γ δ = (1 - δ) * (2 - γ) := rfl
lemma rlKernel_def (α t : ℝ) : rlKernel α t = t ^ (α - 1) / Real.Gamma α := rfl

@[simp, grind =] theorem hilferParamTwo_zero_right (γ : ℝ) : hilferParamTwo γ 0 = γ := by
  simp [hilferParamTwo_def]
@[simp, grind =] theorem hilferParamTwo_one_right (γ : ℝ) : hilferParamTwo γ 1 = 2 := by
  rw [hilferParamTwo_def]; ring
@[simp, grind =] theorem hilferCompExp_zero_right (γ : ℝ) : hilferCompExp γ 0 = 2 - γ := by
  simp [hilferCompExp_def]
@[simp, grind =] theorem hilferCompExp_one_right (γ : ℝ) : hilferCompExp γ 1 = 0 := by
  simp [hilferCompExp_def]
@[simp, grind =] theorem rlKernel_one (t : ℝ) : rlKernel 1 t = 1 := by simp [rlKernel_def]

/-- Complementary identity $2 - \nu(\gamma, \delta) = (1 - \delta)(2 - \gamma)$. -/
theorem two_sub_hilferParamTwo (γ δ : ℝ) : 2 - hilferParamTwo γ δ = hilferCompExp γ δ := by
  rw [hilferParamTwo_def, hilferCompExp_def]; ring
/-- Negation identity $-\mathrm{hilferCosExp}(\gamma, \delta) = (1 - \delta)(2 - \gamma)$. -/
theorem neg_hilferCosExp (γ δ : ℝ) : -hilferCosExp γ δ = hilferCompExp γ δ := by
  rw [hilferCosExp_def, hilferCompExp_def]; ring

/-- Strict lower bound $1 < \gamma + \delta(2 - \gamma)$ for $1 < \gamma < 2$, $\delta \ge 0$. -/
theorem hilferParamTwo_gt_one {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    1 < hilferParamTwo γ δ := by
  rw [hilferParamTwo_def]; linarith [mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le]
/-- Upper bound $\gamma + \delta(2 - \gamma) \le 2$ for $\gamma < 2$, $\delta \le 1$. -/
theorem hilferParamTwo_le_two {γ δ : ℝ} (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) : hilferParamTwo γ δ ≤ 2 := by
  linarith [two_sub_hilferParamTwo γ δ, mul_nonneg (sub_nonneg.mpr hδ₁) (sub_pos.mpr hγ₂).le,
    hilferCompExp_def γ δ]
/-- Positivity $0 < \gamma + \delta(2 - \gamma) - 1$ for $1 < \gamma < 2$, $\delta \ge 0$. -/
theorem hilferSinExp_pos {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    0 < hilferSinExp γ δ := by
  linarith [hilferParamTwo_gt_one hγ₁ hγ₂ hδ₀, hilferSinExp_def γ δ, hilferParamTwo_def γ δ]
/-- Upper bound $\gamma + \delta(2 - \gamma) - 1 \le 1$ for $\gamma < 2$, $\delta \le 1$. -/
theorem hilferSinExp_le_one {γ δ : ℝ} (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) : hilferSinExp γ δ ≤ 1 := by
  linarith [hilferParamTwo_le_two hγ₂ hδ₁, hilferSinExp_def γ δ, hilferParamTwo_def γ δ]
/-- Integrable singularity bound $-1 < \gamma + \delta(2 - \gamma) - 2$ for $1 < \gamma < 2$,
$\delta \ge 0$. -/
theorem hilferCosExp_gt_neg_one {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    -1 < hilferCosExp γ δ := by
  linarith [hilferParamTwo_gt_one hγ₁ hγ₂ hδ₀, hilferCosExp_def γ δ, hilferParamTwo_def γ δ]
/-- Nonpositivity $\gamma + \delta(2 - \gamma) - 2 \le 0$ for $\gamma < 2$, $\delta \le 1$. -/
theorem hilferCosExp_nonpos {γ δ : ℝ} (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) : hilferCosExp γ δ ≤ 0 := by
  linarith [hilferParamTwo_le_two hγ₂ hδ₁, hilferCosExp_def γ δ, hilferParamTwo_def γ δ]
/-- Nonnegativity $0 \le (1 - \delta)(2 - \gamma)$ for $\gamma < 2$, $\delta \le 1$. -/
theorem hilferCompExp_nonneg {γ δ : ℝ} (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) : 0 ≤ hilferCompExp γ δ :=
  mul_nonneg (sub_nonneg.mpr hδ₁) (sub_pos.mpr hγ₂).le
/-- Strict sub-unit bound $(1 - \delta)(2 - \gamma) < 1$ for $1 < \gamma < 2$, $\delta \ge 0$. -/
theorem hilferCompExp_lt_one {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    hilferCompExp γ δ < 1 := by
  linarith [hilferParamTwo_gt_one hγ₁ hγ₂ hδ₀, two_sub_hilferParamTwo γ δ]
/-- Positivity $0 < 1 - \delta(2 - \gamma)$ for $1 < \gamma < 2$, $\delta \le 1$. -/
theorem one_sub_mul_two_sub_pos {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) :
    0 < 1 - δ * (2 - γ) := by linarith [mul_le_mul_of_nonneg_right hδ₁ (sub_pos.mpr hγ₂).le]

/-- Positivity of $\Gamma(\gamma + \delta(2 - \gamma) - 1)$ for $1 < \gamma < 2$, $\delta \ge 0$. -/
theorem Gamma_hilferSinExp_pos {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    0 < Real.Gamma (γ + δ * (2 - γ) - 1) :=
  Real.Gamma_pos_of_pos (hilferSinExp_pos hγ₁ hγ₂ hδ₀)
/-- Positivity of $\Gamma(\gamma + \delta(2 - \gamma))$ for $1 < \gamma < 2$, $\delta \ge 0$. -/
theorem Gamma_hilferParamTwo_pos {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    0 < Real.Gamma (γ + δ * (2 - γ)) :=
  Real.Gamma_pos_of_pos (zero_lt_one.trans (hilferParamTwo_gt_one hγ₁ hγ₂ hδ₀))
/-- Positivity of $\Gamma(2\gamma + \delta(2 - \gamma) - 1)$ for $1 < \gamma < 2$ and
$\delta \ge 0$. -/
theorem Gamma_two_mul_add_pos {γ δ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) :
    0 < Real.Gamma (2 * γ + δ * (2 - γ) - 1) :=
  Real.Gamma_pos_of_pos (by linarith [mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le])
/-- Positivity of $g_\alpha(t) = t^{\alpha - 1} / \Gamma(\alpha)$ for $\alpha > 0$ and $t > 0$. -/
theorem rlKernel_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) : 0 < rlKernel α t :=
  div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hα)

end Exponents

/-! ### Companion Fractional Integral and Order-$2$ Hilfer Derivative -/

section HilferOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Companion fractional integral $\widetilde{I}_{0^+}^{(1 - \delta)(2 - \gamma)} \omega(t)$
modeling $(g_{(1 - \delta)(2 - \gamma)} * \omega)(t)$ across $0 \le \delta \le 1$. -/
noncomputable def hilferCompanionIntegral (γ δ : ℝ) (ω : ℝ → E) (t : ℝ) : E :=
  unitalRiemannLiouvilleIntegral ((1 - δ) * (2 - γ)) 0 ω t
/-- Left-sided order-$2$ Hilfer fractional derivative $D_0^{\gamma, \delta} \omega(t)$ anchored at
$0$. -/
noncomputable def hilferDerivTwo (γ δ : ℝ) (ω : ℝ → E) (t : ℝ) : E :=
  hilferDerivOrder 2 γ δ 0 ω t

lemma hilferCompanionIntegral_def (γ δ : ℝ) (ω : ℝ → E) (t : ℝ) :
    hilferCompanionIntegral γ δ ω t = unitalRiemannLiouvilleIntegral ((1 - δ) * (2 - γ)) 0 ω t :=
  rfl
lemma hilferDerivTwo_def (γ δ : ℝ) (ω : ℝ → E) (t : ℝ) :
    hilferDerivTwo γ δ ω t = hilferDerivOrder 2 γ δ 0 ω t := rfl

@[simp, grind =] theorem hilferCompanionIntegral_one_right (γ : ℝ) (ω : ℝ → E) (t : ℝ) :
    hilferCompanionIntegral γ 1 ω t = ω t := by
  rw [hilferCompanionIntegral_def, sub_self, zero_mul, unitalRiemannLiouvilleIntegral_zero_order]

/-- For $\gamma < 2$ and $\delta < 1$, `hilferCompanionIntegral` reduces to the left-sided
Riemann–Liouville fractional integral of order $(1 - \delta)(2 - \gamma)$. -/
theorem hilferCompanionIntegral_of_lt_one {γ δ : ℝ} (hγ₂ : γ < 2) (hδ₁ : δ < 1)
    (ω : ℝ → E) (t : ℝ) :
    hilferCompanionIntegral γ δ ω t = riemannLiouvilleIntegral ((1 - δ) * (2 - γ)) 0 ω t :=
  unitalRiemannLiouvilleIntegral_of_pos (mul_pos (sub_pos.mpr hδ₁) (sub_pos.mpr hγ₂)) 0 ω t

/-- Evaluation of `hilferDerivTwo` in terms of `hilferCompanionIntegral`. -/
theorem hilferDerivTwo_apply (γ δ : ℝ) (ω : ℝ → E) (t : ℝ) :
    hilferDerivTwo γ δ ω t =
      unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0
        (iteratedDeriv 2 (hilferCompanionIntegral γ δ ω)) t := by
  rw [hilferDerivTwo_def, hilferDerivOrder_def, Nat.cast_ofNat]; rfl

/-- Type-$\delta = 0$ reduction: for $1 < \gamma < 2$, `hilferDerivTwo` reduces to the left-sided
Riemann–Liouville fractional derivative of order $\gamma$. -/
theorem hilferDerivTwo_zero_type {γ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (ω : ℝ → E) (t : ℝ) :
    hilferDerivTwo γ 0 ω t = riemannLiouvilleDerivGeneral γ 0 ω t := by
  have hfl : Nat.floor γ = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hilferDerivTwo_apply, zero_mul, unitalRiemannLiouvilleIntegral_zero_order,
    show hilferCompanionIntegral γ 0 ω = riemannLiouvilleIntegral (2 - γ) 0 ω from
      funext fun s ↦ by simpa using hilferCompanionIntegral_of_lt_one hγ₂ zero_lt_one ω s,
    riemannLiouvilleDerivGeneral_def, hfl, riemannLiouvilleDerivOrder_def]
  norm_num

/-- Type-$\delta = 1$ reduction: for $\gamma < 2$, `hilferDerivTwo` reduces to the order-$2$ Caputo
fractional derivative $I_{0^+}^{2 - \gamma} \omega''(t)$. -/
theorem hilferDerivTwo_one_type {γ : ℝ} (hγ₂ : γ < 2) (ω : ℝ → E) (t : ℝ) :
    hilferDerivTwo γ 1 ω t = riemannLiouvilleIntegral (2 - γ) 0 (iteratedDeriv 2 ω) t := by
  rw [hilferDerivTwo_apply, one_mul,
    show hilferCompanionIntegral γ 1 ω = ω from funext (hilferCompanionIntegral_one_right γ ω),
    unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr hγ₂)]

end HilferOperators

/-! ### Hausdorff Measure of Noncompactness Properties and Slice Sets -/

section Noncompactness

/-- Relative-compactness criterion: in a complete pseudometric space, a bounded set has Hausdorff
measure of noncompactness $0$ if and only if its closure is compact. -/
theorem mnc_eq_zero_iff_isCompact_closure {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    {B : Set X} (hB : Bornology.IsBounded B) :
    Metric.hausdorffNoncompactness B = 0 ↔ IsCompact (closure B) :=
  Metric.hausdorffNoncompactness_eq_zero_iff_isCompact_closure hB

/-- Monotonicity of the Hausdorff measure of noncompactness on bounded subsets. -/
theorem mnc_mono {X : Type*} [PseudoMetricSpace X] {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₂ : Bornology.IsBounded B₂) :
    Metric.hausdorffNoncompactness B₁ ≤ Metric.hausdorffNoncompactness B₂ :=
  Metric.hausdorffNoncompactness_mono hsub hB₂

/-- Adjoining a single point leaves the Hausdorff measure of noncompactness unchanged. -/
@[simp, grind =] theorem mnc_insert_singleton {X : Type*} [PseudoMetricSpace X] (x : X)
    (B : Set X) :
    Metric.hausdorffNoncompactness (insert x B) = Metric.hausdorffNoncompactness B := by
  by_cases hB : Bornology.IsBounded B
  · rw [← singleton_union, Metric.hausdorffNoncompactness_union Bornology.isBounded_singleton hB,
      Metric.hausdorffNoncompactness_singleton,
      max_eq_right (Metric.hausdorffNoncompactness_nonneg B)]
  · have h₁ : {ε : ℝ | 0 < ε ∧ Metric.HasFiniteEpsNet ε (insert x B)} = ∅ :=
      eq_empty_of_forall_notMem fun _ h ↦ hB (h.2.isBounded.subset (subset_insert x B))
    have h₂ : {ε : ℝ | 0 < ε ∧ Metric.HasFiniteEpsNet ε B} = ∅ :=
      eq_empty_of_forall_notMem fun _ h ↦ hB h.2.isBounded
    rw [Metric.hausdorffNoncompactness_def, Metric.hausdorffNoncompactness_def, h₁, h₂]

/-- Binary union upper bound $\psi(B_1 \cup B_2) \le \max(\psi(B_1), \psi(B_2))$ on bounded sets. -/
theorem mnc_union_le_max {X : Type*} [PseudoMetricSpace X] {B₁ B₂ : Set X}
    (hB₁ : Bornology.IsBounded B₁) (hB₂ : Bornology.IsBounded B₂) :
    Metric.hausdorffNoncompactness (B₁ ∪ B₂) ≤
      max (Metric.hausdorffNoncompactness B₁) (Metric.hausdorffNoncompactness B₂) :=
  (Metric.hausdorffNoncompactness_union hB₁ hB₂).le

/-- Algebraic subadditivity $\psi(B_1 + B_2) \le \psi(B_1) + \psi(B_2)$ on seminormed groups. -/
theorem mnc_add_le {X : Type*} [SeminormedAddCommGroup X] {B₁ B₂ : Set X}
    (hB₁ : Bornology.IsBounded B₁) (hB₂ : Bornology.IsBounded B₂) :
    Metric.hausdorffNoncompactness (B₁ + B₂) ≤
      Metric.hausdorffNoncompactness B₁ + Metric.hausdorffNoncompactness B₂ :=
  Metric.hausdorffNoncompactness_add_le hB₁ hB₂

/-- Real scalar homogeneity bound $\psi(r \bullet B) \le |r| \psi(B)$ on real seminormed spaces. -/
theorem mnc_smul_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (r : ℝ)
    {B : Set X} (hB : Bornology.IsBounded B) :
    Metric.hausdorffNoncompactness (r • B) ≤ |r| * Metric.hausdorffNoncompactness B := by
  rw [Metric.hausdorffNoncompactness_smul r hB, Real.norm_eq_abs]

/-- Pointwise evaluation slice $\Phi(s) = \{\omega(s) : \omega \in \Phi\}$ at $s \in [0, T]$. -/
def evalSlice {T : ℝ} {X : Type*} [TopologicalSpace X]
    (Φ : Set C(Icc 0 T, X)) (s : Icc 0 T) : Set X := (fun ω : C(Icc 0 T, X) ↦ ω s) '' Φ
/-- Bochner integral slice $\int_0^t \Phi(s)\,\mathrm{d}s =
\left\{\int_0^t \omega(s)\,\mathrm{d}s : \omega \in \Phi\right\}$ for $t \in [0, T]$. -/
noncomputable def integralSlice {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : Set C(Icc 0 T, X)) (h0T : 0 ≤ T) (t : Icc 0 T) : Set X :=
  (fun ω : C(Icc 0 T, X) ↦ ∫ s in (0 : ℝ)..(t : ℝ), IccExtend h0T ω s) '' Φ

lemma evalSlice_def {T : ℝ} {X : Type*} [TopologicalSpace X]
    (Φ : Set C(Icc 0 T, X)) (s : Icc 0 T) :
    evalSlice Φ s = (fun ω : C(Icc 0 T, X) ↦ ω s) '' Φ := rfl
@[simp, grind =] theorem mem_evalSlice_iff {T : ℝ} {X : Type*} [TopologicalSpace X]
    {Φ : Set C(Icc 0 T, X)} {s : Icc 0 T} {x : X} :
    x ∈ evalSlice Φ s ↔ ∃ ω ∈ Φ, ω s = x := Iff.rfl
lemma integralSlice_def {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : Set C(Icc 0 T, X)) (h0T : 0 ≤ T) (t : Icc 0 T) :
    integralSlice Φ h0T t =
      (fun ω : C(Icc 0 T, X) ↦ ∫ s in (0 : ℝ)..(t : ℝ), IccExtend h0T ω s) '' Φ := rfl
@[simp, grind =] theorem mem_integralSlice_iff {T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : Set C(Icc 0 T, X)} {h0T : 0 ≤ T} {t : Icc 0 T} {x : X} :
    x ∈ integralSlice Φ h0T t ↔
      ∃ ω ∈ Φ, (∫ s in (0 : ℝ)..(t : ℝ), IccExtend h0T ω s) = x := Iff.rfl

end Noncompactness

private lemma differentiableAt_deriv_of_contDiffOn_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t : ℝ} {f : ℝ → E} (hc2 : ContDiffOn ℝ 2 f (Ioo 0 T))
    (ht : t ∈ Ioo 0 T) : DifferentiableAt ℝ (deriv f) t :=
  ((hc2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
    isOpen_Ioo.uniqueDiffOn).congr fun _ hs ↦ by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hs, iteratedDeriv_one]).differentiableAt
    (isOpen_Ioo.mem_nhds ht)

/-! ### Scalar Linear Hilfer Cauchy Problem Solutions -/

section ScalarCauchy

/-- Classical solution of the scalar linear Hilfer fractional Cauchy problem
$D_0^{\gamma, \delta} \omega(t) = c \omega(t) + \eta(t)$ on $(0, T)$ with initial data $(x, y)$. -/
def IsScalarHilferSolution (γ δ c T x y : ℝ) (η ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) ∧
  (∀ t ∈ Ioo 0 T, hilferDerivTwo γ δ ω t = c * ω t + η t) ∧
  Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 x) ∧
  Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 y)

/-- Carathéodory strong solution of the scalar linear Hilfer fractional Cauchy problem on $(0, T)$
for $L^1$-regular forcing terms. -/
def IsScalarHilferCaratheodorySolution (γ δ c T x y : ℝ) (η ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) ∧
  (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    DifferentiableAt ℝ (deriv (hilferCompanionIntegral γ δ ω)) t ∧
      hilferDerivTwo γ δ ω t = c * ω t + η t) ∧
  Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 x) ∧
  Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 y)

@[simp, grind =] theorem isScalarHilferSolution_iff {γ δ c T x y : ℝ} {η ω : ℝ → ℝ} :
    IsScalarHilferSolution γ δ c T x y η ω ↔
      ContDiffOn ℝ 2 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, hilferDerivTwo γ δ ω t = c * ω t + η t) ∧
      Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 x) ∧
      Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 y) := Iff.rfl
@[simp, grind =] theorem isScalarHilferCaratheodorySolution_iff {γ δ c T x y : ℝ} {η ω : ℝ → ℝ} :
    IsScalarHilferCaratheodorySolution γ δ c T x y η ω ↔
      ContDiffOn ℝ 1 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        DifferentiableAt ℝ (deriv (hilferCompanionIntegral γ δ ω)) t ∧
          hilferDerivTwo γ δ ω t = c * ω t + η t) ∧
      Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 x) ∧
      Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 y) := Iff.rfl

/-- Every classical scalar Hilfer solution is also a Carathéodory strong solution. -/
theorem IsScalarHilferSolution.isScalarHilferCaratheodorySolution
    {γ δ c T x y : ℝ} {η ω : ℝ → ℝ} (h : IsScalarHilferSolution γ δ c T x y η ω) :
    IsScalarHilferCaratheodorySolution γ δ c T x y η ω := by
  rcases h with ⟨hc2, heq, hx, hy⟩
  refine ⟨hc2.of_le (by norm_num), ?_, hx, hy⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ⟨differentiableAt_deriv_of_contDiffOn_two hc2 ht, heq t ht⟩

end ScalarCauchy

/-! ### Abstract Operator Families, Unbounded Generator, and Linear Solutions -/

section AbstractOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise left-sided Riemann–Liouville fractional integral $(J_t^\alpha F)(x) =
I_{0^+}^\alpha (s \mapsto F(s)x)(t)$ of an operator family $F : \mathbb{R} \to (X \to_L X)$. -/
noncomputable def opRLIntegralVal (α : ℝ) (F : ℝ → (X →L[ℝ] X)) (t : ℝ) (x : X) : X :=
  riemannLiouvilleIntegral α 0 (fun s ↦ F s x) t

lemma opRLIntegralVal_def (α : ℝ) (F : ℝ → (X →L[ℝ] X)) (t : ℝ) (x : X) :
    opRLIntegralVal α F t x = riemannLiouvilleIntegral α 0 (fun s ↦ F s x) t := rfl
@[simp, grind =] theorem opRLIntegralVal_map_zero (α : ℝ) (F : ℝ → (X →L[ℝ] X)) (t : ℝ) :
    opRLIntegralVal α F t 0 = 0 := by
  rw [opRLIntegralVal_def, show (fun s : ℝ ↦ F s 0) = (0 : ℝ → X) by ext s; simp,
    riemannLiouvilleIntegral_zero]
@[simp, grind =] theorem opRLIntegralVal_map_smul (α : ℝ) (F : ℝ → (X →L[ℝ] X)) (t c : ℝ) (x : X) :
    opRLIntegralVal α F t (c • x) = c • opRLIntegralVal α F t x := by
  rw [opRLIntegralVal_def, opRLIntegralVal_def,
    show (fun s ↦ F s (c • x)) = c • (fun s ↦ F s x) by ext s; simp,
    riemannLiouvilleIntegral_const_smul]

/-- Additivity of `opRLIntegralVal` in the vector argument under Riemann–Liouville
integrability. -/
theorem opRLIntegralVal_map_add {α t : ℝ} {F : ℝ → (X →L[ℝ] X)} {x y : X}
    (hx : RiemannLiouvilleIntegrable α 0 (fun s ↦ F s x) t)
    (hy : RiemannLiouvilleIntegrable α 0 (fun s ↦ F s y) t) :
    opRLIntegralVal α F t (x + y) = opRLIntegralVal α F t x + opRLIntegralVal α F t y := by
  rw [opRLIntegralVal_def,
    show (fun s ↦ F s (x + y)) = (fun s ↦ F s x) + (fun s ↦ F s y) by ext s; simp,
    riemannLiouvilleIntegral_add hx hy]; rfl

/-- General fractional cosine operator family $\{C(t)\}_{t > 0}$ of order $\gamma$ and type
$\delta$. -/
def IsFractionalCosineFamily (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) : Prop :=
  (∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0)) ∧
  (∀ x : X, Tendsto (fun t ↦ t ^ (2 - γ - δ * (2 - γ)) • C t x) (𝓝[>] 0)
    (𝓝 ((Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹ • x))) ∧
  (∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → (C t).comp (C s) = (C s).comp (C t)) ∧
  (∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → ∀ x : X,
    C s (opRLIntegralVal γ C t x) - opRLIntegralVal γ C s (C t x) =
      rlKernel (γ + δ * (2 - γ) - 1) s • opRLIntegralVal γ C t x -
        rlKernel (γ + δ * (2 - γ) - 1) t • opRLIntegralVal γ C s x)

@[simp, grind =] theorem isFractionalCosineFamily_iff {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} :
    IsFractionalCosineFamily γ δ C ↔
      (∀ x : X, ContinuousOn (fun t ↦ C t x) (Ioi 0)) ∧
      (∀ x : X, Tendsto (fun t ↦ t ^ (2 - γ - δ * (2 - γ)) • C t x) (𝓝[>] 0)
        (𝓝 ((Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹ • x))) ∧
      (∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → (C t).comp (C s) = (C s).comp (C t)) ∧
      (∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → ∀ x : X,
        C s (opRLIntegralVal γ C t x) - opRLIntegralVal γ C s (C t x) =
          rlKernel (γ + δ * (2 - γ) - 1) s • opRLIntegralVal γ C t x -
            rlKernel (γ + δ * (2 - γ) - 1) t • opRLIntegralVal γ C s x) := Iff.rfl

theorem IsFractionalCosineFamily.strongCont {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C) (x : X) : ContinuousOn (fun t ↦ C t x) (Ioi 0) := hC.1 x
theorem IsFractionalCosineFamily.initLimit {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C) (x : X) :
    Tendsto (fun t ↦ t ^ (2 - γ - δ * (2 - γ)) • C t x) (𝓝[>] 0)
      (𝓝 ((Real.Gamma (γ + δ * (2 - γ) - 1))⁻¹ • x)) := hC.2.1 x
theorem IsFractionalCosineFamily.comm {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (C t).comp (C s) = (C s).comp (C t) := hC.2.2.1 ht hs
theorem IsFractionalCosineFamily.funcEq {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hC : IsFractionalCosineFamily γ δ C) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : X) :
    C s (opRLIntegralVal γ C t x) - opRLIntegralVal γ C s (C t x) =
      rlKernel (γ + δ * (2 - γ) - 1) s • opRLIntegralVal γ C t x -
        rlKernel (γ + δ * (2 - γ) - 1) t • opRLIntegralVal γ C s x := hC.2.2.2 ht hs x

/-- Infinitesimal generator limit predicate for a fractional cosine family $C$. -/
def HasFractionalCosineGenLimit (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (x y : X) : Prop :=
  Tendsto (fun t ↦ Real.Gamma (2 * γ + δ * (2 - γ) - 1) •
    t ^ (2 - 2 * γ - δ * (2 - γ)) • (C t x - rlKernel (γ + δ * (2 - γ) - 1) t • x)) (𝓝[>] 0) (𝓝 y)

@[simp, grind =] theorem hasFractionalCosineGenLimit_iff {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {x y : X} :
    HasFractionalCosineGenLimit γ δ C x y ↔
      Tendsto (fun t ↦ Real.Gamma (2 * γ + δ * (2 - γ) - 1) •
        t ^ (2 - 2 * γ - δ * (2 - γ)) • (C t x - rlKernel (γ + δ * (2 - γ) - 1) t • x))
        (𝓝[>] 0) (𝓝 y) := Iff.rfl

theorem hasFractionalCosineGenLimit_zero (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) :
    HasFractionalCosineGenLimit γ δ C 0 0 := by simp [HasFractionalCosineGenLimit]
theorem HasFractionalCosineGenLimit.add {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {x₁ y₁ x₂ y₂ : X}
    (h₁ : HasFractionalCosineGenLimit γ δ C x₁ y₁)
    (h₂ : HasFractionalCosineGenLimit γ δ C x₂ y₂) :
    HasFractionalCosineGenLimit γ δ C (x₁ + x₂) (y₁ + y₂) :=
  (Tendsto.add h₁ h₂).congr fun _ ↦ by simp only [map_add, smul_add, add_sub_add_comm]
theorem HasFractionalCosineGenLimit.smul {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {x y : X} (c : ℝ)
    (h : HasFractionalCosineGenLimit γ δ C x y) :
    HasFractionalCosineGenLimit γ δ C (c • x) (c • y) :=
  (Tendsto.const_smul h c).congr fun t ↦ by
    rw [map_smul, smul_comm (rlKernel _ t) c x, ← smul_sub, smul_comm _ c, smul_comm _ c]
theorem HasFractionalCosineGenLimit.unique {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {x y₁ y₂ : X}
    (h₁ : HasFractionalCosineGenLimit γ δ C x y₁)
    (h₂ : HasFractionalCosineGenLimit γ δ C x y₂) : y₁ = y₂ :=
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  tendsto_nhds_unique h₁ h₂

/-- Infinitesimal generator $\mathcal{A} : D(\mathcal{A}) \subseteq X \to X$ of a general
fractional cosine family $C$, bundled as `X →ₗ.[ℝ] X`. -/
noncomputable def fractionalCosineGenerator (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) : X →ₗ.[ℝ] X where
  domain :=
    { carrier := {x : X | ∃ y : X, HasFractionalCosineGenLimit γ δ C x y}
      zero_mem' := ⟨0, hasFractionalCosineGenLimit_zero γ δ C⟩
      add_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, h₁.add h₂⟩
      smul_mem' := fun c _ ⟨y, h⟩ ↦ ⟨c • y, h.smul c⟩ }
  toFun :=
    { toFun := fun x ↦ x.2.choose
      map_add' := fun x₁ x₂ ↦
        ((x₁.2.choose_spec.add x₂.2.choose_spec).unique (x₁ + x₂).2.choose_spec).symm
      map_smul' := fun c x ↦ ((x.2.choose_spec.smul c).unique (c • x).2.choose_spec).symm }

@[simp, grind =] theorem mem_domain_fractionalCosineGenerator_iff {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {x : X} :
    x ∈ (fractionalCosineGenerator γ δ C).domain ↔
      ∃ y : X, HasFractionalCosineGenLimit γ δ C x y := Iff.rfl

/-- Every vector $x \in D(\mathcal{A})$ satisfies the defining generator limit toward
$\mathcal{A} x$. -/
theorem hasFractionalCosineGenLimit_fractionalCosineGenerator {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (x : (fractionalCosineGenerator γ δ C).domain) :
    HasFractionalCosineGenLimit γ δ C (x : X) (fractionalCosineGenerator γ δ C x) :=
  x.2.choose_spec

/-- Evaluation characterization $\mathcal{A} x = y \iff \mathrm{HasFractionalCosineGenLimit}\,
\gamma\,\delta\,C\,x\,y$ for $x \in D(\mathcal{A})$. -/
theorem fractionalCosineGenerator_apply_iff {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {x : (fractionalCosineGenerator γ δ C).domain} {y : X} :
    fractionalCosineGenerator γ δ C x = y ↔ HasFractionalCosineGenLimit γ δ C (x : X) y :=
  ⟨fun h ↦ h ▸ hasFractionalCosineGenLimit_fractionalCosineGenerator x,
    fun h ↦ (hasFractionalCosineGenLimit_fractionalCosineGenerator x).unique h⟩

/-- Witnessing `HasFractionalCosineGenLimit γ δ C x y` yields $x \in D(\mathcal{A})$ and
$\mathcal{A} x = y$. -/
theorem eq_fractionalCosineGenerator_of_hasFractionalCosineGenLimit {γ δ : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {x y : X} (h : HasFractionalCosineGenLimit γ δ C x y) :
    ∃ hx : x ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨x, hx⟩ = y :=
  ⟨⟨y, h⟩, fractionalCosineGenerator_apply_iff.mpr h⟩

/-- Solution operator family $\{\mathfrak{T}(t)\}_{t > 0}$ for the homogeneous linear Hilfer Cauchy
problem $D_0^{\gamma, \delta} \omega(t) = \mathcal{A} \omega(t)$ with initial data $(x, 0)$. -/
def IsHilferSolutionOperator (γ δ : ℝ) (A : X →ₗ.[ℝ] X) (T : ℝ → (X →L[ℝ] X)) : Prop :=
  (∀ x : X, ContinuousOn (fun t ↦ T t x) (Ioi 0)) ∧
  (∀ x : X, Tendsto (fun t ↦ (Real.Gamma (γ + δ * (2 - γ) - 1) * t ^ (2 - γ - δ * (2 - γ))) • T t x)
    (𝓝[>] 0) (𝓝 x)) ∧
  (∀ ⦃t : ℝ⦄, 0 < t → ∀ x : A.domain,
    ∃ hTx : T t (x : X) ∈ A.domain, A ⟨T t (x : X), hTx⟩ = T t (A x)) ∧
  (∀ ⦃t : ℝ⦄, 0 < t → ∀ x : A.domain,
    T t (x : X) = rlKernel (γ + δ * (2 - γ) - 1) t • (x : X) + opRLIntegralVal γ T t (A x))

@[simp, grind =] theorem isHilferSolutionOperator_iff {γ δ : ℝ} {A : X →ₗ.[ℝ] X}
    {T : ℝ → (X →L[ℝ] X)} :
    IsHilferSolutionOperator γ δ A T ↔
      (∀ x : X, ContinuousOn (fun t ↦ T t x) (Ioi 0)) ∧
      (∀ x : X, Tendsto
        (fun t ↦ (Real.Gamma (γ + δ * (2 - γ) - 1) * t ^ (2 - γ - δ * (2 - γ))) • T t x)
        (𝓝[>] 0) (𝓝 x)) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → ∀ x : A.domain,
        ∃ hTx : T t (x : X) ∈ A.domain, A ⟨T t (x : X), hTx⟩ = T t (A x)) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → ∀ x : A.domain,
        T t (x : X) =
          rlKernel (γ + δ * (2 - γ) - 1) t • (x : X) + opRLIntegralVal γ T t (A x)) := Iff.rfl

/-- Mild solution on $(0, \infty)$ of the homogeneous single-datum Hilfer Cauchy problem
$D_0^{\gamma, \delta} \omega(t) = \mathcal{A} \omega(t)$ with initial values $(x, 0)$. -/
def IsHomogeneousMildSolution (γ δ : ℝ) (A : X →ₗ.[ℝ] X) (x : X) (ω : ℝ → X) : Prop :=
  ContinuousOn ω (Ioi 0) ∧
    ∀ t > 0, ∃ hmem : riemannLiouvilleIntegral γ 0 ω t ∈ A.domain,
      ω t = rlKernel (γ + δ * (2 - γ) - 1) t • x + A ⟨riemannLiouvilleIntegral γ 0 ω t, hmem⟩
@[simp, grind =] theorem isHomogeneousMildSolution_iff {γ δ : ℝ} {A : X →ₗ.[ℝ] X} {x : X}
    {ω : ℝ → X} :
    IsHomogeneousMildSolution γ δ A x ω ↔
      ContinuousOn ω (Ioi 0) ∧
      ∀ t > 0, ∃ hmem : riemannLiouvilleIntegral γ 0 ω t ∈ A.domain,
        ω t = rlKernel (γ + δ * (2 - γ) - 1) t • x + A ⟨riemannLiouvilleIntegral γ 0 ω t, hmem⟩ :=
  Iff.rfl

/-- Strong solution on $(0, \infty)$ of the homogeneous Hilfer Cauchy problem
$D_0^{\gamma, \delta} \omega(t) = \mathcal{A} \omega(t)$ with initial limits $(x, 0)$. -/
def IsHomogeneousStrongSolution (γ δ : ℝ) (A : X →ₗ.[ℝ] X) (x : X) (ω : ℝ → X) : Prop :=
  ContinuousOn ω (Ioi 0) ∧ ContDiffOn ℝ 2 (hilferCompanionIntegral γ δ ω) (Ioi 0) ∧
  ContinuousOn (hilferDerivTwo γ δ ω) (Ioi 0) ∧
  (∀ t > 0, ∃ hmem : ω t ∈ A.domain, hilferDerivTwo γ δ ω t = A ⟨ω t, hmem⟩) ∧
  Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 x) ∧
  Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 0)
@[simp, grind =] theorem isHomogeneousStrongSolution_iff {γ δ : ℝ} {A : X →ₗ.[ℝ] X} {x : X}
    {ω : ℝ → X} :
    IsHomogeneousStrongSolution γ δ A x ω ↔
      ContinuousOn ω (Ioi 0) ∧ ContDiffOn ℝ 2 (hilferCompanionIntegral γ δ ω) (Ioi 0) ∧
      ContinuousOn (hilferDerivTwo γ δ ω) (Ioi 0) ∧
      (∀ t > 0, ∃ hmem : ω t ∈ A.domain, hilferDerivTwo γ δ ω t = A ⟨ω t, hmem⟩) ∧
      Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 x) ∧
      Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Pointwise integrated sine operator trajectory $S_{\gamma, \delta}(t)x = \int_{(0, t]} C(s)x\,
\mathrm{d}s$. -/
noncomputable def associatedSineFamilyVal (C : ℝ → (X →L[ℝ] X)) (t : ℝ) (x : X) : X :=
  ∫ s in Ioc 0 t, C s x

lemma associatedSineFamilyVal_def (C : ℝ → (X →L[ℝ] X)) (t : ℝ) (x : X) :
    associatedSineFamilyVal C t x = ∫ s in Ioc 0 t, C s x := rfl
@[simp, grind =] theorem associatedSineFamilyVal_zero (C : ℝ → (X →L[ℝ] X)) (x : X) :
    associatedSineFamilyVal C 0 x = 0 := by simp [associatedSineFamilyVal_def]
theorem associatedSineFamilyVal_eq_intervalIntegral {t : ℝ} (ht : 0 ≤ t)
    (C : ℝ → (X →L[ℝ] X)) (x : X) :
    associatedSineFamilyVal C t x = ∫ s in (0 : ℝ)..t, C s x := by
  rw [associatedSineFamilyVal_def, intervalIntegral.integral_of_le ht]

/-- General fractional sine operator family $\{S(t)\}_{t \ge 0}$ of order $\gamma$ and type
$\delta$ (Mei–Peng–Gao). -/
def IsFractionalSineFamily (γ δ : ℝ) (S : ℝ → (X →L[ℝ] X)) : Prop :=
  (∀ x : X, ContinuousOn (fun t ↦ S t x) (Ici 0)) ∧ S 0 = 0 ∧
  (∀ y : X, Tendsto (fun t ↦ (Real.Gamma (γ + δ * (2 - γ)) * t ^ (1 - γ - δ * (2 - γ))) • S t y)
    (𝓝[>] 0) (𝓝 y)) ∧
  (∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → (S t).comp (S s) = (S s).comp (S t)) ∧
  (∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → ∀ x : X,
    S s (opRLIntegralVal γ S t x) - opRLIntegralVal γ S s (S t x) =
      rlKernel (γ + δ * (2 - γ)) s • opRLIntegralVal γ S t x -
        rlKernel (γ + δ * (2 - γ)) t • opRLIntegralVal γ S s x)
@[simp, grind =] theorem isFractionalSineFamily_iff {γ δ : ℝ} {S : ℝ → (X →L[ℝ] X)} :
    IsFractionalSineFamily γ δ S ↔
      (∀ x : X, ContinuousOn (fun t ↦ S t x) (Ici 0)) ∧ S 0 = 0 ∧
      (∀ y : X, Tendsto
        (fun t ↦ (Real.Gamma (γ + δ * (2 - γ)) * t ^ (1 - γ - δ * (2 - γ))) • S t y)
        (𝓝[>] 0) (𝓝 y)) ∧
      (∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → (S t).comp (S s) = (S s).comp (S t)) ∧
      (∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → ∀ x : X,
        S s (opRLIntegralVal γ S t x) - opRLIntegralVal γ S s (S t x) =
          rlKernel (γ + δ * (2 - γ)) s • opRLIntegralVal γ S t x -
            rlKernel (γ + δ * (2 - γ)) t • opRLIntegralVal γ S s x) := Iff.rfl

/-- Mild solution on $(0, \infty)$ of the homogeneous two-datum Hilfer Cauchy problem
$D_0^{\gamma, \delta} \omega(t) = \mathcal{A} \omega(t)$ with initial data $(x, y)$. -/
def IsTwoTermMildSolution (γ δ : ℝ) (A : X →ₗ.[ℝ] X) (x y : X) (ω : ℝ → X) : Prop :=
  ContinuousOn ω (Ioi 0) ∧
    ∀ t > 0, ∃ hmem : riemannLiouvilleIntegral γ 0 ω t ∈ A.domain,
      ω t = rlKernel (γ + δ * (2 - γ) - 1) t • x + rlKernel (γ + δ * (2 - γ)) t • y +
        A ⟨riemannLiouvilleIntegral γ 0 ω t, hmem⟩
@[simp, grind =] theorem isTwoTermMildSolution_iff {γ δ : ℝ} {A : X →ₗ.[ℝ] X} {x y : X}
    {ω : ℝ → X} :
    IsTwoTermMildSolution γ δ A x y ω ↔
      ContinuousOn ω (Ioi 0) ∧
      ∀ t > 0, ∃ hmem : riemannLiouvilleIntegral γ 0 ω t ∈ A.domain,
        ω t = rlKernel (γ + δ * (2 - γ) - 1) t • x + rlKernel (γ + δ * (2 - γ)) t • y +
          A ⟨riemannLiouvilleIntegral γ 0 ω t, hmem⟩ := Iff.rfl

end AbstractOperators

/-! ### Semilinear Propagator, Mild/Strong Solutions, and Weighted Space $Y$ -/

section SemilinearAndWeightedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise propagator operator value $P_{\gamma, \delta}(t)x =
(J_t^{1 - \delta(2 - \gamma)} C)(x)$ associated with a fractional cosine family $C$. -/
noncomputable def propagatorPVal (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (t : ℝ) (x : X) : X :=
  opRLIntegralVal (1 - δ * (2 - γ)) C t x
lemma propagatorPVal_def (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (t : ℝ) (x : X) :
    propagatorPVal γ δ C t x = opRLIntegralVal (1 - δ * (2 - γ)) C t x := rfl

/-- Mild solution $\omega \in C((0, T], X)$ of the semilinear Hilfer Cauchy problem satisfying
$\omega(t) = C(t)\omega_1 + S(t)\omega_2 + \int_0^t P(t - s)\eta(s, \omega(s))\,\mathrm{d}s$ on
$(0, T]$. -/
def IsSemilinearMildSolution (T : ℝ) (C S P : ℝ → (X →L[ℝ] X))
    (ω₁ ω₂ : X) (η : ℝ → X → X) (ω : ℝ → X) : Prop :=
  ContinuousOn ω (Ioc 0 T) ∧
  (∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s ↦ P (t - s) (η s (ω s))) volume 0 t) ∧
  ∀ t ∈ Ioc 0 T, ω t = C t ω₁ + S t ω₂ + ∫ s in (0 : ℝ)..t, P (t - s) (η s (ω s))
@[simp, grind =] theorem isSemilinearMildSolution_iff {T : ℝ} {C S P : ℝ → (X →L[ℝ] X)}
    {ω₁ ω₂ : X} {η : ℝ → X → X} {ω : ℝ → X} :
    IsSemilinearMildSolution T C S P ω₁ ω₂ η ω ↔
      ContinuousOn ω (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s ↦ P (t - s) (η s (ω s))) volume 0 t) ∧
      ∀ t ∈ Ioc 0 T, ω t = C t ω₁ + S t ω₂ + ∫ s in (0 : ℝ)..t, P (t - s) (η s (ω s)) := Iff.rfl

/-- Classical strong solution of the inhomogeneous Hilfer Cauchy problem
$D_0^{\gamma, \delta} \omega(t) = \mathcal{A} \omega(t) + \eta(t)$ on $(0, T]$ with initial limits
$(\omega_1, \omega_2)$. -/
def IsInhomogeneousStrongSolution (γ δ T : ℝ) (A : X →ₗ.[ℝ] X)
    (ω₁ ω₂ : X) (η ω : ℝ → X) : Prop :=
  ContinuousOn ω (Ioc 0 T) ∧ ContDiffOn ℝ 2 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) ∧
  (∀ t ∈ Ioo 0 T, ∃ hmem : ω t ∈ A.domain, hilferDerivTwo γ δ ω t = A ⟨ω t, hmem⟩ + η t) ∧
  Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 ω₁) ∧
  Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 ω₂)

/-- Carathéodory strong solution of the inhomogeneous Hilfer Cauchy problem on $(0, T]$ for
$L^1$-regular forcing terms. -/
def IsInhomogeneousCaratheodorySolution (γ δ T : ℝ) (A : X →ₗ.[ℝ] X)
    (ω₁ ω₂ : X) (η ω : ℝ → X) : Prop :=
  ContinuousOn ω (Ioc 0 T) ∧ ContDiffOn ℝ 1 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) ∧
  (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    DifferentiableAt ℝ (deriv (hilferCompanionIntegral γ δ ω)) t ∧
      ∃ hmem : ω t ∈ A.domain, hilferDerivTwo γ δ ω t = A ⟨ω t, hmem⟩ + η t) ∧
  Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 ω₁) ∧
  Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 ω₂)

@[simp, grind =] theorem isInhomogeneousStrongSolution_iff {γ δ T : ℝ} {A : X →ₗ.[ℝ] X}
    {ω₁ ω₂ : X} {η ω : ℝ → X} :
    IsInhomogeneousStrongSolution γ δ T A ω₁ ω₂ η ω ↔
      ContinuousOn ω (Ioc 0 T) ∧ ContDiffOn ℝ 2 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, ∃ hmem : ω t ∈ A.domain, hilferDerivTwo γ δ ω t = A ⟨ω t, hmem⟩ + η t) ∧
      Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 ω₁) ∧
      Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 ω₂) := Iff.rfl
@[simp, grind =] theorem isInhomogeneousCaratheodorySolution_iff {γ δ T : ℝ} {A : X →ₗ.[ℝ] X}
    {ω₁ ω₂ : X} {η ω : ℝ → X} :
    IsInhomogeneousCaratheodorySolution γ δ T A ω₁ ω₂ η ω ↔
      ContinuousOn ω (Ioc 0 T) ∧ ContDiffOn ℝ 1 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        DifferentiableAt ℝ (deriv (hilferCompanionIntegral γ δ ω)) t ∧
          ∃ hmem : ω t ∈ A.domain, hilferDerivTwo γ δ ω t = A ⟨ω t, hmem⟩ + η t) ∧
      Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 ω₁) ∧
      Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 ω₂) := Iff.rfl

/-- Every classical inhomogeneous strong solution is also a Carathéodory strong solution. -/
theorem IsInhomogeneousStrongSolution.isInhomogeneousCaratheodorySolution
    {γ δ T : ℝ} {A : X →ₗ.[ℝ] X} {ω₁ ω₂ : X} {η ω : ℝ → X}
    (h : IsInhomogeneousStrongSolution γ δ T A ω₁ ω₂ η ω) :
    IsInhomogeneousCaratheodorySolution γ δ T A ω₁ ω₂ η ω := by
  rcases h with ⟨hc, hc2, heq, h₁, h₂⟩
  refine ⟨hc, hc2.of_le (by norm_num), ?_, h₁, h₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ⟨differentiableAt_deriv_of_contDiffOn_two hc2 ht, heq t ht⟩

/-- Membership in the power-weighted space $Y = C_{(1 - \delta)(2 - \gamma)}([0, T]; X)$. -/
def MemHilferWeightedSpace (γ δ T : ℝ) (ω : ℝ → X) : Prop :=
  MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 T ω
/-- Weighted supremum norm $\|\omega\|_Y = \sup_{t \in (0, T]} \|t^{(1 - \delta)(2 - \gamma)}
\omega(t)\|$ on $Y$. -/
noncomputable def hilferWeightedNorm (γ δ T : ℝ) (ω : ℝ → X) : ℝ :=
  weightedContinuousNorm ((1 - δ) * (2 - γ)) 0 T ω
/-- Closed ball $B_r^Y((0, T]) = \{\omega \in Y : \|\omega\|_Y \le r\}$ in $Y$. -/
def hilferWeightedBall (γ δ T r : ℝ) : Set (ℝ → X) :=
  {ω : ℝ → X | MemHilferWeightedSpace γ δ T ω ∧ hilferWeightedNorm γ δ T ω ≤ r}
/-- Isometric rescaling map sending $y \in C([0, T], X)$ to $\omega(t) =
t^{\gamma + \delta(2 - \gamma) - 2} y(t)$ on $(0, T]$ (and $0$ outside $(0, T]$). -/
noncomputable def fromContinuousIcc (γ δ T : ℝ) (y : C(Icc 0 T, X)) (t : ℝ) : X :=
  if ht : t ∈ Ioc 0 T then t ^ (γ + δ * (2 - γ) - 2) • y ⟨t, Ioc_subset_Icc_self ht⟩ else 0

lemma memHilferWeightedSpace_def (γ δ T : ℝ) (ω : ℝ → X) :
    MemHilferWeightedSpace γ δ T ω = MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 T ω := rfl
lemma hilferWeightedNorm_def (γ δ T : ℝ) (ω : ℝ → X) :
    hilferWeightedNorm γ δ T ω = weightedContinuousNorm ((1 - δ) * (2 - γ)) 0 T ω := rfl
@[simp, grind =] theorem mem_hilferWeightedBall_iff {γ δ T r : ℝ} {ω : ℝ → X} :
    ω ∈ hilferWeightedBall γ δ T r ↔
      MemHilferWeightedSpace γ δ T ω ∧ hilferWeightedNorm γ δ T ω ≤ r := Iff.rfl
theorem fromContinuousIcc_of_mem {γ δ T : ℝ} (y : C(Icc 0 T, X)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    fromContinuousIcc γ δ T y t = t ^ (γ + δ * (2 - γ) - 2) • y ⟨t, Ioc_subset_Icc_self ht⟩ := by
  simp [fromContinuousIcc, ht]

/-- Rescaling any $y \in C([0, T], X)$ by $t^{\gamma + \delta(2 - \gamma) - 2}$ yields an element of
`MemHilferWeightedSpace γ δ T`. -/
theorem memHilferWeightedSpace_fromContinuousIcc (γ δ T : ℝ) (y : C(Icc 0 T, X)) :
    MemHilferWeightedSpace γ δ T (fromContinuousIcc γ δ T y) := by
  by_cases h0T : 0 ≤ T
  · refine ⟨IccExtend h0T y, y.continuous.Icc_extend'.continuousOn, fun t ht ↦ ?_⟩
    rw [IccExtend_of_mem h0T y (Ioc_subset_Icc_self ht), fromContinuousIcc_of_mem y ht, sub_zero,
      smul_smul, ← Real.rpow_add ht.1,
      show (1 - δ) * (2 - γ) + (γ + δ * (2 - γ) - 2) = 0 by ring, Real.rpow_zero, one_smul]
  · exact ⟨fun _ ↦ 0, continuousOn_const, fun t ht ↦ False.elim (h0T (ht.1.le.trans ht.2))⟩

/-- For $0 < T$, `fromContinuousIcc` is norm-preserving:
$\|\mathrm{fromContinuousIcc}\,\gamma\,\delta\,T\,y\|_Y = \|y\|_{C([0, T], X)}$. -/
theorem hilferWeightedNorm_fromContinuousIcc {γ δ T : ℝ} (hT : 0 < T) (y : C(Icc 0 T, X)) :
    hilferWeightedNorm γ δ T (fromContinuousIcc γ δ T y) = ‖y‖ := by
  have hmem := memHilferWeightedSpace_fromContinuousIcc γ δ T y
  have hident : ∀ t : ℝ, (ht : t ∈ Ioc 0 T) →
      (t - 0) ^ ((1 - δ) * (2 - γ)) • fromContinuousIcc γ δ T y t = y ⟨t, Ioc_subset_Icc_self ht⟩ :=
    fun t ht ↦ by
      rw [fromContinuousIcc_of_mem y ht, sub_zero, smul_smul, ← Real.rpow_add ht.1,
        show (1 - δ) * (2 - γ) + (γ + δ * (2 - γ) - 2) = 0 by ring, Real.rpow_zero, one_smul]
  apply le_antisymm
  · rw [hilferWeightedNorm_def, weightedContinuousNorm_le_iff hmem (norm_nonneg y)]
    intro t ht; rw [hident t ht]; exact ContinuousMap.norm_coe_le_norm y _
  · rw [hilferWeightedNorm_def, ContinuousMap.norm_le y (weightedContinuousNorm_nonneg _ _ _ _)]
    rintro ⟨t, ht⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · have hcont : Continuous (IccExtend hT.le y) := y.continuous.Icc_extend'
      have hlim : Tendsto (fun s ↦ ‖IccExtend hT.le y s‖) (𝓝[>] 0) (𝓝 ‖y ⟨0, ht⟩‖) := by
        simpa [IccExtend_left hT.le y] using
          (hcont.norm.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT hT] with s hs
      rw [IccExtend_of_mem hT.le y (Ioc_subset_Icc_self hs), ← hident s hs]
      exact norm_rpow_smul_le_weightedContinuousNorm hmem hs
    · rw [← hident t ⟨ht_pos, ht.2⟩]
      exact norm_rpow_smul_le_weightedContinuousNorm hmem ⟨ht_pos, ht.2⟩

end SemilinearAndWeightedSpace

end Papers.arxiv_1907_11470
