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

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_1901_00833.BenchmarkModels
public import Papers.arxiv_1901_00833.EnergyAndKernels

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Subdomain Generalized Energy Distance, Negative-Definite Characterization, and Counterexamples

Formalization of Section 5.3.2 Theorem 1 of Marcos Matabuena, *"Energy distance and kernel mean
embedding for two sample survival test"*, `arXiv:1901.00833v1`, together with standing-assumption
counterexamples clarifying subdomain negative definiteness and conditional-law equality, proved in
Lean under standard Lean axioms.

## Main declarations

- `subdomainGenEnergy`, `subdomainGenEnergy_self`, `subdomainGenEnergy_univ`,
  `subdomainGenEnergy_symm`, `subdomainGenEnergy_eq_genEnergyDist_cond`,
  `integrable_uncurry_cond_prod`: subdomain generalized energy functional on `S ⊆ A`, exact
  reduction to `genEnergyDist` on the conditional distributions `ProbabilityTheory.cond P S` and
  `ProbabilityTheory.cond Q S`, and preservation of product integrability under conditioning.
- `IsCondNegDefOn`, `IsStrictlyCondNegDefOn`, `genDistKernel`,
  `subdomainGenEnergy_nonneg_of_isCondNegDefOn`,
  `subdomainGenEnergy_nonneg_of_isConditionallyNegDef`,
  `genEnergyDist_nonneg_of_isConditionallyNegDef`, `isCondNegDefOn_of_subdomainGenEnergy_nonneg`,
  `isCondNegDefOn_iff_subdomainGenEnergy_nonneg`, `isConditionallyNegDef_iff_genEnergyDist_nonneg`:
  subdomain conditional negative definiteness on `S`, generalized Berg–Christensen–Ressel kernel
  without diagonal-vanishing assumptions, sublevel-set RKHS nonnegativity on general
  second-countable Borel spaces, finite-Dirac converse, and the exact Theorem 1 equivalence.
- `subdomainGenEnergy_alpha_nonneg`, `subdomainGenEnergy_alpha_eq_zero_iff`,
  `subdomainGenEnergy_two_eq`, `subdomainGenEnergy_two_eq_zero_iff`,
  `realSubdomainAlphaEnergy_nonneg`, `realSubdomainAlphaEnergy_eq_zero_iff`,
  `subdomainGenEnergy_neg_kernel_eq_mmdSq_cond`, `subdomainMmd_nonneg`,
  `subdomainMmd_eq_zero_iff`: equality characterizations
  `ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S` for Euclidean and 1D `α`-energy
  distances (`0 < α < 2`) and characteristic kernels.
- `subdomainCounterexampleGamma`,
  `exists_not_isCondNegDefOn_Ioi_of_subdomainGenEnergy_nonneg_Ioc`,
  `exists_fixedPair_posSupport_subdomainGenEnergy_nonneg_not_isCondNegDefOn`,
  `exists_posSupport_cond_eq_restrict_ne`: standing-assumption-compliant counterexamples showing
  that nonnegativity on a proper subdomain `S ⊂ A` characterizes `IsCondNegDefOn S γ` rather than
  global `TauCeti.IsConditionallyNegDef` on `A`, that nonnegativity (or even strict positivity) for
  a fixed pair `(P, Q)` does not imply `IsCondNegDefOn`, and that zero subdomain energy
  characterizes `cond P S = cond Q S` rather than `P.restrict S = Q.restrict S`.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 5.3.2,
lines 1154–1208):

- Subdomain energy functional and conditional-distribution reduction (lines 1158–1160, 1183–1194):
  `subdomainGenEnergy`, `subdomainGenEnergy_eq_genEnergyDist_cond`,
  `integrable_uncurry_cond_prod`.
- Theorem 1 forward and converse negative-definiteness characterization (lines 1154–1161,
  1173–1196): `IsCondNegDefOn`, `subdomainGenEnergy_nonneg_of_isCondNegDefOn`,
  `subdomainGenEnergy_nonneg_of_isConditionallyNegDef`,
  `isCondNegDefOn_iff_subdomainGenEnergy_nonneg`, `isConditionallyNegDef_iff_genEnergyDist_nonneg`.
- Theorem 1 strict equality characterization on `S` (lines 1161–1162, 1198–1204):
  `IsStrictlyCondNegDefOn`, `subdomainGenEnergy_alpha_eq_zero_iff`,
  `realSubdomainAlphaEnergy_eq_zero_iff`, `subdomainMmd_eq_zero_iff`.

## Formalization notes

In `document.tex` (`arXiv:1901.00833v1`, Section 5.3.2, lines 1154–1208):
1. Line 1161 writes $\phi$ instead of $\gamma$, line 1185 writes $dQ'(x) = c_2\,dP(x)$ instead of
   $c_2\,dQ(x)$ (and omits $\mathbf{1}_S(x)$), and the Theorem 1 equivalence on a proper subdomain
   $S \subsetneq A$ characterizes conditional negative definiteness of $\gamma$ **on $S$**
   (`IsCondNegDefOn S γ`) when quantified over all admissible laws $P, Q$ with $P(S), Q(S) > 0$:
   - For a fixed pair $(P, Q)$, nonnegativity (or even strict positivity for $P \neq Q$) of the
     subdomain functional does not imply `IsCondNegDefOn S γ`
     (`exists_fixedPair_posSupport_subdomainGenEnergy_nonneg_not_isCondNegDefOn`).
   - Even universally across all probability laws $P, Q$ with $P(S), Q(S) > 0$, nonnegativity on
     $S = (0, 1] \subsetneq (0, \infty)$ does not imply `IsCondNegDefOn (Set.Ioi 0) γ` or
     `TauCeti.IsConditionallyNegDef γ`
     (`exists_not_isCondNegDefOn_Ioi_of_subdomainGenEnergy_nonneg_Ioc`).
2. Line 1161's phrase *"identically distributed on $S$"* means equality of the normalized
   conditional distributions `ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S` (as written
   via $X^*, Y^*$ on line 1203), rather than equality of unnormalized restrictions
   `P.restrict S = Q.restrict S` (`exists_posSupport_cond_eq_restrict_ne`).
3. For general Borel probability measures, finite-point strict conditional negative definiteness
   (`IsStrictlyCondNegDefOn`) is strictly weaker than strong negative type; the strict-equality
   characterization `subdomainGenEnergy γ S P Q = 0 ↔ ProbabilityTheory.cond P S =
   ProbabilityTheory.cond Q S` is proved here for Euclidean and 1D $\alpha$-energy ($0 < \alpha <
   2$) and characteristic kernels $-K$ (`subdomainGenEnergy_alpha_eq_zero_iff`,
   `realSubdomainAlphaEnergy_eq_zero_iff`, `subdomainMmd_eq_zero_iff`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_1901_00833

/-! ### 1. Subdomain Generalized Energy Functional and Conditional-Measure Reduction -/

section SubdomainFunctional

/-- Subdomain generalized energy functional on `S : Set A` for measures `P, Q : Measure A`:
$$2 \frac{\int_S \int_S \gamma(x, y)\,\mathrm{d}Q(y)\,\mathrm{d}P(x)}{P(S)\,Q(S)}
  - \frac{\int_S \int_S \gamma(x, x')\,\mathrm{d}P(x')\,\mathrm{d}P(x)}{P(S)^2}
  - \frac{\int_S \int_S \gamma(y, y')\,\mathrm{d}Q(y')\,\mathrm{d}Q(y)}{Q(S)^2}.$$ -/
noncomputable def subdomainGenEnergy {A : Type*} [MeasurableSpace A] (γ : A → A → ℝ) (S : Set A)
    (P Q : Measure A) : ℝ :=
  2 * (∫ x in S, ∫ y in S, γ x y ∂Q ∂P) / (P.real S * Q.real S) -
    (∫ x in S, ∫ x' in S, γ x x' ∂P ∂P) / (P.real S ^ 2) -
    (∫ y in S, ∫ y' in S, γ y y' ∂Q ∂Q) / (Q.real S ^ 2)

theorem subdomainGenEnergy_def {A : Type*} [MeasurableSpace A] (γ : A → A → ℝ) (S : Set A)
    (P Q : Measure A) :
    subdomainGenEnergy γ S P Q =
      2 * (∫ x in S, ∫ y in S, γ x y ∂Q ∂P) / (P.real S * Q.real S) -
        (∫ x in S, ∫ x' in S, γ x x' ∂P ∂P) / (P.real S ^ 2) -
        (∫ y in S, ∫ y' in S, γ y y' ∂Q ∂Q) / (Q.real S ^ 2) := by rfl

/-- Self-vanishing of `subdomainGenEnergy` on identical measures. -/
@[simp, grind =]
theorem subdomainGenEnergy_self {A : Type*} [MeasurableSpace A] (γ : A → A → ℝ) (S : Set A)
    (P : Measure A) :
    subdomainGenEnergy γ S P P = 0 := by
  rw [subdomainGenEnergy_def, ← sq]
  ring

private lemma integral_cond_eq_div {A : Type*} [MeasurableSpace A] (P : Measure A) (S : Set A)
    (f : A → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.cond P S) = (∫ x in S, f x ∂P) / P.real S := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    inv_mul_eq_div, measureReal_def]

private lemma double_integral_cond_eq_div {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) (S : Set A) (T : Set B) (h : A → B → ℝ) :
    (∫ x, ∫ y, h x y ∂(ProbabilityTheory.cond Q T) ∂(ProbabilityTheory.cond P S)) =
      (∫ x in S, ∫ y in T, h x y ∂Q ∂P) / (P.real S * Q.real T) := by
  simp_rw [integral_cond_eq_div]
  rw [integral_div, div_div, mul_comm (Q.real T) (P.real S)]

/-- **Exact conditional-distribution reduction**: `subdomainGenEnergy γ S P Q` coincides with the
population generalized energy distance `genEnergyDist γ` evaluated on the conditional laws
`ProbabilityTheory.cond P S` and `ProbabilityTheory.cond Q S`. -/
theorem subdomainGenEnergy_eq_genEnergyDist_cond {A : Type*} [MeasurableSpace A] (γ : A → A → ℝ)
    (S : Set A) (P Q : Measure A) :
    subdomainGenEnergy γ S P Q =
      genEnergyDist γ (ProbabilityTheory.cond P S) (ProbabilityTheory.cond Q S) := by
  rw [subdomainGenEnergy_def, genEnergyDist_def,
    double_integral_cond_eq_div P Q S S γ, double_integral_cond_eq_div P P S S γ,
    double_integral_cond_eq_div Q Q S S γ, ← sq, ← sq, mul_div_assoc']

/-- On `S = Set.univ`, `subdomainGenEnergy` for probability measures reduces to `genEnergyDist`. -/
theorem subdomainGenEnergy_univ {A : Type*} [MeasurableSpace A] (γ : A → A → ℝ) (P Q : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    subdomainGenEnergy γ Set.univ P Q = genEnergyDist γ P Q := by
  rw [subdomainGenEnergy_eq_genEnergyDist_cond, ProbabilityTheory.cond_univ,
    ProbabilityTheory.cond_univ]

/-- Product-measure formula for conditional distributions of finite measures. -/
theorem cond_prod_cond_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (S : Set A) (T : Set B) (hQT : Q T ≠ 0) :
    (ProbabilityTheory.cond P S).prod (ProbabilityTheory.cond Q T) =
      ((P S)⁻¹ * (Q T)⁻¹) • ((P.prod Q).restrict (S ×ˢ T)) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q T) := cond_isProbabilityMeasure hQT
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.prod_restrict, smul_smul]

/-- **Preservation of product integrability under conditioning**: if `Function.uncurry γ` is
integrable under `P.prod Q` and `P S ≠ 0`, `Q T ≠ 0`, then `Function.uncurry γ` is integrable under
`(ProbabilityTheory.cond P S).prod (ProbabilityTheory.cond Q T)`. -/
theorem integrable_uncurry_cond_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {γ : A → B → ℝ} {P : Measure A} {Q : Measure B} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {S : Set A} {T : Set B} (hPS : P S ≠ 0) (hQT : Q T ≠ 0)
    (hγ : Integrable (Function.uncurry γ) (P.prod Q)) :
    Integrable (Function.uncurry γ)
      ((ProbabilityTheory.cond P S).prod (ProbabilityTheory.cond Q T)) := by
  rw [cond_prod_cond_eq P Q S T hQT]
  exact hγ.restrict.smul_measure
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hPS) (ENNReal.inv_ne_top.mpr hQT))

/-- Symmetry of `subdomainGenEnergy` for symmetric integrable kernels on finite measures. -/
theorem subdomainGenEnergy_symm {A : Type*} [MeasurableSpace A] {γ : A → A → ℝ}
    (hγ : ∀ x y, γ x y = γ y x) (S : Set A) {P Q : Measure A}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : Integrable (Function.uncurry γ) (P.prod Q)) :
    subdomainGenEnergy γ S P Q = subdomainGenEnergy γ S Q P := by
  have hrest : Integrable (fun p : A × A ↦ γ p.1 p.2) ((P.restrict S).prod (Q.restrict S)) := by
    rw [Measure.prod_restrict]
    exact hPQ.restrict
  have hswap : (∫ x in S, ∫ y in S, γ x y ∂Q ∂P) = ∫ y in S, ∫ x in S, γ y x ∂P ∂Q := by
    rw [← integral_prod (fun p : A × A ↦ γ p.1 p.2) hrest,
      integral_prod_symm (fun p : A × A ↦ γ p.1 p.2) hrest]
    exact integral_congr_ae (ae_of_all _ fun y ↦
      integral_congr_ae (ae_of_all _ fun x ↦ hγ x y))
  rw [subdomainGenEnergy_def, subdomainGenEnergy_def, hswap, mul_comm (P.real S) (Q.real S)]
  ring

end SubdomainFunctional

/-! ### 2. Subdomain Conditional Negative Definiteness & Theorem 1 Characterization -/

section SubdomainCondNegDef

/-- Subdomain conditional negative definiteness of `γ : A → A → ℝ` on `S : Set A`: `γ` is symmetric
on `S × S` and satisfies $\sum_{i, j} c_i c_j \gamma(x_i, x_j) \le 0$ for every finite configuration
`x : Fin n → A` in `S` and zero-sum real weights `c : Fin n → ℝ`. -/
def IsCondNegDefOn {A : Type*} (S : Set A) (γ : A → A → ℝ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, γ x y = γ y x) ∧
    ∀ (n : ℕ) (x : Fin n → A) (c : Fin n → ℝ),
      (∀ i, x i ∈ S) → ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0

@[simp, grind =]
theorem isCondNegDefOn_iff {A : Type*} {S : Set A} {γ : A → A → ℝ} :
    IsCondNegDefOn S γ ↔
      (∀ x ∈ S, ∀ y ∈ S, γ x y = γ y x) ∧
        ∀ (n : ℕ) (x : Fin n → A) (c : Fin n → ℝ),
          (∀ i, x i ∈ S) → ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0 := by rfl

/-- Monotonicity of `IsCondNegDefOn` with respect to set inclusion. -/
theorem IsCondNegDefOn.mono {A : Type*} {S T : Set A} {γ : A → A → ℝ} (hST : S ⊆ T)
    (h : IsCondNegDefOn T γ) : IsCondNegDefOn S γ :=
  ⟨fun x hx y hy ↦ h.1 x (hST hx) y (hST hy),
    fun n x c hx hc ↦ h.2 n x c (fun i ↦ hST (hx i)) hc⟩

/-- Every globally conditionally negative-definite function on `A` is conditionally negative
definite on every subset `S : Set A`. -/
theorem isCondNegDefOn_of_isConditionallyNegDef {A : Type*} {γ : A → A → ℝ}
    (h : TauCeti.IsConditionallyNegDef γ) (S : Set A) : IsCondNegDefOn S γ := by
  obtain ⟨hsym, hq⟩ := TauCeti.isConditionallyNegDef_iff.mp h
  exact ⟨fun x _ y _ ↦ hsym x y, fun n x c _ hc ↦ hq n x c hc⟩

/-- On `Set.univ`, `IsCondNegDefOn` is equivalent to `TauCeti.IsConditionallyNegDef`. -/
theorem isCondNegDefOn_univ_iff {A : Type*} {γ : A → A → ℝ} :
    IsCondNegDefOn Set.univ γ ↔ TauCeti.IsConditionallyNegDef γ :=
  ⟨fun h ↦ TauCeti.isConditionallyNegDef_iff.mpr
      ⟨fun x y ↦ h.1 x (Set.mem_univ x) y (Set.mem_univ y),
        fun n x c hc ↦ h.2 n x c (fun i ↦ Set.mem_univ (x i)) hc⟩,
    fun h ↦ isCondNegDefOn_of_isConditionallyNegDef h Set.univ⟩

/-- Subdomain strict conditional negative definiteness on injective configurations in `S` with
nonzero zero-sum weights. -/
def IsStrictlyCondNegDefOn {A : Type*} (S : Set A) (γ : A → A → ℝ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, γ x y = γ y x) ∧
    ∀ (n : ℕ) (x : Fin n → A), (∀ i, x i ∈ S) → Function.Injective x →
      ∀ c : Fin n → ℝ, c ≠ 0 → ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) < 0

@[simp, grind =]
theorem isStrictlyCondNegDefOn_iff {A : Type*} {S : Set A} {γ : A → A → ℝ} :
    IsStrictlyCondNegDefOn S γ ↔
      (∀ x ∈ S, ∀ y ∈ S, γ x y = γ y x) ∧
        ∀ (n : ℕ) (x : Fin n → A), (∀ i, x i ∈ S) → Function.Injective x →
          ∀ c : Fin n → ℝ, c ≠ 0 → ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) < 0 := by
  rfl

/-- Every global `IsStrictlyCondNegDef` function restricts to `IsStrictlyCondNegDefOn S`. -/
theorem IsStrictlyCondNegDef.isStrictlyCondNegDefOn {A : Type*} {γ : A → A → ℝ}
    (h : IsStrictlyCondNegDef γ) (S : Set A) : IsStrictlyCondNegDefOn S γ := by
  obtain ⟨hsym, hq⟩ := isStrictlyCondNegDef_iff.mp h
  exact ⟨fun x _ y _ ↦ hsym x y, fun n x _ hx c hc0 hc ↦ hq n x hx c hc0 hc⟩

/-- Every strictly conditionally negative-definite function on `S` is conditionally negative
definite on `S`. -/
theorem IsStrictlyCondNegDefOn.isCondNegDefOn {A : Type*} {S : Set A} {γ : A → A → ℝ}
    (h : IsStrictlyCondNegDefOn S γ) : IsCondNegDefOn S γ := by
  have hsub : IsStrictlyCondNegDef (fun u v : S ↦ γ u.1 v.1) :=
    isStrictlyCondNegDef_iff.mpr
      ⟨fun u v ↦ h.1 u.1 u.2 v.1 v.2, fun n u hu c hc0 hc ↦
        h.2 n (fun i ↦ (u i).1) (fun i ↦ (u i).2)
          (fun i j hij ↦ hu (Subtype.ext hij)) c hc0 hc⟩
  obtain ⟨_, hq⟩ := TauCeti.isConditionallyNegDef_iff.mp hsub.isConditionallyNegDef
  exact ⟨h.1, fun n x c hx hc ↦ hq n (fun i ↦ ⟨x i, hx i⟩) c hc⟩

/-- If `K : A → A → ℝ` is strictly positive definite, then `-K` is strictly conditionally negative
definite on every subset `S : Set A`. -/
theorem isStrictlyCondNegDefOn_neg_of_isStrictlyPosDef {A : Type*} {K : A → A → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) (S : Set A) :
    IsStrictlyCondNegDefOn S (fun x y ↦ -K x y) := by
  obtain ⟨hsym, hpos⟩ := Matrix.isStrictlyPosDef_iff_sum_pos.mp hK
  refine ⟨fun x _ y _ ↦ ?_, fun n x _ hx c hc0 _ ↦ ?_⟩
  · have hxy := hsym x y
    simp only [RCLike.conj_to_real] at hxy
    exact neg_inj.mpr hxy
  · have hgt := hpos n x hx c hc0
    simp only [RCLike.conj_to_real] at hgt
    have heq : (∑ i : Fin n, ∑ j : Fin n, c i * c j * (-K (x i) (x j))) =
        -(∑ i : Fin n, ∑ j : Fin n, c i * K (x i) (x j) * c j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-- Generalized Berg–Christensen–Ressel kernel centered at `x₀` without assuming `γ x₀ x₀ = 0`:
$$K_{x_0}(x, y) = \frac{1}{2}\bigl(\gamma(x, x_0) + \gamma(y, x_0) - \gamma(x, y) -
  \gamma(x_0, x_0)\bigr).$$ -/
noncomputable def genDistKernel {A : Type*} (γ : A → A → ℝ) (x₀ x y : A) : ℝ :=
  (1 / 2) * (γ x x₀ + γ y x₀ - γ x y - γ x₀ x₀)

theorem genDistKernel_def {A : Type*} (γ : A → A → ℝ) (x₀ x y : A) :
    genDistKernel γ x₀ x y = (1 / 2) * (γ x x₀ + γ y x₀ - γ x y - γ x₀ x₀) := by rfl

/-- When `γ x₀ x₀ = 0`, `genDistKernel γ x₀` agrees with `distKernel γ x₀`. -/
theorem genDistKernel_eq_distKernel {A : Type*} {γ : A → A → ℝ} {x₀ : A} (h0 : γ x₀ x₀ = 0) :
    genDistKernel γ x₀ = distKernel γ x₀ := by
  ext x y
  rw [genDistKernel_def, distKernel_def, h0, sub_zero]

/-- **Generalized Berg–Christensen–Ressel positive semidefiniteness on `S`**: if
`IsCondNegDefOn S γ` and `x₀ ∈ S`, then the restriction of `genDistKernel γ x₀` to the subtype `S`
is positive semidefinite, with no assumption on the diagonal values of `γ`. -/
theorem posSemidef_genDistKernel_subtype {A : Type*} {S : Set A} {γ : A → A → ℝ}
    (hγ : IsCondNegDefOn S γ) {x₀ : A} (hx₀ : x₀ ∈ S) :
    Matrix.PosSemidef (fun u v : S ↦ genDistKernel γ x₀ u.1 v.1) := by
  have hsub_cnd : TauCeti.IsConditionallyNegDef (fun u v : S ↦ γ u.1 v.1) :=
    TauCeti.isConditionallyNegDef_iff.mpr ⟨fun u v ↦ hγ.1 u.1 u.2 v.1 v.2,
      fun n u c hc ↦ hγ.2 n (fun i ↦ (u i).1) c (fun i ↦ (u i).2) hc⟩
  let u₀ : S := ⟨x₀, hx₀⟩
  refine TauCeti.posSemidef_iff_finite_sum.{0, _, 0}.mpr ⟨fun u v ↦ ?_, ?_⟩
  · simp only [star_trivial, genDistKernel_def, hγ.1 u.1 u.2 v.1 v.2]
    ring
  · intro ι _ v c
    let tot : ℝ := ∑ i : ι, c i
    let v' : Option ι → S := fun o ↦ o.elim u₀ v
    let c' : Option ι → ℝ := fun o ↦ o.elim (-tot) c
    have hc' : ∑ o : Option ι, c' o = 0 := by
      rw [Fintype.sum_option]
      simp only [c', Option.elim_none, Option.elim_some, tot, neg_add_cancel]
    have hle := hsub_cnd.sum_nonpos v' hc'
    have hexp₁ : (∑ o₁ : Option ι, ∑ o₂ : Option ι, c' o₁ * c' o₂ * γ (v' o₁).1 (v' o₂).1) =
        tot ^ 2 * γ x₀ x₀ - 2 * tot * (∑ i : ι, c i * γ (v i).1 x₀) +
          ∑ i : ι, ∑ j : ι, c i * c j * γ (v i).1 (v j).1 := by
      simp only [Fintype.sum_option, v', c', u₀, Option.elim_none, Option.elim_some,
        Finset.sum_add_distrib]
      have h1 : (∑ i : ι, c i * -tot * γ (v i).1 x₀) = -tot * ∑ i : ι, c i * γ (v i).1 x₀ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ j : ι, -tot * c j * γ x₀ (v j).1) = -tot * ∑ j : ι, c j * γ (v j).1 x₀ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hγ.1 x₀ hx₀ (v j).1 (v j).2]; ring
      rw [h1, h2]; ring
    have hexp₂ : 2 * (∑ i : ι, ∑ j : ι, star (c i) * genDistKernel γ x₀ (v i).1 (v j).1 * c j) =
        2 * tot * (∑ i : ι, c i * γ (v i).1 x₀) - tot ^ 2 * γ x₀ x₀ -
          ∑ i : ι, ∑ j : ι, c i * c j * γ (v i).1 (v j).1 := by
      have ha : tot * (∑ i : ι, c i * γ (v i).1 x₀) =
          ∑ i : ι, ∑ j : ι, c j * c i * γ (v i).1 x₀ := by
        dsimp [tot]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hb : tot * (∑ j : ι, c j * γ (v j).1 x₀) =
          ∑ i : ι, ∑ j : ι, c i * c j * γ (v j).1 x₀ := by
        dsimp [tot]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hc00 : tot ^ 2 * γ x₀ x₀ = ∑ i : ι, ∑ j : ι, c i * c j * γ x₀ x₀ := by
        dsimp [tot]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      have htwo : 2 * tot * (∑ i : ι, c i * γ (v i).1 x₀) =
          (∑ i : ι, ∑ j : ι, c j * c i * γ (v i).1 x₀) +
            ∑ i : ι, ∑ j : ι, c i * c j * γ (v j).1 x₀ := by linarith [ha, hb]
      rw [htwo, hc00]
      simp only [star_trivial, genDistKernel_def, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

private lemma integral_genDistKernel_prob {A : Type*} [MeasurableSpace A] {γ : A → A → ℝ} (x₀ : A)
    {μ ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ₀ : Integrable (fun x ↦ γ x x₀) μ) (hν₀ : Integrable (fun y ↦ γ y x₀) ν)
    (hμν : Integrable (Function.uncurry γ) (μ.prod ν)) :
    2 * (∫ x, ∫ y, genDistKernel γ x₀ x y ∂ν ∂μ) =
      (∫ x, γ x x₀ ∂μ) + (∫ y, γ y x₀ ∂ν) - (∫ x, ∫ y, γ x y ∂ν ∂μ) - γ x₀ x₀ := by
  have hγ_int : Integrable (fun p : A × A ↦ γ p.1 p.2) (μ.prod ν) := hμν
  have hsum_int : Integrable (fun p : A × A ↦ γ p.1 x₀ + γ p.2 x₀) (μ.prod ν) :=
    (hμ₀.comp_fst ν).add (hν₀.comp_snd μ)
  have hsub_int : Integrable (fun p : A × A ↦ (γ p.1 x₀ + γ p.2 x₀) - γ p.1 p.2) (μ.prod ν) :=
    hsum_int.sub hγ_int
  have hk_prod : Integrable (fun p : A × A ↦ 2 * genDistKernel γ x₀ p.1 p.2) (μ.prod ν) :=
    (hsub_int.sub (integrable_const (γ x₀ x₀))).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, genDistKernel_def]; ring)
  have h2 : 2 * (∫ x, ∫ y, genDistKernel γ x₀ x y ∂ν ∂μ) =
      ∫ x, ∫ y, 2 * genDistKernel γ x₀ x y ∂ν ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ (integral_const_mul 2 _).symm)
  have hcongr : (fun z : A × A ↦ 2 * genDistKernel γ x₀ z.1 z.2) =
      fun z ↦ ((γ z.1 x₀ + γ z.2 x₀) - γ z.1 z.2) - γ x₀ x₀ :=
    funext fun _ ↦ by rw [genDistKernel_def]; ring
  rw [h2, ← integral_prod (fun p : A × A ↦ 2 * genDistKernel γ x₀ p.1 p.2) hk_prod, hcongr,
    integral_sub hsub_int (integrable_const _), integral_sub hsum_int hγ_int,
    integral_add (hμ₀.comp_fst ν) (hν₀.comp_snd μ), integral_const, probReal_univ, one_smul,
    integral_prod (fun p : A × A ↦ γ p.1 p.2) hγ_int,
    integral_prod (fun p : A × A ↦ γ p.1 x₀) (hμ₀.comp_fst ν),
    integral_prod (fun p : A × A ↦ γ p.2 x₀) (hν₀.comp_snd μ)]
  simp

/-- **Generalized Sejdinovic identity without diagonal vanishing**:
`genEnergyDist γ P Q = 2 * mmdSq (genDistKernel γ x₀) P Q`. -/
theorem genEnergyDist_eq_two_mul_mmdSq_genDistKernel {A : Type*} [MeasurableSpace A]
    {γ : A → A → ℝ} (x₀ : A) {P Q : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP₀ : Integrable (fun x ↦ γ x x₀) P) (hQ₀ : Integrable (fun y ↦ γ y x₀) Q)
    (hPP : Integrable (Function.uncurry γ) (P.prod P))
    (hQQ : Integrable (Function.uncurry γ) (Q.prod Q))
    (hPQ : Integrable (Function.uncurry γ) (P.prod Q)) :
    genEnergyDist γ P Q = 2 * mmdSq (genDistKernel γ x₀) P Q := by
  rw [genEnergyDist_def, mmdSq_def]
  linarith [integral_genDistKernel_prob x₀ hP₀ hP₀ hPP,
    integral_genDistKernel_prob x₀ hQ₀ hQ₀ hQQ,
    integral_genDistKernel_prob x₀ hP₀ hQ₀ hPQ]

private lemma cond_comap_subtype_props {A : Type*} [MeasurableSpace A] {B : Set A}
    (hB : MeasurableSet B) {μ : Measure A} [IsFiniteMeasure μ] (hμB : μ B ≠ 0) :
    IsProbabilityMeasure ((ProbabilityTheory.cond μ B).comap (Subtype.val : B → A)) ∧
      ((ProbabilityTheory.cond μ B).comap (Subtype.val : B → A)).map Subtype.val =
        ProbabilityTheory.cond μ B := by
  have hemb := MeasurableEmbedding.subtype_coe hB
  let α := ProbabilityTheory.cond μ B
  have hprob : IsProbabilityMeasure (α.comap (Subtype.val : B → A)) := ⟨by
    rw [hemb.comap_apply, Subtype.coe_image_univ]
    exact cond_apply_self hμB (measure_ne_top μ B)⟩
  refine ⟨hprob, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply measurable_subtype_coe ht, hemb.comap_apply, Subtype.image_preimage_coe,
    cond_apply hB μ (B ∩ t), ← Set.inter_assoc, Set.inter_self, ← cond_apply hB μ t]

private lemma mmdSq_cond_nonneg_of_sublevel {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] {S B : Set A}
    (hB : MeasurableSet B) (hBS : B ⊆ S) {γ : A → A → ℝ} (hγ_cont : Continuous (Function.uncurry γ))
    (hγ_cnd : IsCondNegDefOn S γ) {x₀ : A} (hx₀ : x₀ ∈ S) {C : ℝ}
    (hbound : ∀ x ∈ B, genDistKernel γ x₀ x x ≤ C) {μ ν : Measure A}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμB : μ B ≠ 0) (hνB : ν B ≠ 0) :
    0 ≤ mmdSq (genDistKernel γ x₀) (ProbabilityTheory.cond μ B) (ProbabilityTheory.cond ν B) := by
  let KB : B → B → ℝ := fun u v ↦ genDistKernel γ x₀ u.1 v.1
  have hS_psd := posSemidef_genDistKernel_subtype hγ_cnd hx₀
  have hKB_psd : Matrix.PosSemidef KB := by
    refine TauCeti.posSemidef_iff_finite_sum.{0, _, 0}.mpr ⟨fun u v ↦ ?_, fun v c ↦ ?_⟩
    · simpa [KB] using hS_psd.isHermitian.apply ⟨v.1, hBS v.2⟩ ⟨u.1, hBS u.2⟩
    · exact (TauCeti.posSemidef_iff_finite_sum.mp hS_psd).2
        (fun i ↦ ⟨(v i).1, hBS (v i).2⟩) c
  have hK₀_cont : Continuous (Function.uncurry (genDistKernel γ x₀)) := by
    change Continuous (fun p : A × A ↦ (1 / 2) * (γ p.1 x₀ + γ p.2 x₀ - γ p.1 p.2 - γ x₀ x₀))
    exact continuous_const.mul
      ((((hγ_cont.comp (continuous_fst.prodMk continuous_const)).add
          (hγ_cont.comp (continuous_snd.prodMk continuous_const))).sub hγ_cont).sub
        continuous_const)
  have hKB_cont : Continuous (Function.uncurry KB) :=
    hK₀_cont.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  obtain ⟨hμ_prob, hμ_map⟩ := cond_comap_subtype_props hB hμB
  obtain ⟨hν_prob, hν_map⟩ := cond_comap_subtype_props hB hνB
  let μB := (ProbabilityTheory.cond μ B).comap (Subtype.val : B → A)
  let νB := (ProbabilityTheory.cond ν B).comap (Subtype.val : B → A)
  have hemb := MeasurableEmbedding.subtype_coe hB
  have hpair : ∀ (α β : Measure B),
      (∫ x, ∫ y, genDistKernel γ x₀ x y ∂(β.map Subtype.val) ∂(α.map Subtype.val)) =
        ∫ u, ∫ v, KB u v ∂β ∂α := fun α β ↦ by
    rw [hemb.integral_map]
    exact integral_congr_ae (ae_of_all _ fun u ↦ hemb.integral_map _)
  have heq : mmdSq (genDistKernel γ x₀) (ProbabilityTheory.cond μ B) (ProbabilityTheory.cond ν B) =
      mmdSq KB μB νB := by
    rw [← hμ_map, ← hν_map, mmdSq_def, mmdSq_def, hpair μB μB, hpair νB νB, hpair μB νB]
  rw [heq]
  exact mmdSq_nonneg_of_posSemidef_of_bounded hKB_psd hKB_cont (fun u ↦ hbound u.1 u.2) μB νB

private lemma tendsto_double_integral_cond_iUnion {A : Type*} [MeasurableSpace A] {S : Set A}
    (hS : MeasurableSet S) {B : ℕ → Set A} (hB_meas : ∀ n, MeasurableSet (B n))
    (hB_mono : Monotone B) (hB_union : (⋃ n, B n) = S) {g : A → A → ℝ}
    {μ ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) (hg : Integrable (Function.uncurry g) (μ.prod ν)) :
    Tendsto (fun n ↦ ∫ x, ∫ y, g x y ∂(ProbabilityTheory.cond ν (B n))
        ∂(ProbabilityTheory.cond μ (B n)))
      atTop (𝓝 (∫ x, ∫ y, g x y ∂ν ∂μ)) := by
  have hmeas_real : ∀ (α : Measure A) [IsProbabilityMeasure α], α Sᶜ = 0 →
      Tendsto (fun n ↦ α.real (B n)) atTop (𝓝 1) := fun α _ hαS ↦ by
    have hα_univ : α S = 1 := by
      have hu : α S + α Sᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hS.compl, Set.union_compl_self, measure_univ]
      simpa [hαS] using hu
    have ht : Tendsto (fun n ↦ α (B n)) atTop (𝓝 1) := by
      have ht0 := tendsto_measure_iUnion_atTop (μ := α) hB_mono
      rw [hB_union, hα_univ] at ht0
      exact ht0
    have hreal := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
    exact hreal.congr fun n ↦ (measureReal_def α (B n)).symm
  have hμ_real := hmeas_real μ hμS
  have hν_real := hmeas_real ν hνS
  have hprod_compl : (μ.prod ν) ((S ×ˢ S)ᶜ) = 0 := by
    have hsub : (S ×ˢ S)ᶜ ⊆ (Sᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Sᶜ) := fun p hp ↦ by
      rw [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
      exact hp.imp (fun h1 ↦ ⟨h1, Set.mem_univ _⟩) (fun h2 ↦ ⟨Set.mem_univ _, h2⟩)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hμS, zero_mul]
    · rw [Measure.prod_prod, hνS, mul_zero]
  have hae_mem : ∀ᵐ p ∂(μ.prod ν), p ∈ S ×ˢ S := ae_iff.mpr hprod_compl
  let F : ℕ → A × A → ℝ := fun n p ↦ (B n ×ˢ B n).indicator (Function.uncurry g) p
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (μ.prod ν) := fun n ↦
    hg.aestronglyMeasurable.indicator ((hB_meas n).prod (hB_meas n))
  have hF_bd : ∀ n, ∀ᵐ p ∂(μ.prod ν), ‖F n p‖ ≤ ‖Function.uncurry g p‖ := fun n ↦
    ae_of_all _ fun p ↦ norm_indicator_le_norm_self (Function.uncurry g) p
  have hF_lim : ∀ᵐ p ∂(μ.prod ν), Tendsto (fun n ↦ F n p) atTop (𝓝 (Function.uncurry g p)) := by
    refine hae_mem.mono fun p ⟨hp1, hp2⟩ ↦ tendsto_const_nhds.congr' ?_
    rw [← hB_union, Set.mem_iUnion] at hp1 hp2
    obtain ⟨n₁, hn₁⟩ := hp1
    obtain ⟨n₂, hn₂⟩ := hp2
    filter_upwards [eventually_ge_atTop (max n₁ n₂)] with n hn
    have hpB : p ∈ B n ×ˢ B n := ⟨hB_mono ((le_max_left _ _).trans hn) hn₁,
      hB_mono ((le_max_right _ _).trans hn) hn₂⟩
    exact (Set.indicator_of_mem hpB (Function.uncurry g)).symm
  have hnum_tendsto : Tendsto (fun n ↦ ∫ x in B n, ∫ y in B n, g x y ∂ν ∂μ)
      atTop (𝓝 (∫ x, ∫ y, g x y ∂ν ∂μ)) := by
    have hdct := tendsto_integral_of_dominated_convergence (fun p ↦ ‖Function.uncurry g p‖)
      hF_meas hg.norm hF_bd hF_lim
    rw [integral_prod (Function.uncurry g) hg] at hdct
    simp only [Function.uncurry_apply_pair] at hdct
    refine hdct.congr fun n ↦ ?_
    dsimp only [F]
    rw [integral_indicator ((hB_meas n).prod (hB_meas n)), ← Measure.prod_restrict,
      integral_prod (Function.uncurry g) (by rw [Measure.prod_restrict]; exact hg.restrict)]
    simp only [Function.uncurry_apply_pair]
  have hdiv := hnum_tendsto.div (hμ_real.mul hν_real) (by norm_num)
  rw [mul_one, div_one] at hdiv
  exact hdiv.congr fun n ↦ (double_integral_cond_eq_div μ ν (B n) (B n) g).symm

/-- **Subdomain nonnegativity under conditional negative definiteness**: on any
second-countable Borel topological space `A` (including every separable metric space such as `ℝ`,
`Set.Ioi (0 : ℝ)`, and `EuclideanSpace ℝ (Fin d)`), if `γ` is jointly continuous on `A × A` and
conditionally negative definite on a measurable set `S ⊆ A`, then for all finite measures `P, Q`
with `P S ≠ 0`, `Q S ≠ 0` and finite product expectations, `0 ≤ subdomainGenEnergy γ S P Q`. -/
theorem subdomainGenEnergy_nonneg_of_isCondNegDefOn {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] {S : Set A}
    (hS : MeasurableSet S) {γ : A → A → ℝ} (hγ_cont : Continuous (Function.uncurry γ))
    (hγ_cnd : IsCondNegDefOn S γ) {P Q : Measure A} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPS : P S ≠ 0) (hQS : Q S ≠ 0)
    (hPQ : Integrable (Function.uncurry γ) (P.prod Q))
    (hPP : Integrable (Function.uncurry γ) (P.prod P))
    (hQQ : Integrable (Function.uncurry γ) (Q.prod Q)) :
    0 ≤ subdomainGenEnergy γ S P Q := by
  let μ := ProbabilityTheory.cond P S
  let ν := ProbabilityTheory.cond Q S
  have _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure hQS
  have hμS : μ Sᶜ = 0 := by
    rw [show μ = ProbabilityTheory.cond P S by rfl, cond_apply hS P Sᶜ, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hνS : ν Sᶜ = 0 := by
    rw [show ν = ProbabilityTheory.cond Q S by rfl, cond_apply hS Q Sᶜ, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hμν := integrable_uncurry_cond_prod hPS hQS hPQ
  have hμμ := integrable_uncurry_cond_prod hPS hPS hPP
  have hνν := integrable_uncurry_cond_prod hQS hQS hQQ
  have hae_μμ : ∀ᵐ x₀ ∂μ, Integrable (fun x ↦ γ x x₀) μ :=
    ((integrable_prod_iff' hμμ.aestronglyMeasurable).mp hμμ).1
  have hae_μν_left : ∀ᵐ x₀ ∂μ, Integrable (fun y ↦ γ x₀ y) ν :=
    ((integrable_prod_iff hμν.aestronglyMeasurable).mp hμν).1
  have hae_S : ∀ᵐ x₀ ∂μ, x₀ ∈ S := ae_iff.mpr hμS
  have hae_νS : ∀ᵐ y ∂ν, y ∈ S := ae_iff.mpr hνS
  obtain ⟨x₀, hx₀S, hμ₀, hν₀_rev⟩ := (hae_S.and (hae_μμ.and hae_μν_left)).exists
  have hν₀ : Integrable (fun y ↦ γ y x₀) ν :=
    hν₀_rev.congr (hae_νS.mono fun y hyS ↦ hγ_cnd.1 x₀ hx₀S y hyS)
  let B : ℕ → Set A := fun n ↦ S ∩ {x : A | genDistKernel γ x₀ x x ≤ (n : ℝ)}
  have hdiag_cont : Continuous (fun x : A ↦ genDistKernel γ x₀ x x) := by
    change Continuous (fun x : A ↦ (1 / 2) * (γ x x₀ + γ x x₀ - γ x x - γ x₀ x₀))
    exact continuous_const.mul
      ((((hγ_cont.comp (continuous_id.prodMk continuous_const)).add
          (hγ_cont.comp (continuous_id.prodMk continuous_const))).sub
        (hγ_cont.comp (continuous_id.prodMk continuous_id))).sub continuous_const)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    hS.inter ((isClosed_le hdiag_cont continuous_const).measurableSet)
  have hB_mono : Monotone B := fun m n hmn x hx ↦
    ⟨hx.1, show genDistKernel γ x₀ x x ≤ (n : ℝ) from hx.2.trans (Nat.cast_le.mpr hmn)⟩
  have hB_union : (⋃ n, B n) = S := by
    ext x
    simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hxS, _⟩ ↦ hxS,
      fun hxS ↦ ⟨⌈genDistKernel γ x₀ x x⌉₊, hxS, Nat.le_ceil _⟩⟩
  have hμ_tendsto : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 1) := by
    have hμ_univ : μ S = 1 := cond_apply_self hPS (measure_ne_top P S)
    have ht0 := tendsto_measure_iUnion_atTop (μ := μ) hB_mono
    rw [hB_union, hμ_univ] at ht0
    exact ht0
  have hν_tendsto : Tendsto (fun n ↦ ν (B n)) atTop (𝓝 1) := by
    have hν_univ : ν S = 1 := cond_apply_self hQS (measure_ne_top Q S)
    have ht0 := tendsto_measure_iUnion_atTop (μ := ν) hB_mono
    rw [hB_union, hν_univ] at ht0
    exact ht0
  have hev_μ : ∀ᶠ n in atTop, μ (B n) ≠ 0 := hμ_tendsto.eventually_ne one_ne_zero
  have hev_ν : ∀ᶠ n in atTop, ν (B n) ≠ 0 := hν_tendsto.eventually_ne one_ne_zero
  have ht_μν := tendsto_double_integral_cond_iUnion hS hB_meas hB_mono hB_union hμS hνS hμν
  have ht_μμ := tendsto_double_integral_cond_iUnion hS hB_meas hB_mono hB_union hμS hμS hμμ
  have ht_νν := tendsto_double_integral_cond_iUnion hS hB_meas hB_mono hB_union hνS hνS hνν
  have ht_gen : Tendsto (fun n ↦ genEnergyDist γ (ProbabilityTheory.cond μ (B n))
      (ProbabilityTheory.cond ν (B n))) atTop (𝓝 (genEnergyDist γ μ ν)) := by
    simp_rw [genEnergyDist_def]
    exact ((ht_μν.const_mul 2).sub ht_μμ).sub ht_νν
  have hev_nonneg : ∀ᶠ n in atTop,
      0 ≤ genEnergyDist γ (ProbabilityTheory.cond μ (B n)) (ProbabilityTheory.cond ν (B n)) := by
    filter_upwards [hev_μ, hev_ν] with n hμBn hνBn
    have _ : IsProbabilityMeasure (ProbabilityTheory.cond μ (B n)) := cond_isProbabilityMeasure hμBn
    have _ : IsProbabilityMeasure (ProbabilityTheory.cond ν (B n)) := cond_isProbabilityMeasure hνBn
    have hμ₀_n : Integrable (fun x ↦ γ x x₀) (ProbabilityTheory.cond μ (B n)) :=
      hμ₀.restrict.smul_measure (ENNReal.inv_ne_top.mpr hμBn)
    have hν₀_n : Integrable (fun y ↦ γ y x₀) (ProbabilityTheory.cond ν (B n)) :=
      hν₀.restrict.smul_measure (ENNReal.inv_ne_top.mpr hνBn)
    rw [genEnergyDist_eq_two_mul_mmdSq_genDistKernel x₀ hμ₀_n hν₀_n
      (integrable_uncurry_cond_prod hμBn hμBn hμμ)
      (integrable_uncurry_cond_prod hνBn hνBn hνν)
      (integrable_uncurry_cond_prod hμBn hνBn hμν)]
    exact mul_nonneg zero_le_two
      (mmdSq_cond_nonneg_of_sublevel (hB_meas n) Set.inter_subset_left hγ_cont hγ_cnd hx₀S
        (fun x hx ↦ hx.2) hμBn hνBn)
  rw [subdomainGenEnergy_eq_genEnergyDist_cond]
  exact ge_of_tendsto ht_gen hev_nonneg

/-- Global `TauCeti.IsConditionallyNegDef γ` implies `0 ≤ subdomainGenEnergy γ S P Q` on every
measurable `S ⊆ A` with `P S ≠ 0` and `Q S ≠ 0`. -/
theorem subdomainGenEnergy_nonneg_of_isConditionallyNegDef {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] {S : Set A}
    (hS : MeasurableSet S) {γ : A → A → ℝ} (hγ_cont : Continuous (Function.uncurry γ))
    (hγ_cnd : TauCeti.IsConditionallyNegDef γ) {P Q : Measure A} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hPS : P S ≠ 0) (hQS : Q S ≠ 0)
    (hPQ : Integrable (Function.uncurry γ) (P.prod Q))
    (hPP : Integrable (Function.uncurry γ) (P.prod P))
    (hQQ : Integrable (Function.uncurry γ) (Q.prod Q)) :
    0 ≤ subdomainGenEnergy γ S P Q :=
  subdomainGenEnergy_nonneg_of_isCondNegDefOn hS hγ_cont
    (isCondNegDefOn_of_isConditionallyNegDef hγ_cnd S) hPS hQS hPQ hPP hQQ

/-- Nonnegativity of `genEnergyDist γ P Q` for any continuous conditionally negative-definite
function `γ` on a second-countable Borel probability space. -/
theorem genEnergyDist_nonneg_of_isConditionallyNegDef {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] {γ : A → A → ℝ}
    (hγ_cont : Continuous (Function.uncurry γ)) (hγ_cnd : TauCeti.IsConditionallyNegDef γ)
    {P Q : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : Integrable (Function.uncurry γ) (P.prod Q))
    (hPP : Integrable (Function.uncurry γ) (P.prod P))
    (hQQ : Integrable (Function.uncurry γ) (Q.prod Q)) :
    0 ≤ genEnergyDist γ P Q := by
  rw [← subdomainGenEnergy_univ]
  exact subdomainGenEnergy_nonneg_of_isConditionallyNegDef MeasurableSet.univ hγ_cont hγ_cnd
    (by simp) (by simp) hPQ hPP hQQ

private noncomputable def finiteAtomicMeasure {A : Type*} [MeasurableSpace A] {n : ℕ}
    (w : Fin n → ℝ) (x : Fin n → A) : Measure A :=
  ∑ i : Fin n, ENNReal.ofReal (w i) • Measure.dirac (x i)

private lemma finiteAtomicMeasure_props {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {S : Set A} (hS : MeasurableSet S) {n : ℕ} {w : Fin n → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {x : Fin n → A} (hx : ∀ i, x i ∈ S) :
    IsProbabilityMeasure (finiteAtomicMeasure w x) ∧
      finiteAtomicMeasure w x S = 1 ∧
      ProbabilityTheory.cond (finiteAtomicMeasure w x) S = finiteAtomicMeasure w x ∧
      (∀ f : A → ℝ, ∫ z, f z ∂(finiteAtomicMeasure w x) = ∑ i : Fin n, w i * f (x i)) ∧
      finiteAtomicMeasure w x (Set.range x)ᶜ = 0 := by
  let μ := finiteAtomicMeasure w x
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [show μ = finiteAtomicMeasure w x by rfl, finiteAtomicMeasure, FunLike.coe_sum,
      Finset.sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i),
      hw_sum, ENNReal.ofReal_one]⟩
  have hμS : μ S = 1 := by
    rw [show μ = finiteAtomicMeasure w x by rfl, finiteAtomicMeasure, FunLike.coe_sum,
      Finset.sum_apply]
    have hpt : ∀ i : Fin n,
        (ENNReal.ofReal (w i) • Measure.dirac (x i)) S = ENNReal.ofReal (w i) := fun i ↦ by
      rw [smul_apply, Measure.dirac_apply' _ hS, Set.indicator_of_mem (hx i), Pi.one_apply,
        smul_eq_mul, mul_one]
    simp_rw [hpt, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i), hw_sum, ENNReal.ofReal_one]
  have hcond : ProbabilityTheory.cond μ S = μ := Measure.ext fun t ht ↦ by
    rw [cond_apply hS μ t, hμS, inv_one, one_mul,
      show μ = finiteAtomicMeasure w x by rfl, finiteAtomicMeasure, FunLike.coe_sum,
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_apply, Measure.dirac_apply' _ (hS.inter ht), Measure.dirac_apply' _ ht]
    by_cases hxt : x i ∈ t
    · rw [Set.indicator_of_mem (s := S ∩ t) ⟨hx i, hxt⟩, Set.indicator_of_mem (s := t) hxt]
    · rw [Set.indicator_of_notMem (s := S ∩ t) (fun h ↦ hxt h.2),
        Set.indicator_of_notMem (s := t) hxt]
  have hint : ∀ f : A → ℝ, ∫ z, f z ∂μ = ∑ i : Fin n, w i * f (x i) := fun f ↦ by
    rw [show μ = finiteAtomicMeasure w x by rfl, finiteAtomicMeasure,
      integral_finsetSum_measure
        (fun i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nn i), smul_eq_mul]
  have hrange_meas : MeasurableSet (Set.range x) := by
    rw [show Set.range x = ⋃ i : Fin n, {x i} by ext z; simp [eq_comm]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_singleton (x i)
  have hcompl : μ (Set.range x)ᶜ = 0 := by
    rw [show μ = finiteAtomicMeasure w x by rfl, finiteAtomicMeasure, FunLike.coe_sum,
      Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ hrange_meas.compl,
      Set.indicator_of_notMem (by simp), smul_zero]
  exact ⟨hprob, hμS, hcond, hint, hcompl⟩

private lemma integrable_uncurry_finiteAtomicMeasure_prod {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {γ : A → A → ℝ} (hγ_meas : Measurable (Function.uncurry γ))
    {n : ℕ} {w₁ w₂ : Fin n → ℝ} (hw₁_nn : ∀ i, 0 ≤ w₁ i) (hw₁_sum : ∑ i, w₁ i = 1)
    (hw₂_nn : ∀ i, 0 ≤ w₂ i) (hw₂_sum : ∑ i, w₂ i = 1) (x : Fin n → A) :
    Integrable (Function.uncurry γ)
      ((finiteAtomicMeasure w₁ x).prod (finiteAtomicMeasure w₂ x)) := by
  obtain ⟨hp₁, _, _, _, hc₁⟩ :=
    finiteAtomicMeasure_props MeasurableSet.univ hw₁_nn hw₁_sum (fun i ↦ Set.mem_univ (x i))
  obtain ⟨hp₂, _, _, _, hc₂⟩ :=
    finiteAtomicMeasure_props MeasurableSet.univ hw₂_nn hw₂_sum (fun i ↦ Set.mem_univ (x i))
  let μ₁ := finiteAtomicMeasure w₁ x
  let μ₂ := finiteAtomicMeasure w₂ x
  let R := Set.range x
  have hprod_compl : (μ₁.prod μ₂) ((R ×ˢ R)ᶜ) = 0 := by
    have hsub : (R ×ˢ R)ᶜ ⊆ (Rᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Rᶜ) := fun p hp ↦ by
      rw [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
      exact hp.imp (fun h1 ↦ ⟨h1, Set.mem_univ _⟩) (fun h2 ↦ ⟨Set.mem_univ _, h2⟩)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hc₁, zero_mul]
    · rw [Measure.prod_prod, hc₂, mul_zero]
  have hae : ∀ᵐ p ∂(μ₁.prod μ₂), p ∈ R ×ˢ R := ae_iff.mpr hprod_compl
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, |γ (x i) (x j)|
  refine Integrable.of_bound hγ_meas.aestronglyMeasurable M (hae.mono fun p ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_)
  rw [Function.uncurry, ← hi, ← hj, Real.norm_eq_abs]
  have hj_le : |γ (x i) (x j)| ≤ ∑ k : Fin n, |γ (x i) (x k)| :=
    Finset.single_le_sum (f := fun k : Fin n ↦ |γ (x i) (x k)|)
      (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
  exact hj_le.trans
    (Finset.single_le_sum (f := fun k : Fin n ↦ ∑ l : Fin n, |γ (x k) (x l)|)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- **Converse subdomain negative-definiteness criterion**: if
`0 ≤ subdomainGenEnergy γ S P Q` holds for all probability measures `P, Q` on `A` with
`P S ≠ 0`, `Q S ≠ 0` and integrable `Function.uncurry γ`, then `IsCondNegDefOn S γ`. -/
theorem isCondNegDefOn_of_subdomainGenEnergy_nonneg {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {S : Set A} (hS : MeasurableSet S) {γ : A → A → ℝ}
    (hγ_symm : ∀ x ∈ S, ∀ y ∈ S, γ x y = γ y x) (hγ_meas : Measurable (Function.uncurry γ))
    (hnonneg : ∀ (P Q : Measure A), IsProbabilityMeasure P → IsProbabilityMeasure Q →
      P S ≠ 0 → Q S ≠ 0 →
      Integrable (Function.uncurry γ) (P.prod Q) →
      Integrable (Function.uncurry γ) (P.prod P) →
      Integrable (Function.uncurry γ) (Q.prod Q) →
      0 ≤ subdomainGenEnergy γ S P Q) :
    IsCondNegDefOn S γ := by
  refine ⟨hγ_symm, fun n x c hx hc ↦ ?_⟩
  by_cases hc_zero : ∀ i : Fin n, c i = 0
  · simp [hc_zero]
  · push Not at hc_zero
    obtain ⟨i₀, hi₀⟩ := hc_zero
    let cPos : Fin n → ℝ := fun i ↦ max (c i) 0
    let cNeg : Fin n → ℝ := fun i ↦ max (-c i) 0
    have hPos_nn : ∀ i, 0 ≤ cPos i := fun i ↦ le_max_right _ _
    have hNeg_nn : ∀ i, 0 ≤ cNeg i := fun i ↦ le_max_right _ _
    have hdiff : ∀ i, cPos i - cNeg i = c i := fun i ↦ by
      dsimp [cPos, cNeg]
      rcases le_total 0 (c i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hsum_eq : ∑ i, cNeg i = ∑ i, cPos i := by
      have hsub : (∑ i, cPos i) - ∑ i, cNeg i = ∑ i, c i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hdiff i
      linarith
    let M : ℝ := ∑ i, cPos i
    have hM_pos : 0 < M := by
      have hi₀_pos : 0 < cPos i₀ + cNeg i₀ := by
        dsimp [cPos, cNeg]
        rcases lt_or_gt_of_ne hi₀ with h | h
        · rw [max_eq_right h.le, max_eq_left (by linarith)]; linarith
        · rw [max_eq_left h.le, max_eq_right (by linarith)]; linarith
      have hi₀_le : cPos i₀ + cNeg i₀ ≤ 2 * M := by
        have h1 : cPos i₀ ≤ M := Finset.single_le_sum (fun i _ ↦ hPos_nn i) (Finset.mem_univ i₀)
        have h2 : cNeg i₀ ≤ ∑ i, cNeg i :=
          Finset.single_le_sum (fun i _ ↦ hNeg_nn i) (Finset.mem_univ i₀)
        linarith
      linarith
    let p : Fin n → ℝ := fun i ↦ cPos i / M
    let q : Fin n → ℝ := fun i ↦ cNeg i / M
    have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg (hPos_nn i) hM_pos.le
    have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (hNeg_nn i) hM_pos.le
    have hp_sum : ∑ i, p i = 1 := by
      dsimp [p]; rw [← Finset.sum_div, div_self hM_pos.ne']
    have hq_sum : ∑ i, q i = 1 := by
      dsimp [q]; rw [← Finset.sum_div, hsum_eq, div_self hM_pos.ne']
    obtain ⟨hP_prob, hPS1, hP_cond, hP_int, _⟩ := finiteAtomicMeasure_props hS hp_nn hp_sum hx
    obtain ⟨hQ_prob, hQS1, hQ_cond, hQ_int, _⟩ := finiteAtomicMeasure_props hS hq_nn hq_sum hx
    have hge := hnonneg (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) hP_prob hQ_prob
      (by rw [hPS1]; exact one_ne_zero) (by rw [hQS1]; exact one_ne_zero)
      (integrable_uncurry_finiteAtomicMeasure_prod hγ_meas hp_nn hp_sum hq_nn hq_sum x)
      (integrable_uncurry_finiteAtomicMeasure_prod hγ_meas hp_nn hp_sum hp_nn hp_sum x)
      (integrable_uncurry_finiteAtomicMeasure_prod hγ_meas hq_nn hq_sum hq_nn hq_sum x)
    have hpair : ∀ (w₁ w₂ : Fin n → ℝ),
        (∀ f : A → ℝ, ∫ z, f z ∂(finiteAtomicMeasure w₁ x) = ∑ i, w₁ i * f (x i)) →
        (∀ f : A → ℝ, ∫ z, f z ∂(finiteAtomicMeasure w₂ x) = ∑ j, w₂ j * f (x j)) →
        (∫ u, ∫ v, γ u v ∂(finiteAtomicMeasure w₂ x) ∂(finiteAtomicMeasure w₁ x)) =
          ∑ i, ∑ j, w₁ i * w₂ j * γ (x i) (x j) := fun w₁ w₂ hi₁ hi₂ ↦ by
      simp_rw [hi₂, hi₁, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [subdomainGenEnergy_eq_genEnergyDist_cond, hP_cond, hQ_cond, genEnergyDist_def,
      hpair p q hP_int hQ_int, hpair p p hP_int hP_int, hpair q q hQ_int hQ_int] at hge
    have hsym_pq : (∑ i, ∑ j, q i * p j * γ (x i) (x j)) =
        ∑ i, ∑ j, p i * q j * γ (x i) (x j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hγ_symm (x j) (hx j) (x i) (hx i)]; ring
    have hquad : 2 * (∑ i, ∑ j, p i * q j * γ (x i) (x j)) -
          (∑ i, ∑ j, p i * p j * γ (x i) (x j)) -
          (∑ i, ∑ j, q i * q j * γ (x i) (x j)) =
        -(1 / M ^ 2) * ∑ i, ∑ j, c i * c j * γ (x i) (x j) := by
      have hpq_diff : ∀ i, p i - q i = c i / M := fun i ↦ by
        dsimp [p, q]; rw [← sub_div, hdiff i]
      have h1 : (∑ i, ∑ j, (p i - q i) * (p j - q j) * γ (x i) (x j)) =
          (1 / M ^ 2) * ∑ i, ∑ j, c i * c j * γ (x i) (x j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpq_diff i, hpq_diff j]
        field_simp [hM_pos.ne']
      have h2 : (∑ i, ∑ j, (p i - q i) * (p j - q j) * γ (x i) (x j)) =
          (∑ i, ∑ j, p i * p j * γ (x i) (x j)) + (∑ i, ∑ j, q i * q j * γ (x i) (x j)) -
            (∑ i, ∑ j, p i * q j * γ (x i) (x j)) - (∑ i, ∑ j, q i * p j * γ (x i) (x j)) := by
        have hpt : ∀ i j, (p i - q i) * (p j - q j) * γ (x i) (x j) =
            p i * p j * γ (x i) (x j) + q i * q j * γ (x i) (x j) -
              p i * q j * γ (x i) (x j) - q i * p j * γ (x i) (x j) := fun _ _ ↦ by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linarith [h1, h2, hsym_pq]
    rw [hquad] at hge
    have hinv_pos : 0 < 1 / M ^ 2 := by positivity
    nlinarith

/-- **Subdomain generalized energy nonnegativity characterization**: on any
second-countable $T_1$ Borel topological space `A` (including every separable metric space), for
every measurable subset `S ⊆ A` and continuous symmetric function `γ : A → A → ℝ`, `γ` is
conditionally negative definite on `S` if and only if `0 ≤ subdomainGenEnergy γ S P Q` holds for
all Borel probability measures `P, Q` on `A` with `P S ≠ 0`, `Q S ≠ 0`, and finite product
expectations of `γ` on `A × A`. -/
theorem isCondNegDefOn_iff_subdomainGenEnergy_nonneg {A : Type*} [TopologicalSpace A] [T1Space A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] {S : Set A}
    (hS : MeasurableSet S) {γ : A → A → ℝ} (hγ_cont : Continuous (Function.uncurry γ))
    (hγ_symm : ∀ x y, γ x y = γ y x) :
    IsCondNegDefOn S γ ↔
      ∀ (P Q : Measure A), IsProbabilityMeasure P → IsProbabilityMeasure Q →
        P S ≠ 0 → Q S ≠ 0 →
        Integrable (Function.uncurry γ) (P.prod Q) →
        Integrable (Function.uncurry γ) (P.prod P) →
        Integrable (Function.uncurry γ) (Q.prod Q) →
        0 ≤ subdomainGenEnergy γ S P Q :=
  ⟨fun hcnd P Q hP hQ hPS hQS hPQ hPP hQQ ↦ by
      have _ := hP; have _ := hQ
      exact subdomainGenEnergy_nonneg_of_isCondNegDefOn hS hγ_cont hcnd hPS hQS hPQ hPP hQQ,
    fun hnonneg ↦ isCondNegDefOn_of_subdomainGenEnergy_nonneg hS
      (fun x _ y _ ↦ hγ_symm x y) hγ_cont.measurable hnonneg⟩

/-- Global Székely–Rizzo characterization (`S = Set.univ`): a continuous symmetric function `γ` on
a second-countable $T_1$ Borel space `A` is conditionally negative definite if and only if
`0 ≤ genEnergyDist γ P Q` for all probability measures `P, Q` with finite product expectations. -/
theorem isConditionallyNegDef_iff_genEnergyDist_nonneg {A : Type*} [TopologicalSpace A] [T1Space A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] {γ : A → A → ℝ}
    (hγ_cont : Continuous (Function.uncurry γ)) (hγ_symm : ∀ x y, γ x y = γ y x) :
    TauCeti.IsConditionallyNegDef γ ↔
      ∀ (P Q : Measure A), IsProbabilityMeasure P → IsProbabilityMeasure Q →
        Integrable (Function.uncurry γ) (P.prod Q) →
        Integrable (Function.uncurry γ) (P.prod P) →
        Integrable (Function.uncurry γ) (Q.prod Q) →
        0 ≤ genEnergyDist γ P Q := by
  rw [← isCondNegDefOn_univ_iff,
    isCondNegDefOn_iff_subdomainGenEnergy_nonneg MeasurableSet.univ hγ_cont hγ_symm]
  refine ⟨fun h P Q hP hQ hPQ hPP hQQ ↦ ?_, fun h P Q hP hQ _ _ hPQ hPP hQQ ↦ ?_⟩
  · have _ := hP; have _ := hQ
    rw [← subdomainGenEnergy_univ]
    exact h P Q hP hQ (by simp) (by simp) hPQ hPP hQQ
  · have _ := hP; have _ := hQ
    rw [subdomainGenEnergy_univ]
    exact h P Q hP hQ hPQ hPP hQQ

end SubdomainCondNegDef

/-! ### 3. Conditional-Law Equality Characterizations (`cond P S = cond Q S`) -/

section SubdomainEquality

/-- Nonnegativity of Euclidean `α`-energy subdomain functional (`0 < α`, `α < 2`). -/
theorem subdomainGenEnergy_alpha_nonneg {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {S : Set (EuclideanSpace ℝ (Fin d))} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPS : P S ≠ 0) (hQS : Q S ≠ 0)
    (hP : Integrable (fun x ↦ ‖x‖ ^ α) P) (hQ : Integrable (fun y ↦ ‖y‖ ^ α) Q) :
    0 ≤ subdomainGenEnergy (fun x y ↦ ‖x - y‖ ^ α) S P Q := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQS
  rw [subdomainGenEnergy_eq_genEnergyDist_cond, ← alphaEnergyDist_eq_genEnergyDist]
  exact alphaEnergyDist_nonneg hα0 hα2
    (hP.restrict.smul_measure (ENNReal.inv_ne_top.mpr hPS))
    (hQ.restrict.smul_measure (ENNReal.inv_ne_top.mpr hQS))

/-- **Strict equality characterization for Euclidean `α`-energy on a subdomain** (`0 < α < 2`):
`subdomainGenEnergy (fun x y ↦ ‖x - y‖ ^ α) S P Q = 0` holds if and only if `P` and `Q` have
identical conditional distributions on `S` (`ProbabilityTheory.cond P S =
ProbabilityTheory.cond Q S`). -/
theorem subdomainGenEnergy_alpha_eq_zero_iff {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {S : Set (EuclideanSpace ℝ (Fin d))} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPS : P S ≠ 0) (hQS : Q S ≠ 0)
    (hP : Integrable (fun x ↦ ‖x‖ ^ α) P) (hQ : Integrable (fun y ↦ ‖y‖ ^ α) Q) :
    subdomainGenEnergy (fun x y ↦ ‖x - y‖ ^ α) S P Q = 0 ↔
      ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQS
  rw [subdomainGenEnergy_eq_genEnergyDist_cond, ← alphaEnergyDist_eq_genEnergyDist]
  exact alphaEnergyDist_eq_zero_iff hα0 hα2
    (hP.restrict.smul_measure (ENNReal.inv_ne_top.mpr hPS))
    (hQ.restrict.smul_measure (ENNReal.inv_ne_top.mpr hQS))

/-- At `α = 2`, the Euclidean subdomain functional reduces to `2 * ‖E[X | S] - E[Y | S]‖ ^ 2`. -/
theorem subdomainGenEnergy_two_eq {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPS : P S ≠ 0) (hQS : Q S ≠ 0)
    (hP : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ : Integrable (fun y ↦ ‖y‖ ^ 2) Q) :
    subdomainGenEnergy (fun x y ↦ ‖x - y‖ ^ (2 : ℝ)) S P Q =
      2 * ‖∫ x, x ∂(ProbabilityTheory.cond P S) - ∫ y, y ∂(ProbabilityTheory.cond Q S)‖ ^ 2 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQS
  rw [subdomainGenEnergy_eq_genEnergyDist_cond, ← alphaEnergyDist_eq_genEnergyDist]
  exact alphaEnergyDist_two_eq
    (hP.restrict.smul_measure (ENNReal.inv_ne_top.mpr hPS))
    (hQ.restrict.smul_measure (ENNReal.inv_ne_top.mpr hQS))

/-- At `α = 2`, `subdomainGenEnergy` vanishes iff the conditional means on `S` agree. -/
theorem subdomainGenEnergy_two_eq_zero_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPS : P S ≠ 0) (hQS : Q S ≠ 0)
    (hP : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ : Integrable (fun y ↦ ‖y‖ ^ 2) Q) :
    subdomainGenEnergy (fun x y ↦ ‖x - y‖ ^ (2 : ℝ)) S P Q = 0 ↔
      ∫ x, x ∂(ProbabilityTheory.cond P S) = ∫ y, y ∂(ProbabilityTheory.cond Q S) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQS
  rw [subdomainGenEnergy_eq_genEnergyDist_cond, ← alphaEnergyDist_eq_genEnergyDist]
  exact alphaEnergyDist_two_eq_zero_iff
    (hP.restrict.smul_measure (ENNReal.inv_ne_top.mpr hPS))
    (hQ.restrict.smul_measure (ENNReal.inv_ne_top.mpr hQS))

/-- Nonnegativity of 1D real `α`-energy subdomain functional (`0 < α`, `α < 2`). -/
theorem realSubdomainAlphaEnergy_nonneg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {S : Set ℝ}
    {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPS : P S ≠ 0) (hQS : Q S ≠ 0)
    (hP : Integrable (fun x ↦ |x| ^ α) P) (hQ : Integrable (fun y ↦ |y| ^ α) Q) :
    0 ≤ subdomainGenEnergy (fun x y : ℝ ↦ |x - y| ^ α) S P Q := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQS
  rw [subdomainGenEnergy_eq_genEnergyDist_cond, ← realAlphaEnergyDist_eq_genEnergyDist]
  exact realAlphaEnergyDist_nonneg hα0 hα2
    (hP.restrict.smul_measure (ENNReal.inv_ne_top.mpr hPS))
    (hQ.restrict.smul_measure (ENNReal.inv_ne_top.mpr hQS))

/-- **Strict equality characterization for 1D `α`-energy on a subdomain** (`0 < α < 2`):
`subdomainGenEnergy (fun x y ↦ |x - y| ^ α) S P Q = 0 ↔
ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S`. -/
theorem realSubdomainAlphaEnergy_eq_zero_iff {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {S : Set ℝ}
    {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPS : P S ≠ 0) (hQS : Q S ≠ 0)
    (hP : Integrable (fun x ↦ |x| ^ α) P) (hQ : Integrable (fun y ↦ |y| ^ α) Q) :
    subdomainGenEnergy (fun x y : ℝ ↦ |x - y| ^ α) S P Q = 0 ↔
      ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQS
  rw [subdomainGenEnergy_eq_genEnergyDist_cond, ← realAlphaEnergyDist_eq_genEnergyDist]
  exact realAlphaEnergyDist_eq_zero_iff hα0 hα2
    (hP.restrict.smul_measure (ENNReal.inv_ne_top.mpr hPS))
    (hQ.restrict.smul_measure (ENNReal.inv_ne_top.mpr hQS))

/-- Exact kernel MMD bridge: for `γ = -K`, `subdomainGenEnergy (-K) S P Q` coincides with
`mmdSq K (ProbabilityTheory.cond P S) (ProbabilityTheory.cond Q S)`. -/
theorem subdomainGenEnergy_neg_kernel_eq_mmdSq_cond {A : Type*} [MeasurableSpace A]
    (K : A → A → ℝ) (S : Set A) (P Q : Measure A) :
    subdomainGenEnergy (fun x y ↦ -K x y) S P Q =
      mmdSq K (ProbabilityTheory.cond P S) (ProbabilityTheory.cond Q S) := by
  have hneg : ∀ (μ ν : Measure A),
      (∫ x, ∫ y, -K x y ∂ν ∂μ) = -(∫ x, ∫ y, K x y ∂ν ∂μ) := fun μ ν ↦ by
    simp_rw [integral_neg]
  rw [subdomainGenEnergy_eq_genEnergyDist_cond, genEnergyDist_def, mmdSq_def,
    hneg, hneg, hneg]
  ring

/-- Nonnegativity of `subdomainGenEnergy (-K) S P Q` for any bounded continuous
positive-semidefinite kernel `K`. -/
theorem subdomainMmd_nonneg {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {K : A → A → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) {C : ℝ} (hbound : ∀ x, K x x ≤ C) {S : Set A}
    {P Q : Measure A} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPS : P S ≠ 0) (hQS : Q S ≠ 0) :
    0 ≤ subdomainGenEnergy (fun x y ↦ -K x y) S P Q := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQS
  rw [subdomainGenEnergy_neg_kernel_eq_mmdSq_cond]
  exact mmdSq_nonneg_of_posSemidef_of_bounded hK hKc hbound
    (ProbabilityTheory.cond P S) (ProbabilityTheory.cond Q S)

/-- **Equality characterization for characteristic kernels on a subdomain**:
`subdomainGenEnergy (-K) S P Q = 0` holds if and only if
`ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S`. -/
theorem subdomainMmd_eq_zero_iff {A : Type*} [MeasurableSpace A] {K : A → A → ℝ}
    (hK : IsCharacteristicKernel K) {S : Set A} {P Q : Measure A}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPS : P S ≠ 0) (hQS : Q S ≠ 0) :
    subdomainGenEnergy (fun x y ↦ -K x y) S P Q = 0 ↔
      ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S := by
  have hP_prob : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have hQ_prob : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQS
  rw [subdomainGenEnergy_neg_kernel_eq_mmdSq_cond]
  exact (isCharacteristicKernel_iff.mp hK).2 _ _ hP_prob hQ_prob

end SubdomainEquality

/-! ### 4. Standing-Assumption-Compliant Counterexamples -/

section ErrataWitnesses

/-- Continuous symmetric nonnegative diagonal-zero function on `ℝ × ℝ` agreeing with `|x - y|` on
`(-∞, 1] × (-∞, 1]` (and bounded by `17` on `[0, ∞) × [0, ∞)`), yet failing conditional negative
definiteness on `(0, ∞)` and on `ℝ`:
$$\gamma(x, y) = |\min(x, 1) - \min(y, 1)| +
  \bigl(\min(\max(x - 1, 0), 2) - \min(\max(y - 1, 0), 2)\bigr)^4.$$ -/
def subdomainCounterexampleGamma (x y : ℝ) : ℝ :=
  |min x 1 - min y 1| + (min (max (x - 1) 0) 2 - min (max (y - 1) 0) 2) ^ 4

theorem subdomainCounterexampleGamma_def (x y : ℝ) :
    subdomainCounterexampleGamma x y =
      |min x 1 - min y 1| + (min (max (x - 1) 0) 2 - min (max (y - 1) 0) 2) ^ 4 := by rfl

@[simp, grind =]
theorem subdomainCounterexampleGamma_self (x : ℝ) : subdomainCounterexampleGamma x x = 0 := by
  simp [subdomainCounterexampleGamma_def]

theorem subdomainCounterexampleGamma_symm (x y : ℝ) :
    subdomainCounterexampleGamma x y = subdomainCounterexampleGamma y x := by
  rw [subdomainCounterexampleGamma_def, subdomainCounterexampleGamma_def, abs_sub_comm]
  ring

theorem subdomainCounterexampleGamma_nonneg (x y : ℝ) :
    0 ≤ subdomainCounterexampleGamma x y := by
  rw [subdomainCounterexampleGamma_def]
  positivity

theorem continuous_subdomainCounterexampleGamma :
    Continuous (Function.uncurry subdomainCounterexampleGamma) := by
  change Continuous (fun p : ℝ × ℝ ↦
    |min p.1 1 - min p.2 1| + (min (max (p.1 - 1) 0) 2 - min (max (p.2 - 1) 0) 2) ^ 4)
  fun_prop

theorem subdomainCounterexampleGamma_eq_abs_sub_of_le_one {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    subdomainCounterexampleGamma x y = |x - y| := by
  rw [subdomainCounterexampleGamma_def, min_eq_left hx, min_eq_left hy,
    max_eq_right (by linarith : x - 1 ≤ 0), max_eq_right (by linarith : y - 1 ≤ 0)]
  norm_num

theorem subdomainCounterexampleGamma_le_seventeen {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    subdomainCounterexampleGamma x y ≤ 17 := by
  rw [subdomainCounterexampleGamma_def]
  have h1 : |min x 1 - min y 1| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [le_min hx zero_le_one, min_le_right y 1]
    · linarith [min_le_right x 1, le_min hy zero_le_one]
  have hu0 : 0 ≤ min (max (x - 1) 0) 2 := le_min (le_max_right _ _) zero_le_two
  have hu2 : min (max (x - 1) 0) 2 ≤ 2 := min_le_right _ _
  have hv0 : 0 ≤ min (max (y - 1) 0) 2 := le_min (le_max_right _ _) zero_le_two
  have hv2 : min (max (y - 1) 0) 2 ≤ 2 := min_le_right _ _
  have hdiff_abs : |min (max (x - 1) 0) 2 - min (max (y - 1) 0) 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : (min (max (x - 1) 0) 2 - min (max (y - 1) 0) 2) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |min (max (x - 1) 0) 2 - min (max (y - 1) 0) 2| ≤ |2| by
      simpa using hdiff_abs)
    nlinarith
  nlinarith [sq_nonneg (min (max (x - 1) 0) 2 - min (max (y - 1) 0) 2)]

/-- `subdomainCounterexampleGamma` fails `IsCondNegDefOn (Set.Ioi 0)` (witnessed on `x = ![1, 2, 3]`
in `(0, ∞)` with zero-sum weights `c = ![1, -2, 1]`, where the quadratic form equals `24 > 0`). -/
theorem not_isCondNegDefOn_Ioi_subdomainCounterexampleGamma :
    ¬ IsCondNegDefOn (Set.Ioi (0 : ℝ)) subdomainCounterexampleGamma := by
  intro hcnd
  let x : Fin 3 → ℝ := ![1, 2, 3]
  let c : Fin 3 → ℝ := ![1, -2, 1]
  have hx : ∀ i : Fin 3, x i ∈ Set.Ioi (0 : ℝ) := fun i ↦ by
    fin_cases i <;> norm_num [x]
  have hc : ∑ i : Fin 3, c i = 0 := by
    rw [Fin.sum_univ_three]; norm_num [c]
  have hle := hcnd.2 3 x c hx hc
  have hval : (∑ i : Fin 3, ∑ j : Fin 3, c i * c j * subdomainCounterexampleGamma (x i) (x j)) =
      24 := by
    simp only [Fin.sum_univ_three, x, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, subdomainCounterexampleGamma_def]
    norm_num
  linarith

/-- `subdomainCounterexampleGamma` is not globally conditionally negative definite on `ℝ`. -/
theorem not_isConditionallyNegDef_subdomainCounterexampleGamma :
    ¬ TauCeti.IsConditionallyNegDef subdomainCounterexampleGamma :=
  fun h ↦ not_isCondNegDefOn_Ioi_subdomainCounterexampleGamma
    (isCondNegDefOn_of_isConditionallyNegDef h (Set.Ioi 0))

private lemma isStrictlyCondNegDefOn_Ioc_subdomainCounterexampleGamma :
    IsStrictlyCondNegDefOn (Set.Ioc (0 : ℝ) 1) subdomainCounterexampleGamma := by
  have h1 := isStrictlyCondNegDef_norm_sub_rpow (d := 1) zero_lt_one one_lt_two
  obtain ⟨_, hq⟩ := isStrictlyCondNegDef_iff.mp h1
  refine ⟨fun x _ y _ ↦ subdomainCounterexampleGamma_symm x y, fun n x hx hinj c hc0 hc ↦ ?_⟩
  let y : Fin n → EuclideanSpace ℝ (Fin 1) := fun i ↦ euclideanFinOneEquiv.symm (x i)
  have hy_inj : Function.Injective y := fun i j hij ↦
    hinj (by simpa [y] using congrArg euclideanFinOneEquiv hij)
  have hlt := hq n y hy_inj c hc0 hc
  refine hlt.trans_eq' (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [subdomainCounterexampleGamma_eq_abs_sub_of_le_one (hx i).2 (hx j).2]
  have hn : ‖y i - y j‖ ^ (1 : ℝ) = |x i - x j| := by
    rw [Real.rpow_one]
    change ‖euclideanFinOneEquiv.symm (x i) - euclideanFinOneEquiv.symm (x j)‖ = |x i - x j|
    rw [← map_sub, euclideanFinOneEquiv.symm.norm_map, Real.norm_eq_abs]
  rw [hn]

private lemma subdomainGenEnergy_Ioc_subdomainCounterexampleGamma (P Q : Measure ℝ) :
    subdomainGenEnergy subdomainCounterexampleGamma (Set.Ioc (0 : ℝ) 1) P Q =
      subdomainGenEnergy (fun x y : ℝ ↦ |x - y| ^ (1 : ℝ)) (Set.Ioc (0 : ℝ) 1) P Q := by
  have hpair : ∀ μ ν : Measure ℝ,
      (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1,
          subdomainCounterexampleGamma x y ∂ν ∂μ) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1, |x - y| ^ (1 : ℝ) ∂ν ∂μ :=
    fun μ ν ↦ setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
        rw [subdomainCounterexampleGamma_eq_abs_sub_of_le_one hx.2 hy.2, Real.rpow_one]
  rw [subdomainGenEnergy_def, subdomainGenEnergy_def, hpair P Q, hpair P P, hpair Q Q]

private lemma integrable_abs_cond_Ioc {P : Measure ℝ} [IsFiniteMeasure P]
    (hPS : P (Set.Ioc (0 : ℝ) 1) ≠ 0) :
    Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) (ProbabilityTheory.cond P (Set.Ioc (0 : ℝ) 1)) := by
  let S := Set.Ioc (0 : ℝ) 1
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P S) := cond_isProbabilityMeasure hPS
  have hcompl : (ProbabilityTheory.cond P S) Sᶜ = 0 := by
    rw [cond_apply measurableSet_Ioc P Sᶜ, Set.inter_compl_self, measure_empty, mul_zero]
  have hae : ∀ᵐ x ∂(ProbabilityTheory.cond P S), x ∈ S := ae_iff.mpr hcompl
  refine Integrable.of_bound
    ((continuous_abs.rpow_const fun _ ↦ Or.inr zero_le_one).aestronglyMeasurable) 1
    (hae.mono fun x hx ↦ ?_)
  rw [Real.rpow_one, Real.norm_of_nonneg (abs_nonneg x), abs_of_pos hx.1]
  exact hx.2

/-- **Counterexample 1 (`exists_not_isCondNegDefOn_Ioi_of_subdomainGenEnergy_nonneg_Ioc`)**:
on the positive half-line `Set.Ioi (0 : ℝ)` with proper subdomain `S = Set.Ioc (0 : ℝ) 1`, there
exists a continuous, symmetric, nonnegative, diagonal-zero function `γ : ℝ → ℝ → ℝ` (uniformly
bounded on `[0, ∞) × [0, ∞)`, hence integrable under every positive-support probability law) such
that `0 ≤ subdomainGenEnergy γ S P Q` and `(subdomainGenEnergy γ S P Q = 0 ↔ cond P S = cond Q S)`
hold for **all** probability measures `P, Q` with `P S ≠ 0` and `Q S ≠ 0`, yet `γ` is neither
conditionally negative definite on `Set.Ioi 0` nor on `ℝ`. -/
theorem exists_not_isCondNegDefOn_Ioi_of_subdomainGenEnergy_nonneg_Ioc :
    ∃ γ : ℝ → ℝ → ℝ,
      Continuous (Function.uncurry γ) ∧
      (∀ x y, γ x y = γ y x) ∧
      (∀ x, γ x x = 0) ∧
      (∀ x y, 0 ≤ γ x y) ∧
      (∀ x ≥ 0, ∀ y ≥ 0, γ x y ≤ 17) ∧
      IsStrictlyCondNegDefOn (Set.Ioc 0 1) γ ∧
      IsCondNegDefOn (Set.Ioc 0 1) γ ∧
      (∀ (P Q : Measure ℝ), IsProbabilityMeasure P → IsProbabilityMeasure Q →
        P (Set.Ioc 0 1) ≠ 0 → Q (Set.Ioc 0 1) ≠ 0 →
        0 ≤ subdomainGenEnergy γ (Set.Ioc 0 1) P Q ∧
          (subdomainGenEnergy γ (Set.Ioc 0 1) P Q = 0 ↔
            ProbabilityTheory.cond P (Set.Ioc 0 1) = ProbabilityTheory.cond Q (Set.Ioc 0 1))) ∧
      ¬ IsCondNegDefOn (Set.Ioi 0) γ ∧
      ¬ TauCeti.IsConditionallyNegDef γ := by
  refine ⟨subdomainCounterexampleGamma, continuous_subdomainCounterexampleGamma,
    subdomainCounterexampleGamma_symm, subdomainCounterexampleGamma_self,
    subdomainCounterexampleGamma_nonneg,
    fun x hx y hy ↦ subdomainCounterexampleGamma_le_seventeen hx hy,
    isStrictlyCondNegDefOn_Ioc_subdomainCounterexampleGamma,
    isStrictlyCondNegDefOn_Ioc_subdomainCounterexampleGamma.isCondNegDefOn,
    fun P Q hP hQ hPS hQS ↦ ?_,
    not_isCondNegDefOn_Ioi_subdomainCounterexampleGamma,
    not_isConditionallyNegDef_subdomainCounterexampleGamma⟩
  have _ := hP; have _ := hQ
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P (Set.Ioc 0 1)) :=
    cond_isProbabilityMeasure hPS
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond Q (Set.Ioc 0 1)) :=
    cond_isProbabilityMeasure hQS
  have hP1 := integrable_abs_cond_Ioc hPS
  have hQ1 := integrable_abs_cond_Ioc hQS
  rw [subdomainGenEnergy_Ioc_subdomainCounterexampleGamma,
    subdomainGenEnergy_eq_genEnergyDist_cond, ← realAlphaEnergyDist_eq_genEnergyDist]
  exact ⟨realAlphaEnergyDist_nonneg zero_lt_one one_lt_two hP1 hQ1,
    realAlphaEnergyDist_eq_zero_iff zero_lt_one one_lt_two hP1 hQ1⟩

/-- **Counterexample 2
(`exists_fixedPair_posSupport_subdomainGenEnergy_nonneg_not_isCondNegDefOn`)**:
for a fixed pair of distinct atomless positive-support probability measures `P ≠ Q` on `(0, ∞)`
with finite second moments (`Uniform(0, 1)` and `Uniform(0, 1/2)`), there exists a continuous
symmetric nonnegative diagonal-zero function `γ` integrable on `P × Q`, `P × P`, `Q × Q` such that
`0 < subdomainGenEnergy γ (Set.Ioi 0) P Q` (in particular `≥ 0`), yet
`¬ IsCondNegDefOn (Set.Ioi 0) γ`. -/
theorem exists_fixedPair_posSupport_subdomainGenEnergy_nonneg_not_isCondNegDefOn :
    ∃ (P Q : Measure ℝ) (γ : ℝ → ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      NullSingletonClass P ∧ NullSingletonClass Q ∧
      P (Set.Iic 0) = 0 ∧ Q (Set.Iic 0) = 0 ∧
      P (Set.Ioi 0) ≠ 0 ∧ Q (Set.Ioi 0) ≠ 0 ∧
      Integrable (fun x : ℝ ↦ x ^ 2) P ∧ Integrable (fun y : ℝ ↦ y ^ 2) Q ∧
      Continuous (Function.uncurry γ) ∧ (∀ x y, γ x y = γ y x) ∧
      Integrable (Function.uncurry γ) (P.prod Q) ∧
      Integrable (Function.uncurry γ) (P.prod P) ∧
      Integrable (Function.uncurry γ) (Q.prod Q) ∧
      P ≠ Q ∧
      0 < subdomainGenEnergy γ (Set.Ioi 0) P Q ∧
      ¬ IsCondNegDefOn (Set.Ioi 0) γ := by
  let P := TauCeti.Probability.uniformMeasure 0 1
  let Q := TauCeti.Probability.uniformMeasure 0 (1 / 2)
  have _ : IsProbabilityMeasure P := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    zero_lt_one
  have _ : IsProbabilityMeasure Q := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have hP_Iic : P (Set.Iic 0) = 0 := uniformMeasure_zero_Iic_zero 1
  have hQ_Iic : Q (Set.Iic 0) = 0 := uniformMeasure_zero_Iic_zero (1 / 2)
  have hIoi_one : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Iic 0) = 0 →
      μ (Set.Ioi 0) = 1 ∧ ProbabilityTheory.cond μ (Set.Ioi 0) = μ := fun μ _ h0 ↦ by
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    have hμ1 : μ (Set.Ioi 0) = 1 := by
      have hu : μ (Set.Ioi 0) + μ (Set.Ioi 0)ᶜ = 1 := by
        rw [← measure_union disjoint_compl_right measurableSet_Ioi.compl,
          Set.union_compl_self, measure_univ]
      simpa [hcompl, h0] using hu
    refine ⟨hμ1, Measure.ext fun t ht ↦ ?_⟩
    rw [cond_apply measurableSet_Ioi μ t, hμ1, inv_one, one_mul]
    have hdiff : t = (Set.Ioi (0 : ℝ) ∩ t) ∪ (Set.Iic 0 ∩ t) := by
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
      exact ⟨fun hz ↦ (lt_or_ge 0 z).imp (fun h ↦ ⟨h, hz⟩) (fun h ↦ ⟨h, hz⟩),
        fun h ↦ h.elim And.right And.right⟩
    have hd : Disjoint (Set.Ioi (0 : ℝ) ∩ t) (Set.Iic 0 ∩ t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.1
    have hnull : μ (Set.Iic 0 ∩ t) = 0 := measure_mono_null Set.inter_subset_left h0
    conv_rhs => rw [hdiff, measure_union hd (measurableSet_Iic.inter ht), hnull, add_zero]
  obtain ⟨hPS1, hP_cond⟩ := hIoi_one P hP_Iic
  obtain ⟨hQS1, hQ_cond⟩ := hIoi_one Q hQ_Iic
  have hint_prod : ∀ (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      μ₁ (Set.Iic 0) = 0 → μ₂ (Set.Iic 0) = 0 →
      Integrable (Function.uncurry subdomainCounterexampleGamma) (μ₁.prod μ₂) :=
    fun μ₁ μ₂ _ _ h1 h2 ↦ by
      have hc : (μ₁.prod μ₂) ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ) = 0 := by
        have hsub : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ ⊆
            (Set.Iic 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic 0) := fun p hp ↦ by
          rw [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
          exact hp.imp (fun ha ↦ ⟨not_lt.mp ha, Set.mem_univ _⟩)
            (fun hb ↦ ⟨Set.mem_univ _, not_lt.mp hb⟩)
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · rw [Measure.prod_prod, h1, zero_mul]
        · rw [Measure.prod_prod, h2, mul_zero]
      refine Integrable.of_bound continuous_subdomainCounterexampleGamma.aestronglyMeasurable 17
        ((ae_iff.mpr hc).mono fun p ⟨hp1, hp2⟩ ↦ ?_)
      rw [Function.uncurry, Real.norm_of_nonneg (subdomainCounterexampleGamma_nonneg p.1 p.2)]
      exact subdomainCounterexampleGamma_le_seventeen hp1.le hp2.le
  have hPQ_ne : P ≠ Q := fun hPQ ↦ by
    have hm := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) hPQ
    have hPm : ∫ x, x ∂P = 1 / 2 := integral_id_uniformMeasure_zero_one
    have hQm : ∫ y, y ∂Q = 1 / 4 := by
      have h0 := TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 1 / 2)
      norm_num at h0
      exact h0
    linarith
  have hae_le1 : ∀ {b : ℝ}, b ≤ 1 → ∀ᵐ x ∂(TauCeti.Probability.uniformMeasure 0 b), x ≤ 1 :=
    fun {b} hb ↦ by
      rw [ae_iff, TauCeti.Probability.uniformMeasure_apply]
      have hempty : {x : ℝ | ¬ x ≤ 1} ∩ Set.Ioc 0 b = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, _, hxb⟩ ↦ hx1 (hxb.trans hb)
      rw [hempty, measure_empty, mul_zero]
  have hpair_eq : ∀ {b₁ b₂ : ℝ} (hb₁ : b₁ ≤ 1) (hb₂ : b₂ ≤ 1),
      (∫ x, ∫ y, subdomainCounterexampleGamma x y
        ∂(TauCeti.Probability.uniformMeasure 0 b₂)
        ∂(TauCeti.Probability.uniformMeasure 0 b₁)) =
      ∫ x, ∫ y, |x - y| ^ (1 : ℝ)
        ∂(TauCeti.Probability.uniformMeasure 0 b₂)
        ∂(TauCeti.Probability.uniformMeasure 0 b₁) := fun hb₁ hb₂ ↦
    integral_congr_ae ((hae_le1 hb₁).mono fun x hx ↦
      integral_congr_ae ((hae_le1 hb₂).mono fun y hy ↦ by
        dsimp only
        rw [subdomainCounterexampleGamma_eq_abs_sub_of_le_one hx hy, Real.rpow_one]))
  have hP1 : Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) P := by
    refine Integrable.of_bound
      ((continuous_abs.rpow_const fun _ ↦ Or.inr zero_le_one).aestronglyMeasurable) 1 ?_
    filter_upwards [hae_le1 le_rfl,
      ae_iff.mpr (by simpa [Set.compl_Ioi] using hP_Iic : P (Set.Ioi 0)ᶜ = 0)] with x hx1 hx0
    rw [Real.rpow_one, Real.norm_of_nonneg (abs_nonneg x), abs_of_pos hx0]
    exact hx1
  have hQ1 : Integrable (fun y : ℝ ↦ |y| ^ (1 : ℝ)) Q := by
    refine Integrable.of_bound
      ((continuous_abs.rpow_const fun _ ↦ Or.inr zero_le_one).aestronglyMeasurable) 1 ?_
    filter_upwards [hae_le1 (by norm_num : (1 / 2 : ℝ) ≤ 1),
      ae_iff.mpr (by simpa [Set.compl_Ioi] using hQ_Iic : Q (Set.Ioi 0)ᶜ = 0)] with y hy1 hy0
    rw [Real.rpow_one, Real.norm_of_nonneg (abs_nonneg y), abs_of_pos hy0]
    exact hy1
  have hE_eq : subdomainGenEnergy subdomainCounterexampleGamma (Set.Ioi 0) P Q =
      realAlphaEnergyDist 1 P Q := by
    rw [subdomainGenEnergy_eq_genEnergyDist_cond, hP_cond, hQ_cond, genEnergyDist_def,
      realAlphaEnergyDist_def, hpair_eq le_rfl (by norm_num), hpair_eq le_rfl le_rfl,
      hpair_eq (by norm_num) (by norm_num)]
  have hE_pos : 0 < subdomainGenEnergy subdomainCounterexampleGamma (Set.Ioi 0) P Q := by
    rw [hE_eq]
    exact lt_of_le_of_ne (realAlphaEnergyDist_nonneg zero_lt_one one_lt_two hP1 hQ1)
      (Ne.symm (mt (realAlphaEnergyDist_eq_zero_iff zero_lt_one one_lt_two hP1 hQ1).mp hPQ_ne))
  exact ⟨P, Q, subdomainCounterexampleGamma, inferInstance, inferInstance,
    nullSingletonClass_uniformMeasure 0 1, nullSingletonClass_uniformMeasure 0 (1 / 2),
    hP_Iic, hQ_Iic, by rw [hPS1]; exact one_ne_zero, by rw [hQS1]; exact one_ne_zero,
    integrable_sq_uniformMeasure 0 1, integrable_sq_uniformMeasure 0 (1 / 2),
    continuous_subdomainCounterexampleGamma, subdomainCounterexampleGamma_symm,
    hint_prod P Q hP_Iic hQ_Iic, hint_prod P P hP_Iic hP_Iic, hint_prod Q Q hQ_Iic hQ_Iic,
    hPQ_ne, hE_pos, not_isCondNegDefOn_Ioi_subdomainCounterexampleGamma⟩

/-- **Counterexample 3 (`exists_posSupport_cond_eq_restrict_ne`)**:
on `(0, ∞)` with measurable subdomain `S = Set.Ioc (0 : ℝ) 1`, the atomless positive-support
probability laws `P = Uniform(0, 2)` and `Q = Uniform(0, 4)` have finite second moments,
`subdomainGenEnergy (fun x y ↦ |x - y|) S P Q = 0`, and identical conditional laws
`ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S`, while `P.real S = 1 / 2 ≠ 1 / 4 =
Q.real S` and `P.restrict S ≠ Q.restrict S`. -/
theorem exists_posSupport_cond_eq_restrict_ne :
    ∃ (P Q : Measure ℝ) (S : Set ℝ),
      MeasurableSet S ∧ S ⊆ Set.Ioi 0 ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      NullSingletonClass P ∧ NullSingletonClass Q ∧
      P (Set.Iic 0) = 0 ∧ Q (Set.Iic 0) = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ 2) P ∧ Integrable (fun y : ℝ ↦ y ^ 2) Q ∧
      P.real S = 1 / 2 ∧ Q.real S = 1 / 4 ∧
      ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S ∧
      subdomainGenEnergy (fun x y : ℝ ↦ |x - y|) S P Q = 0 ∧
      P.restrict S ≠ Q.restrict S ∧ P ≠ Q := by
  let P := TauCeti.Probability.uniformMeasure 0 2
  let Q := TauCeti.Probability.uniformMeasure 0 4
  let S := Set.Ioc (0 : ℝ) 1
  have _ : IsProbabilityMeasure P := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    zero_lt_two
  have _ : IsProbabilityMeasure Q := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have hrestrict_unif : ∀ {b : ℝ} (hb : 1 ≤ b),
      (TauCeti.Probability.uniformMeasure 0 b).restrict S =
        (ENNReal.ofReal b)⁻¹ • volume.restrict S ∧
      (TauCeti.Probability.uniformMeasure 0 b) S = (ENNReal.ofReal b)⁻¹ := fun {b} hb ↦ by
    have hinter : Set.Ioc (0 : ℝ) b ∩ S = S :=
      Set.inter_eq_right.mpr fun x hx ↦ ⟨hx.1, hx.2.trans hb⟩
    have hr : (TauCeti.Probability.uniformMeasure 0 b).restrict S =
        (ENNReal.ofReal b)⁻¹ • volume.restrict S := by
      rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, Measure.restrict_smul,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm, hinter]
    have hm : (TauCeti.Probability.uniformMeasure 0 b) S = (ENNReal.ofReal b)⁻¹ := by
      rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, smul_apply,
        Measure.restrict_apply measurableSet_Ioc, Set.inter_comm, hinter, Real.volume_Ioc,
        sub_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one]
    exact ⟨hr, hm⟩
  obtain ⟨hPr, hPm⟩ := hrestrict_unif (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨hQr, hQm⟩ := hrestrict_unif (by norm_num : (1 : ℝ) ≤ 4)
  have hPreal : P.real S = 1 / 2 := by
    rw [measureReal_def, hPm, ENNReal.toReal_inv, ENNReal.toReal_ofReal zero_le_two]
    norm_num
  have hQreal : Q.real S = 1 / 4 := by
    rw [measureReal_def, hQm, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hPcond : ProbabilityTheory.cond P S = volume.restrict S := by
    rw [ProbabilityTheory.cond, hPm, hPr, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr zero_lt_two).ne'),
      one_smul]
  have hQcond : ProbabilityTheory.cond Q S = volume.restrict S := by
    rw [ProbabilityTheory.cond, hQm, hQr, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by norm_num)).ne'),
      one_smul]
  have hcond_eq : ProbabilityTheory.cond P S = ProbabilityTheory.cond Q S :=
    hPcond.trans hQcond.symm
  have hE0 : subdomainGenEnergy (fun x y : ℝ ↦ |x - y|) S P Q = 0 := by
    rw [subdomainGenEnergy_eq_genEnergyDist_cond, hcond_eq, genEnergyDist_self]
  have hrest_ne : P.restrict S ≠ Q.restrict S := fun h ↦ by
    have hu := congrArg (fun μ : Measure ℝ ↦ μ.real Set.univ) h
    simp only [measureReal_restrict_apply_univ, hPreal, hQreal] at hu
    norm_num at hu
  have hPQ_ne : P ≠ Q := fun h ↦ hrest_ne (by rw [h])
  exact ⟨P, Q, S, measurableSet_Ioc, Set.Ioc_subset_Ioi_self, inferInstance, inferInstance,
    nullSingletonClass_uniformMeasure 0 2, nullSingletonClass_uniformMeasure 0 4,
    uniformMeasure_zero_Iic_zero 2, uniformMeasure_zero_Iic_zero 4,
    integrable_sq_uniformMeasure 0 2, integrable_sq_uniformMeasure 0 4,
    hPreal, hQreal, hcond_eq, hE0, hrest_ne, hPQ_ne⟩

end ErrataWitnesses

end Papers.arxiv_1901_00833
