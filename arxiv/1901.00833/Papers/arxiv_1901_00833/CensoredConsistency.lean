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

public import Papers.arxiv_1901_00833.CensoredPermutationTest
public import Papers.arxiv_1901_00833.KaplanMeierTwoSample

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Consistency in Probability of Censored Energy-Distance and Kernel MMD Statistics

Convergence in probability of two-sample right-censored Kaplan–Meier $V$-statistics toward their
unnormalized restricted subdistribution limits (Section 5.1, Eqs. 23–24) and of weight-normalized
two-sample Kaplan–Meier $U$-statistics toward the normalized conditional-law discrepancies
(Section 5.3.2, Theorem 2, Eqs. 32–35), together with the atomless subdistribution CDF formula and
a standing-assumption-compliant counterexample to the literal sign order printed in Eqs. (34)–(35),
proved in Lean under standard Lean axioms for Marcos Matabuena, *"Energy distance and kernel mean
embedding for two sample survival test"*, `arXiv:1901.00833v1`.

## Main declarations

- `Papers.arxiv_1901_00833.rpow_abs_sub_le_add`,
  `Papers.arxiv_1901_00833.integrable_rpow_abs_censoredLimitMeasure_of_integrable`,
  `Papers.arxiv_1901_00833.integrable_rpow_abs_censoredLimitMeasure_of_endpoint_coe`: additive
  power envelope $|x - y|^\alpha \le 2^\alpha |x|^\alpha + 2^\alpha |y|^\alpha$ ($\alpha > 0$) and
  $\alpha$-moment integrability on `censoredLimitMeasure`.
- `Papers.arxiv_1901_00833.tendstoInMeasure_censoredEnergyVStat`,
  `Papers.arxiv_1901_00833.tendstoInMeasure_censoredMmdVStat`: convergence in probability along
  `atTop ×ˢ atTop` of `censoredEnergyVStat` and `censoredMmdVStat` toward
  `unnormalizedCensoredEnergy` and `unnormalizedCensoredMmd`.
- `Papers.arxiv_1901_00833.normalizedCensoredEnergy`,
  `Papers.arxiv_1901_00833.normalizedCensoredMmd`,
  `Papers.arxiv_1901_00833.normalizedCensoredEnergy_eq_limitMeasure_ratios`,
  `Papers.arxiv_1901_00833.normalizedCensoredMmd_eq_limitMeasure_ratios`: normalized population
  censored $\alpha$-energy and kernel MMD discrepancies on `censoredCondMeasure` and their explicit
  subdistribution ratio representations.
- `Papers.arxiv_1901_00833.literalEq34CensoredMmd`,
  `Papers.arxiv_1901_00833.literalEq34CensoredMmd_eq_neg_normalizedCensoredMmd`,
  `Papers.arxiv_1901_00833.exists_posSupport_literalEq34CensoredMmd_neg`: exact negation relation
  for the literal sign order printed in Eqs. (34)–(35) and a positive-support atomless
  counterexample making the literal expression strictly negative.
- `Papers.arxiv_1901_00833.censoredSubdist_eq_of_nullSingleton`: atomless piecewise identity
  $P'(x) = P(\min(x, \tau))$ when $\tau_{P, Q} = \tau \in \mathbb{R}$.
- `Papers.arxiv_1901_00833.tendstoInMeasure_censoredEnergyUStat`,
  `Papers.arxiv_1901_00833.tendstoInMeasure_censoredMmdUStat`: convergence in probability along
  `atTop ×ˢ atTop` of `censoredEnergyUStat` and `censoredMmdUStat` toward
  `normalizedCensoredEnergy` and `normalizedCensoredMmd`.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`):
- Section 5.1, lines 907–915 (Eqs. 23–24): `tendstoInMeasure_censoredEnergyVStat`,
  `tendstoInMeasure_censoredEnergyVStat_of_integrable`, `tendstoInMeasure_censoredMmdVStat`,
  `tendstoInMeasure_censoredMmdVStat_of_bounded`.
- Section 5.3.2, lines 1292–1377 (Theorem 2, Eqs. 32–35, lines 1316–1332, 1354) and lines
  1407–1410 (Eq. 37): `normalizedCensoredEnergy`, `normalizedCensoredMmd`,
  `normalizedCensoredEnergy_eq_limitMeasure_ratios`, `normalizedCensoredMmd_eq_limitMeasure_ratios`,
  `censoredSubdist_eq_of_nullSingleton`, `censoredSubdist_eq_cdf_of_endpoint_top`,
  `tendstoInMeasure_censoredEnergyUStat`, `tendstoInMeasure_censoredEnergyUStat_of_integrable`,
  `tendstoInMeasure_censoredMmdUStat`, `tendstoInMeasure_censoredMmdUStat_of_bounded`.

## Formalization notes

- Section 5.3.2, Theorem 2, lines 1303–1306 (Eqs. 34–35): the limiting normalized MMD expression
  prints $2 \cdot \text{cross} - \text{group}_0 - \text{group}_1$, which equals the exact negative
  of the quadratic MMD limit of Eq. (26) (and contrasts with the sign order printed in the proof of
  Theorem 3 at lines 1407–1410, Eq. 37). `literalEq34CensoredMmd_eq_neg_normalizedCensoredMmd` and
  `exists_posSupport_literalEq34CensoredMmd_neg` establish the exact sign negation and exhibit a
  positive-support atomless model where the literal Eqs. (34)–(35) right-hand side is strictly
  negative; `normalizedCensoredMmd` and `tendstoInMeasure_censoredMmdUStat` formalize the repaired
  limit.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### 1. Fractional Power Envelope & `censoredLimitMeasure` Moment Helpers -/

section EnvelopeHelpers

/-- Joint continuity of $(x, y) \mapsto |x - y|^\alpha$ on $\mathbb{R} \times \mathbb{R}$ for
$\alpha > 0$. -/
theorem continuous_abs_sub_rpow {α : ℝ} (hα : 0 < α) :
    Continuous (Function.uncurry fun x y : ℝ ↦ |x - y| ^ α) :=
  (Real.continuous_rpow_const hα.le).comp
    (continuous_abs.comp (continuous_fst.sub continuous_snd))

/-- Additive fractional-power envelope
$|x - y|^\alpha \le 2^\alpha |x|^\alpha + 2^\alpha |y|^\alpha$ for all $\alpha > 0$ and
$x, y \in \mathbb{R}$. -/
theorem rpow_abs_sub_le_add {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    |x - y| ^ α ≤ 2 ^ α * |x| ^ α + 2 ^ α * |y| ^ α := by
  have hsub : |x - y| ≤ 2 * max |x| |y| := by
    have htri : |x - y| ≤ |x| + |y| := abs_sub x y
    rcases le_total |x| |y| with hxy | hyx
    · rw [max_eq_right hxy]; linarith
    · rw [max_eq_left hyx]; linarith
  have hmax_nn : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  calc |x - y| ^ α
      ≤ (2 * max |x| |y|) ^ α := Real.rpow_le_rpow (abs_nonneg _) hsub hα.le
    _ = 2 ^ α * (max |x| |y|) ^ α := Real.mul_rpow zero_le_two hmax_nn
    _ ≤ 2 ^ α * (|x| ^ α + |y| ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two α)
        rcases le_total |x| |y| with hxy | hyx
        · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg (abs_nonneg x) α]
        · rw [max_eq_left hyx]; linarith [Real.rpow_nonneg (abs_nonneg y) α]
    _ = 2 ^ α * |x| ^ α + 2 ^ α * |y| ^ α := by ring

/-- Restriction to `posObsSet P Q` preserves integrability of $x \mapsto |x|^\alpha$. -/
theorem integrable_rpow_abs_censoredLimitMeasure_of_integrable {P Q : Measure ℝ} {α : ℝ}
    (hP : Integrable (fun x : ℝ ↦ |x| ^ α) P) :
    Integrable (fun x : ℝ ↦ |x| ^ α) (censoredLimitMeasure P Q) := by
  rw [censoredLimitMeasure_def]
  exact hP.restrict

/-- When an atomless lifetime probability measure `P` supported on $(0, \infty)$ has a finite right
endpoint $\tau_{P, Q} = \tau$ under atomless censoring `Q`, $x \mapsto |x|^\alpha$ ($\alpha \ge 0$)
is automatically integrable on `censoredLimitMeasure P Q` without any global moment hypothesis on
`P`. -/
theorem integrable_rpow_abs_censoredLimitMeasure_of_endpoint_coe {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] {τ α : ℝ}
    (hP0 : P (Set.Iic 0) = 0) (hτ : censoredEndpoint P Q = (τ : EReal)) (hα : 0 ≤ α) :
    Integrable (fun x : ℝ ↦ |x| ^ α) (censoredLimitMeasure P Q) := by
  have hcont : Continuous (fun x : ℝ ↦ |x| ^ α) :=
    (Real.continuous_rpow_const hα).comp continuous_abs
  have hae_pos : ∀ᵐ x ∂P, 0 < x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext x; simp]
    exact hP0
  have hpos_eq : posObsSet P Q = Set.Iio τ := by
    ext x
    rw [mem_posObsSet_iff_lt_censoredEndpoint P Q x, hτ, EReal.coe_lt_coe_iff]
    rfl
  refine Integrable.of_bound hcont.aestronglyMeasurable (τ ^ α) ?_
  rw [censoredLimitMeasure_def, hpos_eq]
  filter_upwards [ae_restrict_of_ae hae_pos, ae_restrict_mem measurableSet_Iio] with x hx0 hxτ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) α), abs_of_pos hx0]
  exact Real.rpow_le_rpow hx0.le hxτ.le hα

private lemma abs_rpow_abs_sub_le_add {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    |(|x - y| ^ α)| ≤ 2 ^ α * |x| ^ α + 2 ^ α * |y| ^ α := by
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
  exact rpow_abs_sub_le_add hα x y

end EnvelopeHelpers

/-! ### 2. Convergence in Probability of Censored Kaplan–Meier $V$-Statistics -/

section CensoredVStatConsistency

/-- **Censored Energy $V$-Statistic Convergence in Probability**: for i.i.d. atomless right-censored
observations $(T_{0,i}, C_{0,i})$ under $(P_0, Q_0)$ and $(T_{1,j}, C_{1,j})$ under $(P_1, Q_1)$,
and any exponent $\alpha > 0$ with finite $\alpha$-moments on `censoredLimitMeasure P₀ Q₀` and
`censoredLimitMeasure P₁ Q₁`, `censoredEnergyVStat α` converges in probability along
`atTop ×ˢ atTop` to `unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁`. -/
theorem tendstoInMeasure_censoredEnergyVStat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    {α : ℝ} (hα : 0 < α)
    (hg₀ : Integrable (fun x : ℝ ↦ |x| ^ α) (censoredLimitMeasure P₀ Q₀))
    (hg₁ : Integrable (fun y : ℝ ↦ |y| ^ α) (censoredLimitMeasure P₁ Q₁)) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ censoredEnergyVStat α
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i : Fin p.1 ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j : Fin p.2 ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁) := by
  have hc := continuous_abs_sub_rpow hα
  have hcross := tendstoInMeasure_const_mul 2
    (tendstoInMeasure_twoSample_kmUStat hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁
      hc (hg₀.const_mul (2 ^ α)) (hg₁.const_mul (2 ^ α)) (abs_rpow_abs_sub_le_add hα))
  have hv₀ := tendstoInMeasure_vStat_kmUStat hIndep₀ hTC₀ hT₀ hC₀
    hc (hg₀.const_mul (2 ^ α)) (abs_rpow_abs_sub_le_add hα)
  have hv₁ := tendstoInMeasure_vStat_kmUStat hIndep₁ hTC₁ hT₁ hC₁
    hc (hg₁.const_mul (2 ^ α)) (abs_rpow_abs_sub_le_add hα)
  rw [unnormalizedCensoredEnergy_def, genEnergyDist_def]
  convert tendstoInMeasure_sub_const
    (tendstoInMeasure_sub_const hcross (hv₀.comp tendsto_fst)) (hv₁.comp tendsto_snd) using 2 with p
  ext ω; rw [censoredEnergyVStat_def]; rfl

/-- Corollary of `tendstoInMeasure_censoredEnergyVStat` under global $\alpha$-moment integrability
on `P₀` and `P₁`. -/
theorem tendstoInMeasure_censoredEnergyVStat_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    {α : ℝ} (hα : 0 < α)
    (hP₀ : Integrable (fun x : ℝ ↦ |x| ^ α) P₀) (hP₁ : Integrable (fun y : ℝ ↦ |y| ^ α) P₁) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ censoredEnergyVStat α
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i : Fin p.1 ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j : Fin p.2 ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ unnormalizedCensoredEnergy α P₀ Q₀ P₁ Q₁) :=
  tendstoInMeasure_censoredEnergyVStat hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁ hα
    (integrable_rpow_abs_censoredLimitMeasure_of_integrable hP₀)
    (integrable_rpow_abs_censoredLimitMeasure_of_integrable hP₁)

/-- **Censored Kernel MMD $V$-Statistic Convergence in Probability**: for i.i.d. atomless
right-censored observations $(T_{0,i}, C_{0,i})$ and $(T_{1,j}, C_{1,j})$ and any jointly continuous
kernel $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ dominated by $|K(x, y)| \le g(x) + g(y)$ with
`g` integrable on both `censoredLimitMeasure P₀ Q₀` and `censoredLimitMeasure P₁ Q₁`,
`censoredMmdVStat K` converges in probability along `atTop ×ˢ atTop` to
`unnormalizedCensoredMmd K P₀ Q₀ P₁ Q₁`. -/
theorem tendstoInMeasure_censoredMmdVStat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) {g : ℝ → ℝ}
    (hg₀ : Integrable g (censoredLimitMeasure P₀ Q₀))
    (hg₁ : Integrable g (censoredLimitMeasure P₁ Q₁)) (hle : ∀ x y, |K x y| ≤ g x + g y) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ censoredMmdVStat K
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i : Fin p.1 ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j : Fin p.2 ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ unnormalizedCensoredMmd K P₀ Q₀ P₁ Q₁) := by
  have hv₀ := tendstoInMeasure_vStat_kmUStat hIndep₀ hTC₀ hT₀ hC₀ hK hg₀ hle
  have hv₁ := tendstoInMeasure_vStat_kmUStat hIndep₁ hTC₁ hT₁ hC₁ hK hg₁ hle
  have hcross := tendstoInMeasure_const_mul 2
    (tendstoInMeasure_twoSample_kmUStat hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁ hK hg₀ hg₁ hle)
  rw [unnormalizedCensoredMmd_def, mmdSq_def]
  convert tendstoInMeasure_sub_const
    (tendstoInMeasure_add_const (hv₀.comp tendsto_fst) (hv₁.comp tendsto_snd)) hcross using 2 with p
  ext ω; rw [censoredMmdVStat_def]; rfl

/-- Bounded-kernel specialization of `tendstoInMeasure_censoredMmdVStat` when $|K(x, y)| \le B$. -/
theorem tendstoInMeasure_censoredMmdVStat_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ censoredMmdVStat K
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i : Fin p.1 ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j : Fin p.2 ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ unnormalizedCensoredMmd K P₀ Q₀ P₁ Q₁) := by
  have : IsProbabilityMeasure P₀ := (hT₀ 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure P₁ := (hT₁ 0).isProbabilityMeasure_iff.mp inferInstance
  exact tendstoInMeasure_censoredMmdVStat hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁ hK
    (g := fun _ ↦ max B 0) (integrable_const _) (integrable_const _)
    fun x y ↦ (hB x y).trans (by linarith [le_max_left B 0, le_max_right B 0])

end CensoredVStatConsistency

/-! ### 3. Normalized Population Discrepancies, Eqs. (34)–(35) Sign Note & $U$-Stat Limits -/

section NormalizedCensoredUStatConsistency

/-- Normalized population censored $\alpha$-energy discrepancy evaluated on the conditional
probability measures $P_0'' = \mathrm{censoredCondMeasure}(P_0, Q_0)$ and
$P_1'' = \mathrm{censoredCondMeasure}(P_1, Q_1)$. -/
noncomputable def normalizedCensoredEnergy (α : ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) : ℝ :=
  realAlphaEnergyDist α (censoredCondMeasure P₀ Q₀) (censoredCondMeasure P₁ Q₁)

/-- Definitional expansion of `normalizedCensoredEnergy`. -/
theorem normalizedCensoredEnergy_def (α : ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ =
      realAlphaEnergyDist α (censoredCondMeasure P₀ Q₀) (censoredCondMeasure P₁ Q₁) := by rfl

/-- `normalizedCensoredEnergy` vanishes when both groups share the same lifetime and censoring
laws. -/
@[simp, grind =]
theorem normalizedCensoredEnergy_self (α : ℝ) (P Q : Measure ℝ) :
    normalizedCensoredEnergy α P Q P Q = 0 := by
  simp [normalizedCensoredEnergy_def]

/-- Normalized population censored quadratic kernel MMD discrepancy evaluated on
`censoredCondMeasure P₀ Q₀` and `censoredCondMeasure P₁ Q₁`. -/
noncomputable def normalizedCensoredMmd (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) : ℝ :=
  mmdSq K (censoredCondMeasure P₀ Q₀) (censoredCondMeasure P₁ Q₁)

/-- Definitional expansion of `normalizedCensoredMmd`. -/
theorem normalizedCensoredMmd_def (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    normalizedCensoredMmd K P₀ Q₀ P₁ Q₁ =
      mmdSq K (censoredCondMeasure P₀ Q₀) (censoredCondMeasure P₁ Q₁) := by rfl

/-- `normalizedCensoredMmd` vanishes when both groups share the same lifetime and censoring laws. -/
@[simp, grind =]
theorem normalizedCensoredMmd_self (K : ℝ → ℝ → ℝ) (P Q : Measure ℝ) :
    normalizedCensoredMmd K P Q P Q = 0 := by
  simp [normalizedCensoredMmd_def]

private lemma integral_integral_one_censoredLimitMeasure (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    (∫ _x, ∫ _y, (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) =
      P₀.real (posObsSet P₀ Q₀) * P₁.real (posObsSet P₁ Q₁) := by
  rw [integral_const, smul_eq_mul, integral_const, smul_eq_mul, mul_one,
    censoredLimitMeasure_def, censoredLimitMeasure_def, measureReal_def, measureReal_def,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, ← measureReal_def, ← measureReal_def]

/-- Explicit subdistribution-integral ratio expansion of `normalizedCensoredEnergy`. -/
theorem normalizedCensoredEnergy_eq_limitMeasure_ratios (α : ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ =
      2 * ((∫ x, ∫ y, |x - y| ^ α ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) /
          (∫ _x, ∫ _y, (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀))) -
        (∫ x, ∫ x', |x - x'| ^ α ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) /
          (∫ _x, ∫ _x', (1 : ℝ) ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) -
        (∫ y, ∫ y', |y - y'| ^ α ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁)) /
          (∫ _y, ∫ _y', (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁)) := by
  rw [normalizedCensoredEnergy_def, realAlphaEnergyDist_def,
    integral_integral_censoredCondMeasure, integral_integral_censoredCondMeasure,
    integral_integral_censoredCondMeasure,
    integral_integral_one_censoredLimitMeasure,
    integral_integral_one_censoredLimitMeasure,
    integral_integral_one_censoredLimitMeasure]

/-- Explicit subdistribution-integral ratio expansion of `normalizedCensoredMmd`. -/
theorem normalizedCensoredMmd_eq_limitMeasure_ratios (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    normalizedCensoredMmd K P₀ Q₀ P₁ Q₁ =
      (∫ x, ∫ x', K x x' ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) /
          (∫ _x, ∫ _x', (1 : ℝ) ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) +
        (∫ y, ∫ y', K y y' ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁)) /
          (∫ _y, ∫ _y', (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁)) -
        2 * ((∫ x, ∫ y, K x y ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) /
          (∫ _x, ∫ _y, (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀))) := by
  rw [normalizedCensoredMmd_def, mmdSq_def,
    integral_integral_censoredCondMeasure, integral_integral_censoredCondMeasure,
    integral_integral_censoredCondMeasure,
    integral_integral_one_censoredLimitMeasure,
    integral_integral_one_censoredLimitMeasure,
    integral_integral_one_censoredLimitMeasure]

/-- Two-sample symmetry of `normalizedCensoredEnergy` under finite $\alpha$-moments ($\alpha > 0$)
on `censoredLimitMeasure P₀ Q₀` and `censoredLimitMeasure P₁ Q₁`. -/
theorem normalizedCensoredEnergy_symm {α : ℝ} (hα : 0 < α)
    {P₀ Q₀ P₁ Q₁ : Measure ℝ} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    (hg₀ : Integrable (fun x : ℝ ↦ |x| ^ α) (censoredLimitMeasure P₀ Q₀))
    (hg₁ : Integrable (fun y : ℝ ↦ |y| ^ α) (censoredLimitMeasure P₁ Q₁)) :
    normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ = normalizedCensoredEnergy α P₁ Q₁ P₀ Q₀ := by
  have hint := integrable_uncurry_censoredLimitMeasure_of_le_add (continuous_abs_sub_rpow hα)
    (hg₀.const_mul (2 ^ α)) (hg₁.const_mul (2 ^ α)) (abs_rpow_abs_sub_le_add hα)
  have hswap : (∫ x, ∫ y, |x - y| ^ α
        ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) =
      ∫ y, ∫ x, |y - x| ^ α ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₁ Q₁) := by
    rw [integral_integral_swap hint]
    exact integral_congr_ae (ae_of_all _ fun y ↦
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [abs_sub_comm]))
  rw [normalizedCensoredEnergy_eq_limitMeasure_ratios,
    normalizedCensoredEnergy_eq_limitMeasure_ratios,
    integral_integral_one_censoredLimitMeasure P₀ Q₀ P₁ Q₁,
    integral_integral_one_censoredLimitMeasure P₁ Q₁ P₀ Q₀, hswap]
  ring

/-- Two-sample symmetry of `normalizedCensoredMmd` for a symmetric kernel `K` integrable on
`(censoredLimitMeasure P₀ Q₀).prod (censoredLimitMeasure P₁ Q₁)`. -/
theorem normalizedCensoredMmd_symm {K : ℝ → ℝ → ℝ} (hK_symm : ∀ x y, K x y = K y x)
    {P₀ Q₀ P₁ Q₁ : Measure ℝ} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    (hK_int : Integrable (Function.uncurry K)
      ((censoredLimitMeasure P₀ Q₀).prod (censoredLimitMeasure P₁ Q₁))) :
    normalizedCensoredMmd K P₀ Q₀ P₁ Q₁ = normalizedCensoredMmd K P₁ Q₁ P₀ Q₀ := by
  have hswap : (∫ x, ∫ y, K x y ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) =
      ∫ y, ∫ x, K y x ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₁ Q₁) := by
    rw [integral_integral_swap hK_int]
    exact integral_congr_ae (ae_of_all _ fun y ↦
      integral_congr_ae (ae_of_all _ fun x ↦ hK_symm x y))
  rw [normalizedCensoredMmd_eq_limitMeasure_ratios, normalizedCensoredMmd_eq_limitMeasure_ratios,
    integral_integral_one_censoredLimitMeasure P₀ Q₀ P₁ Q₁,
    integral_integral_one_censoredLimitMeasure P₁ Q₁ P₀ Q₀, hswap]
  ring

/-- Sign-inverted MMD ratio expression $2 \cdot \text{cross} - \text{group}_0 - \text{group}_1$ on
`censoredLimitMeasure` (matching the literal sign order in compiled Eqs. (34)–(35)). -/
noncomputable def literalEq34CensoredMmd (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) : ℝ :=
  2 * ((∫ x, ∫ y, K x y ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) /
      (∫ _x, ∫ _y, (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀))) -
    (∫ x, ∫ x', K x x' ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) /
      (∫ _x, ∫ _x', (1 : ℝ) ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) -
    (∫ y, ∫ y', K y y' ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁)) /
      (∫ _y, ∫ _y', (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁))

/-- Definitional expansion of `literalEq34CensoredMmd`. -/
theorem literalEq34CensoredMmd_def (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    literalEq34CensoredMmd K P₀ Q₀ P₁ Q₁ =
      2 * ((∫ x, ∫ y, K x y ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) /
          (∫ _x, ∫ _y, (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀))) -
        (∫ x, ∫ x', K x x' ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) /
          (∫ _x, ∫ _x', (1 : ℝ) ∂(censoredLimitMeasure P₀ Q₀) ∂(censoredLimitMeasure P₀ Q₀)) -
        (∫ y, ∫ y', K y y' ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁)) /
          (∫ _y, ∫ _y', (1 : ℝ) ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₁ Q₁)) := by
  rfl

/-- Exact negation relation: `literalEq34CensoredMmd` equals `-normalizedCensoredMmd`. -/
theorem literalEq34CensoredMmd_eq_neg_normalizedCensoredMmd
    (K : ℝ → ℝ → ℝ) (P₀ Q₀ P₁ Q₁ : Measure ℝ) :
    literalEq34CensoredMmd K P₀ Q₀ P₁ Q₁ = -normalizedCensoredMmd K P₀ Q₀ P₁ Q₁ := by
  rw [literalEq34CensoredMmd_def, normalizedCensoredMmd_eq_limitMeasure_ratios]
  ring

/-- Standing-assumption-compliant sign-inversion witness: for atomless positive-support exponential
laws $P_0 = \mathrm{Exp}(1)$, $P_1 = \mathrm{Exp}(2)$, and $Q_0 = Q_1 = \mathrm{Exp}(1/2)$ with the
characteristic Laplacian kernel `laplacianKernel 1`, `normalizedCensoredMmd > 0` whereas
`literalEq34CensoredMmd < 0`. -/
theorem exists_posSupport_literalEq34CensoredMmd_neg :
    ∃ P₀ P₁ Q₀ Q₁ : Measure ℝ,
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsProbabilityMeasure Q₀ ∧ IsProbabilityMeasure Q₁ ∧
      NullSingletonClass P₀ ∧ NullSingletonClass P₁ ∧
      NullSingletonClass Q₀ ∧ NullSingletonClass Q₁ ∧
      P₀ (Set.Iic 0) = 0 ∧ P₁ (Set.Iic 0) = 0 ∧
      Q₀ (Set.Iic 0) = 0 ∧ Q₁ (Set.Iic 0) = 0 ∧ P₀ ≠ P₁ ∧
      0 < normalizedCensoredMmd (laplacianKernel 1) P₀ Q₀ P₁ Q₁ ∧
      literalEq34CensoredMmd (laplacianKernel 1) P₀ Q₀ P₁ Q₁ < 0 := by
  let P₀ : Measure ℝ := expMeasure 1
  let P₁ : Measure ℝ := expMeasure 2
  let Q : Measure ℝ := expMeasure (1 / 2)
  have hP₀_prob : IsProbabilityMeasure P₀ := isProbabilityMeasure_expMeasure one_pos
  have hP₁_prob : IsProbabilityMeasure P₁ := isProbabilityMeasure_expMeasure two_pos
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure (by norm_num)
  have hpos₀ : posObsSet P₀ Q = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ mem_posObsSet_iff.mpr
      ⟨survivalFun_expMeasure_pos one_pos x, survivalFun_expMeasure_pos (by norm_num) x⟩
  have hpos₁ : posObsSet P₁ Q = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ mem_posObsSet_iff.mpr
      ⟨survivalFun_expMeasure_pos two_pos x, survivalFun_expMeasure_pos (by norm_num) x⟩
  have hcond₀ : censoredCondMeasure P₀ Q = P₀ := by
    rw [censoredCondMeasure_def, hpos₀, ProbabilityTheory.cond_univ]
  have hcond₁ : censoredCondMeasure P₁ Q = P₁ := by
    rw [censoredCondMeasure_def, hpos₁, ProbabilityTheory.cond_univ]
  have hne : P₀ ≠ P₁ := expMeasure_one_ne_of_ne (by norm_num : (2 : ℝ) ≠ 1)
  have hmmd_nn : 0 ≤ mmdSq (laplacianKernel 1) P₀ P₁ :=
    mmdSq_nonneg_of_posSemidef_of_bounded (posSemidef_laplacianKernel zero_le_one)
      (continuous_laplacianKernel 1) (fun x ↦ laplacianKernel_le_one zero_le_one x x) P₀ P₁
  have hmmd_ne : mmdSq (laplacianKernel 1) P₀ P₁ ≠ 0 :=
    mt ((isCharacteristicKernel_iff.mp (isCharacteristicKernel_laplacianKernel one_pos)).2
      P₀ P₁ hP₀_prob hP₁_prob).mp hne
  have hmmd_pos : 0 < normalizedCensoredMmd (laplacianKernel 1) P₀ Q P₁ Q := by
    rw [normalizedCensoredMmd_def, hcond₀, hcond₁]
    exact lt_of_le_of_ne hmmd_nn hmmd_ne.symm
  refine ⟨P₀, P₁, Q, Q, hP₀_prob, hP₁_prob, hQ_prob, hQ_prob,
    inferInstance, inferInstance, inferInstance, inferInstance,
    expMeasure_Iic_zero 1, expMeasure_Iic_zero 2,
    expMeasure_Iic_zero (1 / 2), expMeasure_Iic_zero (1 / 2), hne, hmmd_pos, ?_⟩
  rw [literalEq34CensoredMmd_eq_neg_normalizedCensoredMmd]
  linarith

/-- Under atomless probability measures `P` and `Q` with finite right endpoint $\tau_{P, Q} = \tau$,
the cumulative subdistribution function satisfies $P'(x) = P(x)$ for $x < \tau$ and
$P'(x) = P(\tau)$ for $x \ge \tau$, equivalently $P'(x) = P(\min(x, \tau))$. -/
theorem censoredSubdist_eq_of_nullSingleton (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] {τ : ℝ}
    (hτ : censoredEndpoint P Q = (τ : EReal)) (x : ℝ) :
    censoredSubdist P Q x = (if x < τ then cdf P x else cdf P τ) ∧
      censoredSubdist P Q x = cdf P (min x τ) := by
  have hleftLim : leftLim (cdf P) τ = cdf P τ := by
    have hIic : Set.Iic τ = Set.Iio τ ∪ {τ} := by ext y; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint (Set.Iio τ) {τ} := Set.disjoint_singleton_right.mpr (lt_irrefl τ)
    have hsing : P.real {τ} = 0 := by rw [measureReal_def, measure_singleton τ, ENNReal.toReal_zero]
    rw [Measure.leftLim_cdf, cdf_eq_real, hIic,
      measureReal_union hdisj (MeasurableSet.singleton τ), hsing, add_zero]
  split_ifs with hlt
  · have he : censoredSubdist P Q x = cdf P x :=
      censoredSubdist_eq_cdf_of_lt P Q (hτ ▸ EReal.coe_lt_coe_iff.mpr hlt)
    rw [he, min_eq_left hlt.le]
    exact ⟨rfl, rfl⟩
  · have hge : τ ≤ x := not_lt.mp hlt
    have he : censoredSubdist P Q x = cdf P τ :=
      (censoredSubdist_eq_leftLim_cdf_of_ge P Q hτ hge).trans hleftLim
    rw [he, min_eq_right hge]
    exact ⟨rfl, rfl⟩

/-- When $\tau_{P, Q} = \infty$ under atomless probability measures `P` and `Q`,
`censoredSubdist P Q x = cdf P x` for every $x \in \mathbb{R}$. -/
theorem censoredSubdist_eq_cdf_of_endpoint_top (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q]
    (hτ : censoredEndpoint P Q = ⊤) (x : ℝ) :
    censoredSubdist P Q x = cdf P x :=
  censoredSubdist_eq_cdf_of_lt P Q (hτ ▸ EReal.coe_lt_top x)

/-- **Normalized Censored Energy $U$-Statistic Consistency in Probability**: for i.i.d. atomless
right-censored observations $(T_{0,i}, C_{0,i})$ under $(P_0, Q_0)$ and $(T_{1,j}, C_{1,j})$ under
$(P_1, Q_1)$ with positive observable mass in both groups and finite $\alpha$-moments ($\alpha > 0$)
on `censoredLimitMeasure P₀ Q₀` and `censoredLimitMeasure P₁ Q₁`, `censoredEnergyUStat α` converges
in probability along `atTop ×ˢ atTop` to `normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁`. -/
theorem tendstoInMeasure_censoredEnergyUStat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁))
    {α : ℝ} (hα : 0 < α)
    (hg₀ : Integrable (fun x : ℝ ↦ |x| ^ α) (censoredLimitMeasure P₀ Q₀))
    (hg₁ : Integrable (fun y : ℝ ↦ |y| ^ α) (censoredLimitMeasure P₁ Q₁)) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ censoredEnergyUStat α
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i : Fin p.1 ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j : Fin p.2 ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁) := by
  have hc := continuous_abs_sub_rpow hα
  have hcross := tendstoInMeasure_const_mul 2
    (tendstoInMeasure_normalized_twoSample_kmUStat_cond hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁
      hpos₀ hpos₁ hc (hg₀.const_mul (2 ^ α)) (hg₁.const_mul (2 ^ α)) (abs_rpow_abs_sub_le_add hα))
  have hu₀ := tendstoInMeasure_normalized_offDiag_kmUStat_cond hIndep₀ hTC₀ hT₀ hC₀ hpos₀
    hc (hg₀.const_mul (2 ^ α)) (abs_rpow_abs_sub_le_add hα)
  have hu₁ := tendstoInMeasure_normalized_offDiag_kmUStat_cond hIndep₁ hTC₁ hT₁ hC₁ hpos₁
    hc (hg₁.const_mul (2 ^ α)) (abs_rpow_abs_sub_le_add hα)
  rw [normalizedCensoredEnergy_def, realAlphaEnergyDist_def]
  convert tendstoInMeasure_sub_const
    (tendstoInMeasure_sub_const hcross (hu₀.comp tendsto_fst)) (hu₁.comp tendsto_snd) using 2 with p
  ext ω; rw [censoredEnergyUStat_def]; rfl

/-- Corollary of `tendstoInMeasure_censoredEnergyUStat` under global $\alpha$-moment integrability
on `P₀` and `P₁`. -/
theorem tendstoInMeasure_censoredEnergyUStat_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁))
    {α : ℝ} (hα : 0 < α)
    (hP₀ : Integrable (fun x : ℝ ↦ |x| ^ α) P₀) (hP₁ : Integrable (fun y : ℝ ↦ |y| ^ α) P₁) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ censoredEnergyUStat α
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i : Fin p.1 ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j : Fin p.2 ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁) :=
  tendstoInMeasure_censoredEnergyUStat hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁ hpos₀ hpos₁ hα
    (integrable_rpow_abs_censoredLimitMeasure_of_integrable hP₀)
    (integrable_rpow_abs_censoredLimitMeasure_of_integrable hP₁)

/-- **Normalized Censored Kernel MMD $U$-Statistic Consistency in Probability**: for i.i.d. atomless
right-censored observations $(T_{0,i}, C_{0,i})$ and $(T_{1,j}, C_{1,j})$ with positive observable
mass in both groups and any jointly continuous kernel $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
dominated by $|K(x, y)| \le g(x) + g(y)$ with `g` integrable on both `censoredLimitMeasure P₀ Q₀`
and `censoredLimitMeasure P₁ Q₁`, `censoredMmdUStat K` converges in probability along
`atTop ×ˢ atTop` to `normalizedCensoredMmd K P₀ Q₀ P₁ Q₁`. -/
theorem tendstoInMeasure_censoredMmdUStat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁))
    {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) {g : ℝ → ℝ}
    (hg₀ : Integrable g (censoredLimitMeasure P₀ Q₀))
    (hg₁ : Integrable g (censoredLimitMeasure P₁ Q₁)) (hle : ∀ x y, |K x y| ≤ g x + g y) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ censoredMmdUStat K
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i : Fin p.1 ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j : Fin p.2 ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ normalizedCensoredMmd K P₀ Q₀ P₁ Q₁) := by
  have hu₀ := tendstoInMeasure_normalized_offDiag_kmUStat_cond hIndep₀ hTC₀ hT₀ hC₀ hpos₀
    hK hg₀ hle
  have hu₁ := tendstoInMeasure_normalized_offDiag_kmUStat_cond hIndep₁ hTC₁ hT₁ hC₁ hpos₁
    hK hg₁ hle
  have hcross := tendstoInMeasure_const_mul 2
    (tendstoInMeasure_normalized_twoSample_kmUStat_cond hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁
      hpos₀ hpos₁ hK hg₀ hg₁ hle)
  rw [normalizedCensoredMmd_def, mmdSq_def]
  convert tendstoInMeasure_sub_const
    (tendstoInMeasure_add_const (hu₀.comp tendsto_fst) (hu₁.comp tendsto_snd)) hcross using 2 with p
  ext ω; rw [censoredMmdUStat_def]; rfl

/-- Bounded-kernel specialization of `tendstoInMeasure_censoredMmdUStat` when $|K(x, y)| \le B$. -/
theorem tendstoInMeasure_censoredMmdUStat_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
    (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ)
    (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ)
    (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ)
    (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁))
    {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B) :
    TendstoInMeasure μ
      (fun p : ℕ × ℕ ↦ fun ω ↦ censoredMmdUStat K
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i : Fin p.1 ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j : Fin p.2 ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop)
      (fun _ ↦ normalizedCensoredMmd K P₀ Q₀ P₁ Q₁) := by
  have : IsProbabilityMeasure P₀ := (hT₀ 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure P₁ := (hT₁ 0).isProbabilityMeasure_iff.mp inferInstance
  exact tendstoInMeasure_censoredMmdUStat hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁ hpos₀ hpos₁ hK
    (g := fun _ ↦ max B 0) (integrable_const _) (integrable_const _)
    fun x y ↦ (hB x y).trans (by linarith [le_max_left B 0, le_max_right B 0])

end NormalizedCensoredUStatConsistency

end Papers.arxiv_1901_00833
