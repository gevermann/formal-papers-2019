module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, "Finite-Sample Concentration
   of the Multinomial in Relative Entropy", arXiv:1904.02291 (v4),
   https://arxiv.org/abs/1904.02291, DOI: https://doi.org/10.1109/TIT.2020.2996134. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_1904_02291.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.Moments.OrliczCondExp
import PaperLib.Probability.Moments.SubexponentialMoments
import Papers.arxiv_1904_02291.MultinomialReduction
import Papers.arxiv_1904_02291.MultinomialWilks

/-!
# Uniform Subexponential Moment Bounds and Asymptotic Moments of Empirical Multinomial KL

Formalization of Sections III and IV.B (Theorems III.2 and III.3, Remark 4, and immediate
corollaries) of Rohit Agrawal, *Finite-Sample Concentration of the Multinomial in Relative
Entropy* (`arXiv:1904.02291v4`, under standard Lean axioms).

## Main declarations

* `tendsto_integral_of_tendstoInDistribution_of_bdd_rpow` and
  `tendsto_integral_of_tendstoInDistribution_of_bdd_sq`: Convergence of expectations under
  convergence in distribution given a uniform $L^p$ ($p > 1$) or $L^2$ moment bound.
* `integral_likelihoodRatioStat_pow_le` and `integral_sub_likelihoodRatioStat_pow_le`:
  Finite-sample $m$-th moment bounds for $2 n V_{n,k,P}$ and its centered version
  (Theorem III.2).
* `chiSquaredMeasure_moments_and_mgf_eq`: Exact moments and MGFs of $\chi^2_d$ ($d > 0$).
* `tendsto_moments_and_mgf_likelihoodRatioStat`: Convergence of raw/central moments and MGFs
  ($s \in [0, 1/2)$) of $2 n V_{n,k,P}$ to $\chi^2_{k-1}$ (Theorem III.3).
* `tendsto_variance_likelihoodRatioStat`, `uniformSimplex`, and
  `tendsto_integral_mul_empiricalKLDiv_uniformSimplex`: Variance limit $2(k-1)$ (Remark 4) and
  uniform mean limit $(k-1)/2$ (Section IV.B).
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02291

local instance instIsProbMultinomialAsymptotic {ι : Type*} [Fintype ι] (n : ℕ)
    (P : StdSimplex NNReal ι) : IsProbabilityMeasure (multinomialMeasure n P) :=
  isProbabilityMeasure_multinomialMeasure n P

/-! ### Uniform integrability and weak convergence of expectations -/

section UniformIntegrability

private noncomputable def clampReal (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma clampReal_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampReal R x = x := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rw [clampReal, min_eq_right hhi, max_eq_right hlo]

private lemma abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampReal R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma continuous_clampReal (R : ℝ) : Continuous (clampReal R) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_sub_clampReal_le_rpow_div {R p : ℝ} (hR : 0 < R) (hp : 1 < p) (x : ℝ) :
    |x - clampReal R x| ≤ |x| ^ p / R ^ (p - 1) := by
  rcases le_or_gt |x| R with hx | hx
  · rw [clampReal_eq_self hx, sub_self, abs_zero]
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (Real.rpow_nonneg hR.le _)
  · have hself : |x - clampReal R x| ≤ |x| := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx ⊢
        rw [clampReal, min_eq_left hx.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos hx0] at hx ⊢
        rw [clampReal, min_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
    have h1 := Real.one_le_rpow ((one_le_div hR).mpr hx.le) (sub_nonneg.mpr hp.le)
    calc |x - clampReal R x| ≤ |x| := hself
      _ ≤ |x| * (|x| / R) ^ (p - 1) := by simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
      _ = (|x| ^ (1 : ℝ) * |x| ^ (p - 1)) / R ^ (p - 1) := by
          rw [Real.div_rpow (abs_nonneg x) hR.le, Real.rpow_one]; ring
      _ = |x| ^ p / R ^ (p - 1) := by
          rw [← Real.rpow_add (hR.trans hx), show (1 : ℝ) + (p - 1) = p by ring]

private lemma integrable_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hXm : AEStronglyMeasurable X μ) (hint : Integrable (fun ω ↦ |X ω| ^ p) μ) :
    Integrable X μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono hXm (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg zero_le_one
    (Real.rpow_nonneg (abs_nonneg _) p))]
  rcases le_or_gt |X ω| 1 with hx | hx
  · exact hx.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p))
  · have hpow : |X ω| ≤ |X ω| ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hp.le
    exact hpow.trans (le_add_of_nonneg_left zero_le_one)

private lemma abs_integral_sub_clampReal_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {g : Ω → ℝ} {p R B : ℝ} (hR : 0 < R) (hp : 1 < p)
    (hg_int : Integrable g ν) (hg_pow : Integrable (fun ω ↦ |g ω| ^ p) ν)
    (hg_bdd : ∫ ω, |g ω| ^ p ∂ν ≤ B) :
    |∫ ω, g ω ∂ν - ∫ ω, clampReal R (g ω) ∂ν| ≤ B / R ^ (p - 1) := by
  have hclamp : Integrable (fun ω ↦ clampReal R (g ω)) ν :=
    Integrable.of_bound ((continuous_clampReal R).comp_aestronglyMeasurable
      hg_int.aestronglyMeasurable) R (ae_of_all _ fun ω ↦ by
        simpa only [Real.norm_eq_abs] using abs_clampReal_le hR.le (g ω))
  rw [← integral_sub hg_int hclamp]
  calc |∫ ω, (g ω - clampReal R (g ω)) ∂ν|
      ≤ ∫ ω, |g ω - clampReal R (g ω)| ∂ν := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ g ω - clampReal R (g ω))
    _ ≤ ∫ ω, |g ω| ^ p / R ^ (p - 1) ∂ν :=
        integral_mono (hg_int.sub hclamp).abs (hg_pow.div_const _)
          (fun ω ↦ abs_sub_clampReal_le_rpow_div hR hp (g ω))
    _ ≤ B / R ^ (p - 1) := by
        rw [integral_div]; exact div_le_div_of_nonneg_right hg_bdd (Real.rpow_nonneg hR.le _)

/-- Convergence of expectations under convergence in distribution given a uniform $L^p$ bound
with $p > 1$. -/
theorem tendsto_integral_of_tendstoInDistribution_of_bdd_rpow
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {p : ℝ} (hp : 1 < p)
    (hXZ : TendstoInDistribution X atTop Z μ μ')
    (hint : ∀ n, Integrable (fun ω ↦ |X n ω| ^ p) (μ n))
    (hbdd : ∃ B : ℝ, ∀ n, ∫ ω, |X n ω| ^ p ∂μ n ≤ B) :
    Integrable Z μ' ∧ Tendsto (fun n ↦ ∫ ω, X n ω ∂μ n) atTop (𝓝 (∫ ω', Z ω' ∂μ')) := by
  rcases hbdd with ⟨B, hB⟩
  have hB_nn : 0 ≤ B :=
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p).trans (hB 0)
  have hX_int (n : ℕ) : Integrable (X n) (μ n) :=
    integrable_of_integrable_abs_rpow hp (hXZ.forall_aemeasurable n).aestronglyMeasurable (hint n)
  let φ : ℕ → BoundedContinuousFunction ℝ ℝ := fun K ↦
    { toFun := fun x ↦ (min ((K : ℝ) + 1) |x|) ^ p
      continuous_toFun :=
        (continuous_const.min continuous_abs).rpow_const fun _ ↦ Or.inr (by linarith)
      map_bounded' := ⟨((K : ℝ) + 1) ^ p, fun x y ↦ by
        have hx0 : 0 ≤ min ((K : ℝ) + 1) |x| := le_min (by positivity) (abs_nonneg x)
        have hy0 : 0 ≤ min ((K : ℝ) + 1) |y| := le_min (by positivity) (abs_nonneg y)
        have hx1 := Real.rpow_le_rpow hx0 (min_le_left ((K : ℝ) + 1) |x|) (by linarith : 0 ≤ p)
        have hy1 := Real.rpow_le_rpow hy0 (min_le_left ((K : ℝ) + 1) |y|) (by linarith : 0 ≤ p)
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [Real.rpow_nonneg hx0 p], by linarith [Real.rpow_nonneg hy0 p]⟩⟩ }
  have hφ_bdd (K : ℕ) (x : ℝ) : ‖φ K x‖ ≤ ((K : ℝ) + 1) ^ p := by
    have hx0 : 0 ≤ min ((K : ℝ) + 1) |x| := le_min (by positivity) (abs_nonneg x)
    dsimp only [φ, BoundedContinuousFunction.coe_mk]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 p)]
    exact Real.rpow_le_rpow hx0 (min_le_left _ _) (by linarith)
  have hφ_int_Z (K : ℕ) : ∫ ω', φ K (Z ω') ∂μ' ≤ B := by
    refine le_of_tendsto ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hXZ.forall_aemeasurable hXZ.aemeasurable_limit).mp hXZ (φ K))
        (Eventually.of_forall fun n ↦ ?_)
    have hint_K : Integrable (fun ω ↦ φ K (X n ω)) (μ n) := Integrable.of_bound
      ((φ K).continuous.measurable.comp_aemeasurable
        (hXZ.forall_aemeasurable n)).aestronglyMeasurable (((K : ℝ) + 1) ^ p)
      (ae_of_all _ fun _ ↦ hφ_bdd K _)
    exact (integral_mono hint_K (hint n) fun ω ↦ Real.rpow_le_rpow
      (le_min (by positivity) (abs_nonneg _)) (min_le_right _ _) (by linarith)).trans (hB n)
  have hlin_Z : ∫⁻ ω', ENNReal.ofReal (|Z ω'| ^ p) ∂μ' ≤ ENNReal.ofReal B := by
    have hsup_eq : ∀ ω' : Ω',
        ENNReal.ofReal (|Z ω'| ^ p) = ⨆ K : ℕ, ENNReal.ofReal (φ K (Z ω')) := fun ω' ↦ by
      refine le_antisymm ?_ (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (le_min (by positivity) (abs_nonneg _)) (min_le_right _ _) (by linarith)))
      obtain ⟨K, hK⟩ := exists_nat_ge |Z ω'|
      exact le_iSup_of_le K (le_of_eq (by simp [φ, min_eq_right (by linarith : |Z ω'| ≤ K + 1)]))
    have hmeas_seq : ∀ K : ℕ, AEMeasurable (fun ω' ↦ ENNReal.ofReal (φ K (Z ω'))) μ' :=
      fun K ↦ ((φ K).continuous.measurable.comp_aemeasurable
        hXZ.aemeasurable_limit).ennreal_ofReal
    have hmono : ∀ᵐ ω' ∂μ', Monotone fun K : ℕ ↦ ENNReal.ofReal (φ K (Z ω')) :=
      ae_of_all _ fun ω' K₁ K₂ hK ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (le_min (by positivity) (abs_nonneg _))
        (min_le_min (by exact_mod_cast Nat.add_le_add_right hK 1) le_rfl) (by linarith))
    simp_rw [hsup_eq]; rw [lintegral_iSup' hmeas_seq hmono]
    refine iSup_le fun K ↦ ?_
    have hint_K : Integrable (fun ω' ↦ φ K (Z ω')) μ' := Integrable.of_bound
      ((φ K).continuous.measurable.comp_aemeasurable
        hXZ.aemeasurable_limit).aestronglyMeasurable (((K : ℝ) + 1) ^ p)
      (ae_of_all _ fun _ ↦ hφ_bdd K _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_K
      (ae_of_all _ fun ω' ↦ Real.rpow_nonneg (le_min (by positivity) (abs_nonneg _)) p)]
    exact ENNReal.ofReal_le_ofReal (hφ_int_Z K)
  have hZ_pow_int : Integrable (fun ω' ↦ |Z ω'| ^ p) μ' :=
    ⟨((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp_aemeasurable
      hXZ.aemeasurable_limit).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω' ↦ Real.rpow_nonneg (abs_nonneg _) p)).mpr
        (hlin_Z.trans_lt ENNReal.ofReal_lt_top)⟩
  have hZ_pow_le : ∫ ω', |Z ω'| ^ p ∂μ' ≤ B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_pow_int
      (ae_of_all _ fun ω' ↦ Real.rpow_nonneg (abs_nonneg _) p)] at hlin_Z
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hlin_Z
  have hZ_int : Integrable Z μ' :=
    integrable_of_integrable_abs_rpow hp hXZ.aemeasurable_limit.aestronglyMeasurable hZ_pow_int
  refine ⟨hZ_int, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  let R : ℝ := max 1 (((3 * (B + 1)) / ε) ^ (1 / (p - 1)))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have htail_bound : B / R ^ (p - 1) < ε / 3 := by
    have hr := Real.rpow_le_rpow (by positivity)
      (le_max_right 1 (((3 * (B + 1)) / ε) ^ (1 / (p - 1)))) hp1_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1_pos.ne', Real.rpow_one] at hr
    have hR_pow_pos : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hR_pos _
    have hlt1 : (B + 1) / R ^ (p - 1) ≤ ε / 3 := by
      rw [div_le_iff₀ hR_pow_pos]; have := (div_le_iff₀ hε).mp hr; linarith
    exact (div_lt_div_of_pos_right (by linarith) hR_pow_pos).trans_le hlt1
  let ψ : BoundedContinuousFunction ℝ ℝ :=
    { toFun := clampReal R, continuous_toFun := continuous_clampReal R
      map_bounded' := ⟨2 * R, fun x y ↦ (Real.dist_eq _ _).trans_le <| (abs_sub _ _).trans
        (by linarith [abs_clampReal_le hR_pos.le x, abs_clampReal_le hR_pos.le y])⟩ }
  have hZ_tail : |∫ ω', clampReal R (Z ω') ∂μ' - ∫ ω', Z ω' ∂μ'| < ε / 3 := by
    rw [abs_sub_comm]
    exact (abs_integral_sub_clampReal_le hR_pos hp hZ_int hZ_pow_int hZ_pow_le).trans_lt htail_bound
  have hmid := Metric.tendsto_nhds.mp ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hXZ.forall_aemeasurable hXZ.aemeasurable_limit).mp hXZ ψ) (ε / 3) (by positivity)
  filter_upwards [hmid] with n hn
  have hX_tail :=
    (abs_integral_sub_clampReal_le hR_pos hp (hX_int n) (hint n) (hB n)).trans_lt htail_bound
  change |∫ ω, clampReal R (X n ω) ∂μ n - ∫ ω', clampReal R (Z ω') ∂μ'| < ε / 3 at hn
  have htri := (abs_sub_le (∫ ω, X n ω ∂μ n) (∫ ω, clampReal R (X n ω) ∂μ n)
    (∫ ω', Z ω' ∂μ')).trans (add_le_add le_rfl (abs_sub_le _ (∫ ω', clampReal R (Z ω') ∂μ') _))
  rw [Real.dist_eq]; linarith

/-- Convergence of expectations under convergence in distribution given a uniform $L^2$ bound. -/
theorem tendsto_integral_of_tendstoInDistribution_of_bdd_sq
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z μ μ')
    (hint : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) (μ n))
    (hbdd : ∃ B : ℝ, ∀ n, ∫ ω, X n ω ^ 2 ∂μ n ≤ B) :
    Integrable Z μ' ∧ Tendsto (fun n ↦ ∫ ω, X n ω ∂μ n) atTop (𝓝 (∫ ω', Z ω' ∂μ')) := by
  have hpow (n : ℕ) : (fun ω ↦ |X n ω| ^ (2 : ℝ)) = fun ω ↦ X n ω ^ 2 := by
    ext ω; rw [Real.rpow_two, sq_abs]
  exact tendsto_integral_of_tendstoInDistribution_of_bdd_rpow (p := 2) one_lt_two hXZ
    (fun n ↦ (hpow n).symm ▸ hint n)
    (let ⟨B, hB⟩ := hbdd; ⟨B, fun n ↦ (hpow n).symm ▸ hB n⟩)

private lemma tendstoInDistribution_sub_const
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {a : ℕ → ℝ} {c : ℝ}
    (hXZ : TendstoInDistribution X atTop Z μ μ') (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInDistribution (fun n ω ↦ X n ω - a n) atTop (fun ω' ↦ Z ω' - c) μ μ' := by
  have hX_shift : TendstoInDistribution (fun n ω ↦ X n ω - c) atTop (fun ω' ↦ Z ω' - c) μ μ' :=
    hXZ.continuous_comp (continuous_id.sub continuous_const)
  refine ⟨fun n ↦ (hXZ.forall_aemeasurable n).sub_const _,
    hXZ.aemeasurable_limit.sub_const _, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  have hshift_int := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hX_shift.tendsto)
    F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  have ha_ev : ∀ᶠ n in atTop, (L : ℝ) * |a n - c| < ε / 2 := by
    by_cases hL : (L : ℝ) = 0
    · exact Eventually.of_forall fun n ↦ by simp [hL, half_pos hε]
    · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL)
      filter_upwards [Metric.tendsto_nhds.mp ha (ε / (2 * (L : ℝ))) (by positivity)] with n hn
      rw [Real.dist_eq] at hn; rw [mul_comm]
      exact (mul_lt_mul_of_pos_right hn hL_pos).trans_eq (by field_simp [hL_pos.ne'])
  filter_upwards [Metric.tendsto_nhds.mp hshift_int (ε / 2) (half_pos hε), ha_ev] with n hn_mid hn_a
  have h_int (s : ℝ) : Integrable (fun ω ↦ F (X n ω - s)) (μ n) :=
    Integrable.of_bound (hF_cont.measurable.comp_aemeasurable
      ((hXZ.forall_aemeasurable n).sub_const s)).aestronglyMeasurable (|F 0| + M)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        linarith [Real.dist_eq (F (X n ω - s)) (F 0) ▸ hF_bdd (X n ω - s) 0,
          abs_sub_abs_le_abs_sub (F (X n ω - s)) (F 0)])
  have hdiff : |∫ ω, F (X n ω - a n) ∂μ n - ∫ ω, F (X n ω - c) ∂μ n| ≤ (L : ℝ) * |a n - c| := by
    rw [← integral_sub (h_int (a n)) (h_int c)]
    have h1 : |∫ ω, (F (X n ω - a n) - F (X n ω - c)) ∂μ n| ≤
        ∫ ω, |F (X n ω - a n) - F (X n ω - c)| ∂μ n := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun ω ↦ F (X n ω - a n) - F (X n ω - c))
    have h2 : ∫ ω, |F (X n ω - a n) - F (X n ω - c)| ∂μ n ≤
        ∫ _ : Ω n, (L : ℝ) * |a n - c| ∂μ n :=
      integral_mono ((h_int (a n)).sub (h_int c)).abs (integrable_const _) fun ω ↦ by
        have hlip := hF_lip.dist_le_mul (X n ω - a n) (X n ω - c)
        rw [Real.dist_eq, Real.dist_eq] at hlip
        simpa [sub_sub_sub_cancel_left, abs_sub_comm] using hlip
    exact (h1.trans h2).trans_eq (by simp [integral_const])
  rw [Real.dist_eq] at hn_mid ⊢; simp only [ProbabilityMeasure.coe_mk] at hn_mid ⊢
  rw [integral_map ((hXZ.forall_aemeasurable n).sub_const _) hF_cont.aestronglyMeasurable]
  rw [integral_map ((hXZ.forall_aemeasurable n).sub_const _) hF_cont.aestronglyMeasurable]
    at hn_mid
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

end UniformIntegrability

/-! ### Uniform $\psi_1$ Orlicz bounds and finite-sample moments (Theorem III.2) -/

section SubexponentialMoments

private theorem card_pos_of_stdSimplex {ι : Type*} [Fintype ι] (P : StdSimplex NNReal ι) :
    1 ≤ Fintype.card ι := by
  by_contra h0
  have hcard0 : Fintype.card ι = 0 := by omega
  have hsum : ∑ i : ι, (P.weights i : ℝ) = 1 := sum_stdSimplex_weights_eq_one P
  rw [Finset.sum_eq_zero (fun i _ ↦ ((Fintype.card_eq_zero_iff.mp hcard0).false i).elim)] at hsum
  exact one_ne_zero hsum.symm

private lemma memOrliczPsi_likelihoodRatioStat {ι : Type*} [Fintype ι] (n : ℕ)
    (P : StdSimplex NNReal ι) :
    MemOrliczPsi 1 (likelihoodRatioStat n P) (multinomialMeasure n P) ∧
      psiOrliczNorm 1 (likelihoodRatioStat n P) (multinomialMeasure n P) ≤
        4 * ((Fintype.card ι : ℝ) - 1) := by
  have hk_pos : 1 ≤ Fintype.card ι := card_pos_of_stdSimplex P
  rcases eq_or_lt_of_le hk_pos with hk1 | hk2
  · have hae : likelihoodRatioStat n P =ᵐ[multinomialMeasure n P] 0 := by
      classical
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ae_of_all _ fun c ↦ by simp [likelihoodRatioStat_def]
      · have huniq : ∀ i j : ι, i = j := Fintype.card_le_one_iff.mp hk1.symm.le
        obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
        have hp_eq : (P.weights i₀ : ℝ) = 1 := by
          have hsum := sum_stdSimplex_weights_eq_one P
          rwa [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i i₀) hi)
            (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hsum
        rw [EventuallyEq, ae_iff, multinomialMeasure_def, _root_.sum_apply]
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc_eq : c i₀ = n := by
          have hs := (Finset.mem_piAntidiag.mp hc).1
          rwa [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i i₀) hi)
            (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hs
        have hlrs0 : likelihoodRatioStat n P c = 0 := by
          rw [likelihoodRatioStat_def, empiricalKLDiv_eq_sum,
            Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i i₀) hi)
              (fun h ↦ absurd (Finset.mem_univ i₀) h)]
          simp [hc_eq, hp_eq, div_self (Nat.cast_ne_zero (R := ℝ).mpr (Nat.pos_iff_ne_zero.mp hn))]
        simp [hlrs0]
    have he0 : eOrliczPsiNorm 1 (likelihoodRatioStat n P) (multinomialMeasure n P) = 0 := by
      rw [eOrliczPsiNorm_congr_ae hae, eOrliczPsiNorm_zero zero_lt_one]
    refine ⟨memOrliczPsi_iff.mpr (by simp [he0]), ?_⟩
    rw [psiOrliczNorm_def, he0, ENNReal.toReal_zero, ← hk1]; norm_num
  · let d : ℕ := Fintype.card ι - 1
    have hd_pos : 1 ≤ d := by omega
    have hd_real : (d : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    let c : ℝ := 4 * (d : ℝ)
    have hc_pos : 0 < c := by positivity
    let cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
    let s : ℝ := 1 / c
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s < 1 / 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      exact (div_lt_div_iff₀ hc_pos two_pos).mpr (by dsimp only [c]; linarith)
    have hmgf_le2 : mgf (likelihoodRatioStat n P) (multinomialMeasure n P) s ≤ 2 := by
      have h2s : 2 * s = 1 / (2 * (d : ℝ)) := by dsimp only [s, c]; field_simp; norm_num
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hbern := one_add_mul_le_pow (by
        have : (1 / (2 * (d : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith : (-2 : ℝ) ≤ -(1 / (2 * (d : ℝ)))) d
      have hlhs : 1 + (d : ℝ) * -(1 / (2 * (d : ℝ))) = 1 / 2 := by
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        field_simp [hd0]; ring
      rw [hlhs, show 1 + -(1 / (2 * (d : ℝ))) = 1 - 2 * s by rw [h2s]; ring] at hbern
      have hpow_le : (1 / (1 - 2 * s)) ^ d ≤ 2 := by
        rw [one_div, inv_pow, inv_le_comm₀ (pow_pos (by linarith) d) two_pos]
        simpa only [one_div] using hbern
      exact (mgf_likelihoodRatioStat_le (n := n) P hs0 hs1).trans (by simpa only [d] using hpow_le)
    have hae_nn : ∀ᵐ x ∂multinomialMeasure n P, 0 ≤ likelihoodRatioStat n P x := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ae_of_all _ fun x ↦ by simp [likelihoodRatioStat_def]
      · exact ae_likelihoodRatioStat_nonneg hn P
    have hint_exp := integrable_exp_mul_likelihoodRatioStat n P s
    have hint_psi : Integrable (fun x ↦ Real.exp (s * likelihoodRatioStat n P x) - 1)
        (multinomialMeasure n P) := hint_exp.sub (integrable_const 1)
    have hlint_le1 : ∫⁻ x, ENNReal.ofReal (psiOrlicz 1 (|likelihoodRatioStat n P x| / (cNN : ℝ)))
        ∂multinomialMeasure n P ≤ 1 := by
      have hlint_eq : ∫⁻ x, ENNReal.ofReal (psiOrlicz 1 (|likelihoodRatioStat n P x| / (cNN : ℝ)))
            ∂multinomialMeasure n P =
          ∫⁻ x, ENNReal.ofReal (Real.exp (s * likelihoodRatioStat n P x) - 1)
            ∂multinomialMeasure n P := lintegral_congr_ae (hae_nn.mono fun x hx ↦ by
        dsimp only; rw [psiOrlicz_def, Real.rpow_one, abs_of_nonneg hx]
        congr 2; rw [show (cNN : ℝ) = c from rfl]; dsimp only [s]; ring)
      rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_psi
        (hae_nn.mono fun x hx ↦ by
          rw [Pi.zero_apply]; linarith [Real.one_le_exp (mul_nonneg hs0 hx)]),
        integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
        mul_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        change mgf (likelihoodRatioStat n P) (multinomialMeasure n P) s - 1 ≤ 1; linarith)
    have he_le := (eOrliczPsiNorm_le_coe_iff zero_lt_one
      (measurable_likelihoodRatioStat n P).aestronglyMeasurable
      (NNReal.coe_pos.mpr hc_pos)).mpr hlint_le1
    refine ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he_le, ?_⟩
    have hto := ENNReal.toReal_mono ENNReal.coe_ne_top he_le
    rw [← psiOrliczNorm_def, ENNReal.coe_toReal] at hto
    change psiOrliczNorm 1 (likelihoodRatioStat n P) (multinomialMeasure n P) ≤ c at hto
    dsimp only [c] at hto; rwa [hd_real] at hto

private lemma integral_abs_pow_le_of_psiOrliczNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {C : ℝ}
    (hYm : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ) (hnorm : psiOrliczNorm 1 Y μ ≤ C)
    {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun ω ↦ |Y ω| ^ m) μ ∧ ∫ ω, |Y ω| ^ m ∂μ ≤ (3 * (m : ℝ) * C) ^ m := by
  refine ⟨integrable_abs_pow_of_memOrliczPsi_one hYm hmem m, ?_⟩
  have hrpow := rpow_integral_abs_pow_le_mul_psiOrliczNorm hYm hmem hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow_le : (∫ ω, |Y ω| ^ m ∂μ) ^ (1 / (m : ℝ)) ≤ 3 * (m : ℝ) * C :=
    hrpow.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring))
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m) _)
    hrpow_le (Nat.cast_nonneg m)
  rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m),
    one_div_mul_cancel hm0, Real.rpow_one, Real.rpow_natCast] at hpow

/-- Finite-sample $m$-th moment bound for $2 n V_{n,k,P}$: for all `m ≥ 1`,
`∫ c, |likelihoodRatioStat n P c| ^ m ∂multinomialMeasure n P ≤ (12 * m * (k - 1)) ^ m`. -/
theorem integral_likelihoodRatioStat_pow_le {ι : Type*} [Fintype ι] (n : ℕ)
    (P : StdSimplex NNReal ι) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun c ↦ |likelihoodRatioStat n P c| ^ m) (multinomialMeasure n P) ∧
      ∫ c, |likelihoodRatioStat n P c| ^ m ∂multinomialMeasure n P ≤
        (12 * (m : ℝ) * ((Fintype.card ι : ℝ) - 1)) ^ m := by
  obtain ⟨hmem, hnorm⟩ := memOrliczPsi_likelihoodRatioStat n P
  simpa only [show (3 * (m : ℝ) * (4 * ((Fintype.card ι : ℝ) - 1))) =
    12 * (m : ℝ) * ((Fintype.card ι : ℝ) - 1) by ring] using
    integral_abs_pow_le_of_psiOrliczNorm_le
      (measurable_likelihoodRatioStat n P).aestronglyMeasurable hmem hnorm hm

/-- Finite-sample $m$-th central moment bound for $2 n V_{n,k,P}$: for all `m ≥ 1`,
`∫ c, |2 n V - E[2 n V]| ^ m ∂multinomialMeasure n P ≤ (24 * m * (k - 1)) ^ m`. -/
theorem integral_sub_likelihoodRatioStat_pow_le {ι : Type*} [Fintype ι] (n : ℕ)
    (P : StdSimplex NNReal ι) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun c ↦ |likelihoodRatioStat n P c -
      ∫ c', likelihoodRatioStat n P c' ∂multinomialMeasure n P| ^ m) (multinomialMeasure n P) ∧
      ∫ c, |likelihoodRatioStat n P c -
        ∫ c', likelihoodRatioStat n P c' ∂multinomialMeasure n P| ^ m
        ∂multinomialMeasure n P ≤
        (24 * (m : ℝ) * ((Fintype.card ι : ℝ) - 1)) ^ m := by
  obtain ⟨hmem, hnorm⟩ := memOrliczPsi_likelihoodRatioStat n P
  have hcent := psiOrliczNorm_sub_integral_le_two_mul le_rfl
    (measurable_likelihoodRatioStat n P).aestronglyMeasurable hmem
  simpa only [show (3 * (m : ℝ) * (8 * ((Fintype.card ι : ℝ) - 1))) =
    24 * (m : ℝ) * ((Fintype.card ι : ℝ) - 1) by ring] using
    integral_abs_pow_le_of_psiOrliczNorm_le
      ((measurable_likelihoodRatioStat n P).sub_const _).aestronglyMeasurable hcent.1
      (hcent.2.trans (show 2 * psiOrliczNorm 1 (likelihoodRatioStat n P)
        (multinomialMeasure n P) ≤ 8 * ((Fintype.card ι : ℝ) - 1) by linarith)) hm

end SubexponentialMoments

/-! ### Chi-squared moments and MGF identities -/

section ChiSquaredMoments

/-- Exact raw moments, centered moments, raw MGF, and centered MGF of `chiSquaredMeasure d`
for `0 < d`. -/
theorem chiSquaredMeasure_moments_and_mgf_eq {d : ℝ} (hd : 0 < d) :
    (∀ {m : ℕ}, 1 ≤ m →
      ∫ x, x ^ m ∂chiSquaredMeasure d =
        2 ^ m * Real.Gamma ((m : ℝ) + d / 2) / Real.Gamma (d / 2)) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      ∫ x, (x - ∫ y, y ∂chiSquaredMeasure d) ^ m ∂chiSquaredMeasure d =
        ∫ x, (x - d) ^ m ∂chiSquaredMeasure d) ∧
    (∀ {s : ℝ}, s < 1 / 2 →
      mgf id (chiSquaredMeasure d) s = (1 - 2 * s) ^ (-(d / 2))) ∧
    (∀ {s : ℝ}, s < 1 / 2 →
      mgf (fun x ↦ x - ∫ y, y ∂chiSquaredMeasure d) (chiSquaredMeasure d) s =
        Real.exp (-(d * s)) * (1 - 2 * s) ^ (-(d / 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    have hcongr : (fun x : ℝ ↦ x ^ m) =ᵐ[chiSquaredMeasure d] fun x : ℝ ↦ x ^ (m : ℝ) :=
      (ae_nonneg_chiSquaredMeasure d).mono fun x _ ↦ (Real.rpow_natCast x m).symm
    rw [integral_congr_ae hcongr,
      integral_rpow_chiSquaredMeasure hd (by linarith : -(d / 2) < (m : ℝ)),
      Real.rpow_natCast, add_comm (d / 2) (m : ℝ)]
  · intro m _; rw [integral_id_chiSquaredMeasure hd.le]
  · intro s hs; exact mgf_id_chiSquaredMeasure hd.le (by linarith : s < 2⁻¹)
  · intro s hs
    rw [integral_id_chiSquaredMeasure hd.le]
    have heq : (fun x : ℝ ↦ x - d) = fun x : ℝ ↦ id x + (-d) := by
      ext x; dsimp only [id]; ring
    rw [heq, mgf_add_const (-d), mgf_id_chiSquaredMeasure hd.le (by linarith : s < 2⁻¹),
      mul_neg, mul_comm s d, mul_comm]

end ChiSquaredMoments

/-! ### Asymptotic moments and MGF (Theorem III.3) and corollaries -/

section AsymptoticMoments

private lemma two_mul_gamma_one_add_half_div {d : ℝ} (hd : 0 < d) :
    (2 : ℝ) * Real.Gamma ((1 : ℝ) + d / 2) / Real.Gamma (d / 2) = d := by
  have hd2 : 0 < d / 2 := half_pos hd
  have hgn : Real.Gamma (d / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd2).ne'
  rw [add_comm (1 : ℝ) (d / 2), Real.Gamma_add_one hd2.ne']
  field_simp [hgn]

/-- Asymptotic raw moments, central moments, raw MGFs, and centered MGFs of the discrete
likelihood-ratio statistic $2 n V_{n,k,P}$ for a strictly positive simplex $P$ on $|\iota| \ge 2$
outcomes (Theorem III.3). -/
theorem tendsto_moments_and_mgf_likelihoodRatioStat
    {ι : Type*} [Fintype ι] (hk : 2 ≤ Fintype.card ι)
    (P : StdSimplex NNReal ι) (hP : ∀ i, P.weights i ≠ 0) :
    (∀ {m : ℕ}, 1 ≤ m →
      Tendsto (fun n ↦ ∫ c, (likelihoodRatioStat (n + 1) P c) ^ m
        ∂multinomialMeasure (n + 1) P) atTop
        (𝓝 (2 ^ m * Real.Gamma ((m : ℝ) + ((Fintype.card ι : ℝ) - 1) / 2) /
          Real.Gamma (((Fintype.card ι : ℝ) - 1) / 2)))) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      Tendsto (fun n ↦ ∫ c, (likelihoodRatioStat (n + 1) P c -
        ∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P) ^ m
        ∂multinomialMeasure (n + 1) P) atTop
        (𝓝 (∫ x, (x - ((Fintype.card ι : ℝ) - 1)) ^ m
          ∂chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)))) ∧
    (∀ {s : ℝ}, 0 ≤ s → s < 1 / 2 →
      Tendsto (fun n ↦ mgf (likelihoodRatioStat (n + 1) P)
        (multinomialMeasure (n + 1) P) s) atTop
        (𝓝 ((1 - 2 * s) ^ (-(((Fintype.card ι : ℝ) - 1) / 2))))) ∧
    (∀ {s : ℝ}, 0 ≤ s → s < 1 / 2 →
      Tendsto (fun n ↦ mgf (fun c ↦ likelihoodRatioStat (n + 1) P c -
        ∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P)
        (multinomialMeasure (n + 1) P) s) atTop
        (𝓝 (Real.exp (-(((Fintype.card ι : ℝ) - 1) * s)) *
          (1 - 2 * s) ^ (-(((Fintype.card ι : ℝ) - 1) / 2))))) := by
  let d : ℝ := (Fintype.card ι : ℝ) - 1
  have hd_pos : 0 < d := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
    dsimp only [d]; linarith
  let : IsProbabilityMeasure (chiSquaredMeasure d) :=
    isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  have hd_cast : ((Fintype.card ι - 1 : ℕ) : ℝ) = d := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  have hwilks : TendstoInDistribution (fun n : ℕ ↦ likelihoodRatioStat (n + 1) P) atTop
      (id : ℝ → ℝ) (fun n ↦ multinomialMeasure (n + 1) P) (chiSquaredMeasure d) := by
    simpa only [hd_cast] using tendstoInDistribution_likelihoodRatioStat_chiSquared hk P hP
  have hchi := chiSquaredMeasure_moments_and_mgf_eq hd_pos
  have hraw : ∀ {m : ℕ}, 1 ≤ m →
      Tendsto (fun n ↦ ∫ c, (likelihoodRatioStat (n + 1) P c) ^ m
        ∂multinomialMeasure (n + 1) P) atTop
        (𝓝 (2 ^ m * Real.Gamma ((m : ℝ) + d / 2) / Real.Gamma (d / 2))) := by
    intro m hm
    have hsq_eq (n : ℕ) : (fun c ↦ ((likelihoodRatioStat (n + 1) P c) ^ m) ^ 2) =
        fun c ↦ |likelihoodRatioStat (n + 1) P c| ^ (2 * m) := by
      ext c; rw [← sq_abs, abs_pow, ← pow_mul, mul_comm m 2]
    have hmom (n : ℕ) := integral_likelihoodRatioStat_pow_le (n + 1) P (m := 2 * m) (by omega)
    have htend := (tendsto_integral_of_tendstoInDistribution_of_bdd_sq
      (hwilks.continuous_comp (continuous_pow m)) (fun n ↦ (hsq_eq n).symm ▸ (hmom n).1)
      ⟨(12 * ((2 * m : ℕ) : ℝ) * d) ^ (2 * m), fun n ↦ (hsq_eq n).symm ▸ (hmom n).2⟩).2
    simpa only [Function.comp_apply, id_eq, hchi.1 hm] using htend
  have hmean : Tendsto (fun n ↦ ∫ c', likelihoodRatioStat (n + 1) P c'
      ∂multinomialMeasure (n + 1) P) atTop (𝓝 d) := by
    have h1 := hraw (m := 1) le_rfl; simp only [pow_one, Nat.cast_one] at h1
    rwa [two_mul_gamma_one_add_half_div hd_pos] at h1
  have hcent : ∀ {m : ℕ}, 1 ≤ m →
      Tendsto (fun n ↦ ∫ c, (likelihoodRatioStat (n + 1) P c -
        ∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P) ^ m
        ∂multinomialMeasure (n + 1) P) atTop (𝓝 (∫ x, (x - d) ^ m ∂chiSquaredMeasure d)) := by
    intro m hm
    have hsq_eq (n : ℕ) : (fun c ↦ ((likelihoodRatioStat (n + 1) P c -
        ∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P) ^ m) ^ 2) =
        fun c ↦ |likelihoodRatioStat (n + 1) P c -
          ∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P| ^ (2 * m) := by
      ext c; rw [← sq_abs, abs_pow, ← pow_mul, mul_comm m 2]
    have hmom (n : ℕ) := integral_sub_likelihoodRatioStat_pow_le (n + 1) P (m := 2 * m) (by omega)
    exact (tendsto_integral_of_tendstoInDistribution_of_bdd_sq
      ((tendstoInDistribution_sub_const hwilks hmean).continuous_comp (continuous_pow m))
      (fun n ↦ (hsq_eq n).symm ▸ (hmom n).1)
      ⟨(24 * ((2 * m : ℕ) : ℝ) * d) ^ (2 * m), fun n ↦ (hsq_eq n).symm ▸ (hmom n).2⟩).2
  have hmgf_raw : ∀ {s : ℝ}, 0 ≤ s → s < 1 / 2 →
      Tendsto (fun n ↦ mgf (likelihoodRatioStat (n + 1) P) (multinomialMeasure (n + 1) P) s)
        atTop (𝓝 ((1 - 2 * s) ^ (-(d / 2)))) := by
    intro s hs0 hs1
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simpa only [mgf_zero, mul_zero, sub_zero, Real.one_rpow] using tendsto_const_nhds
    · let r : ℝ := 1 / 4 + s / 2
      have hpow_eq (n : ℕ) :
          (fun c ↦ |Real.exp (s * likelihoodRatioStat (n + 1) P c)| ^ (r / s)) =
          fun c ↦ Real.exp (r * likelihoodRatioStat (n + 1) P c) := by
        ext c; rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; field_simp [hs_pos.ne']
      have htend := (tendsto_integral_of_tendstoInDistribution_of_bdd_rpow
        ((one_lt_div hs_pos).mpr (by dsimp only [r]; linarith))
        (hwilks.continuous_comp (g := fun x : ℝ ↦ Real.exp (s * x)) (by fun_prop))
        (fun n ↦ (hpow_eq n).symm ▸ integrable_exp_mul_likelihoodRatioStat (n + 1) P r)
        ⟨(1 / (1 - 2 * r)) ^ (Fintype.card ι - 1), fun n ↦ (hpow_eq n).symm ▸
          mgf_likelihoodRatioStat_le (n := n + 1) P (by dsimp only [r]; linarith)
            (by dsimp only [r]; linarith)⟩).2
      simpa only [mgf, Function.comp_apply, id_eq, ← hchi.2.2.1 hs1] using htend
  have hmgf_cent : ∀ {s : ℝ}, 0 ≤ s → s < 1 / 2 →
      Tendsto (fun n ↦ mgf (fun c ↦ likelihoodRatioStat (n + 1) P c -
        ∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P)
        (multinomialMeasure (n + 1) P) s) atTop
        (𝓝 (Real.exp (-(d * s)) * (1 - 2 * s) ^ (-(d / 2)))) := by
    intro s hs0 hs1
    have hexp_mean : Tendsto (fun n ↦ Real.exp (s * -(∫ c', likelihoodRatioStat (n + 1) P c'
        ∂multinomialMeasure (n + 1) P))) atTop (𝓝 (Real.exp (-(d * s)))) := by
      simpa only [Function.comp_def, mul_neg, mul_comm s d] using
        Real.continuous_exp.continuousAt.tendsto.comp (hmean.neg.const_mul s)
    have heq (n : ℕ) : mgf (fun c ↦ likelihoodRatioStat (n + 1) P c -
          ∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P)
          (multinomialMeasure (n + 1) P) s =
        mgf (likelihoodRatioStat (n + 1) P) (multinomialMeasure (n + 1) P) s *
          Real.exp (s * -(∫ c', likelihoodRatioStat (n + 1) P c'
            ∂multinomialMeasure (n + 1) P)) := by
      simpa only [sub_eq_add_neg] using
        mgf_add_const (-(∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P))
          (X := likelihoodRatioStat (n + 1) P) (μ := multinomialMeasure (n + 1) P) (t := s)
    simpa only [heq, mul_comm (Real.exp (-(d * s)))] using (hmgf_raw hs0 hs1).mul hexp_mean
  exact ⟨@hraw, @hcent, @hmgf_raw, @hmgf_cent⟩

/-- Asymptotic variance of the likelihood-ratio statistic $2 n V_{n,k,P}$:
$\lim_{n \to \infty} \mathrm{Var}(2 n V_{n,k,P}) = 2(k - 1)$. -/
theorem tendsto_variance_likelihoodRatioStat
    {ι : Type*} [Fintype ι] (hk : 2 ≤ Fintype.card ι)
    (P : StdSimplex NNReal ι) (hP : ∀ i, P.weights i ≠ 0) :
    Tendsto (fun n ↦ variance (likelihoodRatioStat (n + 1) P) (multinomialMeasure (n + 1) P))
      atTop (𝓝 (2 * ((Fintype.card ι : ℝ) - 1))) := by
  let d : ℝ := (Fintype.card ι : ℝ) - 1
  have hd_nn : 0 ≤ d := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
    dsimp only [d]; linarith
  have hvar_eq (n : ℕ) : variance (likelihoodRatioStat (n + 1) P) (multinomialMeasure (n + 1) P) =
      ∫ c, (likelihoodRatioStat (n + 1) P c -
        ∫ c', likelihoodRatioStat (n + 1) P c' ∂multinomialMeasure (n + 1) P) ^ 2
        ∂multinomialMeasure (n + 1) P :=
    variance_eq_integral (measurable_likelihoodRatioStat (n + 1) P).aemeasurable
  have hchi_var : ∫ x, (x - d) ^ 2 ∂chiSquaredMeasure d = 2 * d := by
    calc ∫ x, (x - d) ^ 2 ∂chiSquaredMeasure d
        = ∫ x, (x - ∫ y, y ∂chiSquaredMeasure d) ^ 2 ∂chiSquaredMeasure d := by
          rw [integral_id_chiSquaredMeasure hd_nn]
      _ = variance id (chiSquaredMeasure d) := (variance_eq_integral aemeasurable_id).symm
      _ = 2 * d := variance_id_chiSquaredMeasure hd_nn
  dsimp only [d] at hchi_var
  simpa only [hvar_eq, hchi_var] using
    (tendsto_moments_and_mgf_likelihoodRatioStat hk P hP).2.1 (m := 2) (by decide)

/-- Uniform probability simplex $U_k$ on a nonempty finite alphabet `ι`. -/
noncomputable def uniformSimplex (ι : Type*) [Fintype ι] [Nonempty ι] : StdSimplex NNReal ι where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card ι : NNReal)⁻¹
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [(Nat.cast_ne_zero (R := NNReal)).mpr Fintype.card_ne_zero]

/-- Definitional unfolding of `uniformSimplex`. -/
theorem uniformSimplex_def (ι : Type*) [Fintype ι] [Nonempty ι] :
    (uniformSimplex ι).weights =
      Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card ι : NNReal)⁻¹ := (rfl)

/-- Coordinate evaluation of `uniformSimplex`. -/
@[simp]
theorem uniformSimplex_weights_apply (ι : Type*) [Fintype ι] [Nonempty ι] (i : ι) :
    (uniformSimplex ι).weights i = (Fintype.card ι : NNReal)⁻¹ := by
  simp [uniformSimplex_def]

/-- Asymptotic normalized mean relative entropy for the uniform distribution $U_k$:
$\lim_{n \to \infty} \mathbb{E}[n V_{n,k,U_k}] = \frac{k - 1}{2}$. -/
theorem tendsto_integral_mul_empiricalKLDiv_uniformSimplex
    {ι : Type*} [Fintype ι] [Nonempty ι] (hk : 2 ≤ Fintype.card ι) :
    Tendsto (fun n ↦ ∫ c, ((n + 1 : ℕ) : ℝ) * empiricalKLDiv (n + 1) (uniformSimplex ι) c
      ∂multinomialMeasure (n + 1) (uniformSimplex ι)) atTop
      (𝓝 (((Fintype.card ι : ℝ) - 1) / 2)) := by
  let d : ℝ := (Fintype.card ι : ℝ) - 1
  have hd_pos : 0 < d := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
    dsimp only [d]; linarith
  have hP : ∀ i : ι, (uniformSimplex ι).weights i ≠ 0 := fun i ↦ by
    rw [uniformSimplex_weights_apply]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have h1 := (tendsto_moments_and_mgf_likelihoodRatioStat hk (uniformSimplex ι) hP).1
    (m := 1) le_rfl
  rw [Nat.cast_one, pow_one, two_mul_gamma_one_add_half_div hd_pos] at h1
  have heq (n : ℕ) :
      (1 / 2 : ℝ) * ∫ c, (likelihoodRatioStat (n + 1) (uniformSimplex ι) c) ^ 1
        ∂multinomialMeasure (n + 1) (uniformSimplex ι) =
      ∫ c, ((n + 1 : ℕ) : ℝ) * empiricalKLDiv (n + 1) (uniformSimplex ι) c
        ∂multinomialMeasure (n + 1) (uniformSimplex ι) := by
    rw [← integral_const_mul]; congr 1 with c; rw [pow_one, likelihoodRatioStat_def]; ring
  simpa only [heq, one_div_mul_eq_div] using h1.const_mul (1 / 2 : ℝ)

end AsymptoticMoments

end Papers.arxiv_1904_02291

end
