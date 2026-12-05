module

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Probability.Moments.SubExponentialTau
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.GeneralizedGamma.Relations

/-!
# Foundations for Concentration of $p$-Norms of Independent $p$-Sub-Exponential Vectors

Core definitions, canonical distribution examples, and $p$-norm vector notation corresponding to
Section 1 of Krzysztof Zajkowski, *Concentration of norms of random vectors with independent
$p$-sub-exponential coordinates* (`arXiv:1909.06776v4`):

1. **Tail decay characterization**: `HasSubExpTailDecay` matching the paper's definition
   (`c, C > 0`, `μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (c * exp (-(t / C) ^ p))` for `t ≥ 0`,
   forcing `IsFiniteMeasure μ`), its equivalence with `ProbabilityTheory.HasSubWeibullTail`,
   and its equivalence with `ProbabilityTheory.MemOrliczPsi`.
2. **Exponential, Weibull, and Gaussian power examples**: exponential `Exp(1)`, Weibull
   pushforward `(expMeasure 1).map (fun x ↦ θ * x ^ (1 / p)) = weibullMeasure p θ`, Gaussian
   bilateral tail decay, and scaled $|g|^{2/p}$ sub-exponential tail bounds.
3. **Standard $p$-normal distribution**: `pNormalPDFReal`, `pNormalPDF`, and `pNormalMeasure`,
   proved equal to the pushforward of `gaussianReal 0 1` under
   `x ↦ Real.sign x * |x| ^ (2 / p)` (`0 < p`), recovering `gaussianReal 0 1` at `p = 2`,
   mean `0`, and $p$-th absolute moment `1`.
4. **Vector $p$-norms and random-variable $L^p$ norms**: `vecLp` on canonical
   `PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)`, `vecLpNorm`, `lpNormRV` via
   `MeasureTheory.eLpNorm`, and `maxPsiOrliczNorm`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1909_06776`:

* `HasSubExpTailDecay`, `HasSubExpTailDecay.isFiniteMeasure`,
  `hasSubExpTailDecay_iff_measureReal`, `memOrliczPsi_iff_hasSubExpTailDecay`.
* `map_mul_rpow_expMeasure_one`, `hasSubExpTailDecay_id_weibullMeasure`,
  `hasSubExpTailDecay_mul_abs_rpow_gaussianReal`.
* `pNormalPDFReal`, `pNormalPDF`, `pNormalMeasure`,
  `map_sign_mul_abs_rpow_gaussianReal_eq_pNormalMeasure`,
  `isProbabilityMeasure_pNormalMeasure`, `integral_id_pNormalMeasure`,
  `integral_abs_rpow_pNormalMeasure`.
* `vecLp`, `vecLpNorm`, `lpNormRV`, `maxPsiOrliczNorm`.

## Source correspondence

* `New-Concentration-3.tex` (`arXiv:1909.06776v4`, Section 1):
  * Lines 81–85 ($p$-sub-exponential tail decay): `HasSubExpTailDecay`,
    `memOrliczPsi_iff_hasSubExpTailDecay`.
  * Lines 86–97 (Example 1.1): `measureReal_id_ge_expMeasure_one`,
    `hasSubExpTailDecay_id_expMeasure_one`, `map_mul_rpow_expMeasure_one`,
    `measureReal_ge_weibullMeasure`, `hasSubExpTailDecay_id_weibullMeasure`,
    `hasSubExpTailDecay_mul_rpow_expMeasure_one`.
  * Lines 101–114 (Example 1.2): `hasSubExpTailDecay_id_gaussianReal`,
    `measureReal_mul_abs_rpow_gaussianReal_ge_le`,
    `hasSubExpTailDecay_mul_abs_rpow_gaussianReal`.
  * Lines 116–135 (model $p$-normal distribution $\mathcal{N}_p(0, 1)$):
    `pNormalPDFReal`, `pNormalPDF`, `pNormalMeasure`, `pNormalMeasure_two_eq_gaussianReal`,
    `map_sign_mul_abs_rpow_gaussianReal_eq_pNormalMeasure`,
    `isProbabilityMeasure_pNormalMeasure`, `integral_id_pNormalMeasure`,
    `integral_abs_rpow_pNormalMeasure`, `hasSubExpTailDecay_id_pNormalMeasure`.
  * Lines 167–178, 191 (vector $p$-norm, Lebesgue $L^p$ norm, and coordinate Orlicz maximum):
    `vecLp`, `vecLpNorm`, `lpNormRV`, `maxPsiOrliczNorm`.

## Formalization notes

None in this module (the four formalization notes concern the Section 1 Lipschitz display,
Example 2.5, Example 2.8, and Proposition 2.9, documented in `TauBounds`, `Concentration`, and
`README.md`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1909_06776

/-! ### Tail decay definition and equivalence with $L^{\psi_p}$ -/

section TailDecay

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p : ℝ}

/-- A random variable `X` on `(Ω, μ)` has $p$-sub-exponential tail decay (`p > 0`) if there exist
`c, C > 0` such that `μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (c * exp (-(t / C) ^ p))` for all
`t ≥ 0` (evaluating at `t = 0` forces `IsFiniteMeasure μ`). -/
def HasSubExpTailDecay (p : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  0 < p ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (c * Real.exp (-((t / C) ^ p)))

/-- Definitional expansion of `HasSubExpTailDecay`. -/
lemma hasSubExpTailDecay_def (p : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    HasSubExpTailDecay p X μ = (0 < p ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 ≤ t →
        μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (c * Real.exp (-((t / C) ^ p)))) := rfl

@[simp, grind =]
theorem hasSubExpTailDecay_iff (p : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    HasSubExpTailDecay p X μ ↔ 0 < p ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 ≤ t →
        μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (c * Real.exp (-((t / C) ^ p))) :=
  Iff.rfl

/-- `HasSubExpTailDecay p X μ` holds iff `HasSubWeibullTail X μ c C p` for some `c, C > 0`. -/
theorem hasSubExpTailDecay_iff_exists_hasSubWeibullTail :
    HasSubExpTailDecay p X μ ↔ ∃ c C : ℝ, HasSubWeibullTail X μ c C p :=
  ⟨fun ⟨hp, c, C, hc, hC, ht⟩ ↦
      ⟨c, C, (hasSubWeibullTail_iff X μ c C p).mpr ⟨hc, hC, hp, ht⟩⟩,
    fun ⟨c, C, hsw⟩ ↦
      let ⟨hc, hC, hp, ht⟩ := (hasSubWeibullTail_iff X μ c C p).mp hsw
      ⟨hp, c, C, hc, hC, ht⟩⟩

/-- Any measure supporting $p$-sub-exponential tail decay is finite. -/
theorem HasSubExpTailDecay.isFiniteMeasure (h : HasSubExpTailDecay p X μ) :
    IsFiniteMeasure μ :=
  let ⟨_, _, hsw⟩ := hasSubExpTailDecay_iff_exists_hasSubWeibullTail.mp h
  hsw.isFiniteMeasure

/-- On a finite measure space, `HasSubExpTailDecay p X μ` is equivalent to the real-valued tail
bound `μ.real {ω | t ≤ |X ω|} ≤ c * exp (-(t / C) ^ p)`. -/
theorem hasSubExpTailDecay_iff_measureReal [IsFiniteMeasure μ] :
    HasSubExpTailDecay p X μ ↔ 0 < p ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ c * Real.exp (-((t / C) ^ p)) := by
  rw [hasSubExpTailDecay_iff_exists_hasSubWeibullTail]
  refine ⟨fun ⟨c, C, hsw⟩ ↦ ?_, fun ⟨hp, c, C, hc, hC, ht⟩ ↦
    ⟨c, C, hasSubWeibullTail_iff_measureReal.mpr ⟨hc, hC, hp, ht⟩⟩⟩
  obtain ⟨hc, hC, hp, ht⟩ := hasSubWeibullTail_iff_measureReal.mp hsw
  exact ⟨hp, c, C, hc, hC, ht⟩

/-- On a probability space, an a.e.-strongly-measurable random variable belongs to $L^{\psi_p}(\mu)$
iff it has $p$-sub-exponential tail decay (`p > 0`). -/
theorem memOrliczPsi_iff_hasSubExpTailDecay [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) :
    MemOrliczPsi p X μ ↔ HasSubExpTailDecay p X μ := by
  rw [hasSubExpTailDecay_iff_measureReal]
  refine ⟨fun hmem ↦ ?_, fun ⟨_, c, C, hc, hC, htail⟩ ↦ ?_⟩
  · rcases eq_or_lt_of_le (psiOrliczNorm_nonneg p X μ) with hzero | hpos
    · refine ⟨hp, 2, 1, two_pos, one_pos, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp [hp.ne']
      · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero hp hX hmem hzero.symm ht_pos]
        positivity
    · exact ⟨hp, 2, psiOrliczNorm p X μ, two_pos, hpos,
        fun _ ht ↦ measureReal_abs_ge_le_of_memOrliczPsi hp hX hmem hpos ht⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set a : ℝ := max 0 (Real.log (c / 2)) / Real.log 2
    have ha0 : 0 ≤ a := div_nonneg (le_max_left _ _) hlog2.le
    set L : ℝ := C * (1 + a) ^ (1 / p)
    have hL : 0 < L := mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
    refine memOrliczPsi_of_tail_rpow hX hp hL fun t ht ↦ ?_
    by_cases hsmall : (t / L) ^ p ≤ Real.log 2
    · have h1 : (1 : ℝ) ≤ 2 * Real.exp (-((t / L) ^ p)) := by
        have := Real.exp_le_exp.mpr (neg_le_neg hsmall)
        rw [Real.exp_neg, Real.exp_log zero_lt_two] at this
        linarith
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])).trans h1
    · push Not at hsmall
      have hpow : (t / C) ^ p = (1 + a) * (t / L) ^ p := by
        rw [show t / C = ((1 + a) ^ (1 / p)) * (t / L) by dsimp [L]; field_simp [hC.ne'],
          Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (div_nonneg ht hL.le),
          ← Real.rpow_mul (by linarith), one_div_mul_cancel hp.ne', Real.rpow_one]
      have hlog_bd : Real.log (c / 2) ≤ a * (t / L) ^ p := by
        have h1 : Real.log (c / 2) ≤ a * Real.log 2 := by
          dsimp [a]; rw [div_mul_cancel₀ _ hlog2.ne']; exact le_max_right _ _
        exact h1.trans (mul_le_mul_of_nonneg_left hsmall.le ha0)
      have hcmp : c * Real.exp (-((t / C) ^ p)) ≤ 2 * Real.exp (-((t / L) ^ p)) := by
        calc c * Real.exp (-((t / C) ^ p))
            = 2 * ((c / 2) * Real.exp (-((t / C) ^ p))) := by ring
          _ = 2 * Real.exp (Real.log (c / 2) - (t / C) ^ p) := by
              rw [Real.exp_sub, Real.exp_log (half_pos hc), Real.exp_neg]; ring
          _ ≤ 2 * Real.exp (-((t / L) ^ p)) := by
              gcongr; rw [hpow]; linarith
      exact (htail t ht).trans hcmp

end TailDecay

/-! ### Example 1.1: Exponential and Weibull variables -/

section ExpAndWeibull

/-- Tail probability of `Exp(1)`: `(expMeasure 1).real {x | t ≤ x} = exp (-t)` for `t ≥ 0`. -/
theorem measureReal_id_ge_expMeasure_one {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real {x : ℝ | t ≤ x} = Real.exp (-t) := by
  have _ : NullSingletonClass (expMeasure 1) := nullSingletonClass_expMeasure 1
  have hIci : (expMeasure 1).real (Set.Ici t) = (expMeasure 1).real (Set.Ioi t) := by
    have hss : Set.Ici t = Set.Ioi t ∪ ({t} : Set ℝ) := by
      ext x; simp [le_iff_lt_or_eq, or_comm]
    simp only [measureReal_def, hss]
    rw [measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
      (measurableSet_singleton t), NullSingletonClass.measure_singleton t, add_zero]
  change (expMeasure 1).real (Set.Ici t) = Real.exp (-t)
  rw [hIci, measureReal_Ioi_expMeasure zero_lt_one t, ite_eq_left ht, one_mul]

/-- The unit exponential distribution has `1`-sub-exponential tail decay (`c = C = 1`). -/
theorem hasSubExpTailDecay_id_expMeasure_one :
    HasSubExpTailDecay 1 id (expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [hasSubExpTailDecay_iff_measureReal]
  refine ⟨zero_lt_one, 1, 1, zero_lt_one, zero_lt_one, fun t ht ↦ ?_⟩
  have hae : {x : ℝ | t ≤ |x|} =ᵐ[expMeasure 1] {x : ℝ | t ≤ x} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [ae_pos_expMeasure 1] with x hx
      simp [abs_of_pos hx]
  change (expMeasure 1).real {x : ℝ | t ≤ |x|} ≤ _
  rw [measureReal_congr hae, measureReal_id_ge_expMeasure_one ht]
  simp

/-- Pushing `expMeasure 1` forward by `x ↦ θ * x ^ (1 / p)` yields `weibullMeasure p θ`. -/
theorem map_mul_rpow_expMeasure_one {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    (expMeasure 1).map (fun x ↦ θ * x ^ (1 / p)) = weibullMeasure p θ := by
  rw [← generalizedGammaMeasure_one_shape_eq_weibullMeasure hp,
    generalizedGammaMeasure_of_valid zero_lt_one hp.ne' hθ]
  simp only [one_div]
  rfl

/-- Exact tail probability of `weibullMeasure p θ` for `t ≥ 0` (`p, θ > 0`). -/
theorem measureReal_ge_weibullMeasure {p θ t : ℝ} (hp : 0 < p) (hθ : 0 < θ) (ht : 0 ≤ t) :
    (weibullMeasure p θ).real {x : ℝ | t ≤ x} = Real.exp (-((t / θ) ^ p)) := by
  have hmeas : AEMeasurable (fun x : ℝ ↦ θ * x ^ (1 / p)) (expMeasure 1) := by fun_prop
  change (weibullMeasure p θ).real (Set.Ici t) = _
  rw [← map_mul_rpow_expMeasure_one hp hθ, measureReal_def,
    Measure.map_apply_of_aemeasurable hmeas measurableSet_Ici, ← measureReal_def]
  have hpre : (fun x : ℝ ↦ θ * x ^ (1 / p)) ⁻¹' Set.Ici t =ᵐ[expMeasure 1]
      {x : ℝ | (t / θ) ^ p ≤ x} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [ae_pos_expMeasure 1] with x hx
      simp only [Set.mem_preimage, Set.mem_Ici]
      rw [← div_le_iff₀' hθ]
      exact ⟨fun h ↦ (Real.rpow_le_rpow (div_nonneg ht hθ.le) h hp.le).trans_eq
          (by rw [← Real.rpow_mul hx.le, one_div_mul_cancel hp.ne', Real.rpow_one]),
        fun h ↦ (Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg ht hθ.le) p) h
            (one_div_pos.mpr hp).le).trans_eq'
          (by rw [← Real.rpow_mul (div_nonneg ht hθ.le), mul_one_div_cancel hp.ne',
            Real.rpow_one])⟩
  rw [measureReal_congr hpre,
    measureReal_id_ge_expMeasure_one (Real.rpow_nonneg (div_nonneg ht hθ.le) p)]

/-- `weibullMeasure p θ` has $p$-sub-exponential tail decay (`c = 1, C = θ`). -/
theorem hasSubExpTailDecay_id_weibullMeasure {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    HasSubExpTailDecay p id (weibullMeasure p θ) := by
  rw [hasSubExpTailDecay_iff_measureReal]
  refine ⟨hp, 1, θ, zero_lt_one, hθ, fun t ht ↦ ?_⟩
  have hae : {x : ℝ | t ≤ |x|} =ᵐ[weibullMeasure p θ] {x : ℝ | t ≤ x} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [ae_pos_weibullMeasure p θ] with x hx
      simp [abs_of_pos hx]
  change (weibullMeasure p θ).real {x : ℝ | t ≤ |x|} ≤ _
  rw [measureReal_congr hae, measureReal_ge_weibullMeasure hp hθ ht, one_mul]

/-- The transformed exponential variable `x ↦ θ * x ^ (1 / p)` has $p$-sub-exponential tail
decay under `expMeasure 1`. -/
theorem hasSubExpTailDecay_mul_rpow_expMeasure_one {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    HasSubExpTailDecay p (fun x ↦ θ * x ^ (1 / p)) (expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [hasSubExpTailDecay_iff_measureReal]
  refine ⟨hp, 1, θ, zero_lt_one, hθ, fun t ht ↦ ?_⟩
  have hmeas : AEMeasurable (fun x : ℝ ↦ θ * x ^ (1 / p)) (expMeasure 1) := by fun_prop
  have hset : {x : ℝ | t ≤ |θ * x ^ (1 / p)|} =
      (fun x : ℝ ↦ θ * x ^ (1 / p)) ⁻¹' {y : ℝ | t ≤ |y|} := by ext x; simp
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hmeas
      (measurableSet_le measurable_const continuous_abs.measurable),
    map_mul_rpow_expMeasure_one hp hθ, ← measureReal_def]
  have hae : {y : ℝ | t ≤ |y|} =ᵐ[weibullMeasure p θ] {y : ℝ | t ≤ y} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [ae_pos_weibullMeasure p θ] with y hy
      simp [abs_of_pos hy]
  rw [measureReal_congr hae, measureReal_ge_weibullMeasure hp hθ ht, one_mul]

end ExpAndWeibull

/-! ### Example 1.2: Standard normal and power-transformed Gaussian tails -/

section GaussianPower

/-- Standard Gaussian `gaussianReal 0 1` has `2`-sub-exponential tail decay (`c = 1, C = √2`). -/
theorem hasSubExpTailDecay_id_gaussianReal :
    HasSubExpTailDecay 2 id (gaussianReal 0 1) := by
  rw [hasSubExpTailDecay_iff_measureReal]
  refine ⟨zero_lt_two, 1, √2, zero_lt_one, Real.sqrt_pos.mpr zero_lt_two, fun t ht ↦ ?_⟩
  rw [one_mul, Real.rpow_two, div_pow, Real.sq_sqrt zero_le_two, ← neg_div]
  exact gaussianReal_zero_one_abs_ge_le ht

/-- Bilateral tail bound for `θ * |g| ^ (2 / p)` under `gaussianReal 0 1` (`p, θ > 0`). -/
theorem measureReal_mul_abs_rpow_gaussianReal_ge_le {p θ t : ℝ} (hp : 0 < p) (hθ : 0 < θ)
    (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | t ≤ θ * |x| ^ (2 / p)} ≤
      Real.exp (-((t / ((2 : ℝ) ^ (1 / p) * θ)) ^ p)) := by
  have hsub : {x : ℝ | t ≤ θ * |x| ^ (2 / p)} ⊆ {x : ℝ | (t / θ) ^ (p / 2) ≤ |x|} := by
    intro x (hx : t ≤ θ * |x| ^ (2 / p))
    have hdiv : t / θ ≤ |x| ^ (2 / p) := (div_le_iff₀' hθ).mpr hx
    have hr := Real.rpow_le_rpow (div_nonneg ht hθ.le) hdiv (half_pos hp).le
    rw [← Real.rpow_mul (abs_nonneg x),
      show (2 / p) * (p / 2) = 1 by field_simp [hp.ne'], Real.rpow_one] at hr
    exact hr
  refine (measureReal_mono hsub).trans
    ((gaussianReal_zero_one_abs_ge_le (Real.rpow_nonneg (div_nonneg ht hθ.le) _)).trans_eq ?_)
  congr 1
  have hpow1 : ((t / θ) ^ (p / 2)) ^ (2 : ℕ) = (t / θ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ht hθ.le),
      show (p / 2) * (2 : ℕ) = p by push_cast; ring]
  have hpow2 : ((2 : ℝ) ^ (1 / p) * θ) ^ p = 2 * θ ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hθ.le, ← Real.rpow_mul zero_le_two,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hpow1, div_rpow ht (mul_nonneg (Real.rpow_nonneg zero_le_two _) hθ.le), hpow2,
    div_rpow ht hθ.le]
  ring

/-- For `p, θ > 0`, `x ↦ θ * |x| ^ (2 / p)` under `gaussianReal 0 1` has $p$-sub-exponential
tail decay (`c = 1, C = 2 ^ (1 / p) * θ`). -/
theorem hasSubExpTailDecay_mul_abs_rpow_gaussianReal {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    HasSubExpTailDecay p (fun x ↦ θ * |x| ^ (2 / p)) (gaussianReal 0 1) := by
  rw [hasSubExpTailDecay_iff_measureReal]
  refine ⟨hp, 1, (2 : ℝ) ^ (1 / p) * θ, zero_lt_one,
    mul_pos (Real.rpow_pos_of_pos two_pos _) hθ, fun t ht ↦ ?_⟩
  have hset : {x : ℝ | t ≤ |θ * |x| ^ (2 / p)|} = {x : ℝ | t ≤ θ * |x| ^ (2 / p)} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, abs_of_nonneg (mul_nonneg hθ.le
      (Real.rpow_nonneg (abs_nonneg x) _))]
  rw [hset, one_mul]
  exact measureReal_mul_abs_rpow_gaussianReal_ge_le hp hθ ht

end GaussianPower

/-! ### Standard $p$-normal distribution $\mathcal{N}_p(0, 1)$ -/

section PNormal

/-- Real-valued density of the standard $p$-normal distribution (`p > 0`):
$f_p(x) = \frac{p}{2\sqrt{2\pi}} |x|^{p/2 - 1} \exp(-|x|^p / 2)$ for `0 < p`, and `0` otherwise. -/
def pNormalPDFReal (p x : ℝ) : ℝ :=
  if 0 < p then (p / (2 * √(2 * π))) * |x| ^ (p / 2 - 1) * Real.exp (-|x| ^ p / 2) else 0

lemma pNormalPDFReal_def (p x : ℝ) :
    pNormalPDFReal p x =
      if 0 < p then (p / (2 * √(2 * π))) * |x| ^ (p / 2 - 1) * Real.exp (-|x| ^ p / 2)
      else 0 := rfl

@[simp, grind =]
theorem pNormalPDFReal_of_pos {p : ℝ} (hp : 0 < p) (x : ℝ) :
    pNormalPDFReal p x = (p / (2 * √(2 * π))) * |x| ^ (p / 2 - 1) * Real.exp (-|x| ^ p / 2) := by
  rw [pNormalPDFReal_def, ite_eq_left hp]

@[simp, grind =]
theorem pNormalPDFReal_of_nonpos {p : ℝ} (hp : p ≤ 0) (x : ℝ) :
    pNormalPDFReal p x = 0 := by
  rw [pNormalPDFReal_def, ite_eq_right (not_lt.mpr hp)]

@[simp, grind =]
theorem pNormalPDFReal_neg (p x : ℝ) : pNormalPDFReal p (-x) = pNormalPDFReal p x := by
  simp [pNormalPDFReal_def, abs_neg]

theorem pNormalPDFReal_nonneg (p x : ℝ) : 0 ≤ pNormalPDFReal p x := by
  by_cases hp : 0 < p
  · rw [pNormalPDFReal_of_pos hp]; positivity
  · rw [pNormalPDFReal_of_nonpos (not_lt.mp hp)]

@[fun_prop]
theorem measurable_pNormalPDFReal (p : ℝ) : Measurable (pNormalPDFReal p) := by
  by_cases hp : 0 < p
  · have heq : pNormalPDFReal p = fun x ↦
        (p / (2 * √(2 * π))) * |x| ^ (p / 2 - 1) * Real.exp (-|x| ^ p / 2) :=
      funext (pNormalPDFReal_of_pos hp)
    rw [heq]
    exact (measurable_const.mul (continuous_abs.measurable.pow_const _)).mul
      (((continuous_abs.measurable.pow_const _).neg.div_const 2).exp)
  · have heq : pNormalPDFReal p = fun _ ↦ (0 : ℝ) :=
      funext (pNormalPDFReal_of_nonpos (not_lt.mp hp))
    rw [heq]; exact measurable_const

/-- At `p = 2`, `pNormalPDFReal 2` equals the standard Gaussian density `gaussianPDFReal 0 1`. -/
theorem pNormalPDFReal_two_eq_gaussianPDFReal (x : ℝ) :
    pNormalPDFReal 2 x = gaussianPDFReal 0 1 x := by
  rw [pNormalPDFReal_of_pos zero_lt_two, gaussianPDFReal]
  have hpow : |x| ^ (2 / 2 - 1 : ℝ) = 1 := by norm_num
  have hexp : -|x| ^ (2 : ℝ) / 2 = -((x - 0) ^ 2) / (2 * ((1 : ℝ≥0) : ℝ)) := by
    rw [Real.rpow_two, sq_abs, NNReal.coe_one]; ring
  have hs : √(2 * π) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hpref : (2 : ℝ) / (2 * √(2 * π)) = (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
    rw [NNReal.coe_one, mul_one]; field_simp
  rw [hpow, mul_one, hexp, hpref]

/-- `ℝ≥0∞`-valued density of the standard $p$-normal distribution. -/
def pNormalPDF (p x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (pNormalPDFReal p x)

lemma pNormalPDF_def (p x : ℝ) : pNormalPDF p x = ENNReal.ofReal (pNormalPDFReal p x) := rfl

@[fun_prop]
theorem measurable_pNormalPDF (p : ℝ) : Measurable (pNormalPDF p) :=
  (measurable_pNormalPDFReal p).ennreal_ofReal

@[simp, grind =]
theorem pNormalPDF_neg (p x : ℝ) : pNormalPDF p (-x) = pNormalPDF p x := by
  simp [pNormalPDF_def]

/-- The standard $p$-normal law $\mathcal{N}_p(0, 1)$ on `ℝ`. -/
def pNormalMeasure (p : ℝ) : Measure ℝ := volume.withDensity (pNormalPDF p)

lemma pNormalMeasure_def (p : ℝ) : pNormalMeasure p = volume.withDensity (pNormalPDF p) := rfl

@[simp]
theorem pNormalMeasure_of_nonpos {p : ℝ} (hp : p ≤ 0) : pNormalMeasure p = 0 := by
  have hpdf : pNormalPDF p = 0 := funext fun x ↦ by
    rw [pNormalPDF_def, pNormalPDFReal_of_nonpos hp, ENNReal.ofReal_zero]; rfl
  rw [pNormalMeasure_def, hpdf, withDensity_zero]

/-- At `p = 2`, `pNormalMeasure 2` coincides with `gaussianReal 0 1`. -/
@[simp]
theorem pNormalMeasure_two_eq_gaussianReal : pNormalMeasure 2 = gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, pNormalMeasure_def]
  congr 1; funext x
  rw [gaussianPDF_def, pNormalPDF_def, pNormalPDFReal_two_eq_gaussianPDFReal]

/-- Every `pNormalMeasure p` is invariant under negation (`IsNegInvariant`). -/
instance instIsNegInvariantPNormalMeasure (p : ℝ) : (pNormalMeasure p).IsNegInvariant where
  neg_eq_self := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.neg_apply]
    change (pNormalMeasure p) (Neg.neg ⁻¹' s) = (pNormalMeasure p) s
    rw [pNormalMeasure_def, withDensity_apply _ (hs.preimage measurable_neg),
      withDensity_apply _ hs]
    have hpre : ∀ x, (Neg.neg ⁻¹' s).indicator (pNormalPDF p) x =
        (s.indicator (pNormalPDF p)) (-x) := fun x ↦ by
      by_cases hx : -x ∈ s
      · simp [hx, pNormalPDF_neg]
      · simp [hx]
    have hset1 : ∫⁻ x in Neg.neg ⁻¹' s, pNormalPDF p x =
        ∫⁻ x, (Neg.neg ⁻¹' s).indicator (pNormalPDF p) x :=
      (lintegral_indicator (hs.preimage measurable_neg) _).symm
    have hset2 : ∫⁻ x in s, pNormalPDF p x = ∫⁻ x, s.indicator (pNormalPDF p) x :=
      (lintegral_indicator hs _).symm
    rw [hset1, hset2, lintegral_congr hpre]
    exact lintegral_neg_eq_self _

private lemma hasDerivAt_cdf_gaussianReal_rpow {p y : ℝ} (hp : 0 < p) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t ^ (p / 2))) (pNormalPDFReal p y) y := by
  have h1 := (hasDerivAt_id y).rpow_const (p := p / 2) (Or.inl hy.ne')
  have h2 := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (y ^ (p / 2))
  refine (h2.comp y h1).congr_deriv ?_
  rw [gaussianPDFReal, pNormalPDFReal_of_pos hp, NNReal.coe_one, mul_one, mul_one, id_eq,
    sub_zero, abs_of_pos hy, ← Real.rpow_natCast (y ^ (p / 2)) 2, ← Real.rpow_mul hy.le,
    show (p / 2) * (2 : ℕ) = p by push_cast; ring, Real.sqrt_mul zero_le_two]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hspi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

private lemma pNormalMeasure_Ioc {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    (pNormalMeasure p) (Set.Ioc a b) = ENNReal.ofReal
      (cdf (gaussianReal 0 1) (b ^ (p / 2)) - cdf (gaussianReal 0 1) (a ^ (p / 2))) := by
  have hcont : ContinuousOn (pNormalPDFReal p) (Set.Icc a b) := by
    have h_eq : pNormalPDFReal p = fun u ↦
        (p / (2 * √(2 * π))) * |u| ^ (p / 2 - 1) * Real.exp (-|u| ^ p / 2) :=
      funext (pNormalPDFReal_of_pos hp)
    rw [h_eq]
    refine (continuousOn_const.mul (continuous_abs.continuousOn.rpow_const fun _ hu ↦
      Or.inl (abs_ne_zero.mpr (ha.trans_le (Set.mem_Icc.mp hu).1).ne'))).mul ?_
    exact Real.continuous_exp.comp_continuousOn
      ((continuous_abs.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le).neg.div_const 2)
  have hint : IntervalIntegrable (pNormalPDFReal p) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hint_eq : ∫ y in Set.Ioc a b, pNormalPDFReal p y =
      cdf (gaussianReal 0 1) (b ^ (p / 2)) - cdf (gaussianReal 0 1) (a ^ (p / 2)) := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_cdf_gaussianReal_rpow hp
        (ha.trans_le (Set.mem_Icc.mp (Set.uIcc_of_le hab ▸ hy)).1)) hint
  rw [pNormalMeasure_def, withDensity_apply _ measurableSet_Ioc]
  simp_rw [pNormalPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ pNormalPDFReal_nonneg _ _), hint_eq]

private lemma pNormalMeasure_Ioi {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    (pNormalMeasure p) (Set.Ioi x) = ENNReal.ofReal (1 - cdf (gaussianReal 0 1) (x ^ (p / 2))) := by
  let s : ℕ → Set ℝ := fun k ↦ Set.Ioc x (x + (k : ℝ) + 1)
  have hmono : Monotone s := fun i j hij _ hy ↦ ⟨hy.1, hy.2.trans (by gcongr)⟩
  have huni : ⋃ k : ℕ, s k = Set.Ioi x := by
    ext y; simp only [Set.mem_iUnion, s, Set.mem_Ioc, Set.mem_Ioi]
    refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hy ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt y; exact ⟨k, hy, by linarith⟩
  have hsup : (pNormalMeasure p) (⋃ k : ℕ, s k) = ⨆ k, (pNormalMeasure p) (s k) :=
    hmono.measure_iUnion
  rw [huni] at hsup
  have hterm : ∀ k : ℕ, (pNormalMeasure p) (s k) = ENNReal.ofReal
      (cdf (gaussianReal 0 1) ((x + (k : ℝ) + 1) ^ (p / 2)) -
        cdf (gaussianReal 0 1) (x ^ (p / 2))) := fun k ↦
    pNormalMeasure_Ioc hp hx (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have ht1 : Tendsto (fun k : ℕ ↦ x + (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim_cdf : Tendsto (fun k : ℕ ↦
      cdf (gaussianReal 0 1) ((x + (k : ℝ) + 1) ^ (p / 2)) -
        cdf (gaussianReal 0 1) (x ^ (p / 2))) atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) (x ^ (p / 2)))) :=
    ((tendsto_cdf_atTop (gaussianReal 0 1)).comp
      ((tendsto_rpow_atTop (half_pos hp)).comp ht1)).sub tendsto_const_nhds
  have hlim_enn : Tendsto (fun k : ℕ ↦ (pNormalMeasure p) (s k)) atTop
      (𝓝 (ENNReal.ofReal (1 - cdf (gaussianReal 0 1) (x ^ (p / 2))))) := by
    simp_rw [hterm]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_cdf
  have hlim_meas : Tendsto (fun k : ℕ ↦ (pNormalMeasure p) (s k)) atTop
      (𝓝 (⨆ k, (pNormalMeasure p) (s k))) :=
    tendsto_atTop_iSup fun i j hij ↦ measure_mono (hmono hij)
  exact hsup.trans (tendsto_nhds_unique hlim_meas hlim_enn)

private lemma pNormalMeasure_Ioi_zero {p : ℝ} (hp : 0 < p) :
    (pNormalMeasure p) (Set.Ioi 0) = ENNReal.ofReal (1 / 2) := by
  let s : ℕ → Set ℝ := fun k ↦ Set.Ioi (1 / ((k : ℝ) + 1))
  have hmono : Monotone s := fun i j hij _ hy ↦
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hy
  have huni : ⋃ k : ℕ, s k = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_iUnion, s, Set.mem_Ioi]
    refine ⟨fun ⟨k, hk⟩ ↦ lt_trans (by positivity) hk, fun hy ↦ exists_nat_one_div_lt hy⟩
  have hsup : (pNormalMeasure p) (⋃ k : ℕ, s k) = ⨆ k, (pNormalMeasure p) (s k) :=
    hmono.measure_iUnion
  rw [huni] at hsup
  have hterm : ∀ k : ℕ, (pNormalMeasure p) (s k) = ENNReal.ofReal
      (1 - cdf (gaussianReal 0 1) ((1 / ((k : ℝ) + 1)) ^ (p / 2))) := fun k ↦
    pNormalMeasure_Ioi hp (by positivity)
  have ht1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ (p / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (p / 2)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (half_pos hp).le).continuousAt
    have hlim := hcont.tendsto.comp h0
    rw [Function.comp_def, Real.zero_rpow (half_pos hp).ne'] at hlim
    exact hlim
  have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) :=
    (show Differentiable ℝ (cdf (gaussianReal 0 1)) from
      fun u ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).differentiableAt).continuous
  have hlim_cdf : Tendsto (fun k : ℕ ↦
      1 - cdf (gaussianReal 0 1) ((1 / ((k : ℝ) + 1)) ^ (p / 2))) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun k : ℕ ↦
        cdf (gaussianReal 0 1) ((1 / ((k : ℝ) + 1)) ^ (p / 2))) atTop
        (𝓝 (cdf (gaussianReal 0 1) 0)) := hcont_cdf.continuousAt.tendsto.comp ht1
    rw [cdf_gaussianReal_self 0 one_ne_zero] at h0
    simpa [one_div, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hlim_enn : Tendsto (fun k : ℕ ↦ (pNormalMeasure p) (s k)) atTop
      (𝓝 (ENNReal.ofReal (1 / 2))) := by
    simp_rw [hterm]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_cdf
  have hlim_meas : Tendsto (fun k : ℕ ↦ (pNormalMeasure p) (s k)) atTop
      (𝓝 (⨆ k, (pNormalMeasure p) (s k))) :=
    tendsto_atTop_iSup fun i j hij ↦ measure_mono (hmono hij)
  exact hsup.trans (tendsto_nhds_unique hlim_meas hlim_enn)

/-- Every `pNormalMeasure p` (`p > 0`) is a probability measure. -/
theorem isProbabilityMeasure_pNormalMeasure {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (pNormalMeasure p) := by
  refine ⟨?_⟩
  have hneg : (pNormalMeasure p) (Set.Iio 0) = (pNormalMeasure p) (Set.Ioi 0) := by
    have hsym := Measure.IsNegInvariant.neg_eq_self (μ := pNormalMeasure p)
    conv_lhs => rw [← hsym, Measure.neg_apply]
    congr 1; ext x; simp
  have hzero : (pNormalMeasure p) ({0} : Set ℝ) = 0 := by
    rw [pNormalMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_singleton, Real.volume_singleton]; simp
  have huniv : (Set.univ : Set ℝ) = (Set.Iio 0 ∪ ({0} : Set ℝ)) ∪ Set.Ioi 0 := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff,
      Set.mem_Ioi, true_iff]
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd1 : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) :=
    Set.disjoint_singleton_right.mpr (Set.notMem_Iio.mpr le_rfl)
  have hd2 : Disjoint (Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ hx hxo ↦ by
      rcases hx with hlt | rfl
      · exact (Set.mem_Iio.mp hlt).not_gt (Set.mem_Ioi.mp hxo)
      · exact (Set.mem_Ioi.mp hxo).ne' rfl
  rw [huniv, measure_union hd2 measurableSet_Ioi,
    measure_union hd1 (measurableSet_singleton 0), hzero, hneg, add_zero,
    pNormalMeasure_Ioi_zero hp, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private def pNormalMap (p u : ℝ) : ℝ := Real.sign u * |u| ^ (2 / p)

private lemma measurable_pNormalMap (p : ℝ) : Measurable (pNormalMap p) :=
  (Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)).mul
    (continuous_abs.measurable.pow_const _)

private lemma abs_pNormalMap_rpow {p : ℝ} (hp : 0 < p) (x : ℝ) :
    |pNormalMap p x| ^ p = x ^ 2 := by
  dsimp [pNormalMap]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hp.ne']
  · have hsign : |Real.sign x| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]
    rw [abs_mul, hsign, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      ← Real.rpow_mul (abs_nonneg x), show (2 / p) * p = 2 by field_simp [hp.ne'],
      Real.rpow_two, sq_abs]

/-- **Pushforward construction of the standard $p$-normal distribution** (`p > 0`):
`(gaussianReal 0 1).map (fun x ↦ Real.sign x * |x| ^ (2 / p)) = pNormalMeasure p`. -/
theorem map_sign_mul_abs_rpow_gaussianReal_eq_pNormalMeasure {p : ℝ} (hp : 0 < p) :
    (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sign x * |x| ^ (2 / p)) = pNormalMeasure p := by
  let _ : IsProbabilityMeasure (pNormalMeasure p) := isProbabilityMeasure_pNormalMeasure hp
  let φ : ℝ → ℝ := pNormalMap p
  have hφ_meas : Measurable φ := measurable_pNormalMap p
  let _ : IsProbabilityMeasure ((gaussianReal 0 1).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).2 inferInstance
  change (gaussianReal 0 1).map φ = pNormalMeasure p
  apply Measure.eq_of_cdf
  ext x
  have _ : NullSingletonClass (pNormalMeasure p) := by
    rw [pNormalMeasure_def]; infer_instance
  have hcdf_map : ((gaussianReal 0 1).map φ).real (Set.Iic x) =
      if 0 < x then cdf (gaussianReal 0 1) (x ^ (p / 2))
      else if x = 0 then 1 / 2
      else cdf (gaussianReal 0 1) (-((-x) ^ (p / 2))) := by
    rw [measureReal_def, Measure.map_apply hφ_meas measurableSet_Iic, ← measureReal_def]
    have hpre_eq : φ ⁻¹' Set.Iic x = Set.Iic (if 0 < x then x ^ (p / 2)
        else if x = 0 then 0 else -((-x) ^ (p / 2))) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, φ, pNormalMap]
      split_ifs with hx_pos hx0
      · rcases le_or_gt u 0 with hu | hu
        · have hle0 : Real.sign u * |u| ^ (2 / p) ≤ 0 := by
            rcases hu.lt_or_eq with hlt | rfl
            · rw [Real.sign_of_neg hlt]; linarith [Real.rpow_nonneg (abs_nonneg u) (2 / p)]
            · simp
          exact iff_of_true (hle0.trans hx_pos.le) (hu.trans (Real.rpow_nonneg hx_pos.le _))
        · rw [Real.sign_of_pos hu, one_mul, abs_of_pos hu]
          exact ⟨fun h ↦ (Real.rpow_le_rpow (Real.rpow_nonneg hu.le _) h
              (half_pos hp).le).trans_eq' (by rw [← Real.rpow_mul hu.le,
              show (2 / p) * (p / 2) = 1 by field_simp [hp.ne'], Real.rpow_one]),
            fun h ↦ (Real.rpow_le_rpow hu.le h (div_pos zero_lt_two hp).le).trans_eq
              (by rw [← Real.rpow_mul hx_pos.le,
                show (p / 2) * (2 / p) = 1 by field_simp [hp.ne'], Real.rpow_one])⟩
      · subst hx0
        rcases lt_trichotomy u 0 with hu | rfl | hu
        · rw [Real.sign_of_neg hu]
          exact iff_of_true (by linarith [Real.rpow_nonneg (abs_nonneg u) (2 / p)]) hu.le
        · simp
        · rw [Real.sign_of_pos hu, one_mul, abs_of_pos hu]
          exact iff_of_false (not_le.mpr (Real.rpow_pos_of_pos hu (2 / p)))
            (not_le.mpr hu)
      · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx_pos) hx0
        rcases le_or_gt 0 u with hu | hu
        · have hge0 : 0 ≤ Real.sign u * |u| ^ (2 / p) := by
            rcases hu.lt_or_eq with hpos | rfl
            · rw [Real.sign_of_pos hpos, one_mul]; exact Real.rpow_nonneg (abs_nonneg u) _
            · simp
          have hneg : -((-x) ^ (p / 2)) < 0 :=
            neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hx_neg) _)
          exact iff_of_false (not_le.mpr (hx_neg.trans_le hge0)) (not_le.mpr (hneg.trans_le hu))
        · rw [Real.sign_of_neg hu, neg_one_mul, abs_of_neg hu, neg_le, le_neg]
          exact ⟨fun h ↦ (Real.rpow_le_rpow (neg_pos.mpr hx_neg).le h
              (half_pos hp).le).trans_eq (by rw [← Real.rpow_mul (neg_pos.mpr hu).le,
              show (2 / p) * (p / 2) = 1 by field_simp [hp.ne'], Real.rpow_one]),
            fun h ↦ (Real.rpow_le_rpow (Real.rpow_nonneg (neg_pos.mpr hx_neg).le _) h
              (div_pos zero_lt_two hp).le).trans_eq'
              (by rw [← Real.rpow_mul (neg_pos.mpr hx_neg).le,
                show (p / 2) * (2 / p) = 1 by field_simp [hp.ne'], Real.rpow_one])⟩
    rw [hpre_eq, ← cdf_eq_real]
    split_ifs <;> simp [cdf_gaussianReal_self 0 one_ne_zero]
  have hcdf_pnorm : (pNormalMeasure p).real (Set.Iic x) =
      if 0 < x then cdf (gaussianReal 0 1) (x ^ (p / 2))
      else if x = 0 then 1 / 2
      else cdf (gaussianReal 0 1) (-((-x) ^ (p / 2))) := by
    split_ifs with hx_pos hx0
    · rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ, measureReal_def,
        pNormalMeasure_Ioi hp hx_pos, ENNReal.toReal_ofReal (sub_nonneg.mpr (cdf_le_one _ _))]
      ring
    · subst hx0
      have hss : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ ({0} : Set ℝ) := by
        ext y; simp [le_iff_lt_or_eq]
      have hIio : (pNormalMeasure p) (Set.Iio 0) = (pNormalMeasure p) (Set.Ioi 0) := by
        have hsym := Measure.IsNegInvariant.neg_eq_self (μ := pNormalMeasure p)
        conv_lhs => rw [← hsym, Measure.neg_apply]
        congr 1; ext y; simp
      rw [measureReal_def, hss, measure_union (Set.disjoint_singleton_right.mpr
        (Set.notMem_Iio.mpr le_rfl)) (measurableSet_singleton 0),
        NullSingletonClass.measure_singleton 0, add_zero, hIio, pNormalMeasure_Ioi_zero hp,
        ENNReal.toReal_ofReal (by norm_num)]
    · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx_pos) hx0
      have hneg : (pNormalMeasure p) (Set.Iic x) = (pNormalMeasure p) (Set.Ici (-x)) := by
        have hsym := Measure.IsNegInvariant.neg_eq_self (μ := pNormalMeasure p)
        conv_lhs => rw [← hsym, Measure.neg_apply]
        congr 1; ext y; simp
      have hci : (pNormalMeasure p) (Set.Ici (-x)) = (pNormalMeasure p) (Set.Ioi (-x)) := by
        have hss : Set.Ici (-x) = Set.Ioi (-x) ∪ ({-x} : Set ℝ) := by
          ext y; simp [le_iff_lt_or_eq, or_comm]
        rw [hss, measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
          (measurableSet_singleton (-x)), NullSingletonClass.measure_singleton (-x), add_zero]
      rw [measureReal_def, hneg, hci, pNormalMeasure_Ioi hp (neg_pos.mpr hx_neg),
        ENNReal.toReal_ofReal (sub_nonneg.mpr (cdf_le_one _ _)), cdf_gaussianReal_zero_one_neg]
  rw [cdf_eq_real, cdf_eq_real, hcdf_pnorm, hcdf_map]

/-- The standard $p$-normal distribution has mean `0`. -/
@[simp]
theorem integral_id_pNormalMeasure (p : ℝ) : ∫ x : ℝ, x ∂pNormalMeasure p = 0 :=
  MeasureTheory.integral_eq_zero_of_odd fun _ ↦ rfl

/-- For `p > 0`, `x ↦ |x| ^ p` is integrable under `pNormalMeasure p`. -/
theorem integrable_abs_rpow_pNormalMeasure {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (pNormalMeasure p) := by
  rw [← map_sign_mul_abs_rpow_gaussianReal_eq_pNormalMeasure hp]
  change Integrable (fun x : ℝ ↦ |x| ^ p) ((gaussianReal 0 1).map (pNormalMap p))
  rw [integrable_map_measure (continuous_abs.measurable.pow_const _).aestronglyMeasurable
    (measurable_pNormalMap p).aemeasurable]
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.congr
    (ae_of_all _ fun x ↦ (abs_pNormalMap_rpow hp x).symm)

/-- The $p$-th absolute moment of `pNormalMeasure p` (`p > 0`) equals `1`. -/
@[simp]
theorem integral_abs_rpow_pNormalMeasure {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, |x| ^ p ∂pNormalMeasure p = 1 := by
  rw [← map_sign_mul_abs_rpow_gaussianReal_eq_pNormalMeasure hp]
  change ∫ x : ℝ, |x| ^ p ∂((gaussianReal 0 1).map (pNormalMap p)) = 1
  rw [integral_map (measurable_pNormalMap p).aemeasurable
      (continuous_abs.measurable.pow_const _).aestronglyMeasurable]
  simp_rw [abs_pNormalMap_rpow hp]
  have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  simp only [variance_id_gaussianReal, NNReal.coe_one, Pi.pow_apply, id_eq,
    integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hv
  exact hv.symm

/-- The standard $p$-normal distribution (`p > 0`) has $p$-sub-exponential tail decay. -/
theorem hasSubExpTailDecay_id_pNormalMeasure {p : ℝ} (hp : 0 < p) :
    HasSubExpTailDecay p id (pNormalMeasure p) := by
  let _ : IsProbabilityMeasure (pNormalMeasure p) := isProbabilityMeasure_pNormalMeasure hp
  rw [hasSubExpTailDecay_iff_measureReal]
  refine ⟨hp, 1, (2 : ℝ) ^ (1 / p), zero_lt_one, Real.rpow_pos_of_pos two_pos _, fun t ht ↦ ?_⟩
  rw [← map_sign_mul_abs_rpow_gaussianReal_eq_pNormalMeasure hp]
  change ((gaussianReal 0 1).map (pNormalMap p)).real {y : ℝ | t ≤ |y|} ≤ _
  rw [measureReal_def, Measure.map_apply (measurable_pNormalMap p)
    (measurableSet_le measurable_const continuous_abs.measurable), ← measureReal_def]
  have hsub : pNormalMap p ⁻¹' {y : ℝ | t ≤ |y|} ⊆ {x : ℝ | t ≤ |x| ^ (2 / p)} := by
    intro x (hx : t ≤ |pNormalMap p x|)
    dsimp [pNormalMap] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa [abs_zero, Real.zero_rpow (div_pos two_pos hp).ne'] using hx
    · have hsign : |Real.sign x| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero x hx0 with h | h <;> simp [h]
      rwa [abs_mul, hsign, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)] at hx
  refine (measureReal_mono hsub).trans ?_
  simpa using measureReal_mul_abs_rpow_gaussianReal_ge_le hp zero_lt_one ht

end PNormal

/-! ### Vector $p$-norms on `PiLp`, random-variable $L^p$ norms, and Orlicz maxima -/

section VectorLpAndMoments

variable {Ω : Type*} {n : ℕ}

/-- Real vector $X(\omega) \in \mathbb{R}^n$ equipped with the canonical `Mathlib` `PiLp`
$p$-norm topology and metric structure. -/
def vecLp (p : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) (fun i ↦ X i ω)

lemma vecLp_def (p : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    vecLp p X ω = WithLp.toLp (ENNReal.ofReal p) (fun i ↦ X i ω) := rfl

@[simp, grind =]
theorem vecLp_apply (p : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) (i : Fin n) :
    vecLp p X ω i = X i ω := rfl

/-- The vector $p$-norm $|X(\omega)|_p = \bigl(\sum_{i=1}^n |X_i(\omega)|^p\bigr)^{1/p}$ via
`PiLp`. -/
def vecLpNorm (p : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := ‖vecLp p X ω‖

lemma vecLpNorm_def (p : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    vecLpNorm p X ω = ‖vecLp p X ω‖ := rfl

private lemma piLp_norm_nonneg {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (v : PiLp q (fun _ : Fin n ↦ ℝ)) : 0 ≤ ‖v‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · have hpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    rw [PiLp.norm_eq_sum hpos]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Nonnegativity of `vecLpNorm p X ω` for all `p : ℝ`. -/
theorem vecLpNorm_nonneg (p : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) : 0 ≤ vecLpNorm p X ω := by
  rw [vecLpNorm_def]
  exact piLp_norm_nonneg ENNReal.ofReal_ne_top (vecLp p X ω)

/-- Explicit coordinate formula for `vecLpNorm p X ω` when `p > 0`. -/
theorem vecLpNorm_eq_sum {p : ℝ} (hp : 0 < p) (X : Fin n → Ω → ℝ) (ω : Ω) :
    vecLpNorm p X ω = (∑ i : Fin n, |X i ω| ^ p) ^ (1 / p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp.le]; exact hp
  rw [vecLpNorm_def, PiLp.norm_eq_sum hp', ENNReal.toReal_ofReal hp.le]
  rfl

/-- Exact `p`-th power identity `(vecLpNorm p X ω) ^ p = ∑ i, |X i ω| ^ p` for `p > 0`. -/
theorem vecLpNorm_rpow_eq_sum {p : ℝ} (hp : 0 < p) (X : Fin n → Ω → ℝ) (ω : Ω) :
    vecLpNorm p X ω ^ p = ∑ i : Fin n, |X i ω| ^ p := by
  rw [vecLpNorm_eq_sum hp, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

section MeasurableVectorLp

variable [MeasurableSpace Ω]

/-- Measurability of the `PiLp`-valued random vector `vecLp p X`. -/
theorem aestronglyMeasurable_vecLp {p : ℝ} {X : Fin n → Ω → ℝ} {μ : Measure Ω}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) :
    AEStronglyMeasurable (vecLp p X) μ :=
  ((PiLp.continuous_toLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable)).aestronglyMeasurable

/-- Measurability of `vecLpNorm p X` for `p > 0`. -/
theorem aestronglyMeasurable_vecLpNorm {p : ℝ} (hp : 0 < p) {X : Fin n → Ω → ℝ} {μ : Measure Ω}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) :
    AEStronglyMeasurable (vecLpNorm p X) μ := by
  have heq : vecLpNorm p X = fun ω ↦ (∑ i : Fin n, |X i ω| ^ p) ^ (1 / p) :=
    funext fun ω ↦ vecLpNorm_eq_sum hp X ω
  rw [heq]
  exact ((Finset.aemeasurable_fun_sum _ fun i _ ↦
    (continuous_abs.measurable.comp_aemeasurable (hX i).aemeasurable).pow_const p).pow_const
    (1 / p)).aestronglyMeasurable

/-- Random-variable $L^p$ norm $\|Z\|_{L^p} = (\mathbb{E}|Z|^p)^{1/p}$ via
`MeasureTheory.eLpNorm`. -/
def lpNormRV (p : ℝ) (Z : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (MeasureTheory.eLpNorm Z (ENNReal.ofReal p) μ).toReal

lemma lpNormRV_def (p : ℝ) (Z : Ω → ℝ) (μ : Measure Ω) :
    lpNormRV p Z μ = (MeasureTheory.eLpNorm Z (ENNReal.ofReal p) μ).toReal := rfl

/-- Nonnegativity of `lpNormRV p Z μ`. -/
theorem lpNormRV_nonneg (p : ℝ) (Z : Ω → ℝ) (μ : Measure Ω) : 0 ≤ lpNormRV p Z μ :=
  ENNReal.toReal_nonneg

/-- For `p > 0`, a.e.-strongly-measurable `Z`, and integrable `|Z| ^ p`, `lpNormRV p Z μ` equals
`(∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p)`. -/
theorem lpNormRV_eq_rpow_integral_abs_rpow {p : ℝ} (hp : 0 < p) {Z : Ω → ℝ} {μ : Measure Ω}
    (hZ : AEStronglyMeasurable Z μ) (hint : Integrable (fun ω ↦ |Z ω| ^ p) μ) :
    lpNormRV p Z μ = (∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lpNormRV_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hZ,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  have heq : ∫⁻ ω, ‖Z ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, |Z ω| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

/-- `p`-th power identity `(lpNormRV p Z μ) ^ p = ∫ ω, |Z ω| ^ p ∂μ` under integrability. -/
theorem lpNormRV_rpow_eq_integral_abs_rpow {p : ℝ} (hp : 0 < p) {Z : Ω → ℝ} {μ : Measure Ω}
    (hZ : AEStronglyMeasurable Z μ) (hint : Integrable (fun ω ↦ |Z ω| ^ p) μ) :
    lpNormRV p Z μ ^ p = ∫ ω, |Z ω| ^ p ∂μ := by
  rw [lpNormRV_eq_rpow_integral_abs_rpow hp hZ hint,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- If every coordinate `X i` has integrable `|X i| ^ p` (`p > 0`), then
`lpNormRV p (vecLpNorm p X) μ ^ p = ∑ i, ∫ ω, |X i ω| ^ p ∂μ`. -/
theorem lpNormRV_vecLpNorm_rpow_eq_sum_integral {p : ℝ} (hp : 0 < p) {X : Fin n → Ω → ℝ}
    {μ : Measure Ω} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ p) μ) :
    lpNormRV p (vecLpNorm p X) μ ^ p = ∑ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ := by
  have hint_norm : Integrable (fun ω ↦ |vecLpNorm p X ω| ^ p) μ := by
    have heq : (fun ω ↦ |vecLpNorm p X ω| ^ p) = fun ω ↦ ∑ i : Fin n, |X i ω| ^ p :=
      funext fun ω ↦ by rw [abs_of_nonneg (vecLpNorm_nonneg p X ω), vecLpNorm_rpow_eq_sum hp]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ hint i
  rw [lpNormRV_rpow_eq_integral_abs_rpow hp (aestronglyMeasurable_vecLpNorm hp hX) hint_norm]
  simp_rw [fun ω ↦ abs_of_nonneg (vecLpNorm_nonneg p X ω), vecLpNorm_rpow_eq_sum hp]
  exact integral_finsetSum _ fun i _ ↦ hint i

/-- Equal-`L^p`-moment formula: when `hn : 0 < n`, `p > 0`, and `∫ |X i| ^ p = ∫ |X ⟨0, hn⟩| ^ p`,
`lpNormRV p (vecLpNorm p X) μ = (n : ℝ) ^ (1 / p) * lpNormRV p (X ⟨0, hn⟩) μ`. -/
theorem lpNormRV_vecLpNorm_eq_mul_rpow_of_eq {p : ℝ} (hp : 0 < p) (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {μ : Measure Ω} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ p) μ)
    (heq : ∀ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ) :
    lpNormRV p (vecLpNorm p X) μ = (n : ℝ) ^ (1 / p) * lpNormRV p (X ⟨0, hn⟩) μ := by
  have hint_norm : Integrable (fun ω ↦ |vecLpNorm p X ω| ^ p) μ := by
    have heq' : (fun ω ↦ |vecLpNorm p X ω| ^ p) = fun ω ↦ ∑ i : Fin n, |X i ω| ^ p :=
      funext fun ω ↦ by rw [abs_of_nonneg (vecLpNorm_nonneg p X ω), vecLpNorm_rpow_eq_sum hp]
    rw [heq']
    exact integrable_finsetSum _ fun i _ ↦ hint i
  rw [lpNormRV_eq_rpow_integral_abs_rpow hp (aestronglyMeasurable_vecLpNorm hp hX) hint_norm,
    lpNormRV_eq_rpow_integral_abs_rpow hp (hX ⟨0, hn⟩) (hint ⟨0, hn⟩)]
  have hsum : ∫ ω, |vecLpNorm p X ω| ^ p ∂μ = (n : ℝ) * ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ := by
    simp_rw [fun ω ↦ abs_of_nonneg (vecLpNorm_nonneg p X ω), vecLpNorm_rpow_eq_sum hp]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, Real.mul_rpow (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ by positivity)]

/-- Maximum coordinate $\psi_p$-norm $K_p = \max_{1 \le i \le n} \|X_i\|_{\psi_p}$
(`0` for `n = 0`). -/
def maxPsiOrliczNorm (p : ℝ) (X : Fin n → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ((Finset.univ.sup (fun i : Fin n ↦
    (⟨psiOrliczNorm p (X i) μ, psiOrliczNorm_nonneg p (X i) μ⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

lemma maxPsiOrliczNorm_def (p : ℝ) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    maxPsiOrliczNorm p X μ = ((Finset.univ.sup (fun i : Fin n ↦
      (⟨psiOrliczNorm p (X i) μ, psiOrliczNorm_nonneg p (X i) μ⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `maxPsiOrliczNorm p X μ`. -/
theorem maxPsiOrliczNorm_nonneg (p : ℝ) (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    0 ≤ maxPsiOrliczNorm p X μ := by
  rw [maxPsiOrliczNorm_def]; exact NNReal.coe_nonneg _

/-- Each coordinate $\psi_p$-norm is bounded above by `maxPsiOrliczNorm`. -/
theorem psiOrliczNorm_le_maxPsiOrliczNorm (p : ℝ) (X : Fin n → Ω → ℝ) (μ : Measure Ω)
    (i : Fin n) : psiOrliczNorm p (X i) μ ≤ maxPsiOrliczNorm p X μ := by
  rw [maxPsiOrliczNorm_def]
  exact_mod_cast Finset.le_sup (f := fun j : Fin n ↦
    (⟨psiOrliczNorm p (X j) μ, psiOrliczNorm_nonneg p (X j) μ⟩ : ℝ≥0)) (Finset.mem_univ i)

/-- If all coordinates have equal $\psi_p$-norm `c ≥ 0` (`n > 0`), `maxPsiOrliczNorm p X μ = c`. -/
theorem maxPsiOrliczNorm_eq_const_of_forall_eq (p : ℝ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (μ : Measure Ω) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i : Fin n, psiOrliczNorm p (X i) μ = c) :
    maxPsiOrliczNorm p X μ = c := by
  refine le_antisymm ?_ ((h ⟨0, hn⟩).symm.trans_le (psiOrliczNorm_le_maxPsiOrliczNorm p X μ _))
  rw [maxPsiOrliczNorm_def]
  have hle : (Finset.univ.sup fun i : Fin n ↦
      (⟨psiOrliczNorm p (X i) μ, psiOrliczNorm_nonneg p (X i) μ⟩ : ℝ≥0)) ≤ (⟨c, hc⟩ : ℝ≥0) :=
    Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (h i).le
  exact_mod_cast hle

end MeasurableVectorLp

end VectorLpAndMoments

end Papers.arxiv_1909_06776
