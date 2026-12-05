module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09299.AppendixSymmetry

/-!
# Sharp Oscillatory Integral Estimates for the Structurally Damped Wave Kernel

Local and global integrability and sharp dimension-dependent two-sided bounds ($n = 1$, $n = 2$,
$n \ge 3$) for $\int e^{-t\|\xi\|^4} \frac{\sin^2(t\|\xi\|)}{\|\xi\|^2}\,d\xi$ on
$\overline{B}(0,1)$ and $\mathbb{R}^n$, formalizing Section 7 (Lemmas 7.3–7.5 and the full-space
upper bound) of `main.tex` (`arXiv:1907.09299`).

## Main declarations

* `integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq`,
  `integrable_exp_mul_sin_sq_div_norm_sq`: ball and full-space integrability of the oscillatory
  kernel.
* `exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_one`,
  `exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_two`,
  `exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_of_three_le`: sharp two-sided
  asymptotic bounds on $\overline{B}(0, 1)$ in dimensions $n = 1$, $n = 2$, and $n \ge 3$.
* `integral_exp_mul_sin_sq_div_norm_sq_le`: unified full-space upper bound on $\mathbb{R}^n$ for
  all $n \ge 1$ and $t \ge e$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`):
  * Section 7 (Lemma 7.3, Eq. (7.4)):
    `exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_one`.
  * Section 7 (Lemma 7.4, Eq. (7.5)):
    `exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_two`.
  * Section 7 (Lemma 7.5, Eq. (7.6)):
    `exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_of_three_le`.
  * Section 7 (full-space upper bound): `integral_exp_mul_sin_sq_div_norm_sq_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise Real

namespace Papers.arxiv_1907_09299

section OscillatoryBallAndFullSpace

private lemma exp_neg_fourth_le_one {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : Real.exp (-t * r ^ 4) ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht)
    (by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]; exact sq_nonneg _))

private lemma rpow_neg_two_eq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma mul_rpow_neg_quarter_four {t : ℝ} (ht : 0 < t) :
    t * (t ^ (-(1 / 4 : ℝ))) ^ 4 = 1 := by
  have : (t ^ (-(1 / 4 : ℝ))) ^ 4 = t ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul ht.le]; norm_num
  rw [this, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']

private lemma oscKernel_nonneg {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma sin_sq_le_sq (x : ℝ) : Real.sin x ^ 2 ≤ x ^ 2 := by
  rw [← sq_abs (Real.sin x), ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2

private lemma measurable_oscKernel {n : ℕ} (t : ℝ) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) :=
  (Real.continuous_exp.measurable.comp
    (measurable_const.mul (continuous_norm.pow 4).measurable)).mul
    (((Real.continuous_sin.comp (continuous_const.mul continuous_norm)).pow 2).measurable.div
      (continuous_norm.pow 2).measurable)

/-- Local integrability on $\overline{B}(0, R)$ of the oscillatory wave kernel
$\xi \mapsto e^{-t\|\xi\|^4} \frac{\sin^2(t\|\xi\|)}{\|\xi\|^2}$ for all $n \in \mathbb{N}$ and
$t \ge 0$. -/
theorem integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (R : ℝ) :
    IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2))
      (Metric.closedBall 0 R) volume := by
  refine (integrableOn_const (C := t ^ 2) measure_closedBall_lt_top.ne).mono'
    (measurable_oscKernel t).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (oscKernel_nonneg t ξ)]
  by_cases h0 : ‖ξ‖ = 0
  · rw [h0, zero_pow two_ne_zero, div_zero, mul_zero]; positivity
  · have hdiv : Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2 ≤ t ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm h0)))]
      exact (sin_sq_le_sq (t * ‖ξ‖)).trans_eq (by ring)
    exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (exp_neg_fourth_le_one ht _)).trans hdiv

/-- Global integrability on $\mathbb{R}^n$ of
$\xi \mapsto e^{-t\|\xi\|^4} \frac{\sin^2(t\|\xi\|)}{\|\xi\|^2}$ for every $t > 0$. -/
theorem integrable_exp_mul_sin_sq_div_norm_sq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2))
      volume := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  rw [← integrableOn_univ, ← Set.union_compl_self B, integrableOn_union]
  refine ⟨integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq n ht.le 1, ?_⟩
  refine (integrable_exp_neg_fourth n ht).integrableOn.mono'
    (measurable_oscKernel t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
  have h1 : 1 < ‖ξ‖ := not_le.1 (by simpa [B] using hξ)
  rw [Real.norm_of_nonneg (oscKernel_nonneg t ξ)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (div_le_one_of_le₀ ((Real.sin_sq_le_one _).trans (one_le_pow₀ h1.le)) (sq_nonneg _))

private lemma Ioo_split_setIntegral_of_pos {g : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hg : IntegrableOn g (Set.Ioo 0 1) volume) :
    ∫ r in Set.Ioo 0 1, g r = (∫ r in Set.Ioo 0 a, g r) + (∫ r in Set.Ico a 1, g r) := by
  have hdisj : Disjoint (Set.Ioo 0 a) (Set.Ico a 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ (not_le_of_gt h1.2) h2.1
  rw [← Set.Ioo_union_Ico_eq_Ioo ha0 ha1, setIntegral_union hdisj measurableSet_Ico
    (hg.mono_set (Set.Ioo_subset_Ioo_right ha1))
    (hg.mono_set fun _ hr ↦ ⟨ha0.trans_le hr.1, hr.2⟩)]

private lemma fin_one_upper_bound {t : ℝ} (ht : 1 ≤ t) :
    ∫ r in Set.Ioo (0 : ℝ) 1, Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r ^ 2) ≤ 2 * t := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r ^ 2)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have ha0 : 0 < 1 / t := by positivity
  have ha1 : 1 / t ≤ 1 := div_le_self zero_le_one ht
  have hg_int : IntegrableOn g (Set.Ioo 0 1) volume := by
    simpa using (integrableOn_closedBall_radial_iff le_rfl 1 g).1
      (integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq 1 ht_pos.le 1)
  have hI1 : ∫ r in Set.Ioo 0 (1 / t), g r ≤ t := by
    calc
      ∫ r in Set.Ioo 0 (1 / t), g r ≤ ∫ _ in Set.Ioo 0 (1 / t), t ^ 2 :=
        setIntegral_mono_on (hg_int.mono_set (Set.Ioo_subset_Ioo_right ha1))
          (integrableOn_const (C := t ^ 2) measure_Ioo_lt_top.ne) measurableSet_Ioo fun r hr ↦ by
            have hdiv : Real.sin (t * r) ^ 2 / r ^ 2 ≤ t ^ 2 := by
              rw [div_le_iff₀ (sq_pos_of_pos hr.1)]; exact (sin_sq_le_sq _).trans_eq (by ring)
            exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (sq_nonneg _))
              (exp_neg_fourth_le_one ht_pos.le r)).trans hdiv
      _ = t := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ha0.le, sub_zero]
          field_simp [ht_pos.ne']
  have hI2 : ∫ r in Set.Ico (1 / t) 1, g r ≤ t := by
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Set.uIcc (1 / t) 1) :=
      ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (by
        rw [Set.uIcc_of_le ha1] at hr; exact (ha0.trans_le hr.1).ne')
    have hint_ico : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Set.Ico (1 / t) 1) volume :=
      hcont.intervalIntegrable.1.congr_set_ae Ico_ae_eq_Ioc
    calc
      ∫ r in Set.Ico (1 / t) 1, g r ≤ ∫ r in Set.Ico (1 / t) 1, r ^ (-2 : ℝ) :=
        setIntegral_mono_on (hg_int.mono_set fun _ hr ↦ ⟨ha0.trans_le hr.1, hr.2⟩)
          hint_ico measurableSet_Ico fun r hr ↦ by
            have hr_pos : 0 < r := ha0.trans_le hr.1
            have hdiv : Real.sin (t * r) ^ 2 / r ^ 2 ≤ r ^ (-2 : ℝ) := by
              rw [rpow_neg_two_eq hr_pos, inv_eq_one_div]
              exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)
            exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (sq_nonneg _))
              (exp_neg_fourth_le_one ht_pos.le r)).trans hdiv
      _ = t - 1 := by
          rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha1,
            integral_rpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt ha0 zero_lt_one⟩),
            show (-2 : ℝ) + 1 = -1 by norm_num, Real.one_rpow, Real.rpow_neg_one,
            one_div, inv_inv]
          ring
      _ ≤ t := by linarith
  rw [Ioo_split_setIntegral_of_pos ha0 ha1 hg_int]; linarith

/-- Sharp $1$-dimensional oscillatory integral bounds on $\overline{B}(0, 1) \subset \mathbb{R}^1$:
there exist $0 < C_1 < C_2$ such that
$C_1 t \le \int_{\|\xi\| \le 1} e^{-t\|\xi\|^4} \frac{\sin^2(t\|\xi\|)}{\|\xi\|^2}\,d\xi \le C_2 t$
for sufficiently large $t$, and the upper bound holds for all $t \ge 1$. -/
theorem exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_one :
    ∃ C₁ > 0, ∃ C₂ > 0, C₁ < C₂ ∧
      (∀ᶠ t in atTop,
        C₁ * t ≤ ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ∧
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤ C₂ * t) ∧
      (∀ t ≥ (1 : ℝ),
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤ C₂ * t) := by
  set ω₁ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real Set.univ
  have hω₁ : 0 < ω₁ := toSphere_real_univ_pos le_rfl
  set C₁ : ℝ := ω₁ * Real.exp (-1) / 4
  set C₂ : ℝ := 2 * ω₁
  have hC₁_lt : C₁ < C₂ := by
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    dsimp only [C₁, C₂]; linarith [mul_lt_mul_of_pos_left hexp hω₁]
  have hupp : ∀ t ≥ (1 : ℝ),
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤ C₂ * t := fun t ht ↦ by
    rw [setIntegral_closedBall_radial le_rfl 1
      (fun r ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r ^ 2))]
    simp only [Nat.sub_self, pow_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left (fin_one_upper_bound ht) hω₁.le).trans_eq
      (by simp [C₂, ω₁]; ring)
  have hlow : ∀ t ≥ (1 : ℝ),
      C₁ * t ≤ ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) := fun t ht ↦ by
    let g : ℝ → ℝ := fun r ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r ^ 2)
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hg_int : IntegrableOn g (Set.Ioo 0 1) volume := by
      simpa using (integrableOn_closedBall_radial_iff le_rfl 1 g).1
        (integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq 1 ht_pos.le 1)
    have hsub : Set.Ioo (0 : ℝ) (1 / t) ⊆ Set.Ioo 0 1 :=
      Set.Ioo_subset_Ioo_right (div_le_self zero_le_one ht)
    have hI : Real.exp (-1) / 4 * t ≤ ∫ r in Set.Ioo 0 (1 / t), g r :=
      (setIntegral_mono_on (integrableOn_const (C := Real.exp (-1) * (t ^ 2 / 4))
        measure_Ioo_lt_top.ne) (hg_int.mono_set hsub) measurableSet_Ioo fun r hr ↦ by
          have htr_pos : 0 < t * r := mul_pos ht_pos hr.1
          have htr_le : t * r ≤ 1 := ((lt_div_iff₀' ht_pos).1 hr.2).le
          have hsin : t * r / 2 ≤ Real.sin (t * r) := by
            have hcube := Real.sin_ge_sub_cube htr_pos.le
            have htr2 : (t * r) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ htr_pos.le htr_le 2
            have htr3 : (t * r) ^ 3 ≤ t * r :=
              ((mul_le_mul_of_nonneg_left htr2 htr_pos.le).trans_eq (mul_one _)).trans_eq'
                (by ring)
            linarith
          have hdiv : t ^ 2 / 4 ≤ Real.sin (t * r) ^ 2 / r ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hr.1)]
            linarith [pow_le_pow_left₀ (div_nonneg htr_pos.le zero_le_two) hsin 2,
              show t ^ 2 / 4 * r ^ 2 = (t * r / 2) ^ 2 by ring]
          have hr4 : t * r ^ 4 ≤ 1 :=
            (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hr.1.le hr.2.le 4).trans
              (pow_le_of_le_one (by positivity) (div_le_self zero_le_one ht)
                (by norm_num : 4 ≠ 0))) ht_pos.le).trans_eq (mul_one_div_cancel ht_pos.ne')
          exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) hdiv (by positivity)
            (Real.exp_pos _).le).trans_eq' (by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by positivity), sub_zero]
        field_simp [ht_pos.ne'])
    have hmono : ∫ r in Set.Ioo 0 (1 / t), g r ≤ ∫ r in Set.Ioo 0 1, g r :=
      setIntegral_mono_set hg_int
        (.of_forall fun r ↦ mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (sq_nonneg _)))
        hsub.eventuallySubset
    rw [setIntegral_closedBall_radial le_rfl 1 g]; simp only [Nat.sub_self, pow_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left (hI.trans hmono) hω₁.le).trans_eq' (by simp [C₁]; ring)
  exact ⟨C₁, by positivity, C₂, by positivity, hC₁_lt,
    (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ⟨hlow t ht, hupp t ht⟩, hupp⟩

private lemma abs_integral_cos_div_le {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b)
    (hta : 1 ≤ t * a) :
    |∫ r in a..b, Real.cos (2 * t * r) * r⁻¹| ≤ 3 / 2 := by
  let F : ℝ → ℝ := fun r ↦ Real.sin (2 * t * r) / (2 * t) * r⁻¹
  have hmem_pos : ∀ r ∈ Set.uIcc a b, 0 < r := fun r hr ↦ by
    rw [Set.uIcc_of_le hab] at hr; exact ha.trans_le hr.1
  have hderiv : ∀ r ∈ Set.uIcc a b,
      HasDerivAt F (Real.cos (2 * t * r) * r⁻¹ - Real.sin (2 * t * r) / (2 * t) * r ^ (-2 : ℝ))
        r := fun r hr ↦ by
    have hr_pos := hmem_pos r hr
    have hsin_d : HasDerivAt (fun x ↦ Real.sin (2 * t * x) / (2 * t)) (Real.cos (2 * t * r)) r := by
      have hs := ((Real.hasDerivAt_sin (2 * t * r)).comp r
        ((hasDerivAt_id r).const_mul (2 * t))).div_const (2 * t)
      rwa [show Real.cos (2 * t * r) * (2 * t * 1) / (2 * t) = Real.cos (2 * t * r) by
        field_simp [ht.ne']] at hs
    convert hsin_d.mul (hasDerivAt_inv hr_pos.ne') using 1; rw [rpow_neg_two_eq hr_pos]; ring
  have hcont1 : ContinuousOn (fun r : ℝ ↦ Real.cos (2 * t * r) * r⁻¹) (Set.uIcc a b) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_inv₀.mono fun r hr h0 ↦ (hmem_pos r hr).ne' h0)
  have hcont2 : ContinuousOn (fun r : ℝ ↦ Real.sin (2 * t * r) / (2 * t) * r ^ (-2 : ℝ))
      (Set.uIcc a b) :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _).continuousOn).mul
      (ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hmem_pos r hr).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont1.intervalIntegrable.sub hcont2.intervalIntegrable)
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
    sub_eq_iff_eq_add] at hftc
  have hb_pos : 0 < b := ha.trans_le hab
  have hF_bd : ∀ r : ℝ, 0 < r → a ≤ r → |F r| ≤ 1 / 2 := fun r hr har ↦ by
    have htr : 1 ≤ t * r := hta.trans (mul_le_mul_of_nonneg_left har ht.le)
    have hpos : 0 < 2 * (t * r) := by linarith
    rw [show F r = Real.sin (2 * t * r) / (2 * (t * r)) by simp [F]; ring, abs_div, abs_of_pos hpos]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos.le).trans
      (div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith))
  have hint2 : |∫ r in a..b, Real.sin (2 * t * r) / (2 * t) * r ^ (-2 : ℝ)| ≤ 1 / 2 := by
    have hmono : |∫ r in a..b, Real.sin (2 * t * r) / (2 * t) * r ^ (-2 : ℝ)| ≤
        ∫ r in a..b, (2 * t)⁻¹ * r ^ (-2 : ℝ) :=
      (intervalIntegral.abs_integral_le_integral_abs hab).trans
        (intervalIntegral.integral_mono_on hab hcont2.abs.intervalIntegrable
          ((ContinuousOn.rpow_const continuousOn_id fun r hr ↦
            Or.inl (hmem_pos r hr).ne').const_mul _).intervalIntegrable fun r hr ↦ by
          rw [abs_mul, abs_div, abs_of_pos (mul_pos zero_lt_two ht),
            abs_of_nonneg (Real.rpow_nonneg (ha.trans_le hr.1).le _), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _)
            (inv_nonneg.2 (mul_pos zero_lt_two ht).le)).trans_eq (one_mul _))
            (Real.rpow_nonneg (ha.trans_le hr.1).le _))
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt ha hb_pos⟩),
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    calc
      (2 * t)⁻¹ * ((b⁻¹ - a⁻¹) / -1) ≤ (2 * t)⁻¹ * a⁻¹ := by
        rw [show (b⁻¹ - a⁻¹) / -1 = a⁻¹ - b⁻¹ by ring]; gcongr; linarith [inv_pos.2 hb_pos]
      _ = (2 * (t * a))⁻¹ := by ring
      _ ≤ (2 * 1 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  rw [hftc]
  have h1 := hF_bd b hb_pos hab
  have h2 := hF_bd a ha le_rfl
  linarith [abs_add_le (F b - F a) (∫ r in a..b, Real.sin (2 * t * r) / (2 * t) * r ^ (-2 : ℝ)),
    abs_sub (F b) (F a)]

private lemma fin_two_radial_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r))
      (Set.Ioo 0 1) volume := by
  have h1 := (integrableOn_closedBall_radial_iff (by decide : 1 ≤ 2) 1
    (fun r ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r ^ 2))).1
    (integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq 2 ht 1)
  refine h1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  simp only [Nat.sub_one, Nat.pred_succ, pow_one]; field_simp [hr.1.ne']

private lemma fin_two_upper_bound {t : ℝ} (ht : Real.exp 1 ≤ t) :
    ∫ r in Set.Ioo (0 : ℝ) 1, Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r) ≤
      2 * Real.log t := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r)
  have ht_gt_one : 1 < t := (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)] :
    1 < Real.exp 1).trans_le ht
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
  have ha0 : 0 < 1 / t := by positivity
  have ha1 : 1 / t ≤ 1 := div_le_self zero_le_one ht_gt_one.le
  have hlog_ge : 1 ≤ Real.log t :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht)
  have hg_int := fin_two_radial_integrable ht_pos.le
  have hI1 : ∫ r in Set.Ioo 0 (1 / t), g r ≤ 1 :=
    (setIntegral_mono_on (hg_int.mono_set (Set.Ioo_subset_Ioo_right ha1))
      (integrableOn_const (C := t) measure_Ioo_lt_top.ne) measurableSet_Ioo fun r hr ↦ by
        have htr : t * r ≤ 1 := ((lt_div_iff₀' ht_pos).1 hr.2).le
        have hdiv : Real.sin (t * r) ^ 2 / r ≤ t := by
          rw [div_le_iff₀ hr.1]
          exact (sin_sq_le_sq _).trans (((mul_le_mul_of_nonneg_right htr
            (mul_pos ht_pos hr.1).le).trans_eq (one_mul _)).trans_eq' (by ring))
        exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hr.1.le)
          (exp_neg_fourth_le_one ht_pos.le r)).trans hdiv).trans_eq (by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ha0.le, sub_zero]
      exact one_div_mul_cancel ht_pos.ne')
  have hI2 : ∫ r in Set.Ico (1 / t) 1, g r ≤ Real.log t := by
    have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.uIcc (1 / t) 1) :=
      continuousOn_inv₀.mono fun r hr h0 ↦
        (by rw [Set.uIcc_of_le ha1] at hr; exact (ha0.trans_le hr.1).ne' h0)
    have hint_ico : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ico (1 / t) 1) volume :=
      hcont.intervalIntegrable.1.congr_set_ae Ico_ae_eq_Ioc
    have hsub2 : Set.Ico (1 / t) 1 ⊆ Set.Ioo 0 1 := fun _ hr ↦ ⟨ha0.trans_le hr.1, hr.2⟩
    exact (setIntegral_mono_on (hg_int.mono_set hsub2)
      hint_ico measurableSet_Ico fun r hr ↦ by
        have hr_pos : 0 < r := ha0.trans_le hr.1
        have hdiv : Real.sin (t * r) ^ 2 / r ≤ r⁻¹ := by
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) hr_pos.le
        exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hr_pos.le)
          (exp_neg_fourth_le_one ht_pos.le r)).trans hdiv).trans_eq (by
      rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha1,
        integral_inv_of_pos ha0 zero_lt_one, one_div_one_div])
  rw [Ioo_split_setIntegral_of_pos ha0 ha1 hg_int]; linarith

private lemma fin_two_lower_bound {t : ℝ} (ht : Real.exp 4 ≤ t) :
    Real.exp (-1) * (3 / 16) * Real.log t ≤
      ∫ r in Set.Ioo (0 : ℝ) 1, Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r) := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r)
  have hlog_ge : 4 ≤ Real.log t :=
    (Real.log_exp 4).symm.trans_le (Real.log_le_log (Real.exp_pos 4) ht)
  have ht_gt_one : 1 < t := (by linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)] :
    1 < Real.exp 4).trans_le ht
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
  set a : ℝ := 1 / t
  set b : ℝ := t ^ (-(1 / 4 : ℝ))
  have ha_pos : 0 < a := by positivity
  have hb_lt_one : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht_gt_one (by norm_num)
  have hab : a ≤ b := by
    rw [show a = t ^ (-1 : ℝ) by simp only [a]; rw [one_div, Real.rpow_neg_one]]
    exact Real.rpow_le_rpow_of_exponent_le ht_gt_one.le (by norm_num)
  have hsub : Set.Ioc a b ⊆ Set.Ioo 0 1 := fun _ hr ↦ ⟨ha_pos.trans hr.1, hr.2.trans_lt hb_lt_one⟩
  have hg_int := fin_two_radial_integrable ht_pos.le
  have hmem_pos : ∀ r ∈ Set.uIcc a b, 0 < r := fun r hr ↦ by
    rw [Set.uIcc_of_le hab] at hr; exact ha_pos.trans_le hr.1
  have hcont_inv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.uIcc a b) :=
    continuousOn_inv₀.mono fun r hr h0 ↦ (hmem_pos r hr).ne' h0
  have hcont_sin : ContinuousOn (fun r : ℝ ↦ Real.sin (t * r) ^ 2 * r⁻¹) (Set.uIcc a b) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn.mul
      hcont_inv
  have hcont_cos : ContinuousOn (fun r : ℝ ↦ Real.cos (2 * t * r) * r⁻¹) (Set.uIcc a b) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont_inv
  have htrig_int : ∫ r in a..b, Real.sin (t * r) ^ 2 * r⁻¹ =
      (1 / 2 : ℝ) * (∫ r in a..b, r⁻¹) -
        (1 / 2 : ℝ) * (∫ r in a..b, Real.cos (2 * t * r) * r⁻¹) := by
    have hfn : (fun r : ℝ ↦ Real.sin (t * r) ^ 2 * r⁻¹) =
        fun r ↦ (1 / 2 : ℝ) * r⁻¹ - (1 / 2 : ℝ) * (Real.cos (2 * t * r) * r⁻¹) := by
      ext r; rw [Real.sin_sq_eq_half_sub, ← mul_assoc]; ring
    rw [hfn, intervalIntegral.integral_sub (hcont_inv.intervalIntegrable.const_mul _)
      (hcont_cos.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hlog_int : ∫ r in a..b, r⁻¹ = (3 / 4 : ℝ) * Real.log t := by
    rw [integral_inv_of_pos ha_pos (ha_pos.trans_le hab),
      Real.log_div (ha_pos.trans_le hab).ne' ha_pos.ne']
    simp only [a, b, one_div, Real.log_inv, sub_neg_eq_add, Real.log_rpow ht_pos]; ring
  have hsin_lb : (3 / 16 : ℝ) * Real.log t ≤ ∫ r in a..b, Real.sin (t * r) ^ 2 * r⁻¹ := by
    rw [htrig_int, hlog_int]
    linarith [(abs_le.1 (abs_integral_cos_div_le ht_pos ha_pos hab (by simp [a, ht_pos.ne']))).2]
  calc
    Real.exp (-1) * (3 / 16) * Real.log t
        ≤ Real.exp (-1) * ∫ r in a..b, Real.sin (t * r) ^ 2 * r⁻¹ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsin_lb (Real.exp_pos _).le
    _ = ∫ r in Set.Ioc a b, Real.exp (-1) * (Real.sin (t * r) ^ 2 * r⁻¹) := by
        rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
    _ ≤ ∫ r in Set.Ioc a b, g r :=
        setIntegral_mono_on (hcont_sin.intervalIntegrable.const_mul _).1
          (hg_int.mono_set hsub) measurableSet_Ioc fun r hr ↦ by
            have hr_pos : 0 < r := ha_pos.trans hr.1
            have hr4 : r ^ 4 ≤ t⁻¹ := (pow_le_pow_left₀ hr_pos.le hr.2 4).trans_eq
              (by rw [← Real.rpow_natCast b 4, ← Real.rpow_mul ht_pos.le]
                  norm_num [Real.rpow_neg_one])
            have htr4 : t * r ^ 4 ≤ 1 :=
              (mul_le_mul_of_nonneg_left hr4 ht_pos.le).trans_eq (mul_inv_cancel₀ ht_pos.ne')
            dsimp only [g]; rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith))
              (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hr_pos.le))
    _ ≤ ∫ r in Set.Ioo 0 1, g r := by
        refine setIntegral_mono_set hg_int ?_ hsub.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) hr.1.le)

/-- Sharp $2$-dimensional oscillatory integral bounds on $\overline{B}(0, 1) \subset \mathbb{R}^2$:
there exist $0 < C_1 < C_2$ such that
$C_1 \log t \le \int_{\|\xi\| \le 1} e^{-t\|\xi\|^4} \frac{\sin^2(t\|\xi\|)}{\|\xi\|^2}\,d\xi
\le C_2 \log t$ for sufficiently large $t$, and the upper bound holds for all $t \ge e$. -/
theorem exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_two :
    ∃ C₁ > 0, ∃ C₂ > 0, C₁ < C₂ ∧
      (∀ᶠ t in atTop,
        C₁ * Real.log t ≤ ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ∧
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤ C₂ * Real.log t) ∧
      (∀ t ≥ Real.exp 1,
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤ C₂ * Real.log t) := by
  set ω₂ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ
  have hω₂ : 0 < ω₂ := toSphere_real_univ_pos (by decide)
  set C₁ : ℝ := ω₂ * Real.exp (-1) * (3 / 16)
  set C₂ : ℝ := 2 * ω₂
  have hC₁_lt : C₁ < C₂ := by
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    dsimp only [C₁, C₂]; linarith [mul_lt_mul_of_pos_left hexp hω₂]
  have hrad : ∀ t : ℝ,
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) =
        ω₂ * ∫ r in Set.Ioo (0 : ℝ) 1,
          Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r) := fun t ↦ by
    rw [setIntegral_closedBall_radial (by decide) 1
      (fun r ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r ^ 2))]
    simp only [ω₂, Nat.sub_one, Nat.pred_succ, pow_one]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by field_simp [hr.1.ne']
  have hupp : ∀ t ≥ Real.exp 1,
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤ C₂ * Real.log t :=
    fun t ht ↦ ((hrad t).trans_le (mul_le_mul_of_nonneg_left (fin_two_upper_bound ht)
      hω₂.le)).trans_eq (by dsimp only [C₂]; ring)
  have hlow : ∀ t ≥ Real.exp 4,
      C₁ * Real.log t ≤ ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) :=
    fun t ht ↦ (by dsimp only [C₁]; ring :
        C₁ * Real.log t = ω₂ * (Real.exp (-1) * (3 / 16) * Real.log t)).trans_le
      ((mul_le_mul_of_nonneg_left (fin_two_lower_bound ht) hω₂.le).trans_eq (hrad t).symm)
  exact ⟨C₁, by positivity, C₂, by positivity, hC₁_lt,
    (eventually_ge_atTop (Real.exp 4)).mono fun t ht ↦
      ⟨hlow t ht, hupp t ((Real.exp_le_exp.2 (by norm_num)).trans ht)⟩, hupp⟩

private lemma pos_closedBall_rpow_neg_two_mul_exp {n : ℕ} (hn : 3 ≤ n) :
    0 < ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖η‖ ^ (-2 : ℝ) * Real.exp (-‖η‖ ^ 4) := by
  have hn1 : 1 ≤ n := by omega
  let h : ℝ → ℝ := fun r ↦ r ^ (-2 : ℝ) * Real.exp (-r ^ 4)
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrad_int : IntegrableOn (fun η : EuclideanSpace ℝ (Fin n) ↦ h ‖η‖)
      (Metric.closedBall 0 1) volume :=
    (integrable_rpow_mul_exp_neg_fourth hn1 (α := -2) (c := 1)
      (by linarith) zero_lt_one).integrableOn.congr_fun
      (fun η _ ↦ by simp [h]) measurableSet_closedBall
  rw [setIntegral_closedBall_radial hn1 1 h]
  have hrad_1d := (integrableOn_closedBall_radial_iff hn1 1 h).1 hrad_int
  have hsub : Set.Ioc (1 / 2 : ℝ) (3 / 4) ⊆ Set.Ioo 0 1 :=
    fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hIoc : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (n - 1) * Real.exp (-1)) ≤
      ∫ r in Set.Ioc (1 / 2 : ℝ) (3 / 4), r ^ (n - 1) * h r := by
    calc
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (n - 1) * Real.exp (-1))
          = ∫ _ in Set.Ioc (1 / 2 : ℝ) (3 / 4), (1 / 2 : ℝ) ^ (n - 1) * Real.exp (-1) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
      _ ≤ ∫ r in Set.Ioc (1 / 2 : ℝ) (3 / 4), r ^ (n - 1) * h r :=
            setIntegral_mono_on (integrableOn_const
              (C := (1 / 2 : ℝ) ^ (n - 1) * Real.exp (-1)) measure_Ioc_lt_top.ne)
              (hrad_1d.mono_set hsub) measurableSet_Ioc fun r hr ↦ by
                have hr_pos : 0 < r := by linarith [hr.1]
                have hr1 : r ≤ 1 := by linarith [hr.2]
                have hr2 : (1 : ℝ) ≤ r ^ (-2 : ℝ) := by
                  rw [rpow_neg_two_eq hr_pos, inv_eq_one_div]
                  exact (one_le_div (sq_pos_of_pos hr_pos)).2 (pow_le_one₀ hr_pos.le hr1)
                have hexp : Real.exp (-1) ≤ Real.exp (-r ^ 4) :=
                  Real.exp_le_exp.2 (by linarith [pow_le_one₀ hr_pos.le hr1 (n := 4)])
                exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hr.1.le _)
                  (by simpa only [h, one_mul] using
                    mul_le_mul hr2 hexp (Real.exp_pos _).le (by positivity))
                  (Real.exp_pos _).le (by positivity)
  have hmono : ∫ r in Set.Ioc (1 / 2 : ℝ) (3 / 4), r ^ (n - 1) * h r ≤
      ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (n - 1) * h r := by
    refine setIntegral_mono_set hrad_1d ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (pow_nonneg hr.1.le _)
      (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.exp_pos _).le)
  exact mul_pos (toSphere_real_univ_pos hn1) (lt_of_lt_of_le (by positivity) (hIoc.trans hmono))

/-- Sharp $n$-dimensional oscillatory integral bounds on $\overline{B}(0, 1) \subset \mathbb{R}^n$
for $n \ge 3$: there exist $0 < C_1 < C_2$ such that
$C_1 t^{-n/4 + 1/2} \le \int_{\|\xi\| \le 1} e^{-t\|\xi\|^4}
\frac{\sin^2(t\|\xi\|)}{\|\xi\|^2}\,d\xi \le C_2 t^{-n/4 + 1/2}$
for sufficiently large $t$, and the upper bound holds for all $t > 0$. -/
theorem exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_of_three_le (n : ℕ)
    (hn : 3 ≤ n) :
    ∃ C₁ > 0, ∃ C₂ > 0, C₁ < C₂ ∧
      (∀ᶠ t in atTop,
        C₁ * t ^ (-(n : ℝ) / 4 + 1 / 2) ≤
          ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ∧
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤
          C₂ * t ^ (-(n : ℝ) / 4 + 1 / 2)) ∧
      (∀ t > (0 : ℝ),
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤
          C₂ * t ^ (-(n : ℝ) / 4 + 1 / 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfull : Integrable (fun η : E ↦ ‖η‖ ^ (-2 : ℝ) * Real.exp (-‖η‖ ^ 4)) volume := by
    simpa only [neg_mul, one_mul] using integrable_rpow_mul_exp_neg_fourth hn1 (α := -2) (c := 1)
      (by linarith) zero_lt_one
  set C₂ : ℝ := ∫ η : E, ‖η‖ ^ (-2 : ℝ) * Real.exp (-‖η‖ ^ 4)
  let h : ℝ → ℝ := fun r ↦ r ^ (-2 : ℝ) * Real.exp (-r ^ 4)
  set I₁ : ℝ := ∫ η in Metric.closedBall (0 : E) 1, h ‖η‖
  have hI₁_pos : 0 < I₁ := pos_closedBall_rpow_neg_two_mul_exp hn
  set C₁ : ℝ := (1 / 4 : ℝ) * I₁
  have hI₁_le_C₂ : I₁ ≤ C₂ := setIntegral_le_integral hfull (.of_forall fun η ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg η) _) (Real.exp_pos _).le)
  have hC₁_lt : C₁ < C₂ := by dsimp only [C₁]; linarith
  have hupp : ∀ t > (0 : ℝ),
      ∫ ξ in Metric.closedBall (0 : E) 1,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤
        C₂ * t ^ (-(n : ℝ) / 4 + 1 / 2) := fun t ht ↦ by
    obtain ⟨hgₜ_int, hfull_eq⟩ := integral_rpow_mul_exp_neg_fourth_scale hn1
      (by linarith : -(n : ℝ) < -2) zero_lt_one ht
    calc
      ∫ ξ in Metric.closedBall (0 : E) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)
          ≤ ∫ ξ in Metric.closedBall (0 : E) 1, ‖ξ‖ ^ (-2 : ℝ) * Real.exp (-1 * t * ‖ξ‖ ^ 4) :=
            setIntegral_mono_on (integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq n ht.le 1)
              hgₜ_int.integrableOn measurableSet_closedBall fun ξ _ ↦ by
                by_cases h0 : ξ = 0
                · simp [h0]
                · rw [rpow_neg_two_eq (norm_pos_iff.2 h0), inv_eq_one_div, neg_one_mul,
                    mul_comm (1 / ‖ξ‖ ^ 2)]
                  exact mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _))
                    (Real.exp_pos _).le
      _ ≤ ∫ ξ : E, ‖ξ‖ ^ (-2 : ℝ) * Real.exp (-1 * t * ‖ξ‖ ^ 4) :=
          setIntegral_le_integral hgₜ_int (.of_forall fun ξ ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.exp_pos _).le)
      _ = C₂ * t ^ (-(n : ℝ) / 4 + 1 / 2) := by
          rw [hfull_eq, show -(n : ℝ) / 4 - (-2 : ℝ) / 4 = -(n : ℝ) / 4 + 1 / 2 by ring]
          simp only [neg_mul, one_mul, C₂]; ring
  have hrl := eventually_integral_closedBall_radial_mul_sin_sq_ge hn1 h hI₁_pos
  have hlow_ev : ∀ᶠ t in atTop,
      C₁ * t ^ (-(n : ℝ) / 4 + 1 / 2) ≤
        ∫ ξ in Metric.closedBall (0 : E) 1,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually hrl] with t ht1 hsin_lb
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    let R : ℝ := t ^ (-(1 / 4 : ℝ))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos ht_pos _
    have hR4 : t * R ^ 4 = 1 := mul_rpow_neg_quarter_four ht_pos
    have hR_smul_set : R • Metric.closedBall (0 : E) 1 ⊆ Metric.closedBall (0 : E) 1 := by
      rintro _ ⟨η, hη, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR_pos.le]
      exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num))
        (mem_closedBall_zero_iff.1 hη) (norm_nonneg η) zero_le_one).trans_eq (one_mul 1)
    let fₜ : E → ℝ := fun ξ ↦ Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)
    have hcomp :=
      Measure.setIntegral_comp_smul_of_pos volume fₜ (Metric.closedBall (0 : E) 1) hR_pos
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
    have hsc_inv : ∫ ξ in R • Metric.closedBall (0 : E) 1, fₜ ξ =
        R ^ n * ∫ η in Metric.closedBall (0 : E) 1, fₜ (R • η) := by
      have := congrArg (R ^ n * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hR_pos.ne'), one_mul] at this
      exact this.symm
    have hfₜ_scale : ∀ η : E,
        fₜ (R • η) = R ^ (-2 : ℝ) * (h ‖η‖ * Real.sin (t ^ (3 / 4 : ℝ) * ‖η‖) ^ 2) := fun η ↦ by
      by_cases h0 : η = 0
      · simp [h0, fₜ, h]
      · have hη_pos : 0 < ‖η‖ := norm_pos_iff.2 h0
        have htR : t * R = t ^ (3 / 4 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos]; norm_num
        dsimp only [fₜ, h]
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le, mul_pow, mul_pow,
          show -t * (R ^ 4 * ‖η‖ ^ 4) = -(t * R ^ 4) * ‖η‖ ^ 4 by ring, hR4, neg_one_mul,
          ← mul_assoc t R ‖η‖, htR, rpow_neg_two_eq hR_pos, rpow_neg_two_eq hη_pos]
        field_simp [hR_pos.ne', hη_pos.ne']
    have hR_pow : R ^ n * R ^ (-2 : ℝ) = t ^ (-(n : ℝ) / 4 + 1 / 2) := by
      rw [← Real.rpow_natCast R n, ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_add ht_pos]; congr 1; ring
    calc
      C₁ * t ^ (-(n : ℝ) / 4 + 1 / 2)
          ≤ t ^ (-(n : ℝ) / 4 + 1 / 2) *
              ∫ η in Metric.closedBall (0 : E) 1, h ‖η‖ * Real.sin (t ^ (3 / 4 : ℝ) * ‖η‖) ^ 2 := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsin_lb (Real.rpow_nonneg ht_pos.le _)
      _ = R ^ n * ∫ η in Metric.closedBall (0 : E) 1, fₜ (R • η) := by
          simp_rw [hfₜ_scale, integral_const_mul]; rw [← mul_assoc, hR_pow]
      _ = ∫ ξ in R • Metric.closedBall (0 : E) 1, fₜ ξ := hsc_inv.symm
      _ ≤ ∫ ξ in Metric.closedBall (0 : E) 1, fₜ ξ :=
          setIntegral_mono_set (integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq n ht_pos.le 1)
            (.of_forall fun ξ ↦ oscKernel_nonneg t ξ) hR_smul_set.eventuallySubset
  exact ⟨C₁, by positivity, C₂, lt_of_lt_of_le hI₁_pos hI₁_le_C₂, hC₁_lt,
    (eventually_gt_atTop (0 : ℝ)).and hlow_ev |>.mono fun t ⟨ht0, hl⟩ ↦ ⟨hl, hupp t ht0⟩, hupp⟩

private lemma one_le_exp_one : (1 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

private lemma split_oscKernel_full_space (n : ℕ) {C_tail t : ℝ}
    (hC_tail : ∀ s ≥ (1 : ℝ), ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖ξ‖},
      Real.exp (-1 * s * ‖ξ‖ ^ 4) ≤ C_tail * Real.exp (-(1 / 2 : ℝ) * s))
    (ht : Real.exp 1 ≤ t) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤
      (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) +
        C_tail * Real.exp (-(1 / 2 : ℝ) * t) := by
  let E := EuclideanSpace ℝ (Fin n)
  have ht1 : 1 ≤ t := one_le_exp_one.trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hint := integrable_exp_mul_sin_sq_div_norm_sq n ht_pos
  have hsplit := integral_add_compl (s := Metric.closedBall (0 : E) 1) measurableSet_closedBall hint
  have hcompl_sub : (Metric.closedBall (0 : E) 1)ᶜ ⊆ {ξ : E | 1 ≤ ‖ξ‖} :=
    fun ξ hξ ↦ (not_le.1 (by simpa using hξ)).le
  have hint_ext : IntegrableOn (fun ξ : E ↦ Real.exp (-1 * t * ‖ξ‖ ^ 4))
      {ξ : E | 1 ≤ ‖ξ‖} volume :=
    (integrable_exp_neg_fourth n ht_pos).integrableOn.congr_fun
      (fun ξ _ ↦ by dsimp only; congr 1; ring)
      (isClosed_le continuous_const continuous_norm).measurableSet
  have hcompl_le : ∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ,
      Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤
      C_tail * Real.exp (-(1 / 2 : ℝ) * t) :=
    (setIntegral_mono_set hint.integrableOn (.of_forall fun ξ ↦ oscKernel_nonneg t ξ)
      hcompl_sub.eventuallySubset).trans ((setIntegral_mono_on hint.integrableOn hint_ext
        (isClosed_le continuous_const continuous_norm).measurableSet fun ξ hξ ↦ by
          rw [neg_one_mul]
          exact mul_le_of_le_one_right (Real.exp_pos _).le
            (div_le_one_of_le₀ ((Real.sin_sq_le_one _).trans (one_le_pow₀ hξ))
              (sq_nonneg _))).trans (hC_tail t ht1))
  linarith

/-- Unified full-space upper bound for the oscillatory wave kernel integral on $\mathbb{R}^n$:
for every $n \ge 1$, there exists $C > 0$ such that for all $t \ge e$,
$\int_{\mathbb{R}^n} e^{-t\|\xi\|^4} \frac{\sin^2(t\|\xi\|)}{\|\xi\|^2}\,d\xi \le C \alpha_n(t)$,
where $\alpha_1(t) = t$, $\alpha_2(t) = \log t$, and $\alpha_n(t) = t^{-n/4 + 1/2}$ ($n \ge 3$). -/
theorem integral_exp_mul_sin_sq_div_norm_sq_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ t : ℝ, Real.exp 1 ≤ t →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) volume ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) ≤
        C * (if n = 1 then t else if n = 2 then Real.log t else t ^ (-(n : ℝ) / 4 + 1 / 2)) := by
  obtain ⟨C_tail, hC_tail_pos, hC_tail⟩ := integral_compl_ball_exp_neg_fourth_le n zero_lt_one
  have hC_tail' : ∀ s ≥ (1 : ℝ), ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖ξ‖},
      Real.exp (-1 * s * ‖ξ‖ ^ 4) ≤ C_tail * Real.exp (-(1 / 2 : ℝ) * s) :=
    fun s hs ↦ by simpa only [one_div] using hC_tail s hs
  rcases eq_or_ne n 1 with rfl | hn1
  · obtain ⟨_, _, C₂, _, _, _, hupp⟩ :=
      exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_one
    refine ⟨C₂ + C_tail, by positivity, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := one_le_exp_one.trans ht
    refine ⟨integrable_exp_mul_sin_sq_div_norm_sq 1 (zero_lt_one.trans_le ht1), ?_⟩
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * t) ≤ t :=
      (Real.exp_le_one_iff.2 (by linarith)).trans ht1
    simp only [↓reduceIte]
    exact (split_oscKernel_full_space 1 hC_tail' ht).trans ((add_le_add (hupp t ht1)
      (mul_le_mul_of_nonneg_left hexp_le hC_tail_pos.le)).trans_eq (by ring))
  · rcases eq_or_ne n 2 with rfl | hn2
    · obtain ⟨_, _, C₂, _, _, _, hupp⟩ :=
        exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_two
      refine ⟨C₂ + C_tail, by positivity, fun t ht ↦ ?_⟩
      refine ⟨integrable_exp_mul_sin_sq_div_norm_sq 2 ((Real.exp_pos 1).trans_le ht), ?_⟩
      have hlog_ge : 1 ≤ Real.log t :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht)
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * t) ≤ Real.log t :=
        (Real.exp_le_one_iff.2 (by linarith [(Real.exp_pos 1).trans_le ht])).trans hlog_ge
      simp only [hn1, ↓reduceIte]
      exact (split_oscKernel_full_space 2 hC_tail' ht).trans ((add_le_add (hupp t ht)
        (mul_le_mul_of_nonneg_left hexp_le hC_tail_pos.le)).trans_eq (by ring))
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨_, _, C₂, _, _, _, hupp⟩ :=
        exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_of_three_le n hn3
      set α : ℝ := (n : ℝ) / 4 - 1 / 2
      have hα_nn : 0 ≤ α := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        dsimp only [α]; linarith
      set K : ℝ := ((Nat.ceil α).factorial : ℝ) * (2 : ℝ) ^ α
      refine ⟨C₂ + C_tail * K, by positivity, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht
      refine ⟨integrable_exp_mul_sin_sq_div_norm_sq n ht_pos, ?_⟩
      have hbd := rpow_mul_exp_neg_le_factorial hα_nn (by positivity : 0 ≤ t / 2)
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * t) ≤ K * t ^ (-(n : ℝ) / 4 + 1 / 2) := by
        rw [Real.div_rpow ht_pos.le zero_le_two] at hbd
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two _
        have hbd' : t ^ α * Real.exp (-(1 / 2 : ℝ) * t) ≤ K := by
          have hmul := mul_le_mul_of_nonneg_left hbd h2pos.le
          rw [show (2 : ℝ) ^ α * (t ^ α / (2 : ℝ) ^ α * Real.exp (-(t / 2))) =
            t ^ α * Real.exp (-(1 / 2 : ℝ) * t) by
              rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring]; field_simp [h2pos.ne'],
            mul_comm ((2 : ℝ) ^ α)] at hmul
          exact hmul
        exact ((le_div_iff₀' (Real.rpow_pos_of_pos ht_pos _)).2 hbd').trans_eq
          (by rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]; congr 2; dsimp only [α]; ring)
      simp only [hn1, hn2, ↓reduceIte]
      exact (split_oscKernel_full_space n hC_tail' ht).trans ((add_le_add (hupp t ht_pos)
        (mul_le_mul_of_nonneg_left hexp_le hC_tail_pos.le)).trans_eq (by ring))

end OscillatoryBallAndFullSpace

end Papers.arxiv_1907_09299
