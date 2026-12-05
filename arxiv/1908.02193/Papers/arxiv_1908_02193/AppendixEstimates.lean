module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari, "Bound on
   FWER for correlated normal distribution", arXiv:1908.02193v2, https://arxiv.org/abs/1908.02193,
   DOI: https://doi.org/10.1016/j.spl.2020.108943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02193.QuantileJacobian

/-!
# Appendix Asymptotic Decay Estimates (Lemmas 6.1 and 6.2)

This module formalizes Lemmas 6.1 and 6.2 from Nabaneet Das and Subir K. Bhandari, *Bound on
FWER for correlated normal distribution* (`main.tex`,
`arXiv:1908.02193v2`), proving uniform convergence to $0$ on compact subintervals $[a, b] \subset
(0, 1)$ (and pointwise convergence on $(0, 1)$) for the third and second derivative pieces of
$H_n''(\rho, c_n)$ (Lemma 6.1) and for the quadratic coefficient approximation remainder
$\int_{\mathbb{R}} n\,\Phi(d)^{n-2}\,\phi(d)\,G(\rho, c_n, z)^2\,|a_n(d) - d(n\,Q(d) - 1)|\,
\phi(z)\,\mathrm{d}z$ (Lemma 6.2).

## Main declarations

- `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm3_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm3`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm2_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm2`: Lemma 6.1 (vanishing of
  the third and second derivative pieces uniformly on $[a, b] \subset (0, 1)$ and pointwise on
  $(0, 1)$).
- `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondCoeffA_approx_error_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondCoeffA_approx_error`: Lemma 6.2
  (vanishing of the $a_n(d) - d(n\,Q(d) - 1)$ remainder integral uniformly on $[a, b] \subset
  (0, 1)$ and pointwise on $(0, 1)$).

## Source correspondence

`main.tex` (`arXiv:1908.02193v2`):
- Section 6, Lemma 6.1 (`\label{Lemma I }`, `lines 265–318`):
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm3_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm3`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm2_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondTerm2`.
- Section 6, Lemma 6.2 (`\label{Lemma II}`, `lines 321–336`):
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondCoeffA_approx_error_on_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedSecondCoeffA_approx_error`.

## Formalization notes

Uses the exact prefactor $n$ and coefficient $a_n(d) = (n - 1)\phi(d) - d\Phi(d)$ established
in `Papers.arxiv_1908_02193.Derivatives`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal

namespace Papers.arxiv_1908_02193

private lemma continuous_cdf_gaussianReal_std' : Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

private lemma continuous_gaussianPDFReal_std' : Continuous (gaussianPDFReal 0 1) :=
  (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : WithTop ℕ∞)) 0 1).continuous

private lemma continuous_gaussianQ' : Continuous gaussianQ := by
  rw [funext gaussianQ_eq_one_sub_cdf]
  exact continuous_const.sub continuous_cdf_gaussianReal_std'

private lemma gaussianPDFReal_std_le_one' (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans
    (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])))

/-! ### Lemma 6.1: vanishing of the second and third terms of $H_n''(\rho, c_n)$ -/

/-- **Lemma 6.1 (third term, uniform on compact subintervals)**: for any $0 < a \le b < 1$
and threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$,
`equicorrelatedSecondTerm3 n ρ (c n)` converges to $0$ uniformly for $\rho \in [a, b]$. -/
theorem tendsto_equicorrelatedSecondTerm3_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ equicorrelatedSecondTerm3 n ρ (c n)) (fun _ ↦ 0)
      atTop (Set.Icc a b) := by
  obtain ⟨κ, _, N_pdf, hN_pdf⟩ := gaussianPDFReal_latent_div_critical_le ha hb hα hc
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  let C : ℝ := 1 / (4 * a * ((1 - b) * √(1 - b)))
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hC_le : ∀ {ρ : ℝ}, ρ ∈ Set.Icc a b → ∀ c' d : ℝ,
      |equicorrelatedSecondCoeffC ρ c' d| ≤ C * |c'| := by
    intro ρ hρ c' d
    have hρ0 : 0 < ρ := ha.trans_le hρ.1
    have h1r : 1 - b ≤ 1 - ρ := sub_le_sub_left hρ.2 1
    have h1r_pos : 0 < 1 - ρ := h1b.trans_le h1r
    rw [equicorrelatedSecondCoeffC_def, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * ρ * ((1 - ρ) * √(1 - ρ)))]
    have hnum : |c'| * |cdf (gaussianReal 0 1) d| ≤ |c'| :=
      mul_le_of_le_one_right (abs_nonneg _)
        (by rw [abs_of_nonneg (cdf_nonneg _ d)]; exact cdf_le_one _ d)
    have hden : 4 * a * ((1 - b) * √(1 - b)) ≤ 4 * ρ * ((1 - ρ) * √(1 - ρ)) :=
      mul_le_mul (by linarith [hρ.1])
        (mul_le_mul h1r (Real.sqrt_le_sqrt h1r) (Real.sqrt_nonneg _) h1r_pos.le)
        (by positivity) (by positivity)
    exact (div_le_div₀ (abs_nonneg _) hnum (by positivity) hden).trans_eq (by dsimp only [C]; ring)
  have hcont_d : ∀ n ρ, Continuous (equicorrelatedThresholdShift ρ (c n)) := fun n ρ ↦ by
    rw [funext (equicorrelatedThresholdShift_def ρ (c n))]; fun_prop
  have hcont_C : ∀ n ρ, Continuous (equicorrelatedSecondCoeffC ρ (c n)) := fun n ρ ↦ by
    rw [funext (equicorrelatedSecondCoeffC_def ρ (c n))]
    exact (continuous_const.mul continuous_cdf_gaussianReal_std').div_const _
  have hW_int : ∀ n ≥ N_pdf, ∀ ρ ∈ Set.Icc a b, Integrable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
        |equicorrelatedSecondCoeffC ρ (c n) (equicorrelatedThresholdShift ρ (c n) z)| *
        gaussianPDFReal 0 1 z) := by
    intro n _ ρ hρ
    have hφ_int : Integrable (gaussianPDFReal 0 1) := by
      simpa using integrable_abs_pow_mul_gaussianPDFReal 0
    have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          |equicorrelatedSecondCoeffC ρ (c n) (equicorrelatedThresholdShift ρ (c n) z)| *
          gaussianPDFReal 0 1 z) volume :=
      (((((continuous_cdf_gaussianReal_std'.comp (hcont_d n ρ)).pow (n - 2)).const_mul (n : ℝ)).mul
        (continuous_gaussianPDFReal_std'.comp (hcont_d n ρ))).mul
        ((hcont_C n ρ).comp (hcont_d n ρ)).norm).mul continuous_gaussianPDFReal_std'
        |>.aestronglyMeasurable
    refine (hφ_int.const_mul ((n : ℝ) * (C * |c n|))).mono' hmeas (ae_of_all _ fun z ↦ ?_)
    set d := equicorrelatedThresholdShift ρ (c n) z
    have hcdf0 := cdf_nonneg (gaussianReal 0 1) d
    have hφd0 := gaussianPDFReal_nonneg 0 1 d
    have hφz0 := gaussianPDFReal_nonneg 0 1 z
    rw [Real.norm_of_nonneg (by positivity)]
    have hcdf1 : cdf (gaussianReal 0 1) d ^ (n - 2) ≤ 1 := pow_le_one₀ hcdf0 (cdf_le_one _ d)
    have hφd1 := gaussianPDFReal_std_le_one' d
    have hW := hC_le hρ (c n) d
    calc
      (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
          |equicorrelatedSecondCoeffC ρ (c n) d| * gaussianPDFReal 0 1 z ≤
        (n : ℝ) * 1 * 1 * (C * |c n|) * gaussianPDFReal 0 1 z := by gcongr
      _ = (n : ℝ) * (C * |c n|) * gaussianPDFReal 0 1 z := by ring
  simpa only [equicorrelatedSecondTerm3_def] using
    tendstoUniformlyOn_integral_of_abs
      (tendstoUniformlyOn_secondMoment_integral_abs_zero ha hb hα hc
        (fun (n : ℕ) (ρ z : ℝ) ↦
          equicorrelatedSecondCoeffC ρ (c n) (equicorrelatedThresholdShift ρ (c n) z))
        (fun n ρ ↦ (hcont_C n ρ).comp (hcont_d n ρ))
        hC_pos hC_pos 0 1 0 1 N_pdf hN_pdf hW_int
        (fun n _ ρ hρ z _ ↦ by
          rw [pow_zero, pow_one, pow_zero, mul_one]
          exact (hC_le hρ (c n) _).trans
            (le_mul_of_one_le_right (by positivity) (by norm_num)))
        (fun n _ ρ hρ u hu ↦ by
          rw [pow_one]
          have hexp1 : Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (by nlinarith [sq_nonneg (scaledTailThreshold n u - unitTailThreshold n)])
          exact (mul_le_mul (hC_le hρ (c n) _) hexp1 (Real.exp_nonneg _) (by positivity)).trans
            (by rw [mul_one]; exact le_mul_of_one_le_right (by positivity) (by linarith [hu.1]))))
      N_pdf hW_int (fun n _ ρ _ z ↦ norm_secondMoment_integrand_le _ _ _ _ _)

/-- **Lemma 6.1 (third term, pointwise)**: for every $\rho \in (0, 1)$ and threshold
sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$, `equicorrelatedSecondTerm3 n ρ (c n)`
converges to $0$ as $n \to \infty$. -/
theorem tendsto_equicorrelatedSecondTerm3 {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedSecondTerm3 n ρ (c n)) atTop (nhds 0) :=
  (tendsto_equicorrelatedSecondTerm3_on_Icc hρ.1 hρ.2 hα hc).tendsto_at ⟨le_rfl, le_rfl⟩

private lemma abs_shiftDeriv_le_of_mem_Ioo {ρ c z : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    |equicorrelatedShiftDeriv ρ c z| ≤
      |c| / (2 * ((1 - ρ) * √(1 - ρ))) +
        (1 / √ρ / (2 * ((1 - ρ) * √(1 - ρ)))) * |z| := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsρ : 0 < √ρ := Real.sqrt_pos.mpr hρ.1
  rw [equicorrelatedShiftDeriv_def, abs_div,
    abs_of_pos (by positivity : 0 < 2 * ((1 - ρ) * √(1 - ρ)))]
  have hnum : |c + z / √ρ| ≤ |c| + (1 / √ρ) * |z| := by
    calc
      |c + z / √ρ| ≤ |c| + |z / √ρ| := abs_add_le _ _
      _ = |c| + (1 / √ρ) * |z| := by rw [abs_div, abs_of_pos hsρ]; ring
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)

private lemma abs_shiftDeriv_le_on_Icc {a b ρ c B z : ℝ}
    (ha : 0 < a) (hb : b < 1) (hρ : ρ ∈ Set.Icc a b) (hcB : |c| ≤ B) (hB1 : 1 ≤ B) :
    |equicorrelatedShiftDeriv ρ c z| ≤
      ((1 + 1 / √a) / (2 * ((1 - b) * √(1 - b)))) * B * (1 + |z|) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1r : 1 - b ≤ 1 - ρ := sub_le_sub_left hρ.2 1
  have h1r_pos : 0 < 1 - ρ := h1b.trans_le h1r
  have hsρ : 0 < √ρ := Real.sqrt_pos.mpr (ha.trans_le hρ.1)
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  rw [equicorrelatedShiftDeriv_def, abs_div,
    abs_of_pos (by positivity : 0 < 2 * ((1 - ρ) * √(1 - ρ)))]
  have hnum : |c + z / √ρ| ≤ (1 + 1 / √a) * B * (1 + |z|) := by
    have hcz : |c| ≤ B * (1 + |z|) :=
      hcB.trans (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg z]))
    have hzc : |z| ≤ B * (1 + |z|) :=
      (by linarith [abs_nonneg z] : |z| ≤ 1 + |z|).trans
        (le_mul_of_one_le_left (by positivity) hB1)
    calc
      |c + z / √ρ| ≤ |c| + |z / √ρ| := abs_add_le _ _
      _ = |c| + (1 / √ρ) * |z| := by rw [abs_div, abs_of_pos hsρ]; ring
      _ ≤ |c| + (1 / √a) * |z| := add_le_add_right
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left zero_le_one hsa (Real.sqrt_le_sqrt hρ.1)) (abs_nonneg z)) _
      _ ≤ B * (1 + |z|) + (1 / √a) * (B * (1 + |z|)) :=
        add_le_add hcz (mul_le_mul_of_nonneg_left hzc (by positivity))
      _ = (1 + 1 / √a) * B * (1 + |z|) := by ring
  have hden : 2 * ((1 - b) * √(1 - b)) ≤ 2 * ((1 - ρ) * √(1 - ρ)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul h1r (Real.sqrt_le_sqrt h1r) (Real.sqrt_nonneg _) h1r_pos.le) zero_le_two
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)

private lemma abs_thresholdShift_le_on_Icc {a b ρ c B z : ℝ}
    (ha : 0 < a) (hb : b < 1) (hρ : ρ ∈ Set.Icc a b) (hcB : |c| ≤ B) (hB1 : 1 ≤ B) :
    |equicorrelatedThresholdShift ρ c z| ≤ (1 / √(1 - b)) * B * (1 + |z|) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1r : 1 - b ≤ 1 - ρ := sub_le_sub_left hρ.2 1
  have h1r_pos : 0 < 1 - ρ := h1b.trans_le h1r
  have hsρ : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have hsρ_le1 : √ρ ≤ 1 := Real.sqrt_le_one.mpr (hρ.2.trans hb.le)
  have hρ0 : 0 ≤ ρ := ha.le.trans hρ.1
  rw [equicorrelatedThresholdShift_def, abs_div, abs_of_pos (Real.sqrt_pos.mpr h1r_pos)]
  have hnum : |c + √ρ * z| ≤ B * (1 + |z|) := by
    have hzc : |z| ≤ B * |z| := le_mul_of_one_le_left (abs_nonneg z) hB1
    calc
      |c + √ρ * z| ≤ |c| + |√ρ * z| := abs_add_le _ _
      _ = |c| + √ρ * |z| := by rw [abs_mul, abs_of_nonneg hsρ]
      _ ≤ |c| + 1 * |z| := add_le_add_right (mul_le_mul_of_nonneg_right hsρ_le1 (abs_nonneg z)) _
      _ ≤ B * (1 + |z|) := by linarith
  exact (div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr h1b)
    (Real.sqrt_le_sqrt h1r)).trans_eq (by ring)

private lemma abs_secondCoeffA_sub_approx_le_on_Icc {a b ρ c B z : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : b < 1) (hρ : ρ ∈ Set.Icc a b) (hcB : |c| ≤ B) (hB1 : 1 ≤ B) :
    |equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) -
      equicorrelatedThresholdShift ρ c z *
        ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ c z) - 1)| ≤
      ((n : ℝ) + 1) * (1 + 1 / √(1 - b)) * B * (1 + |z|) := by
  set d : ℝ := equicorrelatedThresholdShift ρ c z
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  rw [equicorrelatedSecondCoeffA_sub_approx, abs_mul]
  have hn1 : |(n : ℝ) - 1| ≤ (n : ℝ) + 1 :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
  have hd_le := abs_thresholdShift_le_on_Icc ha hb hρ hcB hB1 (z := z)
  have h1_le : 1 ≤ B * (1 + |z|) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith [abs_nonneg z])
  have hrem : |gaussianPDFReal 0 1 d - d * gaussianQ d| ≤
      (1 + 1 / √(1 - b)) * B * (1 + |z|) := by
    calc
      |gaussianPDFReal 0 1 d - d * gaussianQ d| ≤
          |gaussianPDFReal 0 1 d| + |d * gaussianQ d| := abs_sub _ _
      _ ≤ 1 + |d| * 1 := by
        rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 d), abs_mul,
          abs_of_nonneg (gaussianQ_nonneg d)]
        exact add_le_add (gaussianPDFReal_std_le_one' d)
          (mul_le_mul_of_nonneg_left (gaussianQ_lt_one d).le (abs_nonneg d))
      _ ≤ B * (1 + |z|) + (1 / √(1 - b)) * B * (1 + |z|) := by linarith
      _ = (1 + 1 / √(1 - b)) * B * (1 + |z|) := by ring
  exact (mul_le_mul hn1 hrem (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_secondCoeffA_sub_approx_at_scaled_le {n : ℕ} {u : ℝ}
    (hn : 1 ≤ n) (hu0 : 0 < u) (huMax : u < (n : ℝ) * gaussianQ 1) :
    |equicorrelatedSecondCoeffA n (scaledTailThreshold n u) -
      scaledTailThreshold n u * ((n : ℝ) * gaussianQ (scaledTailThreshold n u) - 1)| ≤
      2 * scaledTailThreshold n u * u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_lt_n : u < (n : ℝ) := huMax.trans (mul_lt_of_lt_one_right hn_pos (gaussianQ_lt_one 1))
  set d_u : ℝ := scaledTailThreshold n u
  have hu_mem : u / (n : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hu0 hn_pos, (div_lt_one hn_pos).mpr hu_lt_n⟩
  have hQ1_mem : gaussianQ 1 ∈ Set.Ioo 0 1 := ⟨gaussianQ_pos 1, gaussianQ_lt_one 1⟩
  have hd_gt1 : 1 < d_u := by
    rw [show d_u = scaledTailThreshold n u from rfl, ← gaussianCriticalValue_gaussianQ 1,
      scaledTailThreshold_def]
    exact strictAntiOn_gaussianCriticalValue hu_mem hQ1_mem
      ((div_lt_iff₀ hn_pos).mpr (huMax.trans_eq (mul_comm _ _)))
  have hd_pos : 0 < d_u := zero_lt_one.trans hd_gt1
  have hQd_eq : gaussianQ d_u = u / (n : ℝ) := gaussianQ_scaledTailThreshold hu0 hu_lt_n
  rw [equicorrelatedSecondCoeffA_sub_approx, abs_mul]
  have hn1 : |(n : ℝ) - 1| ≤ (n : ℝ) := by
    rw [abs_of_nonneg (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])]
    linarith
  have h0_lt : 0 < gaussianPDFReal 0 1 d_u - d_u * gaussianQ d_u :=
    sub_pos.mpr (mul_gaussianQ_lt_gaussianPDFReal d_u)
  have hlt_φ : gaussianPDFReal 0 1 d_u - d_u * gaussianQ d_u ≤ gaussianPDFReal 0 1 d_u := by
    linarith [mul_nonneg hd_pos.le (gaussianQ_nonneg d_u)]
  have hmills := div_add_one_lt_millsRatio d_u
  rw [millsRatio_def, hQd_eq, div_lt_div_iff₀ (by positivity)
    (gaussianPDFReal_pos 0 1 d_u one_ne_zero)] at hmills
  have hnφ : (n : ℝ) * gaussianPDFReal 0 1 d_u ≤ 2 * d_u * u := by
    have h1 : d_u * ((n : ℝ) * gaussianPDFReal 0 1 d_u) < u * (d_u ^ 2 + 1) := by
      have hmul := mul_lt_mul_of_pos_right hmills hn_pos
      have hcancel : u / (n : ℝ) * (d_u ^ 2 + 1) * (n : ℝ) = u * (d_u ^ 2 + 1) := by
        field_simp [hn_pos.ne']
      linarith
    have h2 : u * (d_u ^ 2 + 1) ≤ d_u * (2 * d_u * u) := by
      have hsq : d_u ^ 2 + 1 ≤ 2 * d_u ^ 2 := by nlinarith [hd_gt1]
      exact (mul_le_mul_of_nonneg_left hsq hu0.le).trans_eq (by ring)
    exact le_of_mul_le_mul_left (h1.le.trans h2) hd_pos
  rw [abs_of_pos h0_lt]
  exact (mul_le_mul hn1 hlt_φ h0_lt.le (Nat.cast_nonneg n)).trans hnφ

/-- **Lemma 6.1 (second term, uniform on compact subintervals)**: for any $0 < a \le b < 1$
and threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$,
`equicorrelatedSecondTerm2 n ρ (c n)` converges to $0$ uniformly for $\rho \in [a, b]$. -/
theorem tendsto_equicorrelatedSecondTerm2_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ equicorrelatedSecondTerm2 n ρ (c n)) (fun _ ↦ 0)
      atTop (Set.Icc a b) := by
  obtain ⟨κ', hκ', N_pdf', hN_pdf'⟩ := gaussianPDFReal_latent_div_critical_le ha hb hα hc
  obtain ⟨M₁', hM₁', hM₁'_le⟩ := exists_rpow_mul_exp_neg_sq_le 1 hκ'
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  let C_B : ℝ := 3 / (2 * a * (1 - b))
  let C_G : ℝ := (1 + 2 / a) / (2 * ((1 - b) * √(1 - b)))
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  have hB_le : ∀ {ρ : ℝ}, ρ ∈ Set.Icc a b → ∀ d : ℝ,
      |equicorrelatedSecondCoeffB ρ d| ≤ C_B := by
    intro ρ hρ d
    have hρ0 : 0 < ρ := ha.trans_le hρ.1
    have hρ1 : ρ ≤ 1 := hρ.2.trans hb.le
    have h1r : 1 - b ≤ 1 - ρ := sub_le_sub_left hρ.2 1
    have h1r_pos : 0 < 1 - ρ := h1b.trans_le h1r
    rw [equicorrelatedSecondCoeffB_def, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * ρ * (1 - ρ))]
    have h4r : |4 * ρ - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcdf : |cdf (gaussianReal 0 1) d| ≤ 1 := by
      rw [abs_of_nonneg (cdf_nonneg _ d)]; exact cdf_le_one _ d
    have hnum : |4 * ρ - 1| * |cdf (gaussianReal 0 1) d| ≤ 3 :=
      (mul_le_mul h4r hcdf (abs_nonneg _) zero_le_three).trans_eq (mul_one 3)
    exact div_le_div₀ zero_le_three hnum (by positivity)
      (mul_le_mul (by linarith [hρ.1]) h1r h1b.le (by positivity))
  rcases eventually_atTop.mp
    ((tendsto_threshold_atTop hc).eventually (eventually_gt_atTop (1 : ℝ))) with ⟨N_c, hN_c⟩
  rcases eventually_atTop.mp
    ((tendsto_unitTailThreshold_atTop.eventually (eventually_gt_atTop (0 : ℝ))).and
      (eventually_unitTailThreshold_lt_threshold hα hc)) with ⟨N_d, hN_d⟩
  let N₀ : ℕ := max N_pdf' (max N_c N_d)
  have hN₀_pdf : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, ∀ u ∈ Set.Ioo 0 (n : ℝ),
      gaussianPDFReal 0 1 ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) /
          gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n) ≤
        √2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
          Real.exp (-κ' * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) :=
    fun n hn ↦ hN_pdf' n ((le_max_left _ _).trans hn)
  have hW_int : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, Integrable (fun z : ℝ ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
        |equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ (c n) z) *
          equicorrelatedShiftDeriv ρ (c n) z| * gaussianPDFReal 0 1 z) := by
    intro n _ ρ hρ
    have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
    have hlin_int : Integrable (fun z : ℝ ↦
        (|c n| / (2 * ((1 - ρ) * √(1 - ρ))) +
          (1 / √ρ / (2 * ((1 - ρ) * √(1 - ρ)))) * |z|) * gaussianPDFReal 0 1 z) :=
      (Integrable.add
        ((integrable_abs_pow_mul_gaussianPDFReal 0).const_mul
          (|c n| / (2 * ((1 - ρ) * √(1 - ρ)))))
        ((integrable_abs_pow_mul_gaussianPDFReal 1).const_mul
          (1 / √ρ / (2 * ((1 - ρ) * √(1 - ρ)))))).congr
        (ae_of_all _ fun z ↦ by simp only [Pi.add_apply, pow_zero, one_mul, pow_one]; ring)
    have hcont_d : Continuous (equicorrelatedThresholdShift ρ (c n)) := by
      rw [funext (equicorrelatedThresholdShift_def ρ (c n))]; fun_prop
    have hcont_G : Continuous (equicorrelatedShiftDeriv ρ (c n)) := by
      rw [funext (equicorrelatedShiftDeriv_def ρ (c n))]; fun_prop
    have hcont_B : Continuous (equicorrelatedSecondCoeffB ρ) := by
      rw [funext (equicorrelatedSecondCoeffB_def ρ)]
      exact (continuous_const.mul continuous_cdf_gaussianReal_std').div_const _
    have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          |equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ (c n) z) *
            equicorrelatedShiftDeriv ρ (c n) z| * gaussianPDFReal 0 1 z) volume :=
      (((((continuous_cdf_gaussianReal_std'.comp hcont_d).pow (n - 2)).const_mul (n : ℝ)).mul
        (continuous_gaussianPDFReal_std'.comp hcont_d)).mul
        ((hcont_B.comp hcont_d).mul hcont_G).abs).mul continuous_gaussianPDFReal_std'
        |>.aestronglyMeasurable
    refine (hlin_int.const_mul ((n : ℝ) * C_B)).mono' hmeas (ae_of_all _ fun z ↦ ?_)
    have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
    have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ (c n) z)
    have hφz0 := gaussianPDFReal_nonneg 0 1 z
    rw [Real.norm_of_nonneg (by positivity), abs_mul]
    have hcdf1 : cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) ≤ 1 :=
      pow_le_one₀ hcdf0 (cdf_le_one _ _)
    have hφd1 := gaussianPDFReal_std_le_one' (equicorrelatedThresholdShift ρ (c n) z)
    have hB := hB_le hρ (equicorrelatedThresholdShift ρ (c n) z)
    have hG := abs_shiftDeriv_le_of_mem_Ioo (c := c n) (z := z) hρ_ioo
    calc
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          (|equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ (c n) z)| *
            |equicorrelatedShiftDeriv ρ (c n) z|) * gaussianPDFReal 0 1 z ≤
        (n : ℝ) * 1 * 1 * (C_B * (|c n| / (2 * ((1 - ρ) * √(1 - ρ))) +
          (1 / √ρ / (2 * ((1 - ρ) * √(1 - ρ)))) * |z|)) * gaussianPDFReal 0 1 z := by gcongr
      _ = (n : ℝ) * C_B * ((|c n| / (2 * ((1 - ρ) * √(1 - ρ))) +
          (1 / √ρ / (2 * ((1 - ρ) * √(1 - ρ)))) * |z|) * gaussianPDFReal 0 1 z) := by ring
  simpa only [equicorrelatedSecondTerm2_def] using
    tendstoUniformlyOn_integral_of_abs
      (tendstoUniformlyOn_secondMoment_integral_abs_zero ha hb hα hc
        (fun (n : ℕ) (ρ z : ℝ) ↦
          equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ (c n) z) *
            equicorrelatedShiftDeriv ρ (c n) z)
        (fun n ρ ↦ by
          have hcont_d : Continuous (equicorrelatedThresholdShift ρ (c n)) := by
            rw [funext (equicorrelatedThresholdShift_def ρ (c n))]; fun_prop
          have hcont_G : Continuous (equicorrelatedShiftDeriv ρ (c n)) := by
            rw [funext (equicorrelatedShiftDeriv_def ρ (c n))]; fun_prop
          have hcont_B : Continuous (equicorrelatedSecondCoeffB ρ) := by
            rw [funext (equicorrelatedSecondCoeffB_def ρ)]
            exact (continuous_const.mul continuous_cdf_gaussianReal_std').div_const _
          exact (hcont_B.comp hcont_d).mul hcont_G)
        (by positivity : 0 < C_B * ((1 + 1 / √a) / (2 * ((1 - b) * √(1 - b)))))
        (by positivity : 0 < C_B * C_G * (1 + M₁'))
        0 1 1 1 N₀ hN₀_pdf hW_int
        (fun n hn ρ hρ z _ ↦ by
          have hcn1 : 1 < c n := hN_c n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
          have habs_cn : 1 ≤ |c n| := by rw [abs_of_pos (zero_lt_one.trans hcn1)]; exact hcn1.le
          rw [pow_zero, pow_one, pow_one, mul_one, abs_mul]
          exact (mul_le_mul (hB_le hρ _) (abs_shiftDeriv_le_on_Icc ha hb hρ le_rfl habs_cn)
            (abs_nonneg _) hCB_pos.le).trans_eq (by ring))
        (fun n hn ρ hρ u hu ↦ by
          have hcn1 : 1 < c n := hN_c n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
          obtain ⟨hd₀_pos, hd₀_lt⟩ :=
            hN_d n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
          have habs_cn : 1 ≤ |c n| := by rw [abs_of_pos (zero_lt_one.trans hcn1)]; exact hcn1.le
          set x : ℝ := scaledTailThreshold n u - unitTailThreshold n
          have hG : |equicorrelatedShiftDeriv ρ (c n) (latentQuantilePoint n ρ (c n) u)| ≤
              C_G * (|c n| + |x|) := by
            rw [latentQuantilePoint_def]
            exact abs_shiftDeriv_at_latentQuantilePoint_le ha hb hρ hd₀_pos.le hd₀_lt.le
          have hexp_le : (|c n| + |x|) * Real.exp (-κ' * x ^ 2) ≤ (1 + M₁') * |c n| := by
            have he1 : Real.exp (-κ' * x ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
            have hm1 : |x| * Real.exp (-κ' * x ^ 2) ≤ M₁' := by simpa using hM₁'_le x
            calc
              (|c n| + |x|) * Real.exp (-κ' * x ^ 2) =
                  |c n| * Real.exp (-κ' * x ^ 2) + |x| * Real.exp (-κ' * x ^ 2) := by ring
              _ ≤ |c n| + M₁' := add_le_add
                (mul_le_of_le_one_right (abs_nonneg (c n)) he1) hm1
              _ ≤ |c n| + M₁' * |c n| :=
                add_le_add le_rfl (le_mul_of_one_le_right hM₁'.le habs_cn)
              _ = (1 + M₁') * |c n| := by ring
          rw [abs_mul, pow_one]
          calc
            |equicorrelatedSecondCoeffB ρ _| *
                |equicorrelatedShiftDeriv ρ (c n) (latentQuantilePoint n ρ (c n) u)| *
                Real.exp (-κ' * x ^ 2) ≤
              C_B * (C_G * (|c n| + |x|)) * Real.exp (-κ' * x ^ 2) := by
              gcongr
              exact hB_le hρ _
            _ = C_B * C_G * ((|c n| + |x|) * Real.exp (-κ' * x ^ 2)) := by ring
            _ ≤ C_B * C_G * ((1 + M₁') * |c n|) := by gcongr
            _ ≤ (C_B * C_G * ((1 + M₁') * |c n|)) * (1 + u) :=
              le_mul_of_one_le_right (by positivity) (by linarith [hu.1])
            _ = C_B * C_G * (1 + M₁') * |c n| * (1 + u) := by ring))
      N₀ hW_int (fun n _ ρ _ z ↦ norm_secondMoment_integrand_le _ _ _ _ _)

/-- **Lemma 6.1 (second term, pointwise)**: for every $\rho \in (0, 1)$ and threshold
sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$, `equicorrelatedSecondTerm2 n ρ (c n)`
converges to $0$ as $n \to \infty$. -/
theorem tendsto_equicorrelatedSecondTerm2 {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedSecondTerm2 n ρ (c n)) atTop (nhds 0) :=
  (tendsto_equicorrelatedSecondTerm2_on_Icc hρ.1 hρ.2 hα hc).tendsto_at ⟨le_rfl, le_rfl⟩

/-! ### Lemma 6.2: vanishing of the $a_n(d) - d(n\,Q(d) - 1)$ remainder -/

/-- **Lemma 6.2 (uniform on compact subintervals)**: for any $0 < a \le b < 1$ and
threshold sequence $c_n$ with $n\,Q(c_n) \to \alpha \in (0, 1)$, the quadratic coefficient
approximation error
$\int_{\mathbb{R}} n\,\Phi(d)^{n-2}\,\phi(d)\,G(\rho, c_n, z)^2\,
|a_n(d) - d(n\,Q(d) - 1)|\,\phi(z)\,\mathrm{d}z$ converges to $0$ uniformly for
$\rho \in [a, b]$. -/
theorem tendsto_equicorrelatedSecondCoeffA_approx_error_on_Icc {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ ∫ z,
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          (equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
            |equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
              equicorrelatedThresholdShift ρ (c n) z *
                ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1)|) *
          gaussianPDFReal 0 1 z) (fun _ ↦ 0) atTop (Set.Icc a b) := by
  obtain ⟨κ, hκ, N_pdf, hN_pdf⟩ := gaussianPDFReal_latent_div_critical_le ha hb hα hc
  obtain ⟨M₃, hM₃, hM₃_le⟩ := exists_rpow_mul_exp_neg_sq_le 3 hκ
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  let C_G : ℝ := (1 + 2 / a) / (2 * ((1 - b) * √(1 - b)))
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  let C_Gt : ℝ := (1 + 1 / √a) / (2 * ((1 - b) * √(1 - b)))
  have hCGt_pos : 0 < C_Gt := by dsimp only [C_Gt]; positivity
  rcases eventually_atTop.mp
    ((tendsto_threshold_atTop hc).eventually (eventually_gt_atTop (1 : ℝ))) with ⟨N_c, hN_c⟩
  rcases eventually_atTop.mp
    ((tendsto_unitTailThreshold_atTop.eventually (eventually_gt_atTop (0 : ℝ))).and
      (eventually_unitTailThreshold_lt_threshold hα hc)) with ⟨N_d, hN_d⟩
  let N₀ : ℕ := max 1 (max N_pdf (max N_c N_d))
  have hN₀_pdf : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, ∀ u ∈ Set.Ioo 0 (n : ℝ),
      gaussianPDFReal 0 1 ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) /
          gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n) ≤
        √2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
          Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) :=
    fun n hn ↦ hN_pdf n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  refine (tendstoUniformlyOn_secondMoment_integral_abs_zero ha hb hα hc
    (fun (n : ℕ) (ρ z : ℝ) ↦ equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
      |equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
        equicorrelatedThresholdShift ρ (c n) z *
          ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1)|)
    (fun n ρ ↦ by
      have hcont_d : Continuous (equicorrelatedThresholdShift ρ (c n)) := by
        rw [funext (equicorrelatedThresholdShift_def ρ (c n))]; fun_prop
      have hcont_G : Continuous (equicorrelatedShiftDeriv ρ (c n)) := by
        rw [funext (equicorrelatedShiftDeriv_def ρ (c n))]; fun_prop
      have hcont_A : Continuous (equicorrelatedSecondCoeffA n) := by
        rw [funext (equicorrelatedSecondCoeffA_def n)]
        exact (continuous_const.mul continuous_gaussianPDFReal_std').sub
          (continuous_id.mul continuous_cdf_gaussianReal_std')
      exact (hcont_G.pow 2).mul (((hcont_A.comp hcont_d).sub
        (hcont_d.mul ((continuous_const.mul (continuous_gaussianQ'.comp hcont_d)).sub
          continuous_const))).abs))
    (by positivity : 0 < 8 * C_Gt ^ 2 * (1 + 1 / √(1 - b)))
    (by positivity : 0 < 8 * C_G ^ 2 * (1 + M₃))
    1 3 3 3 N₀ hN₀_pdf
    (fun n _ ρ hρ ↦ by
      have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_ioo.2
      have hsρ : 0 < √ρ := Real.sqrt_pos.mpr hρ_ioo.1
      let A_g : ℝ := (1 + 1 / √ρ) / (2 * ((1 - ρ) * √(1 - ρ)))
      have hpoly_int : Integrable (fun z : ℝ ↦ (1 + |z| ^ 3) * gaussianPDFReal 0 1 z) :=
        (Integrable.add (integrable_abs_pow_mul_gaussianPDFReal 0)
          (integrable_abs_pow_mul_gaussianPDFReal 3)).congr
          (ae_of_all _ fun z ↦ by simp only [Pi.add_apply, pow_zero, one_mul, add_mul])
      let K_int : ℝ := 4 * (n : ℝ) * ((n : ℝ) + 1) * (A_g ^ 2 * (|c n| + 1) ^ 3 *
        (1 + 1 / √(1 - ρ)))
      have hcont_d : Continuous (equicorrelatedThresholdShift ρ (c n)) := by
        rw [funext (equicorrelatedThresholdShift_def ρ (c n))]; fun_prop
      have hcont_G : Continuous (equicorrelatedShiftDeriv ρ (c n)) := by
        rw [funext (equicorrelatedShiftDeriv_def ρ (c n))]; fun_prop
      have hcont_A : Continuous (equicorrelatedSecondCoeffA n) := by
        rw [funext (equicorrelatedSecondCoeffA_def n)]
        exact (continuous_const.mul continuous_gaussianPDFReal_std').sub
          (continuous_id.mul continuous_cdf_gaussianReal_std')
      have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
          (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
            gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
            |equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
              abs (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
                equicorrelatedThresholdShift ρ (c n) z *
                  ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1))| *
            gaussianPDFReal 0 1 z) volume :=
        (((((continuous_cdf_gaussianReal_std'.comp hcont_d).pow (n - 2)).const_mul (n : ℝ)).mul
          (continuous_gaussianPDFReal_std'.comp hcont_d)).mul
          ((hcont_G.pow 2).mul (((hcont_A.comp hcont_d).sub
            (hcont_d.mul ((continuous_const.mul (continuous_gaussianQ'.comp hcont_d)).sub
              continuous_const))).abs)).abs).mul continuous_gaussianPDFReal_std'
          |>.aestronglyMeasurable
      refine (hpoly_int.const_mul K_int).mono' hmeas (ae_of_all _ fun z ↦ ?_)
      have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
      have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ (c n) z)
      have hφz0 := gaussianPDFReal_nonneg 0 1 z
      rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_abs,
        abs_of_nonneg (sq_nonneg (equicorrelatedShiftDeriv ρ (c n) z))]
      set d : ℝ := equicorrelatedThresholdShift ρ (c n) z
      have hcdf1 : cdf (gaussianReal 0 1) d ^ (n - 2) ≤ 1 := pow_le_one₀ hcdf0 (cdf_le_one _ _)
      have hφd1 := gaussianPDFReal_std_le_one' d
      have hB1 : 1 ≤ |c n| + 1 := by linarith [abs_nonneg (c n)]
      have hG_le : |equicorrelatedShiftDeriv ρ (c n) z| ≤ A_g * (|c n| + 1) * (1 + |z|) :=
        abs_shiftDeriv_le_on_Icc (a := ρ) (b := ρ) hρ_ioo.1 hρ_ioo.2 ⟨le_rfl, le_rfl⟩
          (by linarith) hB1
      have hdiff_le : |equicorrelatedSecondCoeffA n d - d * ((n : ℝ) * gaussianQ d - 1)| ≤
          ((n : ℝ) + 1) * (1 + 1 / √(1 - ρ)) * (|c n| + 1) * (1 + |z|) :=
        abs_secondCoeffA_sub_approx_le_on_Icc (a := ρ) (b := ρ) hρ_ioo.1 hρ_ioo.2 ⟨le_rfl, le_rfl⟩
          (by linarith) hB1
      have hz3 : (1 + |z|) ^ 3 ≤ 4 * (1 + |z| ^ 3) := by
        have hz0 : 0 ≤ |z| := abs_nonneg z
        nlinarith [sq_nonneg (|z| - 1), sq_nonneg |z|]
      have hG_sq : equicorrelatedShiftDeriv ρ (c n) z ^ 2 ≤
          A_g ^ 2 * (|c n| + 1) ^ 2 * (1 + |z|) ^ 2 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hG_le 2).trans_eq (by ring)
      calc
        (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
            (equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
              |equicorrelatedSecondCoeffA n d - d * ((n : ℝ) * gaussianQ d - 1)|) *
            gaussianPDFReal 0 1 z ≤
          (n : ℝ) * 1 * 1 * ((A_g ^ 2 * (|c n| + 1) ^ 2 * (1 + |z|) ^ 2) *
            (((n : ℝ) + 1) * (1 + 1 / √(1 - ρ)) * (|c n| + 1) * (1 + |z|))) *
            gaussianPDFReal 0 1 z := by gcongr
        _ = (n : ℝ) * ((n : ℝ) + 1) * (A_g ^ 2 * (|c n| + 1) ^ 3 * (1 + 1 / √(1 - ρ))) *
            (1 + |z|) ^ 3 * gaussianPDFReal 0 1 z := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) + 1) * (A_g ^ 2 * (|c n| + 1) ^ 3 * (1 + 1 / √(1 - ρ))) *
            (4 * (1 + |z| ^ 3)) * gaussianPDFReal 0 1 z := by gcongr
        _ = K_int * ((1 + |z| ^ 3) * gaussianPDFReal 0 1 z) := by
            dsimp only [K_int]; ring)
    (fun n hn ρ hρ z _ ↦ by
      have hn_ge1 : 1 ≤ n := (le_max_left _ _).trans hn
      have hcn1 : 1 < c n :=
        hN_c n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      have habs_cn : 1 ≤ |c n| := by rw [abs_of_pos (zero_lt_one.trans hcn1)]; exact hcn1.le
      have hG := abs_shiftDeriv_le_on_Icc ha hb hρ le_rfl habs_cn (z := z)
      have hG_sq : equicorrelatedShiftDeriv ρ (c n) z ^ 2 ≤
          C_Gt ^ 2 * |c n| ^ 2 * (1 + |z|) ^ 2 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hG 2).trans_eq (by dsimp only [C_Gt]; ring)
      have hdiff_le : |equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
          equicorrelatedThresholdShift ρ (c n) z *
            ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1)| ≤
          2 * (n : ℝ) * (1 + 1 / √(1 - b)) * |c n| * (1 + |z|) := by
        have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          linarith [Nat.one_le_cast (α := ℝ).mpr hn_ge1]
        exact (abs_secondCoeffA_sub_approx_le_on_Icc ha hb hρ le_rfl habs_cn).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hn1 (by positivity))
              (abs_nonneg _))
            (by positivity))
      have hz3 : (1 + |z|) ^ 3 ≤ 4 * (1 + |z| ^ 3) := by
        have hz0 : 0 ≤ |z| := abs_nonneg z
        nlinarith [sq_nonneg (|z| - 1), sq_nonneg |z|]
      rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (equicorrelatedShiftDeriv ρ (c n) z)), pow_one]
      calc
        equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
            |equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
              equicorrelatedThresholdShift ρ (c n) z *
                ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1)| ≤
          (C_Gt ^ 2 * |c n| ^ 2 * (1 + |z|) ^ 2) *
            (2 * (n : ℝ) * (1 + 1 / √(1 - b)) * |c n| * (1 + |z|)) := by gcongr
        _ = 2 * C_Gt ^ 2 * (1 + 1 / √(1 - b)) * (n : ℝ) * |c n| ^ 3 * (1 + |z|) ^ 3 := by ring
        _ ≤ 2 * C_Gt ^ 2 * (1 + 1 / √(1 - b)) * (n : ℝ) * |c n| ^ 3 *
            (4 * (1 + |z| ^ 3)) := by gcongr
        _ = (8 * C_Gt ^ 2 * (1 + 1 / √(1 - b))) * (n : ℝ) * |c n| ^ 3 *
            (1 + |z| ^ 3) := by ring)
    (fun n hn ρ hρ u hu ↦ by
      have hn_ge1 : 1 ≤ n := (le_max_left _ _).trans hn
      have hu0 : 0 ≤ u := hu.1.le
      have hcn1 : 1 < c n :=
        hN_c n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      obtain ⟨hd₀_pos, hd₀_lt⟩ :=
        hN_d n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
      have habs_cn : 1 ≤ |c n| := by rw [abs_of_pos (zero_lt_one.trans hcn1)]; exact hcn1.le
      have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
      set d_u : ℝ := scaledTailThreshold n u
      set x : ℝ := d_u - unitTailThreshold n
      have hd_eq : equicorrelatedThresholdShift ρ (c n) (latentQuantilePoint n ρ (c n) u) = d_u :=
        shift_latentQuantilePoint hρ_ioo (c n) u
      have hrem_le : |equicorrelatedSecondCoeffA n d_u - d_u * ((n : ℝ) * gaussianQ d_u - 1)| ≤
          2 * d_u * u :=
        abs_secondCoeffA_sub_approx_at_scaled_le hn_ge1 hu.1 hu.2
      have hd_abs_le : d_u ≤ |c n| + |x| := by
        have h1 : d_u = unitTailThreshold n + x := by dsimp only [x]; ring
        have h2 : x ≤ |x| := le_abs_self x
        rw [abs_of_pos (zero_lt_one.trans hcn1)]
        linarith [hd₀_lt]
      set z_u := latentQuantilePoint n ρ (c n) u
      have hG : |equicorrelatedShiftDeriv ρ (c n) z_u| ≤ C_G * (|c n| + |x|) := by
        dsimp only [z_u]
        rw [latentQuantilePoint_def]
        exact abs_shiftDeriv_at_latentQuantilePoint_le ha hb hρ hd₀_pos.le hd₀_lt.le
      have hG_sq : equicorrelatedShiftDeriv ρ (c n) z_u ^ 2 ≤ C_G ^ 2 * (|c n| + |x|) ^ 2 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hG 2).trans_eq (by ring)
      have hexp3 : (|c n| + |x|) ^ 3 * Real.exp (-κ * x ^ 2) ≤ 4 * (1 + M₃) * |c n| ^ 3 := by
        have he1 : Real.exp (-κ * x ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
        have hm3 : |x| ^ 3 * Real.exp (-κ * x ^ 2) ≤ M₃ := by simpa using hM₃_le x
        have hcube : (|c n| + |x|) ^ 3 ≤ 4 * (|c n| ^ 3 + |x| ^ 3) := by
          have hc0 := abs_nonneg (c n); have hx0 := abs_nonneg x
          nlinarith [sq_nonneg (|c n| - |x|)]
        have hcn_cube : 1 ≤ |c n| ^ 3 := one_le_pow₀ habs_cn
        calc
          (|c n| + |x|) ^ 3 * Real.exp (-κ * x ^ 2) ≤
              4 * (|c n| ^ 3 + |x| ^ 3) * Real.exp (-κ * x ^ 2) :=
            mul_le_mul_of_nonneg_right hcube (Real.exp_nonneg _)
          _ = 4 * (|c n| ^ 3 * Real.exp (-κ * x ^ 2) + |x| ^ 3 * Real.exp (-κ * x ^ 2)) := by ring
          _ ≤ 4 * (|c n| ^ 3 + M₃) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_of_le_one_right (pow_nonneg (abs_nonneg (c n)) 3) he1) hm3)
              (by norm_num)
          _ ≤ 4 * (|c n| ^ 3 + M₃ * |c n| ^ 3) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (le_mul_of_one_le_right hM₃.le hcn_cube)) (by norm_num)
          _ = 4 * (1 + M₃) * |c n| ^ 3 := by ring
      have hpre_nonneg : 0 ≤ 8 * C_G ^ 2 * (1 + M₃) * |c n| ^ 3 := by positivity
      rw [hd_eq, abs_mul, abs_abs,
        abs_of_nonneg (sq_nonneg (equicorrelatedShiftDeriv ρ (c n) z_u))]
      calc
        equicorrelatedShiftDeriv ρ (c n) z_u ^ 2 *
            |equicorrelatedSecondCoeffA n d_u - d_u * ((n : ℝ) * gaussianQ d_u - 1)| *
            Real.exp (-κ * x ^ 2) ≤
          (C_G ^ 2 * (|c n| + |x|) ^ 2) * (2 * (|c n| + |x|) * u) * Real.exp (-κ * x ^ 2) := by
          gcongr
          exact hrem_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd_abs_le zero_le_two) hu0)
        _ = 2 * C_G ^ 2 * u * ((|c n| + |x|) ^ 3 * Real.exp (-κ * x ^ 2)) := by ring
        _ ≤ 2 * C_G ^ 2 * u * (4 * (1 + M₃) * |c n| ^ 3) := by gcongr
        _ = (8 * C_G ^ 2 * (1 + M₃) * |c n| ^ 3) * u := by ring
        _ ≤ (8 * C_G ^ 2 * (1 + M₃) * |c n| ^ 3) * (1 + u) :=
          mul_le_mul_of_nonneg_left (by linarith [hu.1]) hpre_nonneg
        _ = 8 * C_G ^ 2 * (1 + M₃) * |c n| ^ 3 * (1 + u) := by ring)).congr
    (Eventually.of_forall fun n ρ _ ↦ integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      rw [abs_mul, abs_of_nonneg (sq_nonneg (equicorrelatedShiftDeriv ρ (c n) z)), abs_abs]))

/-- **Lemma 6.2 (pointwise)**: for every $\rho \in (0, 1)$ and threshold sequence $c_n$
with $n\,Q(c_n) \to \alpha \in (0, 1)$, the quadratic coefficient approximation remainder integral
converges to $0$ as $n \to \infty$. -/
theorem tendsto_equicorrelatedSecondCoeffA_approx_error {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ ∫ z,
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          (equicorrelatedShiftDeriv ρ (c n) z ^ 2 *
            |equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ (c n) z) -
              equicorrelatedThresholdShift ρ (c n) z *
                ((n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z) - 1)|) *
          gaussianPDFReal 0 1 z) atTop (nhds 0) :=
  (tendsto_equicorrelatedSecondCoeffA_approx_error_on_Icc hρ.1 hρ.2 hα hc).tendsto_at
    ⟨le_rfl, le_rfl⟩

end Papers.arxiv_1908_02193
