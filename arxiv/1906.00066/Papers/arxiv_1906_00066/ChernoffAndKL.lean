module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1–78 / arXiv:1906.00066v3,
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.ProbSetup
public import PaperLib.Probability.Concentration.ChernoffKL

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Relative Chernoff Bound and KL-to-$L_1$ Convergence (Lemmas 7–8)

This module formalizes Lemmas 7 and 8 of `arXiv:1906.00066v3` / JMLR 22 (2021) (`20-1143.tex`
Section 5.3 and Appendix B.1–B.2):

- **Lemma 7 (`lem:chernoffRel`)**: relative-error concentration for empirical event frequencies
  $\hat{p}_m = \frac{1}{m} \sum_{i=1}^m \mathbf{1}_{E}(Z_i)$,
  $$\left|\frac{p}{\hat{p}_m} - 1\right|
    \le \frac{\sqrt{2 \log(2/\delta)}}{\sqrt{m p} - \sqrt{2 \log(2/\delta)}}$$
  with probability at least $1 - \delta$ whenever $m p > 2 \log(2/\delta)$, together with the
  truncation-monotone variant for $\max(\hat{p}_m, \eta)$ under $0 < \eta \le p$ and the MSP/GEO
  specializations.
- **Lemma 8 (`lem:KL_L1`)**: Pinsker's inequality $2(p - q)^2 \le D_{\mathrm{KL}}(p \Vert q)$,
  the $L_1$-to-KL expectation bound
  $\mathbb{E}[|\hat{r}(X) - r(X)|]
    \le \sqrt{\frac{1}{2} \mathbb{E}[D_{\mathrm{KL}}(r(X) \Vert \hat{r}(X))]}$,
  and the implication from Assumption 7 (`ass:rhatKL`) to Assumption 8 (`ass:rhatL1convProb`).

## Main declarations

- `Papers.arxiv_1906_00066.binaryKLDiv_ge_sq_div_two_max`: quadratic lower bound on binary KL.
- `Papers.arxiv_1906_00066.empiricalProb`: empirical probability of an event on `Fin m → Ω`.
- `Papers.arxiv_1906_00066.lem_chernoffRel`,
  `Papers.arxiv_1906_00066.lem_chernoffRel_trunc`,
  `Papers.arxiv_1906_00066.lem_chernoffRel_msp`,
  `Papers.arxiv_1906_00066.lem_chernoffRel_geo`: Lemma 7 (`lem:chernoffRel`).
- `Papers.arxiv_1906_00066.two_mul_sq_le_binaryKLDiv`,
  `Papers.arxiv_1906_00066.integral_abs_sub_le_sqrt_half_integral_binaryKLDiv`,
  `Papers.arxiv_1906_00066.lem_KL_L1`: Pinsker's inequality and Lemma 8 (`lem:KL_L1`).

## Source correspondence

Corresponds to `arXiv:1906.00066v3` / JMLR 22 (2021) (`20-1143.tex` Section 5.3 Lemmas 7–8,
`lem:chernoffRel` and `lem:KL_L1`, and Appendices B.1–B.2).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal ProbabilityTheory

/-! ### Relative Chernoff Bound (Lemma 7, `lem:chernoffRel`) -/

section RelativeChernoff

/-- Quadratic lower bound on binary KL divergence:
$(q - p)^2 / (2 \max(p, q)) \le D_{\mathrm{KL}}(q \Vert p)$ for
$q \in [0, 1]$ and $p \in (0, 1)$. -/
theorem binaryKLDiv_ge_sq_div_two_max {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (q - p) ^ 2 / (2 * max p q) ≤ InformationTheory.binaryKLDiv q p := by
  have hkl := InformationTheory.binaryKLDiv_ge_mul_log_div_add_sub hq0 hq1 hp0 hp1
  suffices h : (q - p) ^ 2 / (2 * max p q) ≤ q * Real.log (q / p) + (p - q) from h.trans hkl
  set M : ℝ := max p q
  have hM_pos : 0 < M := lt_of_lt_of_le hp0 (le_max_left p q)
  have hpM : p ≤ M := le_max_left p q
  have hqM : q ≤ M := le_max_right p q
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hM_eq : M = p := max_eq_left hp0.le
    rw [zero_sub, neg_sq, zero_div, Real.log_zero, mul_zero, zero_add, sub_zero, hM_eq]
    have hsimp : p ^ 2 / (2 * p) = p / 2 := by field_simp [hp0.ne']
    rw [hsimp]; linarith
  · let φ : ℝ → ℝ := fun t ↦ t * Real.log (t / p) + (p - t) - (t - p) ^ 2 / (2 * M)
    let φ' : ℝ → ℝ := fun t ↦ Real.log (t / p) - (t - p) / M
    have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have ht_ne : t ≠ 0 := ne_of_gt ht
      have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log (s / p))
          (1 * Real.log (t / p) + t * ((t / p)⁻¹ * (1 / p))) t := by
        have hdiv : HasDerivAt (fun s : ℝ ↦ s / p) (1 / p) t :=
          (hasDerivAt_id' t).div_const p
        have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / p)) ((t / p)⁻¹ * (1 / p)) t :=
          (hdiv.log (div_ne_zero ht_ne hp0.ne')).congr_deriv (by ring)
        exact (hasDerivAt_id' t).fun_mul hlog
      have h2 : HasDerivAt (fun s : ℝ ↦ p - s) (-1) t := by
        simpa using (hasDerivAt_const t p).fun_sub (hasDerivAt_id' t)
      have h3 : HasDerivAt (fun s : ℝ ↦ (s - p) ^ 2 / (2 * M)) ((t - p) / M) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ (s - p) ^ 2) (2 * (t - p) * 1) t := by
          simpa using ((hasDerivAt_id' t).sub_const p).fun_pow 2
        exact (hsq.div_const (2 * M)).congr_deriv (by field_simp [hM_pos.ne'])
      exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by
        dsimp [φ']
        have : t * ((t / p)⁻¹ * (1 / p)) = 1 := by field_simp [ht_ne, hp0.ne']
        linarith)
    have hφ'_mono : MonotoneOn φ' (Ioc 0 M) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 M) ?_ ?_ ?_
      · intro t ht
        have hdiv : ContinuousAt (fun s : ℝ ↦ s / p) t := continuousAt_id.div_const p
        have hlog : ContinuousAt (fun s : ℝ ↦ Real.log (s / p)) t :=
          hdiv.log (div_ne_zero ht.1.ne' hp0.ne')
        exact (hlog.sub ((continuousAt_id.sub continuousAt_const).div_const M)).continuousWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        have hdiv : HasDerivAt (fun s : ℝ ↦ s / p) (1 / p) t := (hasDerivAt_id' t).div_const p
        have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / p)) (1 / t) t :=
          (hdiv.log (div_ne_zero ht.1.ne' hp0.ne')).congr_deriv (by field_simp [ht.1.ne', hp0.ne'])
        have hlin : HasDerivAt (fun s : ℝ ↦ (s - p) / M) (1 / M) t :=
          ((hasDerivAt_id' t).sub_const p).div_const M
        exact (hlog.fun_sub hlin).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        have hdiv : HasDerivAt (fun s : ℝ ↦ s / p) (1 / p) t := (hasDerivAt_id' t).div_const p
        have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / p)) (1 / t) t :=
          (hdiv.log (div_ne_zero ht.1.ne' hp0.ne')).congr_deriv (by field_simp [ht.1.ne', hp0.ne'])
        have hlin : HasDerivAt (fun s : ℝ ↦ (s - p) / M) (1 / M) t :=
          ((hasDerivAt_id' t).sub_const p).div_const M
        rw [(hlog.fun_sub hlin).deriv]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le ht.1 ht.2.le)
    have hφ'_p : φ' p = 0 := by simp [φ', hp0.ne']
    have hφ_p : φ p = 0 := by simp [φ, hp0.ne']
    have hφ_nn : 0 ≤ φ q := by
      rcases le_total q p with hqp | hpq
      · rcases eq_or_lt_of_le hqp with rfl | hlt
        · exact hφ_p.ge
        · have hcont : ContinuousOn φ (Icc q p) := fun t ht ↦
            (hφ_deriv t (hq_pos.trans_le ht.1)).continuousAt.continuousWithinAt
          obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont
            (fun t ht ↦ hφ_deriv t (hq_pos.trans ht.1))
          have hc_le : φ' c ≤ 0 := hφ'_p ▸ hφ'_mono ⟨hq_pos.trans hc.1, hc.2.le.trans hpM⟩
            ⟨hp0, hpM⟩ hc.2.le
          have hnum : (φ p - φ q) / (p - q) ≤ 0 := hmv.symm ▸ hc_le
          have hsub : φ p - φ q ≤ 0 :=
            (div_nonpos_iff.mp hnum).elim
              (fun h ↦ absurd (sub_pos.mpr hlt) (not_lt.mpr h.2)) (fun h ↦ h.1)
          linarith
      · rcases eq_or_lt_of_le hpq with rfl | hlt
        · exact hφ_p.ge
        · have hcont : ContinuousOn φ (Icc p q) := fun t ht ↦
            (hφ_deriv t (hp0.trans_le ht.1)).continuousAt.continuousWithinAt
          obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont
            (fun t ht ↦ hφ_deriv t (hp0.trans ht.1))
          have hc_ge : 0 ≤ φ' c := hφ'_p ▸ hφ'_mono ⟨hp0, hpM⟩
            ⟨hp0.trans hc.1, hc.2.le.trans hqM⟩ hc.1.le
          have hnum : 0 ≤ (φ q - φ p) / (q - p) := hmv.symm ▸ hc_ge
          have hsub : 0 ≤ φ q - φ p :=
            (div_nonneg_iff.mp hnum).elim (fun h ↦ h.1)
              (fun h ↦ absurd (sub_pos.mpr hlt) (not_lt.mpr h.2))
          linarith
    dsimp [φ] at hφ_nn
    linarith

/-- Empirical probability $\hat{p}_m(E) = \frac{1}{m} \sum_{i=1}^m \mathbf{1}_E(Z_i)$ of a
measurable event `E` on an `m`-sample `z : Fin m → Ω`. -/
noncomputable def empiricalProb {Ω : Type*} {m : ℕ} (E : Set Ω) (z : Fin m → Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (z i)

/-- Definitional expansion of `empiricalProb`. -/
lemma empiricalProb_def {Ω : Type*} {m : ℕ} (E : Set Ω) (z : Fin m → Ω) :
    empiricalProb E z = (m : ℝ)⁻¹ * ∑ i : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (z i) := by
  unfold empiricalProb; rfl

/-- `empiricalProb E z` lies in `[0, 1]` for every `m > 0`. -/
theorem empiricalProb_mem_Icc {Ω : Type*} {m : ℕ} (hm : 0 < m) (E : Set Ω) (z : Fin m → Ω) :
    empiricalProb E z ∈ Icc 0 1 := by
  rw [empiricalProb_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_nn : 0 ≤ ∑ i : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (z i) :=
    Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hsum_le : ∑ i : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (z i) ≤ (m : ℝ) := by
    calc ∑ i : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (z i)
        ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          by_cases h : z i ∈ E <;> simp [h]
      _ = (m : ℝ) := by simp
  refine ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le) hsum_nn, ?_⟩
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (z i)
      ≤ (m : ℝ)⁻¹ * (m : ℝ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
    _ = 1 := inv_mul_cancel₀ hm_pos.ne'

/-- Relative error bound helper: for `0 < p`, `0 < u < 1`, if `(1 - u) * p ≤ pHat` and
`(u < 1 / 2 → pHat ≤ ((1 - u) / (1 - 2 * u)) * p)`, then
`|p / pHat - 1| ≤ u / (1 - u)` and `0 < pHat`. -/
lemma abs_div_sub_one_le_of_bounds {p pHat u : ℝ} (hp : 0 < p) (_hu0 : 0 ≤ u) (hu1 : u < 1)
    (hlo : (1 - u) * p ≤ pHat)
    (hhi : u < 1 / 2 → pHat ≤ ((1 - u) / (1 - 2 * u)) * p) :
    0 < pHat ∧ |p / pHat - 1| ≤ u / (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hpHat_pos : 0 < pHat := lt_of_lt_of_le (mul_pos h1u hp) hlo
  refine ⟨hpHat_pos, abs_le.mpr ⟨?_, ?_⟩⟩
  · by_cases hu_half : u < 1 / 2
    · have h12u : 0 < 1 - 2 * u := by linarith
      have hhi' := hhi hu_half
      have hdiv : (1 - 2 * u) / (1 - u) ≤ p / pHat := by
        rw [div_le_div_iff₀ h1u hpHat_pos]
        have hmul : (1 - 2 * u) * pHat ≤ (1 - u) * p := by
          have := mul_le_mul_of_nonneg_left hhi' h12u.le
          have hsimp : (1 - 2 * u) * (((1 - u) / (1 - 2 * u)) * p) = (1 - u) * p := by
            field_simp [h12u.ne']
          linarith
        linarith
      have heq : 1 - u / (1 - u) = (1 - 2 * u) / (1 - u) := by field_simp [h1u.ne']; ring
      linarith
    · have hge1 : 1 ≤ u / (1 - u) := (one_le_div h1u).mpr (by linarith)
      have hdiv_nn : 0 ≤ p / pHat := div_nonneg hp.le hpHat_pos.le
      linarith
  · have hdiv : p / pHat ≤ 1 / (1 - u) := by
      rw [div_le_div_iff₀ hpHat_pos h1u]
      linarith
    have heq : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
    linarith

/-- Truncation at `η ≤ p` cannot increase the relative error `|p / pHat - 1|`. -/
lemma abs_div_max_sub_one_le {p pHat η : ℝ} (hp : 0 < p) (hpHat : 0 < pHat) (hη0 : 0 < η)
    (hηp : η ≤ p) :
    |p / max pHat η - 1| ≤ |p / pHat - 1| := by
  by_cases hle : η ≤ pHat
  · rw [max_eq_left hle]
  · rw [max_eq_right (le_of_not_ge hle)]
    have h1 : 1 ≤ p / η := (one_le_div hη0).mpr hηp
    have h2 : p / η ≤ p / pHat :=
      div_le_div_of_nonneg_left hp.le hpHat (le_of_not_ge hle)
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith

/-- **Lemma 7 (`lem:chernoffRel`, `20-1143.tex:701-708`)**: relative-error Chernoff bound for the
empirical probability `empiricalProb E` of any measurable event `E` on `m` i.i.d. draws from `P`.
Whenever `m * P.real E > 2 * Real.log (2 / δ)` and `δ ∈ (0, 1]`, with probability at least `1 - δ`,
`0 < empiricalProb E z` and
`|P.real E / empiricalProb E z - 1| ≤
  √(2 * Real.log (2 / δ)) / (√(m * P.real E) - √(2 * Real.log (2 / δ)))`. -/
theorem lem_chernoffRel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 2 * Real.log (2 / δ) < (m : ℝ) * P.real E) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {z : Fin m → Ω | 0 < empiricalProb E z ∧
        |P.real E / empiricalProb E z - 1| ≤
          √(2 * Real.log (2 / δ)) / (√((m : ℝ) * P.real E) - √(2 * Real.log (2 / δ)))} := by
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  set p : ℝ := P.real E
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have hp_le1 : p ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  have h2δ_gt1 : 1 < 2 / δ := (one_lt_div hδ).mpr (by linarith)
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos h2δ_gt1
  have hmp_pos : 0 < (m : ℝ) * p := lt_trans (by positivity) hm
  have hp_pos : 0 < p := by
    by_contra h
    push Not at h
    have hp0 : p = 0 := le_antisymm h hp_nn
    rw [hp0, mul_zero] at hmp_pos
    exact lt_irrefl 0 hmp_pos
  have hm_pos : 0 < m := by
    by_contra h
    push Not at h
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h
    simp [hm0] at hmp_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set L : ℝ := √(2 * Real.log (2 / δ))
  set S : ℝ := √((m : ℝ) * p)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hmp_pos
  have hLS : L < S := Real.sqrt_lt_sqrt (by positivity) hm
  set u : ℝ := L / S
  have hu_pos : 0 < u := div_pos hL_pos hS_pos
  have hu_lt1 : u < 1 := (div_lt_one hS_pos).mpr hLS
  have hratio_eq : u / (1 - u) = L / (S - L) := by
    dsimp [u]
    field_simp [hS_pos.ne', (sub_pos.mpr hLS).ne']
  rcases eq_or_lt_of_le hp_le1 with hp1 | hp_lt1
  · -- Degenerate case `p = 1`: `E` holds a.e., so `empiricalProb E z = 1` a.e.
    have hE_ae : ∀ᵐ ω ∂P, ω ∈ E := by
      have hP1 : P E = 1 := by
        have hne : P E ≠ ⊤ := measure_ne_top P E
        have hto : (P E).toReal = 1 := hp1
        rw [← ENNReal.ofReal_toReal hne, hto, ENNReal.ofReal_one]
      rw [ae_iff]
      have hcompl : P Eᶜ = 0 := by
        rw [prob_compl_eq_one_sub hE, hP1, tsub_self]
      exact hcompl
    have hPm_ae : ∀ᵐ z ∂Pm, ∀ i : Fin m, z i ∈ E := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq.symm ▸ hE_ae)
    have hgood_ae : ∀ᵐ z ∂Pm, z ∈ {z : Fin m → Ω | 0 < empiricalProb E z ∧
        |p / empiricalProb E z - 1| ≤ L / (S - L)} :=
      hPm_ae.mono fun z hz ↦ by
        have hep : empiricalProb E z = 1 := by
          rw [empiricalProb_def]
          have hsum : ∑ i : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (z i) = (m : ℝ) := by
            simp [hz]
          rw [hsum, inv_mul_cancel₀ hm_rpos.ne']
        simp only [Set.mem_ofPred_eq, hep, hp1, div_one, sub_self, abs_zero]
        exact ⟨zero_lt_one, div_nonneg hL_pos.le (sub_pos.mpr hLS).le⟩
    have hmeas_ep : Measurable (empiricalProb E : (Fin m → Ω) → ℝ) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator hE).comp (measurable_pi_apply i))
    have hmeas_set : MeasurableSet {z : Fin m → Ω | 0 < empiricalProb E z ∧
        |p / empiricalProb E z - 1| ≤ L / (S - L)} :=
      (measurableSet_lt measurable_const hmeas_ep).inter
        (measurableSet_le (continuous_abs.measurable.comp
          ((measurable_const.div hmeas_ep).sub measurable_const)) measurable_const)
    rw [measureReal_def, (mem_ae_iff_prob_eq_one hmeas_set).mp hgood_ae, ENNReal.toReal_one]
    linarith
  · -- Non-degenerate case `0 < p < 1`: apply binary-KL Chernoff bounds to the indicators.
    let X : Fin m → (Fin m → Ω) → ℝ := fun i z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (z i)
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦
      (measurable_const.indicator hE).comp (measurable_pi_apply i)
    have hX_indep : iIndepFun X Pm :=
      (iIndepFun_pi (μ := fun _ : Fin m ↦ P) (fun _ ↦ aemeasurable_id)).comp
        (fun _ ↦ E.indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ measurable_const.indicator hE)
    have hX_bdd : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ z ∂Pm, X i z ∈ Icc (0 : ℝ) 1 :=
      fun i _ ↦ ae_of_all Pm fun z ↦ by
        dsimp [X]; by_cases h : z i ∈ E <;> simp [h]
    have hX_mean : ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ z, X i z ∂Pm = (m : ℝ) * p := by
      have hterm : ∀ i : Fin m, ∫ z, X i z ∂Pm = p := fun i ↦ by
        have hmap : Pm.map (fun z : Fin m → Ω ↦ z i) = P :=
          (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq
        change ∫ z, E.indicator (fun _ ↦ (1 : ℝ)) (z i) ∂Pm = p
        rw [← integral_map (measurable_pi_apply i).aemeasurable
          (measurable_const.indicator hE).aestronglyMeasurable, hmap, integral_indicator_const _ hE,
          smul_eq_mul, mul_one]
      simp [hterm]
    have hu_sq : (m : ℝ) * p * u ^ 2 / 2 = Real.log (2 / δ) := by
      dsimp [u, L, S]
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hmp_pos.le]
      field_simp [hmp_pos.ne']
    -- Lower tail: `B_lo = {z | empiricalProb E z ≤ (1 - u) * p}` has probability ≤ `δ / 2`.
    let q_lo : ℝ := (1 - u) * p
    have hq_lo_pos : 0 < q_lo := mul_pos (sub_pos.mpr hu_lt1) hp_pos
    have hq_lo_le : q_lo ≤ p := by nlinarith
    let B_lo : Set (Fin m → Ω) := {z | empiricalProb E z ≤ q_lo}
    have hB_lo : Pm.real B_lo ≤ δ / 2 := by
      have hset : B_lo = {z | ∑ i ∈ (Finset.univ : Finset (Fin m)), X i z ≤
          q_lo * ((Finset.univ : Finset (Fin m)).card : ℝ)} := by
        ext z
        simp only [B_lo, empiricalProb_def, X, Set.mem_ofPred_eq, Finset.card_univ,
          Fintype.card_fin]
        constructor <;> intro h
        · have := mul_le_mul_of_nonneg_left h hm_rpos.le
          rw [mul_inv_cancel_left₀ hm_rpos.ne'] at this
          linarith
        · have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm_rpos.le)
          have h1 : (m : ℝ)⁻¹ * (q_lo * (m : ℝ)) = q_lo := by field_simp [hm_rpos.ne']
          linarith
      rw [hset]
      have hch := hX_indep.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
        (s := Finset.univ) (p := p) (q := q_lo) (fun i _ ↦ (hX_meas i).aemeasurable)
        hX_bdd hp_pos hp_lt1 (by simpa [Finset.card_univ, Fintype.card_fin] using hX_mean.ge)
        hq_lo_pos.le hq_lo_le
      have hkl : (u ^ 2 * p) / 2 ≤ InformationTheory.binaryKLDiv q_lo p := by
        have hq := binaryKLDiv_ge_sq_div_two_max hq_lo_pos.le (hq_lo_le.trans hp_le1) hp_pos hp_lt1
        have hmax : max p q_lo = p := max_eq_left hq_lo_le
        rw [hmax] at hq
        have halg : (q_lo - p) ^ 2 / (2 * p) = (u ^ 2 * p) / 2 := by
          dsimp [q_lo]; field_simp [hp_pos.ne']; ring
        linarith
      have hexp_le : -((m : ℝ) * InformationTheory.binaryKLDiv q_lo p) ≤ -Real.log (2 / δ) := by
        have hmul := mul_le_mul_of_nonneg_left hkl hm_rpos.le
        have : (m : ℝ) * (u ^ 2 * p / 2) = Real.log (2 / δ) := by linarith
        linarith
      have hcard : ((Finset.univ : Finset (Fin m)).card : ℝ) = (m : ℝ) := by simp
      rw [hcard] at hch ⊢
      calc Pm.real {z | ∑ i ∈ Finset.univ, X i z ≤ q_lo * (m : ℝ)}
          ≤ Real.exp (-(m : ℝ) * InformationTheory.binaryKLDiv q_lo p) := hch
        _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]
    -- Upper tail: `B_hi` has probability ≤ `δ / 2`.
    let B_hi : Set (Fin m → Ω) :=
      {z | u < 1 / 2 ∧ ((1 - u) / (1 - 2 * u)) * p ≤ empiricalProb E z}
    have hB_hi : Pm.real B_hi ≤ δ / 2 := by
      by_cases hu_half : u < 1 / 2
      · have h12u : 0 < 1 - 2 * u := by linarith
        set q_hi : ℝ := ((1 - u) / (1 - 2 * u)) * p
        by_cases hq1 : q_hi ≤ 1
        · have hset : B_hi = {z | q_hi * ((Finset.univ : Finset (Fin m)).card : ℝ) ≤
              ∑ i ∈ (Finset.univ : Finset (Fin m)), X i z} := by
            ext z
            simp only [B_hi, hu_half, true_and, empiricalProb_def, X, Set.mem_ofPred_eq,
              Finset.card_univ, Fintype.card_fin]
            constructor <;> intro h
            · have := mul_le_mul_of_nonneg_left h hm_rpos.le
              rw [mul_inv_cancel_left₀ hm_rpos.ne'] at this
              linarith
            · have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm_rpos.le)
              have h1 : (m : ℝ)⁻¹ * (q_hi * (m : ℝ)) = q_hi := by field_simp [hm_rpos.ne']
              linarith
          rw [hset]
          have hp_le_q : p ≤ q_hi := by
            have h1 : 1 ≤ (1 - u) / (1 - 2 * u) := (one_le_div h12u).mpr (by linarith)
            exact le_mul_of_one_le_left hp_pos.le h1
          have hch := hX_indep.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
            (s := Finset.univ) (p := p) (q := q_hi) (fun i _ ↦ (hX_meas i).aemeasurable)
            hX_bdd hp_pos hp_lt1 (by simpa [Finset.card_univ, Fintype.card_fin] using hX_mean.le)
            hp_le_q hq1
          have hkl : (u ^ 2 * p) / 2 ≤ InformationTheory.binaryKLDiv q_hi p := by
            have hq := binaryKLDiv_ge_sq_div_two_max (hp_pos.le.trans hp_le_q) hq1 hp_pos hp_lt1
            have hmax : max p q_hi = q_hi := max_eq_right hp_le_q
            rw [hmax] at hq
            have h1u : 0 < 1 - u := sub_pos.mpr hu_lt1
            have halg : (q_hi - p) ^ 2 / (2 * q_hi) =
                (u ^ 2 * p) / (2 * (1 - u) * (1 - 2 * u)) := by
              have hq_def : q_hi = (1 - u) / (1 - 2 * u) * p := rfl
              have hsub : q_hi - p = u / (1 - 2 * u) * p := by
                rw [hq_def, div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub' h12u.ne']
                congr 1; ring
              rw [hsub, hq_def]
              have hnum : (u / (1 - 2 * u) * p) ^ 2 = u ^ 2 * p ^ 2 / (1 - 2 * u) ^ 2 := by
                rw [mul_pow, div_pow]; ring
              have hden : 2 * ((1 - u) / (1 - 2 * u) * p) = 2 * (1 - u) * p / (1 - 2 * u) := by
                ring
              rw [hnum, hden, div_div_div_eq]
              have hcancel : u ^ 2 * p ^ 2 * (1 - 2 * u) /
                  ((1 - 2 * u) ^ 2 * (2 * (1 - u) * p)) =
                  (u ^ 2 * p) * ((1 - 2 * u) * p) /
                    ((2 * (1 - u) * (1 - 2 * u)) * ((1 - 2 * u) * p)) := by ring
              rw [hcancel, mul_div_mul_right _ _ (mul_ne_zero h12u.ne' hp_pos.ne')]
            have hprod_le : (1 - u) * (1 - 2 * u) ≤ 1 := by nlinarith
            have hdiv_ge : (u ^ 2 * p) / 2 ≤ (u ^ 2 * p) / (2 * (1 - u) * (1 - 2 * u)) := by
              rw [show 2 * (1 - u) * (1 - 2 * u) = 2 * ((1 - u) * (1 - 2 * u)) by ring]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            linarith
          have hcard : ((Finset.univ : Finset (Fin m)).card : ℝ) = (m : ℝ) := by simp
          rw [hcard] at hch ⊢
          have hexp_le : -((m : ℝ) * InformationTheory.binaryKLDiv q_hi p) ≤ -Real.log (2 / δ) := by
            have hmul := mul_le_mul_of_nonneg_left hkl hm_rpos.le
            have : (m : ℝ) * (u ^ 2 * p / 2) = Real.log (2 / δ) := by linarith
            linarith
          calc Pm.real {z | q_hi * (m : ℝ) ≤ ∑ i ∈ Finset.univ, X i z}
              ≤ Real.exp (-(m : ℝ) * InformationTheory.binaryKLDiv q_hi p) := hch
            _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
            _ = δ / 2 := by
              rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]
        · -- `1 < q_hi`: `empiricalProb E z ≤ 1 < q_hi` everywhere, so `B_hi = ∅`.
          have hempty : B_hi = ∅ := by
            ext z; simp only [B_hi, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro _
            linarith [(empiricalProb_mem_Icc hm_pos E z).2, not_le.mp hq1]
          rw [hempty, measureReal_empty]
          positivity
      · have hempty : B_hi = ∅ := by
          ext z
          simp only [B_hi, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h ↦ absurd h hu_half
        rw [hempty, measureReal_empty]
        positivity
    -- Combine lower and upper tails via union bound.
    have huniv : Set.univ ⊆
        {z : Fin m → Ω | 0 < empiricalProb E z ∧
          |p / empiricalProb E z - 1| ≤ L / (S - L)} ∪ (B_lo ∪ B_hi) := by
      intro z _
      by_cases hlo : z ∈ B_lo
      · exact Or.inr (Or.inl hlo)
      · by_cases hhi : z ∈ B_hi
        · exact Or.inr (Or.inr hhi)
        · left
          simp only [B_lo, B_hi, Set.mem_ofPred_eq, not_le, not_and] at hlo hhi
          have hbd := abs_div_sub_one_le_of_bounds hp_pos hu_pos.le hu_lt1 hlo.le
            (fun h ↦ (hhi h).le)
          simpa [hratio_eq] using hbd
    have hun : 1 ≤ Pm.real {z : Fin m → Ω | 0 < empiricalProb E z ∧
        |p / empiricalProb E z - 1| ≤ L / (S - L)} + Pm.real (B_lo ∪ B_hi) :=
      (probReal_univ (μ := Pm)).symm.le.trans
        ((measureReal_mono huniv).trans (measureReal_union_le _ _))
    have hbad : Pm.real (B_lo ∪ B_hi) ≤ δ :=
      (measureReal_union_le B_lo B_hi).trans (by linarith)
    linarith

/-- Truncated variant of Lemma 7 (`20-1143.tex:708`): truncating `empiricalProb E` below by
`η ∈ (0, P.real E]` preserves the exact same relative-error guarantee. -/
theorem lem_chernoffRel_trunc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {m : ℕ} {δ η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hηE : η ≤ P.real E)
    (hm : 2 * Real.log (2 / δ) < (m : ℝ) * P.real E) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {z : Fin m → Ω | |P.real E / max (empiricalProb E z) η - 1| ≤
        √(2 * Real.log (2 / δ)) / (√((m : ℝ) * P.real E) - √(2 * Real.log (2 / δ)))} := by
  refine (lem_chernoffRel P hE hδ hδ1 hm).trans (measureReal_mono fun z hz ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  exact (abs_div_max_sub_one_le (hη.trans_le hηE) hz.1 hη hηE).trans hz.2

/-- Lemma 7 (`lem:chernoffRel`) specialized to a single MSP group probability $p_A(a)$. -/
theorem lem_chernoffRel_msp {Ω 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {A : Ω → 𝒜}
    (hA : Measurable A) (a : 𝒜) {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 2 * Real.log (2 / δ) < (m : ℝ) * P.real {ω | A ω = a}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {z : Fin m → Ω | 0 < empiricalProb {ω | A ω = a} z ∧
        |P.real {ω | A ω = a} / empiricalProb {ω | A ω = a} z - 1| ≤
          √(2 * Real.log (2 / δ)) /
            (√((m : ℝ) * P.real {ω | A ω = a}) - √(2 * Real.log (2 / δ)))} :=
  lem_chernoffRel P (hA (measurableSet_singleton a)) hδ hδ1 hm

/-- Lemma 7 (`lem:chernoffRel`) specialized to a single GEO joint probability $p_{A,Y}(a, y)$. -/
theorem lem_chernoffRel_geo {Ω 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {A : Ω → 𝒜}
    (hA : Measurable A) {Y : Ω → Fin 2} (hY : Measurable Y) (a : 𝒜) (y : Fin 2)
    {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 2 * Real.log (2 / δ) < (m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {z : Fin m → Ω | 0 < empiricalProb {ω | A ω = a ∧ Y ω = y} z ∧
        |P.real {ω | A ω = a ∧ Y ω = y} / empiricalProb {ω | A ω = a ∧ Y ω = y} z - 1| ≤
          √(2 * Real.log (2 / δ)) /
            (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) - √(2 * Real.log (2 / δ)))} :=
  lem_chernoffRel P ((hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y)))
    hδ hδ1 hm

end RelativeChernoff

/-! ### Pinsker's Inequality and KL-to-$L_1$ Convergence (Lemma 8, `lem:KL_L1`) -/

section PinskerAndKLL1

/-- **Pinsker's inequality** for Bernoulli distributions:
$2 (p - q)^2 \le D_{\mathrm{KL}}(p \Vert q)$ for $p \in [0, 1]$ and $q \in (0, 1)$. -/
theorem two_mul_sq_le_binaryKLDiv {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Ioo 0 1) :
    2 * (p - q) ^ 2 ≤ InformationTheory.binaryKLDiv p q := by
  let ψ : ℝ → ℝ := fun t ↦ InformationTheory.binaryKLDiv t q - 2 * (t - q) ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ Real.log (t / q) - Real.log ((1 - t) / (1 - q)) - 4 * (t - q)
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hψ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hkl_eq : (fun s : ℝ ↦ InformationTheory.binaryKLDiv s q) =
        fun s ↦ s * Real.log (s / q) + (1 - s) * Real.log ((1 - s) / (1 - q)) :=
      funext fun s ↦ InformationTheory.binaryKLDiv_def s q
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.log (s / q))
        (Real.log (t / q) + 1) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / q) (1 / q) t := (hasDerivAt_id' t).div_const q
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / q)) (1 / t) t :=
        (hdiv.log (div_ne_zero ht.1.ne' hq.1.ne')).congr_deriv (by field_simp [ht.1.ne', hq.1.ne'])
      exact ((hasDerivAt_id' t).fun_mul hlog).congr_deriv (by field_simp [ht.1.ne'])
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log ((1 - s) / (1 - q)))
        (-Real.log ((1 - t) / (1 - q)) - 1) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have hdiv : HasDerivAt (fun s : ℝ ↦ (1 - s) / (1 - q)) (-1 / (1 - q)) t :=
        hsub.div_const (1 - q)
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((1 - s) / (1 - q))) (-1 / (1 - t)) t :=
        (hdiv.log (div_ne_zero h1t.ne' h1q.ne')).congr_deriv (by field_simp [h1t.ne', h1q.ne'])
      exact (hsub.fun_mul hlog).congr_deriv (by field_simp [h1t.ne']; ring)
    have hd_kl : HasDerivAt (fun s : ℝ ↦ InformationTheory.binaryKLDiv s q)
        (Real.log (t / q) - Real.log ((1 - t) / (1 - q))) t := by
      rw [hkl_eq]
      exact (hd1.fun_add hd2).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun s : ℝ ↦ 2 * (s - q) ^ 2) (4 * (t - q)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - q) ^ 2) (2 * (t - q) * 1) t := by
        simpa using ((hasDerivAt_id' t).sub_const q).fun_pow 2
      exact (hsq.const_mul 2).congr_deriv (by ring)
    exact (hd_kl.fun_sub hd_sq).congr_deriv (by dsimp [ψ'])
  have hψ'_mono : MonotoneOn ψ' (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1 : ContinuousAt (fun s : ℝ ↦ Real.log (s / q)) t :=
        (continuousAt_id.div_const q).log (div_ne_zero ht.1.ne' hq.1.ne')
      have h2 : ContinuousAt (fun s : ℝ ↦ Real.log ((1 - s) / (1 - q))) t :=
        (((continuousAt_const.sub continuousAt_id).div_const (1 - q))).log
          (div_ne_zero h1t.ne' h1q.ne')
      have h3 : ContinuousAt (fun s : ℝ ↦ 4 * (s - q)) t :=
        continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
      exact ((h1.sub h2).sub h3).continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (s / q)) (1 / t) t :=
        (((hasDerivAt_id' t).div_const q).log (div_ne_zero ht.1.ne' hq.1.ne')).congr_deriv
          (by field_simp [ht.1.ne', hq.1.ne'])
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log ((1 - s) / (1 - q))) (-1 / (1 - t)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        exact ((hsub.div_const (1 - q)).log (div_ne_zero h1t.ne' h1q.ne')).congr_deriv
          (by field_simp [h1t.ne', h1q.ne'])
      have h3 : HasDerivAt (fun s : ℝ ↦ 4 * (s - q)) 4 t := by
        simpa using ((hasDerivAt_id' t).sub_const q).const_mul 4
      exact ((h1.fun_sub h2).fun_sub h3).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (s / q)) (1 / t) t :=
        (((hasDerivAt_id' t).div_const q).log (div_ne_zero ht.1.ne' hq.1.ne')).congr_deriv
          (by field_simp [ht.1.ne', hq.1.ne'])
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log ((1 - s) / (1 - q))) (-1 / (1 - t)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        exact ((hsub.div_const (1 - q)).log (div_ne_zero h1t.ne' h1q.ne')).congr_deriv
          (by field_simp [h1t.ne', h1q.ne'])
      have h3 : HasDerivAt (fun s : ℝ ↦ 4 * (s - q)) 4 t := by
        simpa using ((hasDerivAt_id' t).sub_const q).const_mul 4
      rw [((h1.fun_sub h2).fun_sub h3).deriv]
      have halg : 1 / t - -1 / (1 - t) - 4 = (1 - 2 * t) ^ 2 / (t * (1 - t)) := by
        field_simp [ht.1.ne', h1t.ne']; ring
      rw [halg]
      exact div_nonneg (sq_nonneg _) (mul_pos ht.1 h1t).le
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
    have hkl_eq : (fun s : ℝ ↦ InformationTheory.binaryKLDiv s q) =
        fun s ↦ (s * Real.log s - s * Real.log q) +
          ((1 - s) * Real.log (1 - s) - (1 - s) * Real.log (1 - q)) := by
      funext s
      rw [InformationTheory.binaryKLDiv_def]
      have h1 : s * Real.log (s / q) = s * Real.log s - s * Real.log q := by
        by_cases hs : s = 0
        · simp [hs]
        · rw [Real.log_div hs hq.1.ne']; ring
      have h2 : (1 - s) * Real.log ((1 - s) / (1 - q)) =
          (1 - s) * Real.log (1 - s) - (1 - s) * Real.log (1 - q) := by
        by_cases hs : 1 - s = 0
        · simp [hs]
        · rw [Real.log_div hs h1q.ne']; ring
      linarith
    have hkl_cont : Continuous (fun s : ℝ ↦ InformationTheory.binaryKLDiv s q) := by
      rw [hkl_eq]
      exact (Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).add
        ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
          ((continuous_const.sub continuous_id).mul continuous_const))
    exact (hkl_cont.sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
  have hψ_q : ψ q = 0 := by simp [ψ, InformationTheory.binaryKLDiv_self]
  have hψ'_q : ψ' q = 0 := by simp [ψ', hq.1.ne', h1q.ne']
  have hψ_nn : 0 ≤ ψ p := by
    rcases le_total p q with hpq | hqp
    · rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact hψ_q.ge
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt
          (hψ_cont.mono (Icc_subset_Icc hp.1 hq.2.le))
          (fun t ht ↦ hψ_deriv t ⟨hp.1.trans_lt ht.1, ht.2.trans hq.2⟩)
        have hc_le : ψ' c ≤ 0 := hψ'_q ▸ hψ'_mono ⟨hp.1.trans_lt hc.1, hc.2.trans hq.2⟩ hq hc.2.le
        have hnum : (ψ q - ψ p) / (q - p) ≤ 0 := hmv.symm ▸ hc_le
        have hsub : ψ q - ψ p ≤ 0 :=
          (div_nonpos_iff.mp hnum).elim
            (fun h ↦ absurd (sub_pos.mpr hlt) (not_lt.mpr h.2)) (fun h ↦ h.1)
        linarith
    · rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact hψ_q.ge
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt
          (hψ_cont.mono (Icc_subset_Icc hq.1.le hp.2))
          (fun t ht ↦ hψ_deriv t ⟨hq.1.trans ht.1, ht.2.trans_le hp.2⟩)
        have hc_ge : 0 ≤ ψ' c := hψ'_q ▸ hψ'_mono hq ⟨hq.1.trans hc.1, hc.2.trans_le hp.2⟩ hc.1.le
        have hnum : 0 ≤ (ψ p - ψ q) / (p - q) := hmv.symm ▸ hc_ge
        have hsub : 0 ≤ ψ p - ψ q :=
          (div_nonneg_iff.mp hnum).elim (fun h ↦ h.1)
            (fun h ↦ absurd (sub_pos.mpr hlt) (not_lt.mpr h.2))
        linarith
  dsimp [ψ] at hψ_nn
  linarith

/-- Pinsker's inequality extended to boundary points $q \in \{0, 1\}$ under absolute continuity
($q = 0 \implies p = 0$ and $q = 1 \implies p = 1$). -/
theorem two_mul_sq_le_binaryKLDiv_of_ac {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    2 * (p - q) ^ 2 ≤ InformationTheory.binaryKLDiv p q := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · simp [h0 rfl, InformationTheory.binaryKLDiv_self]
  · rcases eq_or_lt_of_le hq.2 with rfl | hq1
    · simp [h1 rfl, InformationTheory.binaryKLDiv_self]
    · exact two_mul_sq_le_binaryKLDiv hp ⟨hq0, hq1⟩

/-- Pointwise expectation bound (`20-1143.tex` Appendix B.2, proof of Lemma 8):
$\mathbb{E}[|\hat{r}(X) - r(X)|]
  \le \sqrt{\frac{1}{2} \mathbb{E}[D_{\mathrm{KL}}(r(X) \Vert \hat{r}(X))]}$. -/
theorem integral_abs_sub_le_sqrt_half_integral_binaryKLDiv {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {r rHat : 𝒳 → ℝ} (hr_meas : Measurable r) (hrHat_meas : Measurable rHat)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (hrHat_mem : ∀ x, rHat x ∈ Icc 0 1)
    (h_ac : ∀ x, (rHat x = 0 → r x = 0) ∧ (rHat x = 1 → r x = 1))
    (hkl_int : Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω))) P) :
    ∫ ω, |rHat (X ω) - r (X ω)| ∂P ≤
      √((1 / 2 : ℝ) * ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) ∂P) := by
  have hdiff_meas : Measurable (fun ω ↦ rHat (X ω) - r (X ω)) :=
    (hrHat_meas.comp hX).sub (hr_meas.comp hX)
  have habs_int : Integrable (fun ω ↦ |rHat (X ω) - r (X ω)|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp hdiff_meas).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        exact ⟨by linarith [(hrHat_mem (X ω)).1, (hr_mem (X ω)).2],
          by linarith [(hrHat_mem (X ω)).2, (hr_mem (X ω)).1]⟩)
  have hsq_int : Integrable (fun ω ↦ (rHat (X ω) - r (X ω)) ^ 2) P :=
    Integrable.of_bound (hdiff_meas.pow_const 2).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |rHat (X ω) - r (X ω)| ≤ 1 := abs_le.mpr
          ⟨by linarith [(hrHat_mem (X ω)).1, (hr_mem (X ω)).2],
            by linarith [(hrHat_mem (X ω)).2, (hr_mem (X ω)).1]⟩
        nlinarith [(abs_le.mp habs).1, (abs_le.mp habs).2])
  -- Cauchy–Schwarz / Jensen: `(∫ |rHat - r|)^2 ≤ ∫ (rHat - r)^2`
  have hjensen : (∫ ω, |rHat (X ω) - r (X ω)| ∂P) ^ 2 ≤
      ∫ ω, (rHat (X ω) - r (X ω)) ^ 2 ∂P := by
    set μ := ∫ ω', |rHat (X ω') - r (X ω')| ∂P
    have hnn : 0 ≤ ∫ ω, (|rHat (X ω) - r (X ω)| - μ) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun ω ↦ (|rHat (X ω) - r (X ω)| - μ) ^ 2) =
        fun ω ↦ (rHat (X ω) - r (X ω)) ^ 2 - 2 * μ * |rHat (X ω) - r (X ω)| + μ ^ 2 := by
      funext ω; rw [sub_sq, sq_abs]; ring
    have hsub_int : Integrable (fun ω ↦ (rHat (X ω) - r (X ω)) ^ 2 -
        2 * μ * |rHat (X ω) - r (X ω)|) P :=
      hsq_int.sub (habs_int.const_mul (2 * μ))
    have hval : ∫ ω, ((rHat (X ω) - r (X ω)) ^ 2 - 2 * μ * |rHat (X ω) - r (X ω)| + μ ^ 2) ∂P =
        (∫ ω, (rHat (X ω) - r (X ω)) ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 := by
      rw [integral_add hsub_int (integrable_const (μ ^ 2)),
        integral_sub hsq_int (habs_int.const_mul (2 * μ)), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    rw [hexpand, hval] at hnn
    linarith
  -- Pinsker pointwise: `2 * (rHat - r)^2 ≤ binaryKLDiv r rHat`
  have hpinsker : ∫ ω, (rHat (X ω) - r (X ω)) ^ 2 ∂P ≤
      (1 / 2 : ℝ) * ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono hsq_int (hkl_int.const_mul (1 / 2 : ℝ)) fun ω ↦ ?_
    have h := two_mul_sq_le_binaryKLDiv_of_ac (hr_mem (X ω)) (hrHat_mem (X ω))
      (h_ac (X ω)).1 (h_ac (X ω)).2
    have hsq : (rHat (X ω) - r (X ω)) ^ 2 = (r (X ω) - rHat (X ω)) ^ 2 := by ring
    linarith
  have hlhs_nn : 0 ≤ ∫ ω, |rHat (X ω) - r (X ω)| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  exact Real.le_sqrt_of_sq_le (hjensen.trans hpinsker)

/-- **Lemma 8 (`lem:KL_L1`, `20-1143.tex:717-719`)**: Assumption 7 (`ass:rhatKL`, convergence in
probability of $\mathbb{E}[D_{\mathrm{KL}}(r(X) \Vert \hat{r}(X))]$ to $0$) implies Assumption 8
(`ass:rhatL1convProb`, convergence in probability of $\mathbb{E}[|\hat{r}(X) - r(X)|]$ to $0$). -/
theorem lem_KL_L1 {Ω Ω_r 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r)
    {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (h_ac : ∀ n ω_r x, (rHat n ω_r x = 0 → r x = 0) ∧ (rHat n ω_r x = 1 → r x = 1))
    (hkl_int : ∀ n ω_r,
      Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω))) P)
    (hkl_tendsto : TendstoInMeasure P_r
      (fun n ω_r ↦ ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P)
      atTop (fun _ ↦ 0)) :
    TendstoInMeasure P_r
      (fun n ω_r ↦ ∫ ω, |rHat n ω_r (X ω) - r (X ω)| ∂P)
      atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hkl_tendsto ⊢
  intro η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hkl_tendsto (2 * η ^ 2) (by positivity)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω_r hω ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  have hL1_nn : 0 ≤ ∫ ω, |rHat n ω_r (X ω) - r (X ω)| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hkl_nn : 0 ≤ ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P :=
    integral_nonneg fun ω ↦
      (mul_nonneg zero_le_two (sq_nonneg (r (X ω) - rHat n ω_r (X ω)))).trans
        (two_mul_sq_le_binaryKLDiv_of_ac (hr_mem (X ω)) (hrHat_mem n ω_r (X ω))
          (h_ac n ω_r (X ω)).1 (h_ac n ω_r (X ω)).2)
  rw [abs_of_nonneg hL1_nn] at hω
  rw [abs_of_nonneg hkl_nn]
  have hbd := integral_abs_sub_le_sqrt_half_integral_binaryKLDiv P hX hr_meas
    (hrHat_meas n ω_r) hr_mem (hrHat_mem n ω_r) (h_ac n ω_r) (hkl_int n ω_r)
  have hle : η ≤
      √((1 / 2 : ℝ) * ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P) :=
    hω.trans hbd
  have hsq := (Real.le_sqrt hη.le (by positivity)).mp hle
  linarith

end PinskerAndKLL1

end Papers.arxiv_1906_00066
