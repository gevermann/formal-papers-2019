module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, "Lebesgue Spaces and
   Inclusion Relation", arXiv:1910.00422, https://arxiv.org/abs/1910.00422v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Papers.arxiv_1910_00422.Defs

/-!
# Standard Inclusion Relations and the $L^\infty$ Case for Lebesgue Spaces

This module formalizes Theorems 0.1 and 0.2 (Section 1 statements and Section 2 proofs via the
closed graph theorem), Example 2.1, and Theorem 2.2 (first part of Section 3) from C. Ganesa
Moorthy, *Lebesgue Spaces and Inclusion Relation* (`arXiv:1910.00422v1`):

* `thm0_1_i_imp_ii`, `thm0_1_ii_imp_iii`, `thm0_1_iii_imp_i`, `thm0_1_tfae`, `thm0_1_iff`
  (Theorem 0.1): equivalence of (i) $L^p \subset L^q$ for some $p < q$ in $[1, \infty]$,
  (ii) $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$, and (iii) $L^p \subset L^q$ for all $p < q$ in
  $[1, \infty]$.
* `thm0_2_i_imp_ii`, `thm0_2_ii_imp_iii`, `thm0_2_iii_imp_i`, `thm0_2_tfae`, `thm0_2_iff`
  (Theorem 0.2): equivalence of (i) $L^q \subset L^p$ for some $p < q$ in $[1, \infty)$,
  (ii) $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$, and (iii) $L^q \subset L^p$ for all
  $p < q$ in $[1, \infty)$.
* `Exm21X`, `exm21Measure`, `exm21Fun`, `exm21_iSup_mInfty`, `exm21Fun_memLp_top`,
  `exm21Fun_not_memLp_one`, `exm21_not_lp_top_le_lp_one` (Example 2.1): a two-point measure space
  with $\sup_{E \in \mathscr{M}_\infty} \mu(E) = 1 < \infty$ where $L^\infty \not\subset L^1$.
* `thm2_2_i_imp_ii`, `thm2_2_ii_imp_iii`, `thm2_2_iii_imp_i`, `thm2_2_tfae`, `thm2_2_iff`
  (Theorem 2.2): equivalence of (i) $L^\infty \subset L^p$ for some $p \in [1, \infty)$,
  (ii) $\mu(X) < \infty$, and (iii) $L^\infty \subset L^p$ for all $p \in [1, \infty)$.

## Main declarations

* `Papers.arxiv_1910_00422.thm0_1_i_imp_ii`
* `Papers.arxiv_1910_00422.thm0_1_ii_imp_iii`
* `Papers.arxiv_1910_00422.thm0_1_tfae`
* `Papers.arxiv_1910_00422.thm0_1_iff`
* `Papers.arxiv_1910_00422.thm0_2_i_imp_ii`
* `Papers.arxiv_1910_00422.thm0_2_ii_imp_iii`
* `Papers.arxiv_1910_00422.thm0_2_tfae`
* `Papers.arxiv_1910_00422.thm0_2_iff`
* `Papers.arxiv_1910_00422.Exm21X`
* `Papers.arxiv_1910_00422.exm21Measure`
* `Papers.arxiv_1910_00422.exm21Fun`
* `Papers.arxiv_1910_00422.exm21_iSup_mInfty`
* `Papers.arxiv_1910_00422.exm21_not_lp_top_le_lp_one`
* `Papers.arxiv_1910_00422.thm2_2_i_imp_ii`
* `Papers.arxiv_1910_00422.thm2_2_ii_imp_iii`
* `Papers.arxiv_1910_00422.thm2_2_tfae`
* `Papers.arxiv_1910_00422.thm2_2_iff`

## Source correspondence

* `main.tex:28-34`, `main.tex:67-69`: Theorem 0.1 and its closed-graph proof.
* `main.tex:37-44`, `main.tex:72-75`: Theorem 0.2 and its closed-graph proof.
* `main.tex:78-80`: Example 2.1.
* `main.tex:83-91`: Theorem 2.2 and its proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1910_00422

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {X E : Type*} [MeasurableSpace X]

/-! ### Helper Lemmas on Unit Vectors and Indicator Inclusions -/

section Helpers

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {p q : ℝ≥0∞}

private theorem exists_unit_vector [Nontrivial E] : ∃ c : E, ‖c‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨(‖v‖⁻¹ : ℝ) • v, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The canonical inclusion map $I : L^p \to L^q$ sends the indicator function $\chi_s \cdot c$
in $L^p$ to the indicator function $\chi_s \cdot c$ in $L^q$. -/
theorem lpInclusion_indicatorConstLp (h : Lp E p μ ≤ Lp E q μ)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E) :
    lpInclusion (𝕜 := ℝ) h (indicatorConstLp p hs hμs c) = indicatorConstLp q hs hμs c := by
  apply Lp.ext
  rw [coeFn_lpInclusion]
  exact (indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c)).trans
    (indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμs) (c := c)).symm

/-- By Lemma 1.1 (`lem1_1_continuous_inclusion`), set-theoretic inclusion $L^p \subset L^q$ yields
a positive constant $k > 0$ such that $\|f\|_q \le k \|f\|_p$ for all $f \in L^p$. -/
theorem exists_norm_bound_of_lp_le [CompleteSpace E] (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : Lp E p μ ≤ Lp E q μ) :
    ∃ k : ℝ, 0 < k ∧ ∀ f : Lp E p μ, ‖lpInclusion (𝕜 := ℝ) h f‖ ≤ k * ‖f‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hq⟩
  exact SemilinearMapClass.bound_of_continuous (lpInclusion (𝕜 := ℝ) h)
    (lem1_1_continuous_inclusion (𝕜 := ℝ) h)

end Helpers

/-! ### Theorem 0.1: $L^p \subset L^q$ for $1 \le p < q \le \infty$ -/

section Theorem01

variable [NormedAddCommGroup E] {μ : Measure X}

/-- **Theorem 0.1, (i) $\Rightarrow$ (ii)** (`main.tex:67`): If $L^p \subset L^q$ for some
$p, q \in [1, \infty]$ with $p < q$, then $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$.
Proved via Lemma 1.1 by testing the bounded inclusion operator on characteristic functions
$\chi_s$ for $s \in \mathscr{M}_0 \cap \mathscr{M}_\infty$, splitting into Case (a) ($q < \infty$)
and Case (b) ($q = \infty$). -/
theorem thm0_1_i_imp_ii [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (h : ∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ Lp E p μ ≤ Lp E q μ) :
    0 < ⨅ s ∈ MZero μ, μ s := by
  rcases h with ⟨p, q, hp, hpq, hsub⟩
  have hq : 1 ≤ q := hp.trans hpq.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hp_top : p ≠ ∞ := hpq.ne_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨k, hk_pos, hk_bound⟩ := exists_norm_bound_of_lp_le hp hq hsub
  obtain ⟨c, hc⟩ := exists_unit_vector (E := E)
  by_cases hq_top : q = ∞
  · -- Case (b): q = ∞, lower bound (1 / k) ^ p ≤ μ(s)
    subst hq_top
    have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / k) ^ p.toReal) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_div_pos.mpr hk_pos) _)
    refine hδ_pos.trans_le (le_iInf₂ fun s hs ↦ ?_)
    obtain ⟨hs_meas, hs_pos⟩ := mem_mZero_iff.mp hs
    by_cases hμs_top : μ s = ∞
    · rw [hμs_top]
      exact le_top
    · have h_ind := hk_bound (indicatorConstLp p hs_meas hμs_top c)
      rw [lpInclusion_indicatorConstLp, norm_indicatorConstLp_top hs_pos.ne',
        norm_indicatorConstLp hp0 hp_top, hc, one_mul] at h_ind
      have h1k : 1 / k ≤ μ.real s ^ (1 / p.toReal) :=
        (div_le_iff₀' hk_pos).mpr h_ind
      have h_rpow : (1 / k) ^ p.toReal ≤ μ.real s := by
        calc (1 / k) ^ p.toReal
            ≤ (μ.real s ^ (1 / p.toReal)) ^ p.toReal :=
              Real.rpow_le_rpow (one_div_nonneg.mpr hk_pos.le) h1k hp_pos.le
          _ = μ.real s := by
              rw [← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hp_pos.ne',
                Real.rpow_one]
      rw [← ENNReal.ofReal_toReal hμs_top]
      exact ENNReal.ofReal_le_ofReal h_rpow
  · -- Case (a): q < ∞, lower bound (1 / k) ^ (p q / (q - p)) ≤ μ(s)
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
    set α : ℝ := 1 / p.toReal - 1 / q.toReal
    have hα_pos : 0 < α := sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hpq_real)
    have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / k) ^ α⁻¹) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_div_pos.mpr hk_pos) _)
    refine hδ_pos.trans_le (le_iInf₂ fun s hs ↦ ?_)
    obtain ⟨hs_meas, hs_pos⟩ := mem_mZero_iff.mp hs
    by_cases hμs_top : μ s = ∞
    · rw [hμs_top]
      exact le_top
    · have h_ind := hk_bound (indicatorConstLp p hs_meas hμs_top c)
      rw [lpInclusion_indicatorConstLp, norm_indicatorConstLp hq0 hq_top,
        norm_indicatorConstLp hp0 hp_top, hc, one_mul, one_mul] at h_ind
      have hμs_real_pos : 0 < μ.real s := ENNReal.toReal_pos hs_pos.ne' hμs_top
      have h_q_pos : 0 < μ.real s ^ (1 / q.toReal) :=
        Real.rpow_pos_of_pos hμs_real_pos _
      have h_sub : 1 / k ≤ μ.real s ^ α := by
        rw [Real.rpow_sub hμs_real_pos, div_le_div_iff₀ hk_pos h_q_pos, one_mul,
          mul_comm _ k]
        exact h_ind
      have h_rpow : (1 / k) ^ α⁻¹ ≤ μ.real s := by
        calc (1 / k) ^ α⁻¹
            ≤ (μ.real s ^ α) ^ α⁻¹ :=
              Real.rpow_le_rpow (one_div_nonneg.mpr hk_pos.le) h_sub (inv_pos.mpr hα_pos).le
          _ = μ.real s := by
              rw [← Real.rpow_mul hμs_real_pos.le, mul_inv_cancel₀ hα_pos.ne',
                Real.rpow_one]
      rw [← ENNReal.ofReal_toReal hμs_top]
      exact ENNReal.ofReal_le_ofReal h_rpow

/-- **Theorem 0.1, (ii) $\Rightarrow$ (iii) for $q = \infty$** (`main.tex:68`): If
$\inf_{E \in \mathscr{M}_0} \mu(E) > 0$ and $1 \le p < \infty$, then every $f \in L^p$ belongs to
$L^\infty$, proved via Markov's inequality on $E_n = \{x \in X : \|f(x)\| > n\}$. -/
theorem thm0_1_memLp_top_of_memLp (h_inf : 0 < ⨅ s ∈ MZero μ, μ s)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : X → E} (hf : MemLp f p μ) :
    MemLp f ∞ μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set f' := hf.aestronglyMeasurable.mk f
  have hf'_ae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_meas : Measurable fun x ↦ ‖f' x‖ₑ :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
  set δ := ⨅ s ∈ MZero μ, μ s
  have h_pow_lt : eLpNorm f p μ ^ p.toReal < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp_pos.le hf.eLpNorm_ne_top
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧
      (n : ℝ≥0∞)⁻¹ ^ p.toReal * eLpNorm f p μ ^ p.toReal < δ := by
    set δ' : ℝ≥0∞ := min δ 1
    have hδ'_pos : 0 < δ' := lt_min h_inf zero_lt_one
    have hδ'_top : δ' ≠ ∞ := (min_le_right δ 1).trans_lt ENNReal.one_lt_top |>.ne
    have hδ'_real_pos : 0 < δ'.toReal := ENNReal.toReal_pos hδ'_pos.ne' hδ'_top
    set B : ℝ := (eLpNorm f p μ ^ p.toReal).toReal
    have hB_nonneg : 0 ≤ B := ENNReal.toReal_nonneg
    obtain ⟨m, hm⟩ := exists_nat_gt ((B / δ'.toReal) ^ (1 / p.toReal))
    set n := max m 1
    refine ⟨n, le_max_right m 1, ?_⟩
    have hn_gt : (B / δ'.toReal) ^ (1 / p.toReal) < (n : ℝ) :=
      hm.trans_le (Nat.cast_le.mpr (le_max_left m 1))
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right m 1))
    have h_rpow_lt : B / δ'.toReal < (n : ℝ) ^ p.toReal := by
      calc B / δ'.toReal
          = ((B / δ'.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
            rw [← Real.rpow_mul (div_nonneg hB_nonneg hδ'_real_pos.le),
              one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        _ < (n : ℝ) ^ p.toReal :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hB_nonneg hδ'_real_pos.le) _)
              hn_gt hp_pos
    have h_mul_lt : (n : ℝ)⁻¹ ^ p.toReal * B < δ'.toReal := by
      rw [Real.inv_rpow hn_pos.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      exact (div_lt_iff₀ hδ'_real_pos).mp h_rpow_lt
    have h_ofReal := (ENNReal.ofReal_lt_ofReal_iff hδ'_real_pos).mpr h_mul_lt
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h_pow_lt.ne,
      ENNReal.ofReal_toReal hδ'_top,
      ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hn_pos),
      ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast] at h_ofReal
    exact h_ofReal.trans_le (min_le_left δ 1)
  set En : Set X := {x | (n : ℝ≥0∞) ≤ ‖f' x‖ₑ}
  have hEn_meas : MeasurableSet En := measurableSet_le measurable_const hf'_meas
  have hEn_le : μ En ≤ (n : ℝ≥0∞)⁻¹ ^ p.toReal * eLpNorm f p μ ^ p.toReal := by
    have h_congr : μ En = μ {x | (n : ℝ≥0∞) ≤ ‖f x‖ₑ} := by
      refine measure_congr (hf'_ae.symm.mono fun x hx ↦ ?_)
      simp only [En, mem_ofPred_eq, hx]
    rw [h_congr]
    exact meas_ge_le_mul_pow_eLpNorm_eNorm μ hp0 hp_top
      (Nat.cast_ne_zero.mpr (by omega)) (by simp)
  have hEn_lt : μ En < δ := hEn_le.trans_lt hn.2
  have hEn_zero : μ En = 0 := by
    by_contra hpos
    have hmem : En ∈ MZero μ := mem_mZero_iff.mpr ⟨hEn_meas, pos_iff_ne_zero.mpr hpos⟩
    have hle : δ ≤ μ En := iInf₂_le (f := fun s _ ↦ μ s) En hmem
    exact hle.not_gt hEn_lt
  refine memLp_top_of_bound hf.aestronglyMeasurable n ?_
  filter_upwards [hf'_ae, measure_eq_zero_iff_ae_notMem.mp hEn_zero] with x hx1 hx2
  rw [hx1]
  have hlt : ‖f' x‖ₑ < (n : ℝ≥0∞) := not_le.mp hx2
  rw [← ofReal_norm, ← ENNReal.ofReal_natCast] at hlt
  exact le_of_not_gt fun hgt ↦ hlt.not_ge (ENNReal.ofReal_le_ofReal hgt.le)

/-- **Theorem 0.1, (ii) $\Rightarrow$ (iii)** (`main.tex:68`): If
$\inf_{E \in \mathscr{M}_0} \mu(E) > 0$, then $L^p \subset L^q$ for all $p, q \in [1, \infty]$
with $p < q$. -/
theorem thm0_1_ii_imp_iii (h_inf : 0 < ⨅ s ∈ MZero μ, μ s) :
    ∀ p q : ℝ≥0∞, 1 ≤ p → p < q → Lp E p μ ≤ Lp E q μ := by
  intro p q hp hpq f hf
  rw [Lp.mem_Lp_iff_memLp] at hf ⊢
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_top : p ≠ ∞ := hpq.ne_top
  have h_top : MemLp f ∞ μ := thm0_1_memLp_top_of_memLp h_inf hp hp_top hf
  by_cases hq_top : q = ∞
  · rwa [hq_top]
  · have hq0 : q ≠ 0 := (hp0.bot_lt.trans hpq).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq.le
    set f' := hf.aestronglyMeasurable.mk f
    have hf'_ae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
    have hf'_aem : AEStronglyMeasurable f' μ :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable
    have hf'_meas : Measurable fun x ↦ ‖f' x‖ₑ :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
    set sE : Set X := {x | ‖f' x‖ₑ ≤ 1}
    set sF : Set X := sEᶜ
    have hsE_meas : MeasurableSet sE := measurableSet_le hf'_meas measurable_const
    have hF_sub : sF ⊆ {x | (1 : ℝ≥0∞) ≤ ‖f' x‖ₑ} := by
      intro x hx
      simp only [sF, sE, mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
      exact hx.le
    have hμF_lt : μ sF < ∞ := by
      have h_congr : μ {x | (1 : ℝ≥0∞) ≤ ‖f' x‖ₑ} = μ {x | (1 : ℝ≥0∞) ≤ ‖f x‖ₑ} := by
        refine measure_congr (hf'_ae.symm.mono fun x hx ↦ ?_)
        simp only [mem_ofPred_eq, hx]
      exact (measure_mono hF_sub).trans_lt
        (h_congr.trans_lt (hf.meas_ge_lt_top'_eNorm hp0 hp_top one_ne_zero (by simp)))
    have h_int_E :
        (∫⁻ x in sE, ‖f' x‖ₑ ^ q.toReal ∂μ) ≤ ∫⁻ x in sE, ‖f' x‖ₑ ^ p.toReal ∂μ := by
      refine setLIntegral_mono (hf'_meas.pow_const _) fun x hx ↦ ?_
      exact ENNReal.rpow_le_rpow_of_exponent_ge hx hpq_real
    have h_int_E_lt : (∫⁻ x in sE, ‖f' x‖ₑ ^ q.toReal ∂μ) < ∞ := by
      refine h_int_E.trans_lt ((setLIntegral_le_lintegral sE _).trans_lt ?_)
      have h_eq : (∫⁻ x, ‖f' x‖ₑ ^ p.toReal ∂μ) = eLpNorm f p μ ^ p.toReal := by
        rw [eLpNorm_congr_ae hf'_ae,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf'_aem,
          one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
      rw [h_eq]
      exact ENNReal.rpow_lt_top_of_nonneg hp_pos.le hf.eLpNorm_ne_top
    have h_int_F_le :
        (∫⁻ x in sF, ‖f' x‖ₑ ^ q.toReal ∂μ) ≤ (eLpNorm f ∞ μ ^ q.toReal) * μ sF := by
      have hae_top : ∀ᵐ x ∂μ, ‖f' x‖ₑ ≤ eLpNorm f ∞ μ := by
        filter_upwards [hf'_ae.symm,
          eLpNorm_exponent_top hf.aestronglyMeasurable ▸ ae_le_eLpNormEssSup] with x hx1 hx2
        rwa [hx1]
      calc (∫⁻ x in sF, ‖f' x‖ₑ ^ q.toReal ∂μ)
          ≤ ∫⁻ _ in sF, eLpNorm f ∞ μ ^ q.toReal ∂μ := by
            refine lintegral_mono_ae (ae_restrict_of_ae (hae_top.mono fun x hx ↦ ?_))
            exact ENNReal.rpow_le_rpow hx hq_pos.le
        _ = (eLpNorm f ∞ μ ^ q.toReal) * μ sF := by
            rw [setLIntegral_const]
    have h_int_F_lt : (∫⁻ x in sF, ‖f' x‖ₑ ^ q.toReal ∂μ) < ∞ :=
      h_int_F_le.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hq_pos.le h_top.eLpNorm_ne_top) hμF_lt)
    have h_int_lt : (∫⁻ x, ‖f' x‖ₑ ^ q.toReal ∂μ) < ∞ := by
      rw [← lintegral_add_compl _ hsE_meas]
      exact ENNReal.add_lt_top.mpr ⟨h_int_E_lt, h_int_F_lt⟩
    rw [memLp_iff, eLpNorm_congr_ae hf'_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf'_aem]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) h_int_lt.ne

/-- **Theorem 0.1, (iii) $\Rightarrow$ (i)** (`main.tex:69`): If $L^p \subset L^q$ for all
$p, q \in [1, \infty]$ with $p < q$, then $L^p \subset L^q$ for some $p, q \in [1, \infty]$
with $p < q$ (taking $p = 1, q = 2$). -/
theorem thm0_1_iii_imp_i
    (h : ∀ p q : ℝ≥0∞, 1 ≤ p → p < q → Lp E p μ ≤ Lp E q μ) :
    ∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ Lp E p μ ≤ Lp E q μ :=
  ⟨1, 2, le_rfl, ENNReal.one_lt_two, h 1 2 le_rfl ENNReal.one_lt_two⟩

/-- **Theorem 0.1** (`main.tex:28-34`, ): The following are equivalent:
(i) $L^p \subset L^q$ for some $p, q \in [1, \infty]$ with $p < q$;
(ii) $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$;
(iii) $L^p \subset L^q$ for all $p, q \in [1, \infty]$ with $p < q$. -/
theorem thm0_1_tfae [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (μ : Measure X) :
    List.TFAE
      [∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ Lp E p μ ≤ Lp E q μ,
       0 < ⨅ s ∈ MZero μ, μ s,
       ∀ p q : ℝ≥0∞, 1 ≤ p → p < q → Lp E p μ ≤ Lp E q μ] := by
  tfae_have 1 → 2 := thm0_1_i_imp_ii
  tfae_have 2 → 3 := thm0_1_ii_imp_iii
  tfae_have 3 → 1 := thm0_1_iii_imp_i
  tfae_finish

/-- Equivalence form of **Theorem 0.1** (`main.tex:28-34`, ). -/
theorem thm0_1_iff [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    (∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ Lp E p μ ≤ Lp E q μ) ↔
      0 < ⨅ s ∈ MZero μ, μ s ∧
        (∀ p q : ℝ≥0∞, 1 ≤ p → p < q → Lp E p μ ≤ Lp E q μ) :=
  ⟨fun h ↦ ⟨thm0_1_i_imp_ii h, thm0_1_ii_imp_iii (thm0_1_i_imp_ii h)⟩,
   fun h ↦ thm0_1_iii_imp_i h.2⟩

end Theorem01

/-! ### Theorem 0.2: $L^q \subset L^p$ for $1 \le p < q < \infty$ -/

section Theorem02

variable [NormedAddCommGroup E] {μ : Measure X}

/-- **Theorem 0.2, (i) $\Rightarrow$ (ii)** (`main.tex:73`): If $L^q \subset L^p$ for some
$p, q \in [1, \infty)$ with $p < q$, then $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$.
Proved via Lemma 1.1 by testing the bounded inclusion operator $I : L^q \to L^p$ on characteristic
functions $\chi_s$ for $s \in \mathscr{M}_0 \cap \mathscr{M}_\infty$ to obtain
$\mu(s) \le k^{pq/(q-p)} < \infty$. -/
theorem thm0_2_i_imp_ii [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (h : ∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ q < ∞ ∧ Lp E q μ ≤ Lp E p μ) :
    (⨆ s ∈ MInfty μ, μ s) < ∞ := by
  rcases h with ⟨p, q, hp, hpq, hq_lt_top, hsub⟩
  have hq : 1 ≤ q := hp.trans hpq.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hp_top : p ≠ ∞ := hpq.ne_top
  have hq_top : q ≠ ∞ := hq_lt_top.ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  set α : ℝ := 1 / p.toReal - 1 / q.toReal
  have hα_pos : 0 < α := sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hpq_real)
  obtain ⟨k, _, hk_bound⟩ := exists_norm_bound_of_lp_le hq hp hsub
  obtain ⟨c, hc⟩ := exists_unit_vector (E := E)
  refine (iSup₂_le fun s hs ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := k ^ α⁻¹))
  obtain ⟨hs_meas, hs_lt_top⟩ := mem_mInfty_iff.mp hs
  by_cases hμs0 : μ s = 0
  · rw [hμs0]
    exact zero_le
  · have hμs_top : μ s ≠ ∞ := hs_lt_top.ne
    have h_ind := hk_bound (indicatorConstLp q hs_meas hμs_top c)
    rw [lpInclusion_indicatorConstLp, norm_indicatorConstLp hp0 hp_top,
      norm_indicatorConstLp hq0 hq_top, hc, one_mul, one_mul] at h_ind
    have hμs_real_pos : 0 < μ.real s := ENNReal.toReal_pos hμs0 hμs_top
    have h_q_pos : 0 < μ.real s ^ (1 / q.toReal) :=
      Real.rpow_pos_of_pos hμs_real_pos _
    have h_sub : μ.real s ^ α ≤ k := by
      rw [Real.rpow_sub hμs_real_pos, div_le_iff₀ h_q_pos]
      exact h_ind
    have h_rpow : μ.real s ≤ k ^ α⁻¹ := by
      calc μ.real s
          = (μ.real s ^ α) ^ α⁻¹ := by
            rw [← Real.rpow_mul hμs_real_pos.le, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one]
        _ ≤ k ^ α⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg hμs_real_pos.le _) h_sub
              (inv_pos.mpr hα_pos).le
    rw [← ENNReal.ofReal_toReal hμs_top]
    exact ENNReal.ofReal_le_ofReal h_rpow

/-- **Theorem 0.2, (ii) $\Rightarrow$ (iii)** (`main.tex:73-75`): If
$\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$, then $L^q \subset L^p$ for all
$p, q \in [1, \infty)$ with $p < q$. Proved by decomposing $E = \{x \in X : 0 < \|f(x)\| < 1\}$
into $E_n = \{x \in X : \frac{1}{n+2} \le \|f(x)\| < \frac{1}{n+1}\} \in \mathscr{M}_\infty$
so that $\mu(E) = \sup_N \mu(\bigcup_{n < N} E_n) \le \sup_{s \in \mathscr{M}_\infty} \mu(s) <
\infty$, and combining with $F = \{x \in X : \|f(x)\| \ge 1\}$. -/
theorem thm0_2_ii_imp_iii (h_sup : (⨆ s ∈ MInfty μ, μ s) < ∞) :
    ∀ p q : ℝ≥0∞, 1 ≤ p → p < q → q < ∞ → Lp E q μ ≤ Lp E p μ := by
  intro p q hp hpq hq_lt_top f hf
  rw [Lp.mem_Lp_iff_memLp] at hf ⊢
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (hp0.bot_lt.trans hpq).ne'
  have hp_top : p ≠ ∞ := hpq.ne_top
  have hq_top : q ≠ ∞ := hq_lt_top.ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq.le
  set f' := hf.aestronglyMeasurable.mk f
  have hf'_ae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_aem : AEStronglyMeasurable f' μ :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable
  have hf'_meas : Measurable fun x ↦ ‖f' x‖ₑ :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
  -- Define E_n = {x : 1 / (n + 2) ≤ ‖f'(x)‖ₑ < 1 / (n + 1)} as in main.tex:73-75
  let En : ℕ → Set X := fun n ↦
    {x | ((n + 2 : ℝ≥0∞)⁻¹) ≤ ‖f' x‖ₑ ∧ ‖f' x‖ₑ < ((n + 1 : ℝ≥0∞)⁻¹)}
  have hEn_mInfty : ∀ n : ℕ, En n ∈ MInfty μ := by
    intro n
    rw [mem_mInfty_iff]
    refine ⟨(measurableSet_le measurable_const hf'_meas).inter
      (measurableSet_lt hf'_meas measurable_const), ?_⟩
    have h_sub : En n ⊆ {x | ((n + 2 : ℝ≥0∞)⁻¹) ≤ ‖f' x‖ₑ} := fun _ hx ↦ hx.1
    have h_congr :
        μ {x | ((n + 2 : ℝ≥0∞)⁻¹) ≤ ‖f' x‖ₑ} = μ {x | ((n + 2 : ℝ≥0∞)⁻¹) ≤ ‖f x‖ₑ} := by
      refine measure_congr (hf'_ae.symm.mono fun x hx ↦ ?_)
      simp only [mem_ofPred_eq, hx]
    have h_ne0 : ((n + 2 : ℝ≥0∞)⁻¹) ≠ 0 :=
      (ENNReal.inv_pos.mpr (by simp)).ne'
    exact (measure_mono h_sub).trans_lt
      (h_congr.trans_lt (hf.meas_ge_lt_top'_eNorm hq0 hq_top h_ne0 (by simp)))
  -- Partial unions U_N = ⋃ n < N, E_n belong to MInfty μ and telescope to [1 / (N + 1), 1)
  let UN : ℕ → Set X := fun N ↦ ⋃ n < N, En n
  have hUN_eq : ∀ N : ℕ, UN N = {x | ((N + 1 : ℝ≥0∞)⁻¹) ≤ ‖f' x‖ₑ ∧ ‖f' x‖ₑ < 1} := by
    intro N
    induction N with
    | zero =>
      ext x
      simp only [UN, Nat.not_lt_zero, iUnion_of_empty, iUnion_empty, mem_empty_iff_false,
        CharP.cast_eq_zero, zero_add, inv_one, mem_ofPred_eq, false_iff, not_and]
      intro h1 h2
      exact (h1.trans_lt h2).false
    | succ N ih =>
      have h_step : UN (N + 1) = UN N ∪ En N := by
        ext x
        simp only [UN, mem_iUnion, mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq]
        aesop
      rw [h_step, ih]
      ext x
      simp only [En, mem_union, mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
      have h_inv_le : (((N : ℝ≥0∞) + 1 + 1)⁻¹) ≤ (((N : ℝ≥0∞) + 1)⁻¹) :=
        ENNReal.inv_le_inv.mpr le_self_add
      have h_inv_le1 : (((N : ℝ≥0∞) + 1)⁻¹) ≤ 1 :=
        ENNReal.inv_le_one.mpr le_add_self
      have h_two : (N : ℝ≥0∞) + 1 + 1 = (N : ℝ≥0∞) + 2 := by ring
      rw [h_two] at h_inv_le ⊢
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h_inv_le.trans h1, h2⟩
        · exact ⟨h1, h2.trans_le h_inv_le1⟩
      · rintro ⟨h1, h2⟩
        rcases le_or_gt (((N : ℝ≥0∞) + 1)⁻¹) ‖f' x‖ₑ with hge | hlt
        · exact Or.inl ⟨hge, h2⟩
        · exact Or.inr ⟨h1, hlt⟩
  have hUN_mInfty : ∀ N : ℕ, UN N ∈ MInfty μ := by
    intro N
    induction N with
    | zero =>
      have : UN 0 = ∅ := by simp [UN]
      rw [this]
      exact empty_mem_mInfty μ
    | succ N ih =>
      have h_step : UN (N + 1) = UN N ∪ En N := by
        ext x
        simp only [UN, mem_iUnion, mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq]
        aesop
      rw [h_step, mem_mInfty_iff]
      obtain ⟨hUN_meas, hUN_lt⟩ := mem_mInfty_iff.mp ih
      obtain ⟨hEn_meas, hEn_lt⟩ := mem_mInfty_iff.mp (hEn_mInfty N)
      exact ⟨hUN_meas.union hEn_meas,
        (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hUN_lt, hEn_lt⟩)⟩
  have hUN_mono : Monotone UN := by
    intro N M hNM x hx
    simp only [UN, mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨n, hn, hxn⟩
    exact ⟨n, hn.trans_le hNM, hxn⟩
  -- Define E = {x : 0 < ‖f'(x)‖ₑ < 1} and F = {x : 1 ≤ ‖f'(x)‖ₑ}
  set sE : Set X := {x | 0 < ‖f' x‖ₑ ∧ ‖f' x‖ₑ < 1}
  set sF : Set X := {x | (1 : ℝ≥0∞) ≤ ‖f' x‖ₑ}
  have hsE_meas : MeasurableSet sE :=
    (measurableSet_lt measurable_const hf'_meas).inter
      (measurableSet_lt hf'_meas measurable_const)
  have hsE_eq_iUnion : sE = ⋃ N : ℕ, UN N := by
    ext x
    simp only [sE, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hpos, hlt1⟩
      have hpos_real : 0 < ‖f' x‖ := norm_pos_iff.mpr (by
        intro h0
        exact hpos.ne' (by simp [h0]))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos_real
      refine ⟨N, ?_⟩
      rw [hUN_eq]
      refine ⟨?_, hlt1⟩
      have hN' := ENNReal.ofReal_le_ofReal hN.le
      rw [ofReal_norm, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one] at hN'
      exact hN'
    · rintro ⟨N, hxN⟩
      rw [hUN_eq] at hxN
      have h_inv_pos : (0 : ℝ≥0∞) < ((N + 1 : ℝ≥0∞)⁻¹) :=
        ENNReal.inv_pos.mpr (by simp)
      exact ⟨h_inv_pos.trans_le hxN.1, hxN.2⟩
  have hμE_lt : μ sE < ∞ := by
    rw [hsE_eq_iUnion, hUN_mono.measure_iUnion]
    refine (iSup_le fun N ↦ ?_).trans_lt h_sup
    exact le_iSup₂_of_le (UN N) (hUN_mInfty N) le_rfl
  -- Now bound ∫ ‖f'(x)‖ₑ^p dμ on sE, sF, and {x : ‖f'(x)‖ₑ = 0}
  have h_int_le :
      (∫⁻ x, ‖f' x‖ₑ ^ p.toReal ∂μ) ≤
        (∫⁻ x in sE, ‖f' x‖ₑ ^ p.toReal ∂μ) + ∫⁻ x in sF, ‖f' x‖ₑ ^ q.toReal ∂μ := by
    have h_pointwise : ∀ x : X,
        ‖f' x‖ₑ ^ p.toReal ≤
          sE.indicator (fun y ↦ ‖f' y‖ₑ ^ p.toReal) x +
            sF.indicator (fun y ↦ ‖f' y‖ₑ ^ q.toReal) x := by
      intro x
      rcases eq_or_ne ‖f' x‖ₑ 0 with h0 | hne0
      · simp [h0, ENNReal.zero_rpow_of_pos hp_pos]
      · rcases lt_or_ge ‖f' x‖ₑ 1 with hlt1 | hge1
        · have hxE : x ∈ sE := ⟨hne0.bot_lt, hlt1⟩
          rw [indicator_of_mem hxE]
          exact le_self_add
        · have hxF : x ∈ sF := hge1
          rw [indicator_of_mem hxF]
          exact (ENNReal.rpow_le_rpow_of_exponent_le hge1 hpq_real).trans le_add_self
    calc (∫⁻ x, ‖f' x‖ₑ ^ p.toReal ∂μ)
        ≤ ∫⁻ x, (sE.indicator (fun y ↦ ‖f' y‖ₑ ^ p.toReal) x +
            sF.indicator (fun y ↦ ‖f' y‖ₑ ^ q.toReal) x) ∂μ :=
          lintegral_mono h_pointwise
      _ = (∫⁻ x in sE, ‖f' x‖ₑ ^ p.toReal ∂μ) + ∫⁻ x in sF, ‖f' x‖ₑ ^ q.toReal ∂μ := by
          have hsF_meas : MeasurableSet sF := measurableSet_le measurable_const hf'_meas
          rw [lintegral_add_left ((hf'_meas.pow_const _).indicator hsE_meas),
            lintegral_indicator hsE_meas, lintegral_indicator hsF_meas]
  have h_int_E_lt : (∫⁻ x in sE, ‖f' x‖ₑ ^ p.toReal ∂μ) < ∞ := by
    have h_le : (∫⁻ x in sE, ‖f' x‖ₑ ^ p.toReal ∂μ) ≤ μ sE := by
      calc (∫⁻ x in sE, ‖f' x‖ₑ ^ p.toReal ∂μ)
          ≤ ∫⁻ _ in sE, (1 : ℝ≥0∞) ∂μ := by
            refine setLIntegral_mono measurable_const fun x hx ↦ ?_
            exact ENNReal.rpow_le_one hx.2.le hp_pos.le
        _ = μ sE := by simp
    exact h_le.trans_lt hμE_lt
  have h_int_F_lt : (∫⁻ x in sF, ‖f' x‖ₑ ^ q.toReal ∂μ) < ∞ := by
    refine (setLIntegral_le_lintegral sF _).trans_lt ?_
    have h_eq : (∫⁻ x, ‖f' x‖ₑ ^ q.toReal ∂μ) = eLpNorm f q μ ^ q.toReal := by
      rw [eLpNorm_congr_ae hf'_ae,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf'_aem,
        one_div, ENNReal.rpow_inv_rpow hq_pos.ne']
    rw [h_eq]
    exact ENNReal.rpow_lt_top_of_nonneg hq_pos.le hf.eLpNorm_ne_top
  have h_int_lt : (∫⁻ x, ‖f' x‖ₑ ^ p.toReal ∂μ) < ∞ :=
    h_int_le.trans_lt (ENNReal.add_lt_top.mpr ⟨h_int_E_lt, h_int_F_lt⟩)
  rw [memLp_iff, eLpNorm_congr_ae hf'_ae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf'_aem]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) h_int_lt.ne

/-- **Theorem 0.2, (iii) $\Rightarrow$ (i)** (`main.tex:75`): If $L^q \subset L^p$ for all
$p, q \in [1, \infty)$ with $p < q$, then $L^q \subset L^p$ for some $p, q \in [1, \infty)$
with $p < q$ (taking $p = 1, q = 2$). -/
theorem thm0_2_iii_imp_i
    (h : ∀ p q : ℝ≥0∞, 1 ≤ p → p < q → q < ∞ → Lp E q μ ≤ Lp E p μ) :
    ∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ q < ∞ ∧ Lp E q μ ≤ Lp E p μ :=
  ⟨1, 2, le_rfl, ENNReal.one_lt_two, ENNReal.ofNat_lt_top,
    h 1 2 le_rfl ENNReal.one_lt_two ENNReal.ofNat_lt_top⟩

/-- **Theorem 0.2** (`main.tex:37-44`, ): The following are equivalent:
(i) $L^p \supset L^q$ for some $p, q \in [1, \infty)$ with $p < q$;
(ii) $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$;
(iii) $L^p \supset L^q$ for all $p, q \in [1, \infty)$ with $p < q$. -/
theorem thm0_2_tfae [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (μ : Measure X) :
    List.TFAE
      [∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ q < ∞ ∧ Lp E q μ ≤ Lp E p μ,
       (⨆ s ∈ MInfty μ, μ s) < ∞,
       ∀ p q : ℝ≥0∞, 1 ≤ p → p < q → q < ∞ → Lp E q μ ≤ Lp E p μ] := by
  tfae_have 1 → 2 := thm0_2_i_imp_ii
  tfae_have 2 → 3 := thm0_2_ii_imp_iii
  tfae_have 3 → 1 := thm0_2_iii_imp_i
  tfae_finish

/-- Equivalence form of **Theorem 0.2** (`main.tex:37-44`, ). -/
theorem thm0_2_iff [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    (∃ p q : ℝ≥0∞, 1 ≤ p ∧ p < q ∧ q < ∞ ∧ Lp E q μ ≤ Lp E p μ) ↔
      (⨆ s ∈ MInfty μ, μ s) < ∞ ∧
        (∀ p q : ℝ≥0∞, 1 ≤ p → p < q → q < ∞ → Lp E q μ ≤ Lp E p μ) :=
  ⟨fun h ↦ ⟨thm0_2_i_imp_ii h, thm0_2_ii_imp_iii (thm0_2_i_imp_ii h)⟩,
   fun h ↦ thm0_2_iii_imp_i h.2⟩

end Theorem02

/-! ### Section 3: Example 2.1 and Theorem 2.2 ($L^\infty$ Case) -/

section Example21

/-- The two-point space $X = \{a, b\}$ of **Example 2.1** (`main.tex:78-80`, ). -/
inductive Exm21X : Type
  | a : Exm21X
  | b : Exm21X
  deriving DecidableEq

instance instMeasurableSpaceExm21X : MeasurableSpace Exm21X := ⊤

instance instMeasurableSingletonClassExm21X : MeasurableSingletonClass Exm21X :=
  ⟨fun _ ↦ trivial⟩

/-- The measure $\mu$ on $X = \{a, b\}$ in **Example 2.1** (`main.tex:78-80`):
$\mu(\emptyset) = 0$, $\mu(\{a\}) = 1$, and $\mu(\{b\}) = \mu(X) = \infty$. -/
noncomputable def exm21Measure : Measure Exm21X :=
  Measure.dirac .a + ∞ • Measure.dirac .b

theorem exm21Measure_empty : exm21Measure ∅ = 0 := by simp

@[simp]
theorem exm21Measure_singleton_a : exm21Measure {.a} = 1 := by
  simp [exm21Measure]

@[simp]
theorem exm21Measure_singleton_b : exm21Measure {.b} = ∞ := by
  simp [exm21Measure]

@[simp]
theorem exm21Measure_univ : exm21Measure Set.univ = ∞ := by
  simp [exm21Measure]

/-- In **Example 2.1** (`main.tex:79`), $\sup_{E \in \mathscr{M}_\infty} \mu(E) = 1 < \infty$. -/
theorem exm21_iSup_mInfty :
    (⨆ s ∈ MInfty exm21Measure, exm21Measure s) = 1 := by
  apply le_antisymm
  · refine iSup₂_le fun s hs ↦ ?_
    have hs_lt : exm21Measure s < ∞ := measure_lt_top_of_mem_mInfty hs
    have hb_not : Exm21X.b ∉ s := by
      intro hb
      have htop : ∞ ≤ exm21Measure s := by
        rw [← exm21Measure_singleton_b]
        exact measure_mono (singleton_subset_iff.mpr hb)
      exact hs_lt.not_ge htop
    have hs_sub : s ⊆ {.a} := by
      intro x hx
      cases x with
      | a => rfl
      | b => exact (hb_not hx).elim
    exact (measure_mono hs_sub).trans_eq exm21Measure_singleton_a
  · have ha_mem : ({Exm21X.a} : Set Exm21X) ∈ MInfty exm21Measure :=
      mem_mInfty_iff.mpr ⟨trivial, by simp⟩
    rw [← exm21Measure_singleton_a]
    exact le_iSup₂_of_le {.a} ha_mem le_rfl

theorem exm21_iSup_mInfty_lt_top :
    (⨆ s ∈ MInfty exm21Measure, exm21Measure s) < ∞ := by
  rw [exm21_iSup_mInfty]
  exact ENNReal.one_lt_top

/-- The function $f : X \to \mathbb{R}$ in **Example 2.1** (`main.tex:79-80`) given by
$f(a) = 0$ and $f(b) = 1$. -/
def exm21Fun : Exm21X → ℝ
  | .a => 0
  | .b => 1

@[simp]
theorem exm21Fun_a : exm21Fun .a = 0 := by rfl

@[simp]
theorem exm21Fun_b : exm21Fun .b = 1 := by rfl

/-- In **Example 2.1** (`main.tex:79-80`), $f \in L^\infty(X, \mu)$. -/
theorem exm21Fun_memLp_top : MemLp exm21Fun ∞ exm21Measure := by
  refine memLp_top_of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
    (Eventually.of_forall fun x ↦ ?_)
  cases x <;> simp

/-- In **Example 2.1** (`main.tex:79-80`), $f \notin L^1(X, \mu)$. -/
theorem exm21Fun_not_memLp_one : ¬ MemLp exm21Fun 1 exm21Measure := by
  intro hf
  have hle : eLpNorm exm21Fun 1 (exm21Measure.restrict {.b}) ≤ eLpNorm exm21Fun 1 exm21Measure :=
    eLpNorm_mono_measure exm21Fun Measure.restrict_le_self
  have htop : eLpNorm exm21Fun 1 (exm21Measure.restrict {.b}) = ∞ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable.restrict, lintegral_singleton]
    simp
  exact hf.eLpNorm_lt_top.not_ge (htop ▸ hle)

/-- **Example 2.1** (`main.tex:78-80`, ): On $(X, \mathscr{M}, \mu)$,
$\sup_{E \in \mathscr{M}_\infty} \mu(E) = 1 < \infty$, yet $L^\infty \not\subset L^1$, showing that
Theorem 0.2 cannot be extended to $q = \infty$. -/
theorem exm21_not_lp_top_le_lp_one :
    ¬ (Lp ℝ ∞ exm21Measure ≤ Lp ℝ 1 exm21Measure) := by
  intro h
  let f_top : Lp ℝ ∞ exm21Measure := exm21Fun_memLp_top.toLp exm21Fun
  have hf_lp : (f_top : Exm21X →ₘ[exm21Measure] ℝ) ∈ Lp ℝ 1 exm21Measure := h f_top.2
  rw [Lp.mem_Lp_iff_memLp] at hf_lp
  have hf_mem : MemLp exm21Fun 1 exm21Measure :=
    hf_lp.ae_eq (MemLp.coeFn_toLp exm21Fun_memLp_top)
  exact exm21Fun_not_memLp_one hf_mem

/-- As noted in `main.tex:95`, the $\AC$-equivalence classes in $L^\infty$ may differ from the
usual almost-everywhere equivalence classes: in **Example 2.1**, the function $f \in L^\infty$
with $f(a) = 0, f(b) = 1$ is nonzero in $L^\infty(X, \mu)$ yet projects to $0$ in
$L^\infty_{qt}(X, \mu)$ (i.e. $f \AC 0$). -/
theorem exm21Fun_toLinftyQt_eq_zero_and_ne_zero :
    let f : Lp ℝ ∞ exm21Measure := exm21Fun_memLp_top.toLp exm21Fun
    f ≠ 0 ∧ toLinftyQt (𝕜 := ℝ) f = 0 := by
  intro f
  refine ⟨?_, ?_⟩
  · intro hf0
    have hf0' : (f : Exm21X → ℝ) =ᵐ[exm21Measure] 0 := by
      rw [hf0]
      exact Lp.coeFn_zero ℝ ∞ exm21Measure
    have hae : ∀ᵐ x ∂exm21Measure, exm21Fun x = 0 :=
      (MemLp.coeFn_toLp exm21Fun_memLp_top).symm.trans hf0'
    have hnot : exm21Measure {x : Exm21X | exm21Fun x ≠ 0} = 0 := ae_iff.mp hae
    have hb_sub : ({Exm21X.b} : Set Exm21X) ⊆ {x : Exm21X | exm21Fun x ≠ 0} := by
      intro x hx
      rw [mem_singleton_iff.mp hx]
      simp [exm21Fun]
    have htop := measure_mono_null hb_sub hnot
    rw [exm21Measure_singleton_b] at htop
    exact ENNReal.top_ne_zero htop
  · rw [toLinftyQt_eq_zero_iff, mem_linftyNullSubmodule_iff]
    intro s hs
    have hb_not : Exm21X.b ∉ s := by
      intro hb
      have htop : ∞ ≤ exm21Measure s := by
        rw [← exm21Measure_singleton_b]
        exact measure_mono (singleton_subset_iff.mpr hb)
      exact (measure_lt_top_of_mem_mInfty hs).not_ge htop
    filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp exm21Fun_memLp_top),
      ae_restrict_mem (measurableSet_of_mem_mInfty hs)] with x hx hxs
    rw [hx]
    cases x with
    | a => rfl
    | b => exact (hb_not hxs).elim

end Example21

section Theorem22

variable [NormedAddCommGroup E] {μ : Measure X}

/-- Quantitative operator-norm bound from the proof of **Theorem 2.2, (i) $\Rightarrow$ (ii)**
(`main.tex:91`): if $\|f\|_p \le k \|f\|_\infty$ for all $f \in L^\infty$ ($1 \le p < \infty$),
then $\mu(X) \le k^p$. -/
theorem thm2_2_measure_univ_le_of_norm_bound [NormedSpace ℝ E] [Nontrivial E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_lt_top : p < ∞) (hsub : Lp E ∞ μ ≤ Lp E p μ)
    {k : ℝ} (hk_bound : ∀ f : Lp E ∞ μ, ‖lpInclusion (𝕜 := ℝ) hsub f‖ ≤ k * ‖f‖) :
    μ Set.univ ≤ ENNReal.ofReal (k ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_top : p ≠ ∞ := hp_lt_top.ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨c, hc⟩ := exists_unit_vector (E := E)
  let f_top : Lp E ∞ μ := (memLp_top_const c).toLp (fun _ : X ↦ c)
  have hf_p : (f_top : X →ₘ[μ] E) ∈ Lp E p μ := hsub f_top.2
  rw [Lp.mem_Lp_iff_memLp] at hf_p
  have hconst_p : MemLp (fun _ : X ↦ c) p μ :=
    hf_p.ae_eq (MemLp.coeFn_toLp (memLp_top_const c))
  by_cases hμ0 : μ Set.univ = 0
  · rw [hμ0]
    exact zero_le
  · have hμ_ne0 : μ ≠ 0 := by
      intro h0
      exact hμ0 (by simp [h0])
    have hμ_fin : μ Set.univ ≠ ∞ := by
      have h_eLp := hconst_p.eLpNorm_lt_top
      rw [eLpNorm_const c hp0 hμ_ne0] at h_eLp
      have hc_enorm : ‖c‖ₑ = 1 := by
        rw [← ofReal_norm, hc, ENNReal.ofReal_one]
      rw [hc_enorm, one_mul] at h_eLp
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at h_eLp
      exact lt_irrefl ∞ h_eLp
    have h_ind := hk_bound (indicatorConstLp ∞ MeasurableSet.univ hμ_fin c)
    rw [lpInclusion_indicatorConstLp, norm_indicatorConstLp hp0 hp_top,
      norm_indicatorConstLp_top hμ0, hc, one_mul, mul_one] at h_ind
    have h_rpow : μ.real Set.univ ≤ k ^ p.toReal := by
      calc μ.real Set.univ
          = (μ.real Set.univ ^ (1 / p.toReal)) ^ p.toReal := by
            rw [← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hp_pos.ne',
              Real.rpow_one]
        _ ≤ k ^ p.toReal :=
            Real.rpow_le_rpow (by positivity) h_ind hp_pos.le
    rw [← ENNReal.ofReal_toReal hμ_fin]
    exact ENNReal.ofReal_le_ofReal h_rpow

/-- **Theorem 2.2, (i) $\Rightarrow$ (ii)** (`main.tex:91`): If $L^\infty \subset L^p$ for some
$p \in [1, \infty)$, then $\mu(X) < \infty$. Proved via Lemma 1.1 (`exists_norm_bound_of_lp_le`)
and `thm2_2_measure_univ_le_of_norm_bound` so that $\|\chi_X\|_p \le k \|\chi_X\|_\infty$ and
$\mu(X) \le k^p < \infty$. -/
theorem thm2_2_i_imp_ii [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (h : ∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ Lp E ∞ μ ≤ Lp E p μ) :
    μ Set.univ < ∞ := by
  rcases h with ⟨p, hp, hp_lt_top, hsub⟩
  obtain ⟨k, _, hk_bound⟩ := exists_norm_bound_of_lp_le (le_top : 1 ≤ ∞) hp hsub
  exact (thm2_2_measure_univ_le_of_norm_bound hp hp_lt_top hsub hk_bound).trans_lt
    ENNReal.ofReal_lt_top

/-- **Theorem 2.2, (ii) $\Rightarrow$ (iii)** (`main.tex:91`): If $\mu(X) < \infty$, then
$L^\infty \subset L^p$ for all $p \in [1, \infty)$, since
$\int_X \|f\|^p d\mu \le \|f\|_\infty^p \mu(X) < \infty$. -/
theorem thm2_2_ii_imp_iii (hμ : μ Set.univ < ∞) :
    ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → Lp E ∞ μ ≤ Lp E p μ := by
  have : IsFiniteMeasure μ := ⟨hμ⟩
  intro p _ _ f hf
  rw [Lp.mem_Lp_iff_memLp] at hf ⊢
  exact hf.mono_exponent le_top

/-- **Theorem 2.2, (iii) $\Rightarrow$ (i)** (`main.tex:91`): If $L^\infty \subset L^p$ for all
$p \in [1, \infty)$, then $L^\infty \subset L^p$ for some $p \in [1, \infty)$ (taking $p = 1$). -/
theorem thm2_2_iii_imp_i
    (h : ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → Lp E ∞ μ ≤ Lp E p μ) :
    ∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ Lp E ∞ μ ≤ Lp E p μ :=
  ⟨1, le_rfl, ENNReal.one_lt_top, h 1 le_rfl ENNReal.one_lt_top⟩

/-- **Theorem 2.2** (`main.tex:83-91`, ): The following are equivalent:
(i) $L^p \supset L^\infty$ for some $p \in [1, \infty)$;
(ii) $\mu(X) < \infty$;
(iii) $L^p \supset L^\infty$ for all $p \in [1, \infty)$. -/
theorem thm2_2_tfae [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (μ : Measure X) :
    List.TFAE
      [∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ Lp E ∞ μ ≤ Lp E p μ,
       μ Set.univ < ∞,
       ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → Lp E ∞ μ ≤ Lp E p μ] := by
  tfae_have 1 → 2 := thm2_2_i_imp_ii
  tfae_have 2 → 3 := thm2_2_ii_imp_iii
  tfae_have 3 → 1 := thm2_2_iii_imp_i
  tfae_finish

/-- Equivalence form of **Theorem 2.2** (`main.tex:83-91`, ). -/
theorem thm2_2_iff [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    (∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ Lp E ∞ μ ≤ Lp E p μ) ↔
      μ Set.univ < ∞ ∧ (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → Lp E ∞ μ ≤ Lp E p μ) :=
  ⟨fun h ↦ ⟨thm2_2_i_imp_ii h, thm2_2_ii_imp_iii (thm2_2_i_imp_ii h)⟩,
   fun h ↦ thm2_2_iii_imp_i h.2⟩

end Theorem22

end Papers.arxiv_1910_00422
