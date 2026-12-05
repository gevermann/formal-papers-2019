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

public import PaperLib.Probability.Moments.OrliczCondExp
public import Papers.arxiv_1904_02291.Defs

import PaperLib.Probability.Moments.SubexponentialMoments
import Papers.arxiv_1904_02291.MultinomialReduction
import TauCeti.Probability.Distributions.Multinomial.Support

/-!
# Subexponential Norm Characterization and Finite-Sample Moment Bounds

Formalization of the subexponential Orlicz norm characterization (Lemma III.1) and uniform
finite-sample moment bounds (Theorem III.2) for the discrete likelihood-ratio statistic
$2 n V_{n,k,P}$ from Section III of Rohit Agrawal, *Finite-Sample Concentration of the
Multinomial in Relative Entropy* (`arXiv:1904.02291v4`, under standard Lean axioms):

1. **Subexponential norm infimum characterization** (Lemma III.1): equivalence between
   `psiOrliczNorm 1 X μ` and the infimum of $t > 0$ with $\mathbb{E}[\exp(|X|/t)] \le 2$,
   together with the linear-$m$ moment growth bound
   $\mathbb{E}[|X|^m]^{1/m} \le C m \|X\|_{\psi_1}$ for $m \ge 1$.
2. **Uniform subexponential and moment bounds for $2 n V_{n,k,P}$** (Theorem III.2): for every
   finite alphabet $\iota$, sample size $n \in \mathbb{N}$, and $P \in \Delta(\iota)$,
   $\|2 n V_{n,k,P}\|_{\psi_1} \le 4 (k - 1)$ and
   $\|2 n V_{n,k,P} - \mathbb{E}[2 n V_{n,k,P}]\|_{\psi_1} \le 8 (k - 1)$, yielding uniform
   moment bounds $\mathbb{E}[(2 n V_{n,k,P})^m] \le (C_1 m (k - 1))^m$ and
   $\mathbb{E}[(2 n V_{n,k,P} - \mathbb{E}[2 n V_{n,k,P}])^m] \le (C_2 m (k - 1))^m$ for all
   $m \ge 1$.

## Source correspondence

* Agrawal (`arXiv:1904.02291v4`, Section III):
  * Lemma III.1: `psiOrliczNorm_one_le_of_integral_exp_abs_div_le_two`,
    `integral_exp_abs_div_psiOrliczNorm_one_le_two`,
    `psiOrliczNorm_one_eq_sInf_integral_exp_abs_div_le_two`,
    `exists_rpow_integral_abs_pow_le_mul_psiOrliczNorm_one`.
  * Theorem III.2: `memOrliczPsi_likelihoodRatioStat_and_norm_le`,
    `exists_integral_pow_likelihoodRatioStat_le`.
-/

public section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1904_02291

/-! ### Subexponential ($\psi_1$) norm characterization and moment growth -/

section SubexponentialCharacterization

/-- If `0 < t`, `exp (|X| / t)` is integrable under a probability measure `μ`, and
`∫ ω, Real.exp (|X ω| / t) ∂μ ≤ 2`, then `X ∈ L^{ψ₁}(μ)` and `psiOrliczNorm 1 X μ ≤ t`. -/
theorem psiOrliczNorm_one_le_of_integral_exp_abs_div_le_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun ω ↦ Real.exp (|X ω| / t)) μ)
    (hle : ∫ ω, Real.exp (|X ω| / t) ∂μ ≤ 2) :
    MemOrliczPsi 1 X μ ∧ psiOrliczNorm 1 X μ ≤ t := by
  let tNN : ℝ≥0 := ⟨t, ht.le⟩
  have htNN : 0 < tNN := NNReal.coe_pos.mp ht
  have hexp_eq : ∀ ω : Ω, ENNReal.ofReal (Real.exp (|X ω| / t)) =
      ENNReal.ofReal (psiOrlicz 1 (|X ω| / (tNN : ℝ))) + 1 := fun ω ↦ by
    have hnn : 0 ≤ psiOrlicz 1 (|X ω| / (tNN : ℝ)) :=
      psiOrlicz_nonneg 1 (div_nonneg (abs_nonneg _) ht.le)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hnn zero_le_one, psiOrlicz_def,
      Real.rpow_one, sub_add_cancel]
    rfl
  have hlint_exp : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / t)) ∂μ ≤ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_ofNat 2)
  have hlint_add : (∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω| / (tNN : ℝ))) ∂μ) + 1 ≤
      (1 : ℝ≥0∞) + 1 := by
    calc (∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω| / (tNN : ℝ))) ∂μ) + 1
        = (∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω| / (tNN : ℝ))) ∂μ) +
            ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ ω, (ENNReal.ofReal (psiOrlicz 1 (|X ω| / (tNN : ℝ))) + 1) ∂μ := by
          rw [lintegral_add_right _ measurable_const]
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / t)) ∂μ := by
          refine lintegral_congr fun ω ↦ (hexp_eq ω).symm
      _ ≤ 2 := hlint_exp
      _ = 1 + 1 := one_add_one_eq_two.symm
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω| / (tNN : ℝ))) ∂μ ≤ 1 :=
    (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hlint_add
  have he_le : eOrliczPsiNorm 1 X μ ≤ (tNN : ℝ≥0∞) := by
    rw [eOrliczPsiNorm_def]
    exact iInf₂_le_of_le tNN htNN (iInf_le _ hlint_le)
  exact ⟨memOrliczPsi_iff.mpr (ne_top_of_le_ne_top ENNReal.coe_ne_top he_le),
    (ENNReal.toReal_mono ENNReal.coe_ne_top he_le).trans_eq rfl⟩

/-- For an a.e.-strongly-measurable variable `X ∈ L^{ψ₁}(μ)` with `0 < psiOrliczNorm 1 X μ` on a
probability space, `exp (|X| / psiOrliczNorm 1 X μ)` is integrable with integral at most `2`. -/
theorem integral_exp_abs_div_psiOrliczNorm_one_le_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 1 X μ) (hpos : 0 < psiOrliczNorm 1 X μ) :
    Integrable (fun ω ↦ Real.exp (|X ω| / psiOrliczNorm 1 X μ)) μ ∧
      ∫ ω, Real.exp (|X ω| / psiOrliczNorm 1 X μ) ∂μ ≤ 2 := by
  have h1 := lintegral_psiOrlicz_div_psiOrliczNorm_le_one zero_lt_one hX hmem hpos
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / psiOrliczNorm 1 X μ)) ∂μ ≤ 2 := by
    simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp (|X ω| / psiOrliczNorm 1 X μ)) =
        ENNReal.ofReal (psiOrlicz 1 (|X ω| / psiOrliczNorm 1 X μ)) + 1 from fun ω ↦ by
      rw [← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (psiOrlicz_nonneg 1 (div_nonneg (abs_nonneg _) hpos.le)) zero_le_one,
        psiOrlicz_def, Real.rpow_one, sub_add_cancel]]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact (add_le_add_left h1 1).trans_eq one_add_one_eq_two
  have hint : Integrable (fun ω ↦ Real.exp (|X ω| / psiOrliczNorm 1 X μ)) μ := by
    refine ⟨Real.continuous_exp.comp_aestronglyMeasurable
      ((continuous_id.div_const (psiOrliczNorm 1 X μ)).comp_aestronglyMeasurable hX.norm), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact hlint_le.trans_lt ENNReal.ofNat_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hlint_le)

/-- Infimum characterization of the subexponential Orlicz norm (Lemma III.1):
for any a.e.-strongly-measurable real random variable `X` on a probability space `μ`,
`psiOrliczNorm 1 X μ = sInf {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp (|X ω| / t)) μ ∧
∫ ω, Real.exp (|X ω| / t) ∂μ ≤ 2}`. -/
theorem psiOrliczNorm_one_eq_sInf_integral_exp_abs_div_le_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    psiOrliczNorm 1 X μ =
      sInf {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp (|X ω| / t)) μ ∧
        ∫ ω, Real.exp (|X ω| / t) ∂μ ≤ 2} := by
  let S : Set ℝ :=
    {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp (|X ω| / t)) μ ∧
      ∫ ω, Real.exp (|X ω| / t) ∂μ ≤ 2}
  change psiOrliczNorm 1 X μ = sInf S
  by_cases hmem : MemOrliczPsi 1 X μ
  · rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 X μ) with hzero | hpos
    · have hae0 : X =ᵐ[μ] 0 :=
        (eOrliczPsiNorm_eq_zero_iff zero_lt_one hX).mp
          ((ENNReal.toReal_eq_zero_iff _).mp hzero.symm |>.resolve_right hmem)
      have hmem_of_pos : ∀ {t : ℝ}, 0 < t → t ∈ S := fun {t} ht ↦ by
        have hcongr : (fun ω ↦ Real.exp (|X ω| / t)) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
          hae0.mono fun ω hω ↦ by simp [hω]
        have hint : Integrable (fun ω ↦ Real.exp (|X ω| / t)) μ :=
          (integrable_const (1 : ℝ)).congr hcongr.symm
        have hle : ∫ ω, Real.exp (|X ω| / t) ∂μ ≤ 2 := by
          rw [integral_congr_ae hcongr, integral_const, probReal_univ]
          norm_num
        exact ⟨ht, hint, hle⟩
      have hne : S.Nonempty := ⟨1, hmem_of_pos zero_lt_one⟩
      have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.le⟩
      have hsInf_nonneg : 0 ≤ sInf S := le_csInf hne fun _ ht ↦ ht.1.le
      have hsInf_le : sInf S ≤ 0 := by
        by_contra! hpos_inf
        have hhalf := csInf_le hbdd (hmem_of_pos (half_pos hpos_inf))
        linarith
      exact hzero.symm.trans (le_antisymm hsInf_le hsInf_nonneg).symm
    · obtain ⟨hint_s, hle_s⟩ := integral_exp_abs_div_psiOrliczNorm_one_le_two hX hmem hpos
      have hs_mem : psiOrliczNorm 1 X μ ∈ S := ⟨hpos, hint_s, hle_s⟩
      have hs_lb : ∀ t ∈ S, psiOrliczNorm 1 X μ ≤ t := fun t ⟨ht, hint_t, hle_t⟩ ↦
        (psiOrliczNorm_one_le_of_integral_exp_abs_div_le_two ht hint_t hle_t).2
      have hbdd : BddBelow S := ⟨psiOrliczNorm 1 X μ, hs_lb⟩
      exact le_antisymm (le_csInf ⟨_, hs_mem⟩ hs_lb) (csInf_le hbdd hs_mem)
  · have htop : eOrliczPsiNorm 1 X μ = ⊤ := by
      simpa only [memOrliczPsi_iff, not_not] using hmem
    have hnorm0 : psiOrliczNorm 1 X μ = 0 := by
      rw [psiOrliczNorm_def, htop, ENNReal.toReal_top]
    have hS_empty : S = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ⟨ht, hint_t, hle_t⟩
      exact hmem (psiOrliczNorm_one_le_of_integral_exp_abs_div_le_two ht hint_t hle_t).1
    rw [hnorm0, hS_empty, Real.sInf_empty]

/-- Linear-$m$ moment growth bound for subexponential random variables
(Lemma III.1): there exists a universal constant `C > 0` such that every
a.e.-strongly-measurable `X ∈ L^{ψ₁}(μ)` on a probability space satisfies
`(∫ ω, |X ω| ^ m ∂μ) ^ (1 / (m : ℝ)) ≤ C * (m : ℝ) * psiOrliczNorm 1 X μ` for every `m ≥ 1`. -/
theorem exists_rpow_integral_abs_pow_le_mul_psiOrliczNorm_one :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℝ}, AEStronglyMeasurable X μ → MemOrliczPsi 1 X μ →
        ∀ {m : ℕ}, 1 ≤ m →
          (∫ ω, |X ω| ^ m ∂μ) ^ (1 / (m : ℝ)) ≤ C * (m : ℝ) * psiOrliczNorm 1 X μ :=
  ⟨3, three_pos, fun hX hmem ↦ fun {_m} hm ↦ rpow_integral_abs_pow_le_mul_psiOrliczNorm hX hmem hm⟩

end SubexponentialCharacterization

/-! ### Uniform subexponential and moment bounds for $2 n V_{n,k,P}$ (Theorem III.2) -/

section LikelihoodRatioMoments

/-- A finite type carrying a `StdSimplex NNReal ι` is nonempty. -/
private theorem card_pos_of_stdSimplex {ι : Type*} [Fintype ι] (P : StdSimplex NNReal ι) :
    1 ≤ Fintype.card ι := by
  by_contra h0
  have hcard0 : Fintype.card ι = 0 := by omega
  have hsum : ∑ i : ι, (P.weights i : ℝ) = 1 := sum_stdSimplex_weights_eq_one P
  have hempty : ∀ i : ι, False := (Fintype.card_eq_zero_iff.mp hcard0).false
  rw [Finset.sum_eq_zero (fun i _ ↦ (hempty i).elim)] at hsum
  exact one_ne_zero hsum.symm

/-- Elementary bound `(1 / (1 - 1 / (2 * m))) ^ m ≤ 2` for every `m : ℕ` with `1 ≤ m`, proved via
Bernoulli's inequality. -/
private theorem one_div_one_sub_one_div_two_mul_pow_le_two {m : ℕ} (hm : 1 ≤ m) :
    (1 / (1 - 1 / (2 * (m : ℝ)))) ^ m ≤ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx_ge : (-2 : ℝ) ≤ -(1 / (2 * (m : ℝ))) := by
    have hle : 1 / (2 * (m : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hbern : 1 + (m : ℝ) * (-(1 / (2 * (m : ℝ)))) ≤ (1 + (-(1 / (2 * (m : ℝ))))) ^ m :=
    one_add_mul_le_pow hx_ge m
  have hlhs : 1 + (m : ℝ) * (-(1 / (2 * (m : ℝ)))) = 1 / 2 := by
    field_simp [hm_pos.ne']
    ring
  have hbase_pos : 0 < 1 - 1 / (2 * (m : ℝ)) := by
    have hlt : 1 / (2 * (m : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
    rw [hlhs] at hbern
    simpa only [sub_eq_add_neg] using hbern
  have hpow_pos : 0 < (1 - 1 / (2 * (m : ℝ))) ^ m := pow_pos hbase_pos m
  rw [one_div, inv_pow, ← one_div, div_le_iff₀ hpow_pos]
  linarith

/-- Subexponential Orlicz norm bounds for `likelihoodRatioStat` and its centered version
(Theorem III.2): for every finite alphabet `ι`, sample size `n`, and simplex `P`,
`‖2 n V_{n,k,P}‖_{ψ₁} ≤ 4 (|ι| - 1)` and `‖2 n V_{n,k,P} - E[2 n V_{n,k,P}]‖_{ψ₁} ≤ 8 (|ι| - 1)`. -/
theorem memOrliczPsi_likelihoodRatioStat_and_norm_le
    {ι : Type*} [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) :
    MemOrliczPsi 1 (likelihoodRatioStat n P) (multinomialMeasure n P) ∧
      psiOrliczNorm 1 (likelihoodRatioStat n P) (multinomialMeasure n P) ≤
        4 * ((Fintype.card ι : ℝ) - 1) ∧
      MemOrliczPsi 1
        (fun c ↦ likelihoodRatioStat n P c -
          ∫ c', likelihoodRatioStat n P c' ∂multinomialMeasure n P)
        (multinomialMeasure n P) ∧
      psiOrliczNorm 1
        (fun c ↦ likelihoodRatioStat n P c -
          ∫ c', likelihoodRatioStat n P c' ∂multinomialMeasure n P)
        (multinomialMeasure n P) ≤ 8 * ((Fintype.card ι : ℝ) - 1) := by
  have : IsProbabilityMeasure (multinomialMeasure n P) :=
    isProbabilityMeasure_multinomialMeasure n P
  have hk_pos : 1 ≤ Fintype.card ι := card_pos_of_stdSimplex P
  have hk1_nn : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
    have hk_cast : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk_pos
    linarith
  by_cases hdeg : n = 0 ∨ Fintype.card ι = 1
  · have h_zero_norm : ∀ {Y : (ι → ℕ) → ℝ} (c : ℝ), 0 ≤ c →
        Y =ᵐ[multinomialMeasure n P] 0 →
        MemOrliczPsi 1 Y (multinomialMeasure n P) ∧
          psiOrliczNorm 1 Y (multinomialMeasure n P) ≤ c * ((Fintype.card ι : ℝ) - 1) :=
      fun {Y} c hc hae ↦ by
        have he0 : eOrliczPsiNorm 1 Y (multinomialMeasure n P) = 0 :=
          (eOrliczPsiNorm_congr_ae hae).trans (eOrliczPsiNorm_zero zero_lt_one _)
        refine ⟨by rw [memOrliczPsi_iff, he0]; exact ENNReal.zero_ne_top, ?_⟩
        rw [psiOrliczNorm_def, he0, ENNReal.toReal_zero]
        exact mul_nonneg hc hk1_nn
    have hae0 : likelihoodRatioStat n P =ᵐ[multinomialMeasure n P] 0 := by
      rcases hdeg with rfl | hk1
      · exact ae_of_all _ fun c ↦ by simp [likelihoodRatioStat_def]
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact ae_of_all _ fun c ↦ by simp [likelihoodRatioStat_def]
        · have hsupp := (multinomialMeasure n P).support_mem_ae
          rw [support_multinomialMeasure] at hsupp
          filter_upwards [hsupp] with c hc
          obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hk1
          have huniv : (Finset.univ : Finset ι) = {i₀} := by ext j; simp [hi₀ j]
          have hpi₀ : (P.weights i₀ : ℝ) = 1 := by
            simpa [huniv] using sum_stdSimplex_weights_eq_one P
          have hci₀ : c i₀ = n := by simpa [huniv] using hc.1
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hkl0 : empiricalKLDiv n P c = 0 := by
            rw [empiricalKLDiv_eq_sum, huniv, Finset.sum_singleton, hci₀, hpi₀, div_self hn0,
              div_one, Real.log_one, mul_zero]
          simp [likelihoodRatioStat_def, hkl0]
    have hint0 : ∫ c', likelihoodRatioStat n P c' ∂multinomialMeasure n P = 0 := by
      rw [integral_congr_ae hae0, Pi.zero_def, integral_zero]
    have hae0_c :
        (fun c ↦ likelihoodRatioStat n P c -
            ∫ c', likelihoodRatioStat n P c' ∂multinomialMeasure n P) =ᵐ[multinomialMeasure n P]
          0 := hae0.mono fun c hc ↦ by simp [hc, hint0]
    exact ⟨(h_zero_norm 4 (by norm_num) hae0).1, (h_zero_norm 4 (by norm_num) hae0).2,
      (h_zero_norm 8 (by norm_num) hae0_c).1, (h_zero_norm 8 (by norm_num) hae0_c).2⟩
  · push Not at hdeg
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hdeg.1
    have hk2 : 2 ≤ Fintype.card ι := by omega
    have hk1_pos : 0 < (Fintype.card ι : ℝ) - 1 := by
      have hk_cast : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk2
      linarith
    let t : ℝ := 4 * ((Fintype.card ι : ℝ) - 1)
    have ht_pos : 0 < t := by positivity
    let u : ℝ := (n : ℝ) / (2 * ((Fintype.card ι : ℝ) - 1))
    have hu0 : 0 ≤ u := by positivity
    have hun : u < (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hden : 1 < 2 * ((Fintype.card ι : ℝ) - 1) := by
        have hk_cast : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk2
        linarith
      exact div_lt_self hn_pos hden
    have hmgf := mgf_empiricalKLDiv_le P hu0 hun
    have hmgf_bound : (1 / (1 - u / (n : ℝ))) ^ (Fintype.card ι - 1) ≤ 2 := by
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      have hk_sub_cast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      have hu_div : u / (n : ℝ) = 1 / (2 * ((Fintype.card ι - 1 : ℕ) : ℝ)) := by
        dsimp only [u]
        rw [hk_sub_cast]
        field_simp [hn_ne]
      rw [hu_div]
      exact one_div_one_sub_one_div_two_mul_pow_le_two (by omega : 1 ≤ Fintype.card ι - 1)
    have hfun_ae : (fun c ↦ Real.exp (|likelihoodRatioStat n P c| / t)) =ᵐ[multinomialMeasure n P]
        fun c ↦ Real.exp (u * empiricalKLDiv n P c) := by
      filter_upwards [ae_likelihoodRatioStat_nonneg hn P] with c hc
      rw [abs_of_nonneg hc, likelihoodRatioStat_def]
      congr 1
      dsimp only [t, u]
      field_simp [hk1_pos.ne']
      ring
    have hint_exp : Integrable (fun c ↦ Real.exp (|likelihoodRatioStat n P c| / t))
        (multinomialMeasure n P) :=
      (integrable_exp_mul_empiricalKLDiv n P u).congr hfun_ae.symm
    have hle_exp :
        ∫ c, Real.exp (|likelihoodRatioStat n P c| / t) ∂multinomialMeasure n P ≤ 2 := by
      rw [integral_congr_ae hfun_ae]
      exact hmgf.trans hmgf_bound
    obtain ⟨hmem, hnorm⟩ :=
      psiOrliczNorm_one_le_of_integral_exp_abs_div_le_two ht_pos hint_exp hle_exp
    obtain ⟨hmem_c, hnorm_c⟩ :=
      psiOrliczNorm_sub_integral_le_two_mul le_rfl
        (measurable_likelihoodRatioStat n P).aestronglyMeasurable hmem
    refine ⟨hmem, hnorm, hmem_c, hnorm_c.trans ?_⟩
    calc 2 * psiOrliczNorm 1 (likelihoodRatioStat n P) (multinomialMeasure n P)
        ≤ 2 * (4 * ((Fintype.card ι : ℝ) - 1)) := mul_le_mul_of_nonneg_left hnorm zero_le_two
      _ = 8 * ((Fintype.card ι : ℝ) - 1) := by ring

/-- Uniform finite-sample moment bounds for `likelihoodRatioStat` and its centered version
(Theorem III.2): there exist universal constants `C₁, C₂ > 0` such that for every finite
alphabet `ι`, sample size `n`, simplex `P`, and moment order `m ≥ 1`,
`∫ c, (2 n V_{n,k,P}(c))^m ∂μ ≤ (C₁ m (|ι| - 1))^m` and
`∫ c, (2 n V_{n,k,P}(c) - E[2 n V_{n,k,P}])^m ∂μ ≤ (C₂ m (|ι| - 1))^m`. -/
theorem exists_integral_pow_likelihoodRatioStat_le :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ι : Type*} [Fintype ι] (n : ℕ) (P : StdSimplex NNReal ι) {m : ℕ}, 1 ≤ m →
        (∫ c, (likelihoodRatioStat n P c) ^ m ∂multinomialMeasure n P ≤
          (C₁ * (m : ℝ) * ((Fintype.card ι : ℝ) - 1)) ^ m) ∧
        (∫ c, (likelihoodRatioStat n P c -
            ∫ c', likelihoodRatioStat n P c' ∂multinomialMeasure n P) ^ m
            ∂multinomialMeasure n P ≤
          (C₂ * (m : ℝ) * ((Fintype.card ι : ℝ) - 1)) ^ m) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_rpow_integral_abs_pow_le_mul_psiOrliczNorm_one
  refine ⟨4 * C, 8 * C, by positivity, by positivity, fun {ι} _ n P {m} hm ↦ ?_⟩
  have : IsProbabilityMeasure (multinomialMeasure n P) :=
    isProbabilityMeasure_multinomialMeasure n P
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hmem, hnorm, hmem_c, hnorm_c⟩ := memOrliczPsi_likelihoodRatioStat_and_norm_le n P
  have h_pow_bound : ∀ {Y : (ι → ℕ) → ℝ} {a : ℝ}, Measurable Y →
      MemOrliczPsi 1 Y (multinomialMeasure n P) →
      psiOrliczNorm 1 Y (multinomialMeasure n P) ≤ a * ((Fintype.card ι : ℝ) - 1) →
      ∫ c, (Y c) ^ m ∂multinomialMeasure n P ≤
        (a * C * (m : ℝ) * ((Fintype.card ι : ℝ) - 1)) ^ m := fun {Y} {a} hYm hYmem hle ↦ by
    have hrhs : C * (m : ℝ) * psiOrliczNorm 1 Y (multinomialMeasure n P) ≤
        a * C * (m : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hC_pos.le hm_pos.le)
      linarith
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m) _)
      ((hC hYm.aestronglyMeasurable hYmem hm).trans hrhs) m
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m),
      one_div_mul_cancel hm_pos.ne', Real.rpow_one] at hpow
    exact (integral_mono (integrable_multinomialMeasure _ n P)
      (integrable_multinomialMeasure _ n P) fun c ↦
        (le_abs_self _).trans_eq (abs_pow _ m)).trans hpow
  exact ⟨h_pow_bound (measurable_likelihoodRatioStat n P) hmem hnorm,
    h_pow_bound ((measurable_likelihoodRatioStat n P).sub measurable_const) hmem_c hnorm_c⟩

end LikelihoodRatioMoments

end Papers.arxiv_1904_02291

end
