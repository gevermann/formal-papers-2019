module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PierGianLuca Porta Mana, "A relation
   between log-likelihood and cross-validation log-scores", arXiv:1908.08741 (v1),
   https://arxiv.org/abs/1908.08741. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.ConditionalProbability

/-!
# Probability Calculus, Bayes' Theorem, and Non-Relative Bayes Factors

This module formalizes the foundational probability-calculus relations from Section 1 of
PierGianLuca Porta Mana, *A relation between log-likelihood and cross-validation log-scores*
(`arXiv:1908.08741v1`).

## Main declarations

* `Papers.arxiv_1908_08741.condProb`: real-valued conditional probability
  $\mathrm{P}(T \mid S) = (\mu[T \mid S]).\mathrm{toReal}$ derived from
  `ProbabilityTheory.cond`.
* `Papers.arxiv_1908_08741.odds`: odds transformation $p / (1 - p)$.
* `Papers.arxiv_1908_08741.bayesTheoremUniversal`: universal Bayes' theorem
  $\mathrm{P}(H \mid D \cap I) =
  \mathrm{P}(D \mid H \cap I)\,\mathrm{P}(H \mid I) / \mathrm{P}(D \mid I)$.
* `Papers.arxiv_1908_08741.lawOfTotalProbabilityExhaustive`: total probability expansion
  $\mathrm{P}(D \mid I) =
  \sum_{h' \in \mathscr{H}} \mathrm{P}(D \mid H_{h'} \cap I)\,\mathrm{P}(H_{h'} \mid I)$
  under mutually exclusive and exhaustive hypotheses.
* `Papers.arxiv_1908_08741.bayesTheoremExhaustive`: Bayes' theorem expanded over a finite
  mutually exclusive and exhaustive hypothesis set.
* `Papers.arxiv_1908_08741.posteriorRatio_eq_likelihoodRatio_mul_priorRatio`: cancellation of
  the marginal evidence $\mathrm{P}(D \mid I)$ in binary posterior ratios.
* `Papers.arxiv_1908_08741.nonRelativeBayesFactor_eq_oddsRatio` and
  `Papers.arxiv_1908_08741.nonRelativeBayesFactor_eq_sum`: Good's non-relative Bayes factor
  expressed both as the posterior-to-prior odds ratio and in terms of competing hypotheses.

## Source correspondence

* Equation (1a) (`pglpm190808-evidence_vs_scores.tex`, line 725):
  `bayesTheoremUniversal`.
* Equations (1b) and (2) (lines 728, 774):
  `lawOfTotalProbabilityExhaustive` and `bayesTheoremExhaustive`.
* Binary hypothesis comparison (Section 1, lines 803–806):
  `posteriorRatio_eq_likelihoodRatio_mul_priorRatio`.
* Equation (4) (line 845): `nonRelativeBayesFactor_eq_oddsRatio` and
  `nonRelativeBayesFactor_eq_sum`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1908_08741

section CondProb

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real-valued conditional probability $\mathrm{P}(t \mid s) = (\mu[t \mid s]).\mathrm{toReal}$
for a measure `μ` on `Ω`. -/
noncomputable def condProb (μ : Measure Ω) (t s : Set Ω) : ℝ :=
  (μ[t | s]).toReal

@[simp]
theorem condProb_apply (μ : Measure Ω) (t s : Set Ω) :
    condProb μ t s = (μ[t | s]).toReal := by
  rfl

theorem condProb_def (μ : Measure Ω) (t s : Set Ω) :
    condProb μ t s = (μ[t | s]).toReal := by
  rfl

/-- Conditional probabilities are non-negative. -/
theorem condProb_nonneg (μ : Measure Ω) (t s : Set Ω) :
    0 ≤ condProb μ t s :=
  ENNReal.toReal_nonneg

/-- Conditional probabilities are at most `1`. -/
theorem condProb_le_one (μ : Measure Ω) (t s : Set Ω) :
    condProb μ t s ≤ 1 := by
  rw [condProb_def]
  have hle : μ[t | s] ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Conditioning on `s` assigns probability `1` to `Set.univ` whenever `μ s ≠ 0` and
`μ` is finite. -/
theorem condProb_univ (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : μ s ≠ 0) :
    condProb μ Set.univ s = 1 := by
  have : IsProbabilityMeasure μ[|s] := cond_isProbabilityMeasure hs
  simp

/-- Conditioning on `s` assigns probability `1` to `s` whenever `μ s ≠ 0` and `μ` is finite. -/
theorem condProb_self (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : μ s ≠ 0) :
    condProb μ s s = 1 := by
  rw [condProb_def, cond_apply_self hs (measure_ne_top μ s), ENNReal.toReal_one]

/-- Conditional probability `condProb μ t s` is strictly positive when `s` is measurable,
`μ` is finite, and `μ (s ∩ t) ≠ 0`. -/
theorem condProb_pos (μ : Measure Ω) [IsFiniteMeasure μ] {s t : Set Ω}
    (hms : MeasurableSet s) (hst : μ (s ∩ t) ≠ 0) :
    0 < condProb μ t s := by
  rw [condProb_def]
  have hpos : 0 < μ[t | s] := cond_pos_of_inter_ne_zero hms hst
  have hlt : μ[t | s] < ⊤ := measure_lt_top _ _
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- Multiplication rule `condProb μ t s * (μ s).toReal = (μ (s ∩ t)).toReal` for a finite
measure `μ` and measurable conditioning set `s`. -/
theorem condProb_mul_measure (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω}
    (hms : MeasurableSet s) (t : Set Ω) :
    condProb μ t s * (μ s).toReal = (μ (s ∩ t)).toReal := by
  rw [condProb_def, ← ENNReal.toReal_mul, cond_mul_eq_inter hms t μ]

/-- Formula `condProb μ t s = (μ (s ∩ t)).toReal / (μ s).toReal` for a measurable conditioning
set `s`. -/
theorem condProb_eq_div (μ : Measure Ω) {s : Set Ω}
    (hms : MeasurableSet s) (t : Set Ω) :
    condProb μ t s = (μ (s ∩ t)).toReal / (μ s).toReal := by
  rw [condProb_def, cond_apply hms, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]

/-- Complement rule `condProb μ tᶜ s = 1 - condProb μ t s` when `t` is measurable,
`μ` is finite, and `μ s ≠ 0`. -/
theorem condProb_compl (μ : Measure Ω) [IsFiniteMeasure μ] {s t : Set Ω}
    (hmt : MeasurableSet t) (hs : μ s ≠ 0) :
    condProb μ tᶜ s = 1 - condProb μ t s := by
  have : IsProbabilityMeasure μ[|s] := cond_isProbabilityMeasure hs
  have hadd : (μ[t | s]).toReal + (μ[tᶜ | s]).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      prob_add_prob_compl hmt, ENNReal.toReal_one]
  linarith [condProb_def μ t s, condProb_def μ tᶜ s]

end CondProb

section BayesAndOdds

/-- Odds $\mathrm{O}(p) = p / (1 - p)$ associated with a probability $p \in \mathbb{R}$. -/
noncomputable def odds (p : ℝ) : ℝ :=
  p / (1 - p)

@[simp]
theorem odds_apply (p : ℝ) : odds p = p / (1 - p) := by
  rfl

theorem odds_def (p : ℝ) : odds p = p / (1 - p) := by
  rfl

/-- Odds are strictly positive when `0 < p` and `p < 1`. -/
theorem odds_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < odds p :=
  div_pos hp0 (sub_pos.mpr hp1)

/-- Odds are non-zero when `0 < p` and `p < 1`. -/
theorem odds_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : odds p ≠ 0 :=
  (odds_pos hp0 hp1).ne'

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Universal Bayes' Theorem** (Equation (1a)):
for measurable data `D`, hypothesis `H`, and background `I` under a finite measure `μ` with
`μ (D ∩ I) ≠ 0` and `μ (H ∩ I) ≠ 0`,
$$\mathrm{P}(H \mid D \cap I) =
  \frac{\mathrm{P}(D \mid H \cap I)\,\mathrm{P}(H \mid I)}{\mathrm{P}(D \mid I)}.$$ -/
theorem bayesTheoremUniversal (μ : Measure Ω) [IsFiniteMeasure μ] {D H I : Set Ω}
    (hD : MeasurableSet D) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hDI : μ (D ∩ I) ≠ 0) (hHI : μ (H ∩ I) ≠ 0) :
    condProb μ H (D ∩ I) =
      condProb μ D (H ∩ I) * condProb μ H I / condProb μ D I := by
  have hI_ne : μ I ≠ 0 := fun h0 ↦ hHI (measure_mono_null Set.inter_subset_right h0)
  have hI_pos : 0 < (μ I).toReal := ENNReal.toReal_pos hI_ne (measure_ne_top μ I)
  have hHI_pos : 0 < (μ (H ∩ I)).toReal := ENNReal.toReal_pos hHI (measure_ne_top μ _)
  have hDI_pos : 0 < (μ (D ∩ I)).toReal := ENNReal.toReal_pos hDI (measure_ne_top μ _)
  rw [condProb_eq_div μ (hD.inter hI), condProb_eq_div μ (hH.inter hI),
    condProb_eq_div μ hI, condProb_eq_div μ hI]
  have hset1 : D ∩ I ∩ H = H ∩ I ∩ D := by ext x; simp [and_left_comm, and_comm]
  have hset2 : I ∩ H = H ∩ I := Set.inter_comm I H
  have hset3 : I ∩ D = D ∩ I := Set.inter_comm I D
  rw [hset1, hset2, hset3]
  field_simp [hI_pos.ne', hHI_pos.ne', hDI_pos.ne']

/-- **Law of total probability over an exhaustive hypothesis set** (Equation (2) and
denominator of Equation (1b)): if `ℋ : Finset ι` indexes measurable
hypotheses `H h` that are pairwise disjoint up to `μ[|I]`-null sets and cover `Set.univ`
`μ[|I]`-almost surely, then
$$\mathrm{P}(D \mid I) =
  \sum_{h' \in \mathscr{H}} \mathrm{P}(D \mid H_{h'} \cap I)\,\mathrm{P}(H_{h'} \mid I).$$ -/
theorem lawOfTotalProbabilityExhaustive {ι : Type*}
    (μ : Measure Ω) [IsFiniteMeasure μ] {D I : Set Ω}
    (hD : MeasurableSet D) (hI : MeasurableSet I) (hI_ne : μ I ≠ 0)
    (ℋ : Finset ι) (H : ι → Set Ω)
    (hH_meas : ∀ h ∈ ℋ, MeasurableSet (H h))
    (hH_disj : ∀ h₁ ∈ ℋ, ∀ h₂ ∈ ℋ, h₁ ≠ h₂ → μ[H h₁ ∩ H h₂ | I] = 0)
    (hH_exh : μ[⋃ h ∈ ℋ, H h | I] = 1) :
    condProb μ D I =
      ∑ h' ∈ ℋ, condProb μ D (H h' ∩ I) * condProb μ (H h') I := by
  classical
  have : IsProbabilityMeasure μ[|I] := cond_isProbabilityMeasure hI_ne
  have hterm : ∀ h' ∈ ℋ,
      condProb μ D (H h' ∩ I) * condProb μ (H h') I = (μ[D ∩ H h' | I]).toReal := by
    intro h' hh'
    by_cases hHh' : μ (H h' ∩ I) = 0
    · have hsub1 : I ∩ H h' ⊆ H h' ∩ I := by rw [Set.inter_comm]
      have hsub2 : I ∩ (D ∩ H h') ⊆ H h' ∩ I := fun x hx ↦ ⟨hx.2.2, hx.1⟩
      have h1 : condProb μ (H h') I = 0 := by
        rw [condProb_def, cond_apply hI, measure_mono_null hsub1 hHh', mul_zero,
          ENNReal.toReal_zero]
      have h2 : (μ[D ∩ H h' | I]).toReal = 0 := by
        rw [cond_apply hI, measure_mono_null hsub2 hHh', mul_zero, ENNReal.toReal_zero]
      rw [h1, mul_zero, h2]
    · have hI_pos : 0 < (μ I).toReal := ENNReal.toReal_pos hI_ne (measure_ne_top μ I)
      have hH_pos : 0 < (μ (H h' ∩ I)).toReal :=
        ENNReal.toReal_pos hHh' (measure_ne_top μ _)
      rw [condProb_eq_div μ ((hH_meas h' hh').inter hI), condProb_eq_div μ hI,
        cond_apply hI, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
      have hset1 : H h' ∩ I ∩ D = I ∩ (D ∩ H h') := by ext x; simp [and_left_comm, and_comm]
      have hset2 : I ∩ H h' = H h' ∩ I := Set.inter_comm I (H h')
      rw [hset1, hset2]
      field_simp [hI_pos.ne', hH_pos.ne']
  rw [Finset.sum_congr rfl hterm]
  have hsum_enn :
      ∑ h' ∈ ℋ, μ[D ∩ H h' | I] = μ[D ∩ ⋃ h' ∈ ℋ, H h' | I] := by
    have hdisj' : ∀ h₁ ∈ ℋ, ∀ h₂ ∈ ℋ, h₁ ≠ h₂ →
        AEDisjoint μ[|I] (D ∩ H h₁) (D ∩ H h₂) := by
      intro h₁ hh₁ h₂ hh₂ hne
      rw [AEDisjoint]
      have hsub : (D ∩ H h₁) ∩ (D ∩ H h₂) ⊆ H h₁ ∩ H h₂ :=
        fun x hx ↦ ⟨hx.1.2, hx.2.2⟩
      exact measure_mono_null hsub (hH_disj h₁ hh₁ h₂ hh₂ hne)
    have hmeas' : ∀ h' ∈ ℋ, MeasurableSet (D ∩ H h') :=
      fun h' hh' ↦ hD.inter (hH_meas h' hh')
    rw [← measure_biUnion_finset₀ hdisj' (fun h' hh' ↦ (hmeas' h' hh').nullMeasurableSet)]
    congr 1
    ext x
    simp
  have hfull : μ[D ∩ ⋃ h' ∈ ℋ, H h' | I] = μ[D | I] := by
    apply measure_congr
    have hae : ∀ᵐ x ∂μ[|I], x ∈ ⋃ h' ∈ ℋ, H h' := by
      rw [ae_iff]
      have hcompl : μ[|I] ((⋃ h' ∈ ℋ, H h')ᶜ) = 0 := by
        rw [prob_compl_eq_zero_iff (Finset.measurableSet_biUnion ℋ hH_meas)]
        exact hH_exh
      exact hcompl
    filter_upwards [hae] with x hx
    simp [hx]
  rw [← ENNReal.toReal_sum (fun h' _ ↦ measure_ne_top _ _), hsum_enn, hfull, condProb_def]

/-- **Bayes' Theorem over a mutually exclusive and exhaustive hypothesis set**
(Equation (1b)):
$$\mathrm{P}(H_h \mid D \cap I) =
  \frac{\mathrm{P}(D \mid H_h \cap I)\,\mathrm{P}(H_h \mid I)}
       {\sum_{h' \in \mathscr{H}} \mathrm{P}(D \mid H_{h'} \cap I)\,\mathrm{P}(H_{h'} \mid I)}.$$ -/
theorem bayesTheoremExhaustive {ι : Type*}
    (μ : Measure Ω) [IsFiniteMeasure μ] {D I : Set Ω}
    (hD : MeasurableSet D) (hI : MeasurableSet I)
    (ℋ : Finset ι) (H : ι → Set Ω) {h : ι} (hh : h ∈ ℋ)
    (hH_meas : ∀ h' ∈ ℋ, MeasurableSet (H h'))
    (hH_disj : ∀ h₁ ∈ ℋ, ∀ h₂ ∈ ℋ, h₁ ≠ h₂ → μ[H h₁ ∩ H h₂ | I] = 0)
    (hH_exh : μ[⋃ h' ∈ ℋ, H h' | I] = 1)
    (hDI : μ (D ∩ I) ≠ 0) (hHI : μ (H h ∩ I) ≠ 0) :
    condProb μ (H h) (D ∩ I) =
      condProb μ D (H h ∩ I) * condProb μ (H h) I /
        ∑ h' ∈ ℋ, condProb μ D (H h' ∩ I) * condProb μ (H h') I := by
  have hI_ne : μ I ≠ 0 := fun h0 ↦ hHI (measure_mono_null Set.inter_subset_right h0)
  rw [bayesTheoremUniversal μ hD (hH_meas h hh) hI hDI hHI,
    lawOfTotalProbabilityExhaustive μ hD hI hI_ne ℋ H hH_meas hH_disj hH_exh]

/-- **Binary hypothesis comparison ratio** (Section 1, lines 803–806): the marginal probability
$\mathrm{P}(D \mid I)$ cancels out when comparing two hypotheses $H_h$ and $H_{h'}$:
$$\frac{\mathrm{P}(H_h \mid D \cap I)}{\mathrm{P}(H_{h'} \mid D \cap I)} =
  \frac{\mathrm{P}(D \mid H_h \cap I)\,\mathrm{P}(H_h \mid I)}
       {\mathrm{P}(D \mid H_{h'} \cap I)\,\mathrm{P}(H_{h'} \mid I)}.$$ -/
theorem posteriorRatio_eq_likelihoodRatio_mul_priorRatio
    (μ : Measure Ω) [IsFiniteMeasure μ] {D H₁ H₂ I : Set Ω}
    (hD : MeasurableSet D) (hH₁ : MeasurableSet H₁) (hH₂ : MeasurableSet H₂)
    (hI : MeasurableSet I)
    (hDI : μ (D ∩ I) ≠ 0) (hH₁I : μ (H₁ ∩ I) ≠ 0) (hH₂I : μ (H₂ ∩ I) ≠ 0)
    (hDH₂I : μ (D ∩ H₂ ∩ I) ≠ 0) :
    condProb μ H₁ (D ∩ I) / condProb μ H₂ (D ∩ I) =
      (condProb μ D (H₁ ∩ I) * condProb μ H₁ I) /
        (condProb μ D (H₂ ∩ I) * condProb μ H₂ I) := by
  have hI_ne : μ I ≠ 0 := fun h0 ↦ hH₁I (measure_mono_null Set.inter_subset_right h0)
  rw [bayesTheoremUniversal μ hD hH₁ hI hDI hH₁I,
    bayesTheoremUniversal μ hD hH₂ hI hDI hH₂I]
  have hDI_pos : 0 < condProb μ D I := condProb_pos μ hI (by rwa [Set.inter_comm])
  have hDH₂I_pos : 0 < condProb μ D (H₂ ∩ I) := by
    refine condProb_pos μ (hH₂.inter hI) ?_
    have hset : H₂ ∩ I ∩ D = D ∩ H₂ ∩ I := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rwa [hset]
  have hH₂I_pos : 0 < condProb μ H₂ I := condProb_pos μ hI (by rwa [Set.inter_comm])
  field_simp [hDI_pos.ne', hDH₂I_pos.ne', hH₂I_pos.ne']

/-- **Non-relative Bayes factor as an odds ratio** (Equation (4), first equality):
for any hypothesis $H_h$,
$$\frac{\mathrm{P}(D \mid H_h \cap I)}{\mathrm{P}(D \mid H_h^c \cap I)} =
  \frac{\mathrm{O}(\mathrm{P}(H_h \mid D \cap I))}{\mathrm{O}(\mathrm{P}(H_h \mid I))}.$$ -/
theorem nonRelativeBayesFactor_eq_oddsRatio
    (μ : Measure Ω) [IsFiniteMeasure μ] {D H I : Set Ω}
    (hD : MeasurableSet D) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hDHI : μ (D ∩ H ∩ I) ≠ 0) (hDHcI : μ (D ∩ Hᶜ ∩ I) ≠ 0) :
    condProb μ D (H ∩ I) / condProb μ D (Hᶜ ∩ I) =
      odds (condProb μ H (D ∩ I)) / odds (condProb μ H I) := by
  have hsubDI : D ∩ H ∩ I ⊆ D ∩ I := fun x hx ↦ ⟨hx.1.1, hx.2⟩
  have hsubHI : D ∩ H ∩ I ⊆ H ∩ I := fun x hx ↦ ⟨hx.1.2, hx.2⟩
  have hsubHcI : D ∩ Hᶜ ∩ I ⊆ Hᶜ ∩ I := fun x hx ↦ ⟨hx.1.2, hx.2⟩
  have hDI : μ (D ∩ I) ≠ 0 := fun h0 ↦ hDHI (measure_mono_null hsubDI h0)
  have hHI : μ (H ∩ I) ≠ 0 := fun h0 ↦ hDHI (measure_mono_null hsubHI h0)
  have hHcI : μ (Hᶜ ∩ I) ≠ 0 := fun h0 ↦ hDHcI (measure_mono_null hsubHcI h0)
  have hI_ne : μ I ≠ 0 := fun h0 ↦ hHI (measure_mono_null Set.inter_subset_right h0)
  rw [odds_def, odds_def,
    ← condProb_compl μ hH hDI,
    ← condProb_compl μ hH hI_ne]
  have hratio := posteriorRatio_eq_likelihoodRatio_mul_priorRatio
    μ hD hH hH.compl hI hDI hHI hHcI hDHcI
  have h1 : 0 < condProb μ D (Hᶜ ∩ I) := by
    refine condProb_pos μ (hH.compl.inter hI) ?_
    have hset : Hᶜ ∩ I ∩ D = D ∩ Hᶜ ∩ I := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rwa [hset]
  have h2 : 0 < condProb μ H I := condProb_pos μ hI (by rwa [Set.inter_comm])
  have h3 : 0 < condProb μ Hᶜ I := condProb_pos μ hI (by rwa [Set.inter_comm])
  have h4 : 0 < condProb μ Hᶜ (D ∩ I) := by
    refine condProb_pos μ (hD.inter hI) ?_
    have hset : D ∩ I ∩ Hᶜ = D ∩ Hᶜ ∩ I := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rwa [hset]
  have halg :
      condProb μ H (D ∩ I) / condProb μ Hᶜ (D ∩ I) / (condProb μ H I / condProb μ Hᶜ I) =
        (condProb μ H (D ∩ I) / condProb μ Hᶜ (D ∩ I)) *
          (condProb μ Hᶜ I / condProb μ H I) := by
    rw [div_div_eq_mul_div, mul_div_assoc]
  rw [halg, hratio]
  field_simp [h1.ne', h2.ne', h3.ne', h4.ne']

/-- **Non-relative Bayes factor expanded over competing hypotheses** (Equation (4),
second equality): under a finite mutually exclusive and exhaustive set of hypotheses `ℋ`,
$$\frac{\mathrm{P}(D \mid H_h \cap I)}{\mathrm{P}(D \mid H_h^c \cap I)} =
  \frac{\mathrm{P}(D \mid H_h \cap I)\,[1 - \mathrm{P}(H_h \mid I)]}
       {\sum_{h' \in \mathscr{H} \setminus \{h\}}
         \mathrm{P}(D \mid H_{h'} \cap I)\,\mathrm{P}(H_{h'} \mid I)}.$$ -/
theorem nonRelativeBayesFactor_eq_sum {ι : Type*} [DecidableEq ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] {D I : Set Ω}
    (hD : MeasurableSet D) (hI : MeasurableSet I)
    (ℋ : Finset ι) (H : ι → Set Ω) {h : ι} (hh : h ∈ ℋ)
    (hH_meas : ∀ h' ∈ ℋ, MeasurableSet (H h'))
    (hH_disj : ∀ h₁ ∈ ℋ, ∀ h₂ ∈ ℋ, h₁ ≠ h₂ → μ[H h₁ ∩ H h₂ | I] = 0)
    (hH_exh : μ[⋃ h' ∈ ℋ, H h' | I] = 1)
    (hDHI : μ (D ∩ H h ∩ I) ≠ 0) (hDHcI : μ (D ∩ (H h)ᶜ ∩ I) ≠ 0) :
    condProb μ D (H h ∩ I) / condProb μ D ((H h)ᶜ ∩ I) =
      condProb μ D (H h ∩ I) * (1 - condProb μ (H h) I) /
        ∑ h' ∈ ℋ.erase h, condProb μ D (H h' ∩ I) * condProb μ (H h') I := by
  have hsubHI : D ∩ H h ∩ I ⊆ H h ∩ I := fun x hx ↦ ⟨hx.1.2, hx.2⟩
  have hsubHcI : D ∩ (H h)ᶜ ∩ I ⊆ (H h)ᶜ ∩ I := fun x hx ↦ ⟨hx.1.2, hx.2⟩
  have hHI : μ (H h ∩ I) ≠ 0 := fun h0 ↦ hDHI (measure_mono_null hsubHI h0)
  have hHcI : μ ((H h)ᶜ ∩ I) ≠ 0 := fun h0 ↦ hDHcI (measure_mono_null hsubHcI h0)
  have hI_ne : μ I ≠ 0 := fun h0 ↦ hHI (measure_mono_null Set.inter_subset_right h0)
  have htot := lawOfTotalProbabilityExhaustive μ hD hI hI_ne ℋ H hH_meas hH_disj hH_exh
  rw [← Finset.add_sum_erase ℋ _ hh] at htot
  have hbin : condProb μ D I =
      condProb μ D (H h ∩ I) * condProb μ (H h) I +
        condProb μ D ((H h)ᶜ ∩ I) * condProb μ (H h)ᶜ I := by
    have : IsProbabilityMeasure μ[|I] := cond_isProbabilityMeasure hI_ne
    have hbin_exh : μ[⋃ b ∈ ({true, false} : Finset Bool), bif b then H h else (H h)ᶜ | I] = 1 := by
      have hunion :
          (⋃ b ∈ ({true, false} : Finset Bool), bif b then H h else (H h)ᶜ) = Set.univ := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
          Set.mem_univ, iff_true]
        by_cases hx : x ∈ H h
        · exact ⟨true, Or.inl rfl, by simp [hx]⟩
        · exact ⟨false, Or.inr rfl, by simp [hx]⟩
      rw [hunion, measure_univ]
    have hbin_disj : ∀ b₁ ∈ ({true, false} : Finset Bool),
        ∀ b₂ ∈ ({true, false} : Finset Bool), b₁ ≠ b₂ →
          μ[(bif b₁ then H h else (H h)ᶜ) ∩ (bif b₂ then H h else (H h)ᶜ) | I] = 0 := by
      intro b₁ _ b₂ _ hne
      cases b₁ <;> cases b₂ <;> simp at hne ⊢
    have hbin_meas : ∀ b ∈ ({true, false} : Finset Bool),
        MeasurableSet (bif b then H h else (H h)ᶜ) := by
      intro b _; cases b <;> simp [hH_meas h hh, (hH_meas h hh).compl]
    have htot2 := lawOfTotalProbabilityExhaustive μ hD hI hI_ne
      ({true, false} : Finset Bool) (fun b ↦ bif b then H h else (H h)ᶜ)
      hbin_meas hbin_disj hbin_exh
    simpa using htot2
  have hsum_eq :
      ∑ h' ∈ ℋ.erase h, condProb μ D (H h' ∩ I) * condProb μ (H h') I =
        condProb μ D ((H h)ᶜ ∩ I) * (1 - condProb μ (H h) I) := by
    rw [← condProb_compl μ (hH_meas h hh) hI_ne]
    linarith
  rw [hsum_eq]
  have h1 : 0 < condProb μ D ((H h)ᶜ ∩ I) := by
    refine condProb_pos μ ((hH_meas h hh).compl.inter hI) ?_
    have hset : (H h)ᶜ ∩ I ∩ D = D ∩ (H h)ᶜ ∩ I := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rwa [hset]
  have h2 : 0 < 1 - condProb μ (H h) I := by
    rw [← condProb_compl μ (hH_meas h hh) hI_ne]
    exact condProb_pos μ hI (by rwa [Set.inter_comm])
  field_simp [h1.ne', h2.ne']

end BayesAndOdds

end Papers.arxiv_1908_08741
