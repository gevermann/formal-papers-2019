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

public import PaperLib.Statistics.Survival.CompetingRisks
public import PaperLib.Statistics.Survival.KaplanMeier.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

/-!
# Classical Two-Sample Survival Tests Under Right Censoring

Formalization of Section 3 (`\section{Previous research}`: directional weighted log-rank tests and
Schumacher omnibus Kolmogorov–Smirnov and Cramér–von Mises tests under right censoring) of Marcos
Matabuena, *"Energy distance and kernel mean embedding for two sample survival test"*,
`arXiv:1901.00833v1`, proved in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1901_00833.maxObsTime`, `Papers.arxiv_1901_00833.minGroupMaxObsTime`,
  `Papers.arxiv_1901_00833.cumHazardDiff`, `Papers.arxiv_1901_00833.empiricalCumHazardDiff`:
  group horizons, population cumulative-hazard difference, and Nelson–Aalen cumulative-hazard
  difference, with two-sample null and alternative hypothesis equivalences
  (`cdf_eq_iff_cumHazardDiff_eq_zero`, `measure_eq_iff_forall_pos_cumHazardDiff_eq_zero`,
  `measure_ne_iff_exists_pos_cumHazardDiff_ne_zero`).
- `Papers.arxiv_1901_00833.pooledTime`, `Papers.arxiv_1901_00833.pooledInd`,
  `Papers.arxiv_1901_00833.logRankExpected1`, `Papers.arxiv_1901_00833.logRankVar1`,
  `Papers.arxiv_1901_00833.weightedLogRankStat`: pooled counting processes, hypergeometric
  conditional mean and variance (`TauCeti.Probability.hypergeometricMeasure`), and the weighted
  log-rank family (`mantelHaenszelLogRankStat`, `gehanWilcoxonStat`, `taroneWareStat`,
  `petoPetoStat`, `flemingHarringtonStat`).
- `Papers.arxiv_1901_00833.schumacherGroupVar`, `Papers.arxiv_1901_00833.schumacherPooledVar`,
  `Papers.arxiv_1901_00833.schumacherTransfVar`, `Papers.arxiv_1901_00833.schumacherKS`,
  `Papers.arxiv_1901_00833.schumacherKS0`, `Papers.arxiv_1901_00833.schumacherCM`,
  `Papers.arxiv_1901_00833.schumacherCM0`: Schumacher (1984) omnibus Kolmogorov–Smirnov and
  Cramér–von Mises two-sample statistics.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 3,
lines 284–625):

- Right-censored setup, group horizons $\tau_0, \tau_1, \tau$, and cumulative-hazard reformulation
  of Equations (1) and (3) (lines 286–306, 535–544): `eventIndicator_eq_true_iff_censoredTime_eq`,
  `maxObsTime`, `minGroupMaxObsTime`, `cumHazardDiff`, `cumHazardDiff_eq_neg_log_add_log`,
  `cdf_eq_iff_cumHazardDiff_eq_zero`, `measure_eq_iff_forall_pos_cumHazardDiff_eq_zero`,
  `measure_ne_iff_exists_pos_cumHazardDiff_ne_zero`, `empiricalCumHazardDiff`.
- Section 3.1 directional weighted log-rank family and Equation (2) (lines 309–453): `pooledTime`,
  `pooledInd`, `atRiskCount_pooledTime`, `eventCountAt_pooledTime`, `logRankExpected1`,
  `logRankVar1`, `integral_hypergeometricMeasure_pooled_eq_logRankExpected1`,
  `variance_hypergeometricMeasure_pooled_eq_logRankVar1`,
  `variance_weighted_centered_hypergeometricMeasure_pooled`, `weightedLogRankStat`,
  `mantelHaenszelLogRankStat`, `gehanWilcoxonStat`, `taroneWareStat`, `petoPetoStat`,
  `flemingHarringtonStat`, `flemingHarringtonStat_zero_zero`.
- Section 3.2 Schumacher (1984) omnibus tests and Equations (4)–(5) (lines 527–625):
  `schumacherGroupVar`, `schumacherGroupVar_eq_sum_filter`, `schumacherPooledVar`,
  `schumacherTransfVar`, `schumacherWeight`, `schumacherWeight0`, `schumacherGrid`,
  `bddAbove_image_schumacherKS`, `bddAbove_image_schumacherKS0`, `schumacherKS`, `schumacherKS0`,
  `schumacherCM`, `schumacherCM0`.

## Formalization notes

- Section 3.1 (`arXiv:1901.00833v1`, `document.tex`, line 346): the conditional hypergeometric
  expectation is printed as $E(d_{1j}) = \frac{d_{1j}}{Y_j} Y_{1j}$ with group-1 failures $d_{1j}$
  in place of pooled failures $d_j$; `logRankExpected1` formalizes $\frac{d_j}{Y_j} Y_{1j}$, while
  `errata_line346_literal_ne_hypergeometricMean` and
  `exists_continuous_posProb_line346_literal_ne_hypergeometricMean` exhibit both a deterministic
  sample witness and a positive-probability event under continuous $\mathrm{Exp}(1)$ lifetime and
  censoring laws with finite second moments on which the two expressions differ.
- Section 3.1 (`arXiv:1901.00833v1`, `document.tex`, line 437): the Fleming–Harrington weight in
  Section 3.1 is printed as $\hat{S}(t_{j-1})^\rho (1 - \hat{S}(t_{k-1}))^\gamma$ with subscript
  $t_{k-1}$ in the second factor in place of $t_{j-1}$; `flemingHarringtonStat` uses the
  predictable pooled Kaplan–Meier left limit `leftLim (kaplanMeier ...) u` in both factors.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### 1. Two-sample right-censored setup and cumulative-hazard hypothesis equivalence -/

section TwoSampleSetup

/-- Uncensored indicator equivalence
$\delta(\omega) = \mathrm{true} \iff \min(T, C)(\omega) = T(\omega)$. -/
theorem eventIndicator_eq_true_iff_censoredTime_eq {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) :
    eventIndicator T C ω = true ↔ censoredTime T C ω = T ω := by
  rw [eventIndicator_eq_true_iff, censoredTime_apply, min_eq_left_iff]

/-- Maximum observed time $\tau_j = \max_{1 \le i \le n} X_i$ of a nonempty finite group sample. -/
noncomputable def maxObsTime {n : ℕ} [NeZero n] (X : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty X
theorem maxObsTime_def {n : ℕ} [NeZero n] (X : Fin n → ℝ) :
    maxObsTime X = Finset.univ.sup' Finset.univ_nonempty X := by rfl
/-- Every observation in the sample is bounded above by `maxObsTime X`. -/
theorem le_maxObsTime {n : ℕ} [NeZero n] (X : Fin n → ℝ) (i : Fin n) : X i ≤ maxObsTime X :=
  Finset.le_sup' X (Finset.mem_univ i)
@[simp, grind =] theorem maxObsTime_le_iff {n : ℕ} [NeZero n] {X : Fin n → ℝ} {b : ℝ} :
    maxObsTime X ≤ b ↔ ∀ i, X i ≤ b := by rw [maxObsTime_def, Finset.sup'_le_iff]; simp
/-- Some sample index attains `maxObsTime X`. -/
theorem exists_eq_maxObsTime {n : ℕ} [NeZero n] (X : Fin n → ℝ) :
    ∃ i : Fin n, X i = maxObsTime X := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X; exact ⟨i, hi.symm⟩

/-- Joint comparison horizon $\tau = \min(\tau_0, \tau_1)$ of two nonempty group samples. -/
noncomputable def minGroupMaxObsTime {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) : ℝ := min (maxObsTime X₀) (maxObsTime X₁)
theorem minGroupMaxObsTime_def {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    minGroupMaxObsTime X₀ X₁ = min (maxObsTime X₀) (maxObsTime X₁) := by rfl
/-- Symmetry of `minGroupMaxObsTime` in the two group samples. -/
theorem minGroupMaxObsTime_comm {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    minGroupMaxObsTime X₀ X₁ = minGroupMaxObsTime X₁ X₀ := min_comm _ _
/-- Nonnegativity of `minGroupMaxObsTime` when all observed times in both groups are nonnegative. -/
theorem minGroupMaxObsTime_nonneg {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {X₀ : Fin n₀ → ℝ} {X₁ : Fin n₁ → ℝ} (h₀ : ∀ i, 0 ≤ X₀ i) (h₁ : ∀ j, 0 ≤ X₁ j) :
    0 ≤ minGroupMaxObsTime X₀ X₁ :=
  le_min ((h₀ ⟨0, NeZero.pos n₀⟩).trans (le_maxObsTime X₀ _))
    ((h₁ ⟨0, NeZero.pos n₁⟩).trans (le_maxObsTime X₁ _))
/-- Up to `minGroupMaxObsTime X₀ X₁`, both groups retain at least one subject at risk. -/
theorem one_le_atRiskCount_of_le_minGroupMaxObsTime {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {X₀ : Fin n₀ → ℝ} {X₁ : Fin n₁ → ℝ} {t : ℝ} (ht : t ≤ minGroupMaxObsTime X₀ X₁) :
    1 ≤ atRiskCount X₀ t ∧ 1 ≤ atRiskCount X₁ t := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxObsTime X₀; obtain ⟨i₁, hi₁⟩ := exists_eq_maxObsTime X₁
  rw [minGroupMaxObsTime_def] at ht; refine ⟨?_, ?_⟩ <;> rw [atRiskCount_def]
  · exact Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (ht.trans (min_le_left _ _)).trans hi₀.symm.le⟩⟩
  · exact Finset.one_le_card.mpr ⟨i₁, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (ht.trans (min_le_right _ _)).trans hi₁.symm.le⟩⟩

/-- Population cumulative-hazard difference $\epsilon(t) = \Lambda_1(t) - \Lambda_0(t)$. -/
noncomputable def cumHazardDiff (P₀ P₁ : Measure ℝ) (t : ℝ) : ℝ :=
  cumHazardFun P₁ t - cumHazardFun P₀ t
theorem cumHazardDiff_def (P₀ P₁ : Measure ℝ) (t : ℝ) :
    cumHazardDiff P₀ P₁ t = cumHazardFun P₁ t - cumHazardFun P₀ t := by rfl
@[simp, grind =] theorem cumHazardDiff_self (P : Measure ℝ) (t : ℝ) : cumHazardDiff P P t = 0 :=
  sub_self _
/-- Skew-symmetry of `cumHazardDiff` under swapping the two populations. -/
theorem cumHazardDiff_antisymm (P₀ P₁ : Measure ℝ) (t : ℝ) :
    cumHazardDiff P₁ P₀ t = -cumHazardDiff P₀ P₁ t := (neg_sub _ _).symm

/-- Logarithmic survival representation $\epsilon(t) = -\log S_1(t) + \log S_0(t)$ wherever both
survival probabilities are strictly positive. -/
theorem cumHazardDiff_eq_neg_log_add_log {P₀ P₁ : Measure ℝ} {t : ℝ}
    (h₀ : 0 < survivalFun P₀ t) (h₁ : 0 < survivalFun P₁ t) :
    cumHazardDiff P₀ P₁ t = -Real.log (survivalFun P₁ t) + Real.log (survivalFun P₀ t) := by
  have e₀ := congrArg Real.log (survivalFun_eq_exp_neg_cumHazardFun h₀)
  have e₁ := congrArg Real.log (survivalFun_eq_exp_neg_cumHazardFun h₁)
  rw [Real.log_exp] at e₀ e₁; rw [cumHazardDiff_def]; linarith

/-- Pointwise equivalence between CDF equality and vanishing cumulative-hazard difference at any
point of strictly positive survival for both measures. -/
theorem cdf_eq_iff_cumHazardDiff_eq_zero {P₀ P₁ : Measure ℝ} {t : ℝ}
    (h₀ : 0 < survivalFun P₀ t) (h₁ : 0 < survivalFun P₁ t) :
    cdf P₀ t = cdf P₁ t ↔ cumHazardDiff P₀ P₁ t = 0 := by
  have hs₀ := survivalFun_eq_exp_neg_cumHazardFun h₀
  have hs₁ := survivalFun_eq_exp_neg_cumHazardFun h₁
  have hiff : cdf P₀ t = cdf P₁ t ↔ survivalFun P₀ t = survivalFun P₁ t := by
    rw [survivalFun_def, survivalFun_def]; exact ⟨fun h ↦ by rw [h], fun h ↦ by linarith⟩
  rw [hiff, hs₀, hs₁, Real.exp_injective.eq_iff, cumHazardDiff_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Two-sample null-hypothesis equivalence: for probability laws $P_0, P_1$ concentrated on
$(0, \infty)$ with strictly positive survival on $(0, \infty)$, $P_0 = P_1$ holds if and only if
$\epsilon(t) = 0$ for every $t > 0$. -/
theorem measure_eq_iff_forall_pos_cumHazardDiff_eq_zero {P₀ P₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hsupp₀ : P₀ (Set.Iic 0) = 0) (hsupp₁ : P₁ (Set.Iic 0) = 0)
    (hpos₀ : ∀ t > 0, 0 < survivalFun P₀ t) (hpos₁ : ∀ t > 0, 0 < survivalFun P₁ t) :
    P₀ = P₁ ↔ ∀ t > 0, cumHazardDiff P₀ P₁ t = 0 := by
  refine ⟨by rintro rfl _ _; exact cumHazardDiff_self P₀ _, fun h ↦ ?_⟩
  refine (Measure.cdf_eq_iff P₀ P₁).mp (StieltjesFunction.ext fun t ↦ ?_)
  rcases le_or_gt t 0 with ht | ht
  · have h₀ : P₀ (Set.Iic t) = 0 := measure_mono_null (Set.Iic_subset_Iic.mpr ht) hsupp₀
    have h₁ : P₁ (Set.Iic t) = 0 := measure_mono_null (Set.Iic_subset_Iic.mpr ht) hsupp₁
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, h₀, h₁]
  · exact (cdf_eq_iff_cumHazardDiff_eq_zero (hpos₀ t ht) (hpos₁ t ht)).mpr (h t ht)

/-- Two-sample alternative-hypothesis equivalence: for probability laws $P_0, P_1$ concentrated on
$(0, \infty)$ with strictly positive survival on $(0, \infty)$, $P_0 \ne P_1$ holds if and only if
$\epsilon(t) \ne 0$ for some $t > 0$. -/
theorem measure_ne_iff_exists_pos_cumHazardDiff_ne_zero {P₀ P₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hsupp₀ : P₀ (Set.Iic 0) = 0) (hsupp₁ : P₁ (Set.Iic 0) = 0)
    (hpos₀ : ∀ t > 0, 0 < survivalFun P₀ t) (hpos₁ : ∀ t > 0, 0 < survivalFun P₁ t) :
    P₀ ≠ P₁ ↔ ∃ t > 0, cumHazardDiff P₀ P₁ t ≠ 0 := by
  rw [ne_eq, measure_eq_iff_forall_pos_cumHazardDiff_eq_zero hsupp₀ hsupp₁ hpos₀ hpos₁]
  push Not; rfl

/-- Empirical Nelson–Aalen cumulative-hazard difference
$\hat{\epsilon}(t) = \hat{\Lambda}_1(t) - \hat{\Lambda}_0(t)$. -/
noncomputable def empiricalCumHazardDiff {n₀ n₁ : ℕ}
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) (t : ℝ) : ℝ :=
  nelsonAalen X₁ δ₁ t - nelsonAalen X₀ δ₀ t
theorem empiricalCumHazardDiff_def {n₀ n₁ : ℕ}
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) (t : ℝ) :
    empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ t = nelsonAalen X₁ δ₁ t - nelsonAalen X₀ δ₀ t := by rfl
@[simp, grind =] theorem empiricalCumHazardDiff_self {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool)
    (t : ℝ) : empiricalCumHazardDiff X δ X δ t = 0 := sub_self _
/-- Right-continuity of `empiricalCumHazardDiff` at every time $t \in \mathbb{R}$. -/
theorem rightContinuous_empiricalCumHazardDiff {n₀ n₁ : ℕ}
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) (t : ℝ) :
    ContinuousWithinAt (empiricalCumHazardDiff X₀ δ₀ X₁ δ₁) (Set.Ici t) t :=
  (rightContinuous_nelsonAalen X₁ δ₁ t).sub (rightContinuous_nelsonAalen X₀ δ₀ t)

end TwoSampleSetup

/-! ### 2. Directional tests: pooled counting processes and weighted log-rank family -/

section WeightedLogRank
variable {n₀ n₁ : ℕ}

/-- Pooled observed-time vector on `Fin n₀ ⊕ Fin n₁` combining groups `0` and `1`. -/
def pooledTime (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) : Fin n₀ ⊕ Fin n₁ → ℝ := Sum.elim X₀ X₁
theorem pooledTime_def (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) :
    pooledTime X₀ X₁ = Sum.elim X₀ X₁ := by rfl
@[simp, grind =] theorem pooledTime_inl (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) (i : Fin n₀) :
    pooledTime X₀ X₁ (Sum.inl i) = X₀ i := by rfl
@[simp, grind =] theorem pooledTime_inr (X₀ : Fin n₀ → ℝ) (X₁ : Fin n₁ → ℝ) (j : Fin n₁) :
    pooledTime X₀ X₁ (Sum.inr j) = X₁ j := by rfl

/-- Pooled uncensored-indicator vector on `Fin n₀ ⊕ Fin n₁` combining groups `0` and `1`. -/
def pooledInd (δ₀ : Fin n₀ → Bool) (δ₁ : Fin n₁ → Bool) : Fin n₀ ⊕ Fin n₁ → Bool := Sum.elim δ₀ δ₁
theorem pooledInd_def (δ₀ : Fin n₀ → Bool) (δ₁ : Fin n₁ → Bool) :
    pooledInd δ₀ δ₁ = Sum.elim δ₀ δ₁ := by rfl
@[simp, grind =] theorem pooledInd_inl (δ₀ : Fin n₀ → Bool) (δ₁ : Fin n₁ → Bool) (i : Fin n₀) :
    pooledInd δ₀ δ₁ (Sum.inl i) = δ₀ i := by rfl
@[simp, grind =] theorem pooledInd_inr (δ₀ : Fin n₀ → Bool) (δ₁ : Fin n₁ → Bool) (j : Fin n₁) :
    pooledInd δ₀ δ₁ (Sum.inr j) = δ₁ j := by rfl

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun a ↦ p (Sum.inl a)).card +
        (Finset.univ.filter fun b ↦ p (Sum.inr b)).card := by
  classical
  have huniv : (Finset.univ : Finset (α ⊕ β)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x; cases x <;> simp
  have hdisj : Disjoint ((Finset.univ.map Function.Embedding.inl).filter p)
      ((Finset.univ.map Function.Embedding.inr).filter p) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hx₁).1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hx₂).1 with ⟨_, _, h⟩; cases h
  rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
    Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]; rfl

section PooledMoments
variable (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool)

/-- Pooled at-risk count decomposition $Y(u) = Y_0(u) + Y_1(u)$. -/
@[simp, grind =] theorem atRiskCount_pooledTime (u : ℝ) :
    atRiskCount (pooledTime X₀ X₁) u = atRiskCount X₀ u + atRiskCount X₁ u := by
  rw [atRiskCount_def, atRiskCount_def, atRiskCount_def, card_filter_sum]; rfl
/-- Pooled failure-multiplicity decomposition $d(u) = d_0(u) + d_1(u)$. -/
@[simp, grind =] theorem eventCountAt_pooledTime (u : ℝ) :
    eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u =
      eventCountAt X₀ δ₀ u + eventCountAt X₁ δ₁ u := by
  rw [eventCountAt_def, eventCountAt_def, eventCountAt_def, card_filter_sum]; rfl
/-- The pooled failure-time set is the union of the two group failure-time sets. -/
theorem eventTimeFinset_pooledTime :
    eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) =
      eventTimeFinset X₀ δ₀ ∪ eventTimeFinset X₁ δ₁ := by
  ext u; simp [mem_eventTimeFinset_iff, Sum.exists]
/-- Group-1 at-risk count never exceeds the pooled at-risk count. -/
theorem atRiskCount_right_le_pooled (u : ℝ) :
    atRiskCount X₁ u ≤ atRiskCount (pooledTime X₀ X₁) u := by
  rw [atRiskCount_pooledTime]; exact Nat.le_add_left _ _

/-- Hypergeometric conditional expectation $E(d_1(u)) = d(u) Y_1(u) / Y(u)$ of Group-1 failures at
time $u$ under the null hypothesis. -/
noncomputable def logRankExpected1 (u : ℝ) : ℝ :=
  (eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u : ℝ) * (atRiskCount X₁ u : ℝ) /
    (atRiskCount (pooledTime X₀ X₁) u : ℝ)
theorem logRankExpected1_def (u : ℝ) :
    logRankExpected1 X₀ δ₀ X₁ δ₁ u =
      (eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u : ℝ) * (atRiskCount X₁ u : ℝ) /
        (atRiskCount (pooledTime X₀ X₁) u : ℝ) := by rfl

/-- Hypergeometric conditional variance
$\mathrm{Var}(d_1(u)) = d(u)(Y_1(u)/Y(u))(1 - Y_1(u)/Y(u))(Y(u) - d(u))/(Y(u) - 1)$ for $Y(u) > 1$
and $0$ for $Y(u) \le 1$. -/
noncomputable def logRankVar1 (u : ℝ) : ℝ :=
  let Y := atRiskCount (pooledTime X₀ X₁) u; let Y₁ := atRiskCount X₁ u
  let d := eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u
  if 1 < Y then (d : ℝ) * ((Y₁ : ℝ) / (Y : ℝ)) * (1 - (Y₁ : ℝ) / (Y : ℝ)) *
    (((Y : ℝ) - (d : ℝ)) / ((Y : ℝ) - 1)) else 0
theorem logRankVar1_def (u : ℝ) :
    logRankVar1 X₀ δ₀ X₁ δ₁ u =
      let Y := atRiskCount (pooledTime X₀ X₁) u; let Y₁ := atRiskCount X₁ u
      let d := eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u
      if 1 < Y then (d : ℝ) * ((Y₁ : ℝ) / (Y : ℝ)) * (1 - (Y₁ : ℝ) / (Y : ℝ)) *
        (((Y : ℝ) - (d : ℝ)) / ((Y : ℝ) - 1)) else 0 := by rfl

/-- At every time $u \in \mathbb{R}$, $(Y(u), Y_1(u), d(u))$ defines a valid hypergeometric law. -/
theorem isProbabilityMeasure_hypergeometricMeasure_pooled (u : ℝ) :
    IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure
      (atRiskCount (pooledTime X₀ X₁) u) (atRiskCount X₁ u)
      (eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u)) :=
  TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure
    (atRiskCount_right_le_pooled X₀ X₁ u)
    (eventCountAt_le_atRiskCount (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u)

/-- Exact identification of `logRankExpected1` with the expectation of the real-cast hypergeometric
law $\mathrm{Hypergeometric}(Y(u), Y_1(u), d(u))$. -/
theorem integral_hypergeometricMeasure_pooled_eq_logRankExpected1 (u : ℝ) :
    ∫ x, x ∂((TauCeti.Probability.hypergeometricMeasure
        (atRiskCount (pooledTime X₀ X₁) u) (atRiskCount X₁ u)
        (eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u)).map (Nat.cast : ℕ → ℝ)) =
      logRankExpected1 X₀ δ₀ X₁ δ₁ u :=
  TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure
    (atRiskCount_right_le_pooled X₀ X₁ u)
    (eventCountAt_le_atRiskCount (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u)

/-- Exact identification of `logRankVar1` with the variance of the real-cast hypergeometric law
$\mathrm{Hypergeometric}(Y(u), Y_1(u), d(u))$ at every time $u \in \mathbb{R}$. -/
theorem variance_hypergeometricMeasure_pooled_eq_logRankVar1 (u : ℝ) :
    variance id ((TauCeti.Probability.hypergeometricMeasure
        (atRiskCount (pooledTime X₀ X₁) u) (atRiskCount X₁ u)
        (eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u)).map (Nat.cast : ℕ → ℝ)) =
      logRankVar1 X₀ δ₀ X₁ δ₁ u := by
  have hK := atRiskCount_right_le_pooled X₀ X₁ u
  have hn := eventCountAt_le_atRiskCount (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u
  rw [TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hK hn, logRankVar1_def]
  dsimp only; set Y := atRiskCount (pooledTime X₀ X₁) u
  by_cases hY : 1 < Y
  · rw [ite_eq_left hY]
  · rw [ite_eq_right hY]; have hle : Y ≤ 1 := Nat.le_of_not_lt hY; interval_cases Y <;> simp

/-- The conditional hypergeometric variance `logRankVar1` is everywhere nonnegative. -/
theorem logRankVar1_nonneg (u : ℝ) : 0 ≤ logRankVar1 X₀ δ₀ X₁ δ₁ u := by
  rw [← variance_hypergeometricMeasure_pooled_eq_logRankVar1]; exact variance_nonneg _ _

end PooledMoments

/-- Variance of $\omega(u)(d_1 - E(d_1))$ under the null hypergeometric law equals
$\omega(u)^2 \,\mathrm{logRankVar1}(u)$. -/
theorem variance_weighted_centered_hypergeometricMeasure_pooled (ω : ℝ → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) (u : ℝ) :
    variance (fun x : ℝ ↦ ω u * (x - logRankExpected1 X₀ δ₀ X₁ δ₁ u))
        ((TauCeti.Probability.hypergeometricMeasure
          (atRiskCount (pooledTime X₀ X₁) u) (atRiskCount X₁ u)
          (eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u)).map (Nat.cast : ℕ → ℝ)) =
      (ω u) ^ 2 * logRankVar1 X₀ δ₀ X₁ δ₁ u := by
  let ν := TauCeti.Probability.hypergeometricMeasure (atRiskCount (pooledTime X₀ X₁) u)
    (atRiskCount X₁ u) (eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_hypergeometricMeasure_pooled X₀ δ₀ X₁ δ₁ u
  let _ : IsProbabilityMeasure (ν.map (Nat.cast : ℕ → ℝ)) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  change variance (fun x : ℝ ↦ ω u * (id x - logRankExpected1 X₀ δ₀ X₁ δ₁ u))
    (ν.map (Nat.cast : ℕ → ℝ)) = _
  rw [variance_const_mul, variance_sub_const aestronglyMeasurable_id,
    variance_hypergeometricMeasure_pooled_eq_logRankVar1]

private lemma literal_ne_logRankExpected1_of_lt {x₀ x₁ : ℝ} (hlt : x₀ < x₁) :
    let X₀ : Fin 1 → ℝ := fun _ ↦ x₀; let δ₀ : Fin 1 → Bool := fun _ ↦ true
    let X₁ : Fin 1 → ℝ := fun _ ↦ x₁; let δ₁ : Fin 1 → Bool := fun _ ↦ true
    x₀ ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) ∧
      ((eventCountAt X₁ δ₁ x₀ : ℝ) / (atRiskCount (pooledTime X₀ X₁) x₀ : ℝ)) *
          (atRiskCount X₁ x₀ : ℝ) ≠
        logRankExpected1 X₀ δ₀ X₁ δ₁ x₀ := by
  refine ⟨?_, ?_⟩
  · rw [eventTimeFinset_pooledTime, Finset.mem_union, mem_eventTimeFinset_iff]
    exact Or.inl ⟨0, rfl, rfl⟩
  · rw [logRankExpected1_def, atRiskCount_pooledTime, eventCountAt_pooledTime]
    have hY₀ : atRiskCount (fun _ : Fin 1 ↦ x₀) x₀ = 1 := by rw [atRiskCount_def]; simp
    have hY₁ : atRiskCount (fun _ : Fin 1 ↦ x₁) x₀ = 1 := by rw [atRiskCount_def]; simp [hlt.le]
    have hd₀ : eventCountAt (fun _ : Fin 1 ↦ x₀) (fun _ ↦ true) x₀ = 1 := by
      rw [eventCountAt_def]; simp
    have hd₁ : eventCountAt (fun _ : Fin 1 ↦ x₁) (fun _ ↦ true) x₀ = 0 := by
      rw [eventCountAt_def]; simp [hlt.ne']
    rw [hY₀, hY₁, hd₀, hd₁]; norm_num

/-- Deterministic discrepancy witness separating the literal ratio $(d_{1j} / Y_j) Y_{1j}$ from the
hypergeometric mean $(d_j / Y_j) Y_{1j}$: on the positive untied two-sample configuration
$X_0 = (1)$, $X_1 = (2)$ with uncensored indicators $\delta_0 = (\mathrm{true})$,
$\delta_1 = (\mathrm{true})$ at failure time $u = 1$, $(d_1(1) / Y(1)) Y_1(1) = 0 \ne 1 / 2$. -/
theorem errata_line346_literal_ne_hypergeometricMean :
    let X₀ : Fin 1 → ℝ := fun _ ↦ 1; let δ₀ : Fin 1 → Bool := fun _ ↦ true
    let X₁ : Fin 1 → ℝ := fun _ ↦ 2; let δ₁ : Fin 1 → Bool := fun _ ↦ true
    (∀ i, 0 < X₀ i) ∧ (∀ j, 0 < X₁ j) ∧ X₀ 0 ≠ X₁ 0 ∧
      (1 : ℝ) ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) ∧
      ((eventCountAt X₁ δ₁ 1 : ℝ) / (atRiskCount (pooledTime X₀ X₁) 1 : ℝ)) *
          (atRiskCount X₁ 1 : ℝ) ≠
        ∫ x, x ∂((TauCeti.Probability.hypergeometricMeasure
            (atRiskCount (pooledTime X₀ X₁) 1) (atRiskCount X₁ 1)
            (eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) 1)).map (Nat.cast : ℕ → ℝ)) := by
  obtain ⟨hmem, hne⟩ := literal_ne_logRankExpected1_of_lt one_lt_two
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, hmem, ?_⟩
  rwa [integral_hypergeometricMeasure_pooled_eq_logRankExpected1]

private lemma expMeasure_one_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < expMeasure 1 (Set.Ioo a b) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hIoc : expMeasure 1 (Set.Ioc a b) = expMeasure 1 (Set.Ioo a b) := by
    rw [← Set.Ioo_union_right hab,
      measure_union (Set.disjoint_singleton_right.mpr fun (h : b ∈ Set.Ioo a b) ↦ h.2.ne rfl)
        (measurableSet_singleton b), measure_singleton, add_zero]
  have hreal : 0 < (expMeasure 1).real (Set.Ioc a b) := by
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
    have hunion : (expMeasure 1).real (Set.Iic a) + (expMeasure 1).real (Set.Ioc a b) =
        (expMeasure 1).real (Set.Iic b) := by
      rw [← measureReal_union hdisj measurableSet_Ioc, Set.Iic_union_Ioc_eq_Iic hab.le]
    have hc_a : (expMeasure 1).real (Set.Iic a) = 1 - Real.exp (-a) := by
      rw [← cdf_eq_real, cdf_expMeasure_eq one_pos a, ite_eq_left ha, one_mul]
    have hc_b : (expMeasure 1).real (Set.Iic b) = 1 - Real.exp (-b) := by
      rw [← cdf_eq_real, cdf_expMeasure_eq one_pos b, ite_eq_left (ha.trans hab.le), one_mul]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]
  rw [← hIoc]
  exact pos_iff_ne_zero.mpr fun h0 ↦ hreal.ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])

/-- Probabilistic discrepancy witness under continuous positive-half-line lifetime and censoring
laws with finite second moments: under the null hypothesis with common lifetime law
$P = \mathrm{Exp}(1)$ and common censoring law $Q = \mathrm{Exp}(1)$ on the canonical product
probability space of two independent right-censored subjects ($n_0 = n_1 = 1$), the measurable
event on which $0 < X_{0,0}$, $0 < X_{1,0}$, $X_{0,0} < X_{1,0}$, $\delta_{0,0} = \mathrm{true}$,
$\delta_{1,0} = \mathrm{true}$, and the literal ratio $(d_1(X_{0,0}) / Y(X_{0,0})) Y_1(X_{0,0})$
strictly differs from `logRankExpected1` has strictly positive probability. -/
theorem exists_continuous_posProb_line346_literal_ne_hypergeometricMean :
    let P : Measure ℝ := expMeasure 1; let Q : Measure ℝ := expMeasure 1
    let μ : Measure (Fin 4 → ℝ) := Measure.pi ![P, Q, P, Q]
    let T₀ : Fin 1 → (Fin 4 → ℝ) → ℝ := fun _ ω ↦ ω 0
    let C₀ : Fin 1 → (Fin 4 → ℝ) → ℝ := fun _ ω ↦ ω 1
    let T₁ : Fin 1 → (Fin 4 → ℝ) → ℝ := fun _ ω ↦ ω 2
    let C₁ : Fin 1 → (Fin 4 → ℝ) → ℝ := fun _ ω ↦ ω 3
    let X₀ : (Fin 4 → ℝ) → Fin 1 → ℝ := fun ω i ↦ censoredTime (T₀ i) (C₀ i) ω
    let δ₀ : (Fin 4 → ℝ) → Fin 1 → Bool := fun ω i ↦ eventIndicator (T₀ i) (C₀ i) ω
    let X₁ : (Fin 4 → ℝ) → Fin 1 → ℝ := fun ω j ↦ censoredTime (T₁ j) (C₁ j) ω
    let δ₁ : (Fin 4 → ℝ) → Fin 1 → Bool := fun ω j ↦ eventIndicator (T₁ j) (C₁ j) ω
    let E : Set (Fin 4 → ℝ) :=
      {ω | 0 < X₀ ω 0 ∧ 0 < X₁ ω 0 ∧ X₀ ω 0 < X₁ ω 0 ∧ δ₀ ω 0 = true ∧ δ₁ ω 0 = true ∧
        X₀ ω 0 ∈ eventTimeFinset (pooledTime (X₀ ω) (X₁ ω)) (pooledInd (δ₀ ω) (δ₁ ω)) ∧
        ((eventCountAt (X₁ ω) (δ₁ ω) (X₀ ω 0) : ℝ) /
            (atRiskCount (pooledTime (X₀ ω) (X₁ ω)) (X₀ ω 0) : ℝ)) *
            (atRiskCount (X₁ ω) (X₀ ω 0) : ℝ) ≠
          logRankExpected1 (X₀ ω) (δ₀ ω) (X₁ ω) (δ₁ ω) (X₀ ω 0)}
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      NullSingletonClass P ∧ NullSingletonClass Q ∧
      P (Set.Iic 0) = 0 ∧ Q (Set.Iic 0) = 0 ∧
      Integrable (fun t : ℝ ↦ t ^ 2) P ∧ Integrable (fun t : ℝ ↦ t ^ 2) Q ∧
      IsProbabilityMeasure μ ∧ iIndepFun ![T₀ 0, C₀ 0, T₁ 0, C₁ 0] μ ∧
      HasLaw (T₀ 0) P μ ∧ HasLaw (C₀ 0) Q μ ∧ HasLaw (T₁ 0) P μ ∧ HasLaw (C₁ 0) Q μ ∧
      NullSingletonClass (μ.map fun ω ↦ X₀ ω 0) ∧ NullSingletonClass (μ.map fun ω ↦ X₁ ω 0) ∧
      MeasurableSet E ∧ 0 < μ E := by
  intro P Q μ T₀ C₀ T₁ C₁ X₀ δ₀ X₁ δ₁ E
  let hProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hfam : (![P, Q, P, Q] : Fin 4 → Measure ℝ) = fun _ ↦ expMeasure 1 := by
    ext k; fin_cases k <;> rfl
  have hμ_eq : μ = Measure.pi (fun _ : Fin 4 ↦ expMeasure 1) := by dsimp [μ]; rw [hfam]
  let _ : IsProbabilityMeasure μ := by rw [hμ_eq]; infer_instance
  have hsupp : expMeasure 1 (Set.Iic 0) = 0 := by
    rw [show Set.Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} by ext x; simp]
    exact ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (expMeasure 1) :=
    TauCeti.Probability.integrable_pow_expMeasure one_pos 2
  have hcoord : (![T₀ 0, C₀ 0, T₁ 0, C₁ 0] : Fin 4 → (Fin 4 → ℝ) → ℝ) = fun k ω ↦ ω k := by
    ext k ω; fin_cases k <;> rfl
  have hiIndep : iIndepFun (fun k (ω : Fin 4 → ℝ) ↦ ω k) μ := by
    rw [hμ_eq]; exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ k : Fin 4, HasLaw (fun ω : Fin 4 → ℝ ↦ ω k) (expMeasure 1) μ := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, by
      rw [hμ_eq]; exact (MeasureTheory.measurePreserving_eval _ k).map_eq⟩
  have hmin₀ : HasLaw (fun ω ↦ X₀ ω 0) (expMeasure (1 + 1)) μ := by
    simpa only [X₀, T₀, C₀, censoredTime_apply] using
      TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun one_pos one_pos
        (hiIndep.indepFun (by decide : (0 : Fin 4) ≠ 1)) (hlaw 0) (hlaw 1)
  have hmin₁ : HasLaw (fun ω ↦ X₁ ω 0) (expMeasure (1 + 1)) μ := by
    simpa only [X₁, T₁, C₁, censoredTime_apply] using
      TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun one_pos one_pos
        (hiIndep.indepFun (by decide : (2 : Fin 4) ≠ 3)) (hlaw 2) (hlaw 3)
  let A : Set (Fin 4 → ℝ) :=
    {ω | 0 < X₀ ω 0 ∧ 0 < X₁ ω 0 ∧ X₀ ω 0 < X₁ ω 0 ∧ δ₀ ω 0 = true ∧ δ₁ ω 0 = true}
  have hEA : E = A := by
    ext ω; simp only [E, A, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, fun h ↦ ?_⟩
    rcases h with ⟨hx₀, hx₁, hlt, hδ₀, hδ₁⟩
    have hX₀_fn : X₀ ω = fun _ ↦ X₀ ω 0 := funext fun i ↦ by fin_cases i; rfl
    have hX₁_fn : X₁ ω = fun _ ↦ X₁ ω 0 := funext fun j ↦ by fin_cases j; rfl
    have hδ₀_fn : δ₀ ω = fun _ ↦ true := funext fun i ↦ by fin_cases i; exact hδ₀
    have hδ₁_fn : δ₁ ω = fun _ ↦ true := funext fun j ↦ by fin_cases j; exact hδ₁
    obtain ⟨hmem, hne⟩ := literal_ne_logRankExpected1_of_lt hlt
    rw [← hX₀_fn, ← hX₁_fn] at hmem hne
    exact ⟨hx₀, hx₁, hlt, hδ₀, hδ₁, by rwa [hδ₀_fn, hδ₁_fn], by rwa [hδ₀_fn, hδ₁_fn]⟩
  have hmX₀ : Measurable fun ω ↦ X₀ ω 0 :=
    measurable_censoredTime (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hmX₁ : Measurable fun ω ↦ X₁ ω 0 :=
    measurable_censoredTime (measurable_pi_apply 2) (measurable_pi_apply 3)
  have hmδ₀ : Measurable fun ω ↦ δ₀ ω 0 :=
    measurable_eventIndicator (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hmδ₁ : Measurable fun ω ↦ δ₁ ω 0 :=
    measurable_eventIndicator (measurable_pi_apply 2) (measurable_pi_apply 3)
  have hmeasE : MeasurableSet E := by
    rw [hEA]
    exact (measurableSet_lt measurable_const hmX₀).inter <|
      (measurableSet_lt measurable_const hmX₁).inter <|
      (measurableSet_lt hmX₀ hmX₁).inter <|
      (measurableSet_eq_fun hmδ₀ measurable_const).inter
      (measurableSet_eq_fun hmδ₁ measurable_const)
  let S : Fin 4 → Set ℝ := ![Set.Ioo 0 1, Set.Ioi 1, Set.Ioo 1 2, Set.Ioi 2]
  have hsub : Set.univ.pi S ⊆ E := by
    rw [hEA]; intro ω hω
    have h0 : ω 0 ∈ Set.Ioo (0 : ℝ) 1 := hω 0 (Set.mem_univ _)
    have h1 : (1 : ℝ) < ω 1 := hω 1 (Set.mem_univ _)
    have h2 : ω 2 ∈ Set.Ioo (1 : ℝ) 2 := hω 2 (Set.mem_univ _)
    have h3 : (2 : ℝ) < ω 3 := hω 3 (Set.mem_univ _)
    have hX₀_val : X₀ ω 0 = ω 0 := by
      dsimp only [X₀, T₀, C₀]; rw [censoredTime_apply]; exact min_eq_left (h0.2.le.trans h1.le)
    have hX₁_val : X₁ ω 0 = ω 2 := by
      dsimp only [X₁, T₁, C₁]; rw [censoredTime_apply]; exact min_eq_left (h2.2.le.trans h3.le)
    exact ⟨by linarith [h0.1], by linarith [h2.1], by linarith [h0.2, h2.1],
      eventIndicator_eq_true_iff.mpr (h0.2.le.trans h1.le),
      eventIndicator_eq_true_iff.mpr (h2.2.le.trans h3.le)⟩
  have hpos_pi : 0 < μ (Set.univ.pi S) := by
    rw [hμ_eq, Measure.pi_pi, Fin.prod_univ_four]
    have p0 : 0 < expMeasure 1 (Set.Ioo 0 1) := expMeasure_one_Ioo_pos le_rfl zero_lt_one
    have p1 : 0 < expMeasure 1 (Set.Ioi 1) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos 1, ite_eq_left zero_le_one]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have p2 : 0 < expMeasure 1 (Set.Ioo 1 2) := expMeasure_one_Ioo_pos zero_le_one one_lt_two
    have p3 : 0 < expMeasure 1 (Set.Ioi 2) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos 2, ite_eq_left zero_le_two]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    dsimp [S]
    exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos p0.ne' p1.ne').ne' p2.ne').ne' p3.ne'
  refine ⟨hProb, hProb, inferInstance, inferInstance, hsupp, hsupp, hsq, hsq, inferInstance,
    hcoord ▸ hiIndep, hlaw 0, hlaw 1, hlaw 2, hlaw 3, ?_, ?_, hmeasE,
    hpos_pi.trans_le (measure_mono hsub)⟩
  · rw [hmin₀.map_eq]; infer_instance
  · rw [hmin₁.map_eq]; infer_instance

/-- General two-sample weighted log-rank statistic over pooled uncensored failure times. -/
noncomputable def weightedLogRankStat (ω : ℝ → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  (∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
      ω u * ((eventCountAt X₁ δ₁ u : ℝ) - logRankExpected1 X₀ δ₀ X₁ δ₁ u)) ^ 2 /
    ∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
      (ω u) ^ 2 * logRankVar1 X₀ δ₀ X₁ δ₁ u
theorem weightedLogRankStat_def (ω : ℝ → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    weightedLogRankStat ω X₀ δ₀ X₁ δ₁ =
      (∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
          ω u * ((eventCountAt X₁ δ₁ u : ℝ) - logRankExpected1 X₀ δ₀ X₁ δ₁ u)) ^ 2 /
        ∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
          (ω u) ^ 2 * logRankVar1 X₀ δ₀ X₁ δ₁ u := by rfl
/-- The weighted log-rank statistic is everywhere nonnegative. -/
theorem weightedLogRankStat_nonneg (ω : ℝ → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    0 ≤ weightedLogRankStat ω X₀ δ₀ X₁ δ₁ := by
  rw [weightedLogRankStat_def]
  exact div_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun u _ ↦ mul_nonneg (sq_nonneg _) (logRankVar1_nonneg X₀ δ₀ X₁ δ₁ u))

/-- Scale invariance of `weightedLogRankStat` under multiplication of $\omega$ by any $c \ne 0$. -/
theorem weightedLogRankStat_const_mul {c : ℝ} (hc : c ≠ 0) (ω : ℝ → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    weightedLogRankStat (fun u ↦ c * ω u) X₀ δ₀ X₁ δ₁ = weightedLogRankStat ω X₀ δ₀ X₁ δ₁ := by
  rw [weightedLogRankStat_def, weightedLogRankStat_def]
  have hnum : (∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
      c * ω u * ((eventCountAt X₁ δ₁ u : ℝ) - logRankExpected1 X₀ δ₀ X₁ δ₁ u)) ^ 2 =
      c ^ 2 * (∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
        ω u * ((eventCountAt X₁ δ₁ u : ℝ) - logRankExpected1 X₀ δ₀ X₁ δ₁ u)) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_pow]
  have hden : (∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
      (c * ω u) ^ 2 * logRankVar1 X₀ δ₀ X₁ δ₁ u) =
      c ^ 2 * ∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
        (ω u) ^ 2 * logRankVar1 X₀ δ₀ X₁ δ₁ u := by simp_rw [mul_pow, mul_assoc, ← Finset.mul_sum]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- On identical two-group samples, every weighted log-rank statistic vanishes. -/
@[simp, grind =] theorem weightedLogRankStat_self {n : ℕ} (ω : ℝ → ℝ)
    (X : Fin n → ℝ) (δ : Fin n → Bool) : weightedLogRankStat ω X δ X δ = 0 := by
  rw [weightedLogRankStat_def]
  have hsum : ∑ u ∈ eventTimeFinset (pooledTime X X) (pooledInd δ δ),
      ω u * ((eventCountAt X δ u : ℝ) - logRankExpected1 X δ X δ u) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hpool := atRiskCount_pos_of_mem_eventTimeFinset hu; rw [atRiskCount_pooledTime] at hpool
    have hpos : 0 < (atRiskCount X u : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [logRankExpected1_def, atRiskCount_pooledTime, eventCountAt_pooledTime]; push_cast
    have h2 : (atRiskCount X u : ℝ) + (atRiskCount X u : ℝ) ≠ 0 := by linarith
    have heq : ((eventCountAt X δ u : ℝ) + (eventCountAt X δ u : ℝ)) * (atRiskCount X u : ℝ) /
        ((atRiskCount X u : ℝ) + (atRiskCount X u : ℝ)) = (eventCountAt X δ u : ℝ) := by
      field_simp [h2]
    rw [heq, sub_self, mul_zero]
  rw [hsum, zero_pow two_ne_zero, zero_div]

/-- Group-swap symmetry of `weightedLogRankStat` for any time-indexed weight function $\omega$. -/
theorem weightedLogRankStat_comm (ω : ℝ → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    weightedLogRankStat ω X₁ δ₁ X₀ δ₀ = weightedLogRankStat ω X₀ δ₀ X₁ δ₁ := by
  rw [weightedLogRankStat_def, weightedLogRankStat_def]
  have hset : eventTimeFinset (pooledTime X₁ X₀) (pooledInd δ₁ δ₀) =
      eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) := by
    rw [eventTimeFinset_pooledTime, eventTimeFinset_pooledTime, Finset.union_comm]
  have hY : ∀ u, atRiskCount (pooledTime X₁ X₀) u = atRiskCount (pooledTime X₀ X₁) u := fun u ↦ by
    rw [atRiskCount_pooledTime, atRiskCount_pooledTime, add_comm]
  have hd : ∀ u, eventCountAt (pooledTime X₁ X₀) (pooledInd δ₁ δ₀) u =
      eventCountAt (pooledTime X₀ X₁) (pooledInd δ₀ δ₁) u := fun u ↦ by
    rw [eventCountAt_pooledTime, eventCountAt_pooledTime, add_comm]
  rw [hset]
  have hnum : ∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
      ω u * ((eventCountAt X₀ δ₀ u : ℝ) - logRankExpected1 X₁ δ₁ X₀ δ₀ u) =
      -(∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
        ω u * ((eventCountAt X₁ δ₁ u : ℝ) - logRankExpected1 X₀ δ₀ X₁ δ₁ u)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hYpos : 0 < (atRiskCount (pooledTime X₀ X₁) u : ℝ) :=
      Nat.cast_pos.mpr (atRiskCount_pos_of_mem_eventTimeFinset hu)
    rw [logRankExpected1_def, logRankExpected1_def, hY u, atRiskCount_pooledTime X₀ X₁ u,
      eventCountAt_pooledTime X₁ δ₁ X₀ δ₀ u, eventCountAt_pooledTime X₀ δ₀ X₁ δ₁ u]
    rw [atRiskCount_pooledTime] at hYpos; push_cast at hYpos ⊢; field_simp [hYpos.ne']; ring
  have hden : ∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
      (ω u) ^ 2 * logRankVar1 X₁ δ₁ X₀ δ₀ u =
      ∑ u ∈ eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁),
        (ω u) ^ 2 * logRankVar1 X₀ δ₀ X₁ δ₁ u := Finset.sum_congr rfl fun u _ ↦ by
    congr 1; rw [logRankVar1_def, logRankVar1_def]; dsimp only; rw [hY u, hd u]
    by_cases hgt : 1 < atRiskCount (pooledTime X₀ X₁) u
    · rw [ite_eq_left hgt, ite_eq_left hgt]
      have hYne : (atRiskCount (pooledTime X₀ X₁) u : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.zero_lt_one.trans hgt).ne'
      have hsumY : (atRiskCount X₀ u : ℝ) =
          (atRiskCount (pooledTime X₀ X₁) u : ℝ) - (atRiskCount X₁ u : ℝ) := by
        rw [atRiskCount_pooledTime]; push_cast; ring
      rw [hsumY]; field_simp [hYne]; ring
    · rw [ite_eq_right hgt, ite_eq_right hgt]
  rw [hnum, neg_sq, hden]

/-- Classical Mantel–Haenszel unweighted log-rank statistic ($\omega \equiv 1$). -/
noncomputable def mantelHaenszelLogRankStat
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  weightedLogRankStat (fun _ ↦ 1) X₀ δ₀ X₁ δ₁
theorem mantelHaenszelLogRankStat_def
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    mantelHaenszelLogRankStat X₀ δ₀ X₁ δ₁ = weightedLogRankStat (fun _ ↦ 1) X₀ δ₀ X₁ δ₁ := by rfl
/-- Gehan generalized Wilcoxon test statistic ($\omega(u) = Y(u)$). -/
noncomputable def gehanWilcoxonStat
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  weightedLogRankStat (fun u ↦ (atRiskCount (pooledTime X₀ X₁) u : ℝ)) X₀ δ₀ X₁ δ₁
theorem gehanWilcoxonStat_def
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    gehanWilcoxonStat X₀ δ₀ X₁ δ₁ =
      weightedLogRankStat (fun u ↦ (atRiskCount (pooledTime X₀ X₁) u : ℝ)) X₀ δ₀ X₁ δ₁ := by rfl
/-- Tarone–Ware test statistic ($\omega(u) = \sqrt{Y(u)}$). -/
noncomputable def taroneWareStat
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  weightedLogRankStat (fun u ↦ Real.sqrt (atRiskCount (pooledTime X₀ X₁) u : ℝ)) X₀ δ₀ X₁ δ₁
theorem taroneWareStat_def
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    taroneWareStat X₀ δ₀ X₁ δ₁ =
      weightedLogRankStat (fun u ↦ Real.sqrt (atRiskCount (pooledTime X₀ X₁) u : ℝ))
        X₀ δ₀ X₁ δ₁ := by rfl
/-- Peto–Peto test statistic weighted by the pooled Kaplan–Meier survival estimator. -/
noncomputable def petoPetoStat
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  weightedLogRankStat (kaplanMeier (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)) X₀ δ₀ X₁ δ₁
theorem petoPetoStat_def
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    petoPetoStat X₀ δ₀ X₁ δ₁ =
      weightedLogRankStat (kaplanMeier (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)) X₀ δ₀ X₁ δ₁ := by rfl

/-- Predictable Fleming–Harrington $G^{\rho, \gamma}$ two-sample statistic with weight
$\omega(u) = \hat{S}(u^-)^\rho (1 - \hat{S}(u^-))^\gamma$. -/
noncomputable def flemingHarringtonStat (ρ γ : ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ :=
  weightedLogRankStat
    (fun u ↦ leftLim (kaplanMeier (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)) u ^ ρ *
      (1 - leftLim (kaplanMeier (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)) u) ^ γ) X₀ δ₀ X₁ δ₁
theorem flemingHarringtonStat_def (ρ γ : ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    flemingHarringtonStat ρ γ X₀ δ₀ X₁ δ₁ = weightedLogRankStat
      (fun u ↦ leftLim (kaplanMeier (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)) u ^ ρ *
        (1 - leftLim (kaplanMeier (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)) u) ^ γ)
      X₀ δ₀ X₁ δ₁ := by rfl

/-- The predictable Kaplan–Meier left limit lies in $[0, 1]$, ensuring nonnegative bases in
`flemingHarringtonStat`. -/
theorem leftLim_kaplanMeier_mem_Icc {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    leftLim (kaplanMeier t δ) u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [leftLim_kaplanMeier]
  exact ⟨Finset.prod_nonneg fun v _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ v),
    Finset.prod_le_one₀ (fun v _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ v))
      (fun v _ ↦ sub_le_self 1 (eventCountAt_div_atRiskCount_nonneg t δ v))⟩
/-- At $(\rho, \gamma) = (0, 0)$, the Fleming–Harrington $G^{0, 0}$ family reduces identically to
the Mantel–Haenszel log-rank test. -/
@[simp, grind =] theorem flemingHarringtonStat_zero_zero :
    @flemingHarringtonStat n₀ n₁ 0 0 = @mantelHaenszelLogRankStat n₀ n₁ := by
  funext X₀ δ₀ X₁ δ₁; simp [flemingHarringtonStat_def, mantelHaenszelLogRankStat_def]

end WeightedLogRank

/-! ### 3. Schumacher (1984) omnibus Kolmogorov–Smirnov and Cramér–von Mises tests -/

section SchumacherTests
variable {n₀ n₁ : ℕ}

/-- Single-group Schumacher variance process
$\hat{A}_j(t) = n_j \sum_{u \in \mathcal{D}_j \cap (-\infty, t]}
\frac{d_j(u)}{Y_j(u)(Y_j(u) + 1)}$. -/
noncomputable def schumacherGroupVar {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (t : ℝ) : ℝ :=
  (n : ℝ) * ∑ u ∈ (eventTimeFinset X δ).filter (· ≤ t),
    (eventCountAt X δ u : ℝ) / ((atRiskCount X u : ℝ) * ((atRiskCount X u : ℝ) + 1))
theorem schumacherGroupVar_def {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (t : ℝ) :
    schumacherGroupVar X δ t = (n : ℝ) * ∑ u ∈ (eventTimeFinset X δ).filter (· ≤ t),
      (eventCountAt X δ u : ℝ) / ((atRiskCount X u : ℝ) * ((atRiskCount X u : ℝ) + 1)) := by rfl

/-- Exact subject-index sum representation of `schumacherGroupVar`. -/
theorem schumacherGroupVar_eq_sum_filter {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (t : ℝ) :
    schumacherGroupVar X δ t =
      (n : ℝ) * ∑ i ∈ Finset.univ.filter (fun i ↦ X i ≤ t ∧ δ i = true),
        1 / ((atRiskCount X (X i) : ℝ) * ((atRiskCount X (X i) : ℝ) + 1)) := by
  classical
  rw [schumacherGroupVar_def]; congr 1
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ X i ≤ t ∧ δ i = true
  have himg : A.image X = (eventTimeFinset X δ).filter (· ≤ t) := by
    ext u; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_eventTimeFinset_iff]
    exact ⟨fun ⟨i, ⟨hle, hδ⟩, hXu⟩ ↦ ⟨⟨i, hδ, hXu⟩, hXu ▸ hle⟩,
      fun ⟨⟨i, hδ, hXu⟩, hle⟩ ↦ ⟨i, ⟨hXu.symm ▸ hle, hδ⟩, hXu⟩⟩
  rw [show (Finset.univ.filter fun i ↦ X i ≤ t ∧ δ i = true) = A from rfl,
    ← Finset.sum_fiberwise_of_maps_to (g := X) (t := A.image X)
      (fun i hi ↦ Finset.mem_image_of_mem X hi), himg]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hut : u ≤ t := (Finset.mem_filter.mp hu).2
  have hfib : A.filter (fun i ↦ X i = u) = Finset.univ.filter (fun i ↦ X i = u ∧ δ i = true) := by
    ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hδ⟩, hXu⟩ ↦ ⟨hXu, hδ⟩, fun ⟨hXu, hδ⟩ ↦ ⟨⟨hXu.symm ▸ hut, hδ⟩, hXu⟩⟩
  have hcongr : ∑ i ∈ A.filter (fun i ↦ X i = u),
      1 / ((atRiskCount X (X i) : ℝ) * ((atRiskCount X (X i) : ℝ) + 1)) =
      ∑ _i ∈ A.filter (fun i ↦ X i = u),
        1 / ((atRiskCount X u : ℝ) * ((atRiskCount X u : ℝ) + 1)) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.sum_const, hfib, ← eventCountAt_def, nsmul_eq_mul, mul_one_div]

/-- Nonnegativity of `schumacherGroupVar`. -/
theorem schumacherGroupVar_nonneg {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (t : ℝ) :
    0 ≤ schumacherGroupVar X δ t := by
  rw [schumacherGroupVar_def]
  exact mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ ↦ by positivity)
/-- Monotonicity of `t ↦ schumacherGroupVar X δ t` on `ℝ`. -/
theorem monotone_schumacherGroupVar {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) :
    Monotone (schumacherGroupVar X δ) := fun _ _ h ↦ by
  rw [schumacherGroupVar_def, schumacherGroupVar_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
      (Finset.mem_filter.mp hu).2.trans h⟩) (fun _ _ _ ↦ by positivity)) (Nat.cast_nonneg n)

section SchumacherTwoGroup
variable (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool)

/-- Pooled Schumacher variance process
$\hat{A}(t) = \frac{n_0 + n_1}{n_0} \hat{A}_0(t) + \frac{n_0 + n_1}{n_1} \hat{A}_1(t)$. -/
noncomputable def schumacherPooledVar (t : ℝ) : ℝ :=
  ((n₀ + n₁ : ℝ) / (n₀ : ℝ)) * schumacherGroupVar X₀ δ₀ t +
    ((n₀ + n₁ : ℝ) / (n₁ : ℝ)) * schumacherGroupVar X₁ δ₁ t
theorem schumacherPooledVar_def (t : ℝ) :
    schumacherPooledVar X₀ δ₀ X₁ δ₁ t = ((n₀ + n₁ : ℝ) / (n₀ : ℝ)) * schumacherGroupVar X₀ δ₀ t +
      ((n₀ + n₁ : ℝ) / (n₁ : ℝ)) * schumacherGroupVar X₁ δ₁ t := by rfl
/-- Nonnegativity of `schumacherPooledVar`. -/
theorem schumacherPooledVar_nonneg (t : ℝ) : 0 ≤ schumacherPooledVar X₀ δ₀ X₁ δ₁ t := by
  rw [schumacherPooledVar_def]
  exact add_nonneg (mul_nonneg (by positivity) (schumacherGroupVar_nonneg X₀ δ₀ t))
    (mul_nonneg (by positivity) (schumacherGroupVar_nonneg X₁ δ₁ t))
/-- Monotonicity of `t ↦ schumacherPooledVar X₀ δ₀ X₁ δ₁ t` on `ℝ`. -/
theorem monotone_schumacherPooledVar : Monotone (schumacherPooledVar X₀ δ₀ X₁ δ₁) := fun _ _ h ↦
  add_le_add (mul_le_mul_of_nonneg_left (monotone_schumacherGroupVar X₀ δ₀ h) (by positivity))
    (mul_le_mul_of_nonneg_left (monotone_schumacherGroupVar X₁ δ₁ h) (by positivity))

/-- Transformed variance time-scale $\hat{H}(t) = \hat{A}(t) / (1 + \hat{A}(t))$. -/
noncomputable def schumacherTransfVar (t : ℝ) : ℝ :=
  schumacherPooledVar X₀ δ₀ X₁ δ₁ t / (1 + schumacherPooledVar X₀ δ₀ X₁ δ₁ t)
theorem schumacherTransfVar_def (t : ℝ) :
    schumacherTransfVar X₀ δ₀ X₁ δ₁ t =
      schumacherPooledVar X₀ δ₀ X₁ δ₁ t / (1 + schumacherPooledVar X₀ δ₀ X₁ δ₁ t) := by rfl
/-- Nonnegativity of `schumacherTransfVar`. -/
theorem schumacherTransfVar_nonneg (t : ℝ) : 0 ≤ schumacherTransfVar X₀ δ₀ X₁ δ₁ t := by
  rw [schumacherTransfVar_def]; have := schumacherPooledVar_nonneg X₀ δ₀ X₁ δ₁ t; positivity
/-- Strict unit upper bound $\hat{H}(t) < 1$ for `schumacherTransfVar`. -/
theorem schumacherTransfVar_lt_one (t : ℝ) : schumacherTransfVar X₀ δ₀ X₁ δ₁ t < 1 := by
  rw [schumacherTransfVar_def, div_lt_one (by linarith [schumacherPooledVar_nonneg X₀ δ₀ X₁ δ₁ t])]
  linarith
/-- Monotonicity of `t ↦ schumacherTransfVar X₀ δ₀ X₁ δ₁ t` on `ℝ`. -/
theorem monotone_schumacherTransfVar :
    Monotone (schumacherTransfVar X₀ δ₀ X₁ δ₁) := fun t₁ t₂ h ↦ by
  rw [schumacherTransfVar_def, schumacherTransfVar_def]
  have h₁ := schumacherPooledVar_nonneg X₀ δ₀ X₁ δ₁ t₁
  have h₂ := schumacherPooledVar_nonneg X₀ δ₀ X₁ δ₁ t₂
  have hm := monotone_schumacherPooledVar X₀ δ₀ X₁ δ₁ h
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Brownian-motion Schumacher weight $\hat{\psi}_\epsilon(\tau) = 1 / \sqrt{\hat{A}(\tau)}$. -/
noncomputable def schumacherWeight (τ : ℝ) : ℝ := 1 / Real.sqrt (schumacherPooledVar X₀ δ₀ X₁ δ₁ τ)
theorem schumacherWeight_def (τ : ℝ) :
    schumacherWeight X₀ δ₀ X₁ δ₁ τ = 1 / Real.sqrt (schumacherPooledVar X₀ δ₀ X₁ δ₁ τ) := by rfl
/-- Brownian-bridge Schumacher weight $\hat{\psi}^0_\epsilon(t) = 1 / (1 + \hat{A}(t))$. -/
noncomputable def schumacherWeight0 (t : ℝ) : ℝ := 1 / (1 + schumacherPooledVar X₀ δ₀ X₁ δ₁ t)
theorem schumacherWeight0_def (t : ℝ) :
    schumacherWeight0 X₀ δ₀ X₁ δ₁ t = 1 / (1 + schumacherPooledVar X₀ δ₀ X₁ δ₁ t) := by rfl
/-- Strict positivity of `schumacherWeight0` everywhere on `ℝ`. -/
theorem schumacherWeight0_pos (t : ℝ) : 0 < schumacherWeight0 X₀ δ₀ X₁ δ₁ t := by
  rw [schumacherWeight0_def]; have := schumacherPooledVar_nonneg X₀ δ₀ X₁ δ₁ t; positivity

/-- Schumacher Kolmogorov–Smirnov statistic $Q_{\mathrm{KS}\epsilon}$ on $[0, \tau]$, guarded by
`0 ≤ τ`. -/
noncomputable def schumacherKS (τ : ℝ) : ℝ :=
  if 0 ≤ τ then (n₀ + n₁ : ℝ) * sSup ((fun t ↦
    |empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ t * schumacherWeight X₀ δ₀ X₁ δ₁ τ|) '' Set.Icc 0 τ) else 0
theorem schumacherKS_def (τ : ℝ) :
    schumacherKS X₀ δ₀ X₁ δ₁ τ = if 0 ≤ τ then (n₀ + n₁ : ℝ) * sSup ((fun t ↦
      |empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ t * schumacherWeight X₀ δ₀ X₁ δ₁ τ|) '' Set.Icc 0 τ)
      else 0 := by rfl
/-- Brownian-bridge Schumacher Kolmogorov–Smirnov statistic $Q^0_{\mathrm{KS}\epsilon}$ on
$[0, \tau]$, guarded by `0 ≤ τ`. -/
noncomputable def schumacherKS0 (τ : ℝ) : ℝ :=
  if 0 ≤ τ then (n₀ + n₁ : ℝ) * sSup ((fun t ↦
    |empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ t * schumacherWeight0 X₀ δ₀ X₁ δ₁ t|) '' Set.Icc 0 τ) else 0
theorem schumacherKS0_def (τ : ℝ) :
    schumacherKS0 X₀ δ₀ X₁ δ₁ τ = if 0 ≤ τ then (n₀ + n₁ : ℝ) * sSup ((fun t ↦
      |empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ t * schumacherWeight0 X₀ δ₀ X₁ δ₁ t|) '' Set.Icc 0 τ)
      else 0 := by rfl

/-- Finite jump grid $\{0, \tau\} \cup (\mathcal{D}_{\mathrm{pool}} \cap [0, \tau])$ on which step
estimators attain all values taken on $[0, \tau]$. -/
noncomputable def schumacherGrid (τ : ℝ) : Finset ℝ :=
  insert 0 (insert τ ((eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)).filter
    fun u ↦ 0 ≤ u ∧ u ≤ τ))
theorem schumacherGrid_def (τ : ℝ) :
    schumacherGrid X₀ δ₀ X₁ δ₁ τ =
      insert 0 (insert τ ((eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)).filter
        fun u ↦ 0 ≤ u ∧ u ≤ τ)) := by rfl

private lemma image_Icc_eq_image_schumacherGrid {τ : ℝ} (hτ : 0 ≤ τ)
    (F : Finset ℝ → Finset ℝ → ℝ) :
    ((fun t ↦ F ((eventTimeFinset X₀ δ₀).filter (· ≤ t))
        ((eventTimeFinset X₁ δ₁).filter (· ≤ t))) '' Set.Icc 0 τ) =
      (((schumacherGrid X₀ δ₀ X₁ δ₁ τ).image fun t ↦
        F ((eventTimeFinset X₀ δ₀).filter (· ≤ t))
          ((eventTimeFinset X₁ δ₁).filter (· ≤ t))) : Set ℝ) := by
  ext y; simp only [Set.mem_image, Finset.coe_image]
  refine ⟨fun ⟨t, ht, hy⟩ ↦ ?_, fun ⟨u, hu, hy⟩ ↦ ⟨u, ?_, hy⟩⟩
  · let D := eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)
    let P := insert (0 : ℝ) (D.filter fun u ↦ 0 ≤ u ∧ u ≤ t)
    have hP : P.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
    let u := P.max' hP; have huP : u ∈ P := P.max'_mem hP
    have hut : u ≤ t := by
      rcases Finset.mem_insert.mp huP with h0 | hm
      · exact h0.le.trans ht.1
      · exact (Finset.mem_filter.mp hm).2.2
    have hu0 : 0 ≤ u := P.le_max' 0 (Finset.mem_insert_self 0 _)
    have huG : u ∈ schumacherGrid X₀ δ₀ X₁ δ₁ τ := by
      rcases Finset.mem_insert.mp huP with hu0_eq | hm
      · rw [hu0_eq]; exact Finset.mem_insert_self 0 _
      · obtain ⟨huD, hu0', _⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨huD, hu0', hut.trans ht.2⟩))
    have hsub : ∀ S : Finset ℝ, S ⊆ D → S.filter (· ≤ t) = S.filter (· ≤ u) := fun S hSD ↦ by
      ext v; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hv, hvt⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hvu⟩ ↦ ⟨hv, hvu.trans hut⟩⟩
      rcases lt_or_ge v 0 with hv0 | hv0
      · exact hv0.le.trans hu0
      · exact P.le_max' v (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hSD hv, hv0, hvt⟩))
    have hD : D = eventTimeFinset X₀ δ₀ ∪ eventTimeFinset X₁ δ₁ :=
      eventTimeFinset_pooledTime X₀ δ₀ X₁ δ₁
    have h₀ := hsub (eventTimeFinset X₀ δ₀) (hD ▸ Finset.subset_union_left)
    have h₁ := hsub (eventTimeFinset X₁ δ₁) (hD ▸ Finset.subset_union_right)
    exact ⟨u, huG, (congrArg₂ F h₀.symm h₁.symm).trans hy⟩
  · rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨le_rfl, hτ⟩
    · rcases Finset.mem_insert.mp hu' with rfl | hu''
      · exact ⟨hτ, le_rfl⟩
      · exact (Finset.mem_filter.mp hu'').2

private lemma bddAbove_image_of_step (τ : ℝ) (g : ℝ → ℝ) (F : Finset ℝ → Finset ℝ → ℝ)
    (hg : ∀ t, g t = F ((eventTimeFinset X₀ δ₀).filter (· ≤ t))
      ((eventTimeFinset X₁ δ₁).filter (· ≤ t))) : BddAbove (g '' Set.Icc 0 τ) := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [show g = _ from funext hg, image_Icc_eq_image_schumacherGrid X₀ δ₀ X₁ δ₁ hτ F]
    exact Finset.bddAbove _
  · rw [Set.Icc_eq_empty (not_le.mpr hτ), Set.image_empty]; exact bddAbove_empty

/-- Unconditional upper boundedness of the `schumacherKS` integrand image on $[0, \tau]$. -/
theorem bddAbove_image_schumacherKS (τ : ℝ) :
    BddAbove ((fun t ↦
      |empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ t * schumacherWeight X₀ δ₀ X₁ δ₁ τ|) '' Set.Icc 0 τ) :=
  bddAbove_image_of_step X₀ δ₀ X₁ δ₁ τ _
    (fun S₀ S₁ ↦ |(∑ u ∈ S₁, (eventCountAt X₁ δ₁ u : ℝ) / (atRiskCount X₁ u : ℝ) -
      ∑ u ∈ S₀, (eventCountAt X₀ δ₀ u : ℝ) / (atRiskCount X₀ u : ℝ)) *
      schumacherWeight X₀ δ₀ X₁ δ₁ τ|) fun _ ↦ by
      rw [empiricalCumHazardDiff_def, nelsonAalen_def, nelsonAalen_def]

/-- Unconditional upper boundedness of the `schumacherKS0` integrand image on $[0, \tau]$. -/
theorem bddAbove_image_schumacherKS0 (τ : ℝ) :
    BddAbove ((fun t ↦
      |empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ t * schumacherWeight0 X₀ δ₀ X₁ δ₁ t|) '' Set.Icc 0 τ) :=
  bddAbove_image_of_step X₀ δ₀ X₁ δ₁ τ _
    (fun S₀ S₁ ↦ |(∑ u ∈ S₁, (eventCountAt X₁ δ₁ u : ℝ) / (atRiskCount X₁ u : ℝ) -
      ∑ u ∈ S₀, (eventCountAt X₀ δ₀ u : ℝ) / (atRiskCount X₀ u : ℝ)) *
      (1 / (1 + (((n₀ + n₁ : ℝ) / (n₀ : ℝ)) * ((n₀ : ℝ) * ∑ u ∈ S₀,
          (eventCountAt X₀ δ₀ u : ℝ) / ((atRiskCount X₀ u : ℝ) * ((atRiskCount X₀ u : ℝ) + 1))) +
        ((n₀ + n₁ : ℝ) / (n₁ : ℝ)) * ((n₁ : ℝ) * ∑ u ∈ S₁,
          (eventCountAt X₁ δ₁ u : ℝ) /
            ((atRiskCount X₁ u : ℝ) * ((atRiskCount X₁ u : ℝ) + 1))))))|)
    fun _ ↦ by
      rw [empiricalCumHazardDiff_def, nelsonAalen_def, nelsonAalen_def,
        schumacherWeight0_def, schumacherPooledVar_def, schumacherGroupVar_def,
        schumacherGroupVar_def]

/-- Nonnegativity of `schumacherKS`. -/
theorem schumacherKS_nonneg (τ : ℝ) : 0 ≤ schumacherKS X₀ δ₀ X₁ δ₁ τ := by
  rw [schumacherKS_def]; split_ifs with hτ
  · exact mul_nonneg (by positivity) ((abs_nonneg _).trans
      (le_csSup (bddAbove_image_schumacherKS X₀ δ₀ X₁ δ₁ τ) ⟨0, ⟨le_rfl, hτ⟩, rfl⟩))
  · exact le_rfl
/-- Nonnegativity of `schumacherKS0`. -/
theorem schumacherKS0_nonneg (τ : ℝ) : 0 ≤ schumacherKS0 X₀ δ₀ X₁ δ₁ τ := by
  rw [schumacherKS0_def]; split_ifs with hτ
  · exact mul_nonneg (by positivity) ((abs_nonneg _).trans
      (le_csSup (bddAbove_image_schumacherKS0 X₀ δ₀ X₁ δ₁ τ) ⟨0, ⟨le_rfl, hτ⟩, rfl⟩))
  · exact le_rfl

/-- Schumacher Cramér–von Mises statistic $Q_{\mathrm{CM}\epsilon}$ as the discrete Stieltjes jump
sum over pooled failure times in $(0, \tau]$. -/
noncomputable def schumacherCM (τ : ℝ) : ℝ :=
  ((n₀ + n₁ : ℝ) / schumacherPooledVar X₀ δ₀ X₁ δ₁ τ) *
    ∑ u ∈ (eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)).filter (fun u ↦ 0 < u ∧ u ≤ τ),
      (empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ u * schumacherWeight X₀ δ₀ X₁ δ₁ τ) ^ 2 *
        (schumacherPooledVar X₀ δ₀ X₁ δ₁ u - leftLim (schumacherPooledVar X₀ δ₀ X₁ δ₁) u)
theorem schumacherCM_def (τ : ℝ) :
    schumacherCM X₀ δ₀ X₁ δ₁ τ = ((n₀ + n₁ : ℝ) / schumacherPooledVar X₀ δ₀ X₁ δ₁ τ) *
      ∑ u ∈ (eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)).filter (fun u ↦ 0 < u ∧ u ≤ τ),
        (empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ u * schumacherWeight X₀ δ₀ X₁ δ₁ τ) ^ 2 *
          (schumacherPooledVar X₀ δ₀ X₁ δ₁ u - leftLim (schumacherPooledVar X₀ δ₀ X₁ δ₁) u) := by
  rfl
/-- Brownian-bridge Schumacher Cramér–von Mises statistic $Q^0_{\mathrm{CM}\epsilon}$ as the
discrete Stieltjes jump sum with respect to $\hat{H}$ on $(0, \tau]$. -/
noncomputable def schumacherCM0 (τ : ℝ) : ℝ :=
  (n₀ + n₁ : ℝ) *
    ∑ u ∈ (eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)).filter (fun u ↦ 0 < u ∧ u ≤ τ),
      (empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ u * schumacherWeight0 X₀ δ₀ X₁ δ₁ u) ^ 2 *
        (schumacherTransfVar X₀ δ₀ X₁ δ₁ u - leftLim (schumacherTransfVar X₀ δ₀ X₁ δ₁) u)
theorem schumacherCM0_def (τ : ℝ) :
    schumacherCM0 X₀ δ₀ X₁ δ₁ τ = (n₀ + n₁ : ℝ) *
      ∑ u ∈ (eventTimeFinset (pooledTime X₀ X₁) (pooledInd δ₀ δ₁)).filter (fun u ↦ 0 < u ∧ u ≤ τ),
        (empiricalCumHazardDiff X₀ δ₀ X₁ δ₁ u * schumacherWeight0 X₀ δ₀ X₁ δ₁ u) ^ 2 *
          (schumacherTransfVar X₀ δ₀ X₁ δ₁ u - leftLim (schumacherTransfVar X₀ δ₀ X₁ δ₁) u) := by
  rfl

/-- Nonnegativity of `schumacherCM`. -/
theorem schumacherCM_nonneg (τ : ℝ) : 0 ≤ schumacherCM X₀ δ₀ X₁ δ₁ τ := by
  rw [schumacherCM_def]; have hA := schumacherPooledVar_nonneg X₀ δ₀ X₁ δ₁ τ
  exact mul_nonneg (div_nonneg (by positivity) hA) (Finset.sum_nonneg fun u _ ↦
    mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr ((monotone_schumacherPooledVar X₀ δ₀ X₁ δ₁).leftLim_le le_rfl)))
/-- Nonnegativity of `schumacherCM0`. -/
theorem schumacherCM0_nonneg (τ : ℝ) : 0 ≤ schumacherCM0 X₀ δ₀ X₁ δ₁ τ := by
  rw [schumacherCM0_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr ((monotone_schumacherTransfVar X₀ δ₀ X₁ δ₁).leftLim_le le_rfl)))

end SchumacherTwoGroup

/-- Under identical two-group samples, `schumacherKS` vanishes. -/
@[simp, grind =] theorem schumacherKS_self {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (τ : ℝ) :
    schumacherKS X δ X δ τ = 0 := by
  rw [schumacherKS_def]; split_ifs with hτ
  · simp [empiricalCumHazardDiff_self, (Set.nonempty_Icc.mpr hτ).image_const]
  · rfl
/-- Under identical two-group samples, `schumacherKS0` vanishes. -/
@[simp, grind =] theorem schumacherKS0_self {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (τ : ℝ) :
    schumacherKS0 X δ X δ τ = 0 := by
  rw [schumacherKS0_def]; split_ifs with hτ
  · simp [empiricalCumHazardDiff_self, (Set.nonempty_Icc.mpr hτ).image_const]
  · rfl
/-- Under identical two-group samples, `schumacherCM` vanishes. -/
@[simp, grind =] theorem schumacherCM_self {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (τ : ℝ) :
    schumacherCM X δ X δ τ = 0 := by simp [schumacherCM_def]
/-- Under identical two-group samples, `schumacherCM0` vanishes. -/
@[simp, grind =] theorem schumacherCM0_self {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool) (τ : ℝ) :
    schumacherCM0 X δ X δ τ = 0 := by simp [schumacherCM0_def]

end SchumacherTests

end Papers.arxiv_1901_00833
