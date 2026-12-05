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

public import Papers.arxiv_1908_08741.MainEquivalence

/-!
# Generalization to Leave-$r$-Out and Subset-Block Cross-Validation Log-Scores

This module formalizes the discussion in Section 3 (lines 1149–1156) of PierGianLuca Porta Mana,
*A relation between log-likelihood and cross-validation log-scores* (`arXiv:1908.08741v1`),
extending the leave-one-out identity to general leave-$r$-out (subset-block) cross-validation
log-scores on arbitrary subsets of the data and recovering the binomial weights
$\binom{\lvert S \rvert}{\lvert U \rvert}^{-1}$ at $r = 1$.

## Main declarations

* `Papers.arxiv_1908_08741.leaveROutLogScore`: average base-$b$ log predictive probability
  $\binom{\lvert U \rvert}{m}^{-1} \sum_{A \subseteq U,\, \lvert A \rvert = m}
    \log_b \mathrm{P}(D_A \mid D_{U \setminus A} \cap H \cap I)$ with
  $m = \min(r, \lvert U \rvert)$.
* `Papers.arxiv_1908_08741.leaveROutLogScore_one_eq_looLogScore`: agreement of
  `leaveROutLogScore 1` with `looLogScore` on non-empty subsets.
* `Papers.arxiv_1908_08741.blockDataProductRule` and
  `Papers.arxiv_1908_08741.leaveROut_oneStep_expansion`: subset-block product rule and
  one-step leave-$r$-out logarithmic recurrence.
* `Papers.arxiv_1908_08741.leaveROutWeight` and
  `Papers.arxiv_1908_08741.logLikelihood_eq_weighted_leaveROutLogScore`: non-negative
  recursive weights expressing $\log_b \mathrm{P}(D_S \mid H \cap I)$ as a weighted sum of
  leave-$r$-out log-scores over all subsets $U \subseteq S$.
* `Papers.arxiv_1908_08741.leaveROutWeight_one_eq`: closed-form evaluation
  $\mathrm{leaveROutWeight}(1, S, U) = \binom{\lvert S \rvert}{\lvert U \rvert}^{-1}$ for
  $\emptyset \neq U \subseteq S$.

## Source correspondence

* Section 3 (`pglpm190808-evidence_vs_scores.tex`, lines 1149–1156):
  `leaveROutLogScore`, `leaveROut_oneStep_expansion`, `leaveROutWeight`,
  `logLikelihood_eq_weighted_leaveROutLogScore`, and `leaveROutWeight_one_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1908_08741

section KFold

private lemma dataEvent_sdiff_inter_self {Ω α : Type*} [DecidableEq α]
    (D : α → Set Ω) {U A : Finset α} (hAU : A ⊆ U) :
    dataEvent D (U \ A) ∩ dataEvent D A = dataEvent D U := by
  ext x
  simp only [dataEvent_def, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩ i hiU
    by_cases hiA : i ∈ A
    · exact h2 i hiA
    · exact h1 i ⟨hiU, hiA⟩
  · intro hU
    exact ⟨fun i hi ↦ hU i hi.1, fun i hi ↦ hU i (hAU hi)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Subset-block product rule**: for any subset $A \subseteq U$,
$$\mathrm{P}(D_U \mid H \cap I) =
  \mathrm{P}(D_A \mid D_{U \setminus A} \cap H \cap I) \cdot
  \mathrm{P}(D_{U \setminus A} \mid H \cap I).$$ -/
theorem blockDataProductRule {α : Type*} [DecidableEq α]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {U A : Finset α} (hAU : A ⊆ U)
    (hD : ∀ j ∈ U, MeasurableSet (D j)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hU : μ (dataEvent D U ∩ H ∩ I) ≠ 0) :
    condProb μ (dataEvent D U) (H ∩ I) =
      condProb μ (dataEvent D A) (dataEvent D (U \ A) ∩ H ∩ I) *
        condProb μ (dataEvent D (U \ A)) (H ∩ I) := by
  have hmeas_sdiff : MeasurableSet (dataEvent D (U \ A)) :=
    measurableSet_dataEvent (fun j hj ↦ hD j (Finset.sdiff_subset hj))
  have hHI_ne : μ (H ∩ I) ≠ 0 := by
    have hsub := dataEvent_inter_measure_ne_zero μ (Finset.empty_subset U) hU
    simpa using hsub
  have hsdiff_ne : μ (dataEvent D (U \ A) ∩ H ∩ I) ≠ 0 :=
    dataEvent_inter_measure_ne_zero μ Finset.sdiff_subset hU
  have hHI_pos : 0 < (μ (H ∩ I)).toReal := ENNReal.toReal_pos hHI_ne (measure_ne_top μ _)
  have hsdiff_pos : 0 < (μ (dataEvent D (U \ A) ∩ H ∩ I)).toReal :=
    ENNReal.toReal_pos hsdiff_ne (measure_ne_top μ _)
  rw [condProb_eq_div μ (hH.inter hI),
    condProb_eq_div μ ((hmeas_sdiff.inter hH).inter hI),
    condProb_eq_div μ (hH.inter hI)]
  have hset1 : (dataEvent D (U \ A) ∩ H ∩ I) ∩ dataEvent D A =
      dataEvent D U ∩ H ∩ I := by
    ext x
    have hmem := dataEvent_sdiff_inter_self D hAU
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hx : x ∈ dataEvent D U := hmem ▸ ⟨h1, h4⟩
      exact ⟨⟨hx, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hx : x ∈ dataEvent D (U \ A) ∩ dataEvent D A := hmem ▸ h1
      exact ⟨⟨⟨hx.1, h2⟩, h3⟩, hx.2⟩
  have hset2 : H ∩ I ∩ dataEvent D U = dataEvent D U ∩ H ∩ I := by
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hset3 : H ∩ I ∩ dataEvent D (U \ A) = dataEvent D (U \ A) ∩ H ∩ I := by
    ext x; simp only [Set.mem_inter_iff]; tauto
  rw [hset1, hset2, hset3]
  field_simp [hHI_pos.ne', hsdiff_pos.ne']

/-- **Leave-$r$-out cross-validation log-score** on a finite data subset `U`:
$$\mathrm{leaveROutLogScore}(r, b, \mu, D, H, I, U) =
  \binom{\lvert U \rvert}{m}^{-1}
    \sum_{\substack{A \subseteq U \\ \lvert A \rvert = m}}
      \log_b \mathrm{P}(D_A \mid D_{U \setminus A} \cap H \cap I), \qquad
  m = \min(r, \lvert U \rvert).$$ -/
noncomputable def leaveROutLogScore {α : Type*}
    (r : ℕ) (b : ℝ) (μ : Measure Ω) (D : α → Set Ω) (H I : Set Ω) (U : Finset α) : ℝ :=
  let _ := Classical.decEq α
  (Nat.choose U.card (min r U.card) : ℝ)⁻¹ *
    ∑ A ∈ U.powersetCard (min r U.card),
      Real.logb b (condProb μ (dataEvent D A) (dataEvent D (U \ A) ∩ H ∩ I))

theorem leaveROutLogScore_def {α : Type*} [inst : DecidableEq α]
    (r : ℕ) (b : ℝ) (μ : Measure Ω) (D : α → Set Ω) (H I : Set Ω) (U : Finset α) :
    leaveROutLogScore r b μ D H I U =
      (Nat.choose U.card (min r U.card) : ℝ)⁻¹ *
        ∑ A ∈ U.powersetCard (min r U.card),
          Real.logb b (condProb μ (dataEvent D A) (dataEvent D (U \ A) ∩ H ∩ I)) := by
  simp only [leaveROutLogScore]
  rw [Subsingleton.elim (Classical.decEq α) inst]

/-- At $r = 1$, `leaveROutLogScore 1` reduces identically to `looLogScore` on every non-empty
data subset `U`. -/
theorem leaveROutLogScore_one_eq_looLogScore {α : Type*}
    (b : ℝ) (μ : Measure Ω) (D : α → Set Ω) (H I : Set Ω) {U : Finset α}
    (hU : U.Nonempty) :
    leaveROutLogScore 1 b μ D H I U = looLogScore b μ D H I U := by
  classical
  have hmin : min 1 U.card = 1 := Nat.min_eq_left (Finset.card_pos.mpr hU)
  rw [leaveROutLogScore_def, looLogScore_def, hmin, Nat.choose_one_right,
    Finset.powersetCard_one, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Finset.sdiff_singleton_eq_erase]

private lemma condProb_block_given_sdiff_pos {α : Type*} [DecidableEq α]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {U A : Finset α} (hAU : A ⊆ U) {H I : Set Ω}
    (hD : ∀ j ∈ U, MeasurableSet (D j)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hU : μ (dataEvent D U ∩ H ∩ I) ≠ 0) :
    0 < condProb μ (dataEvent D A) (dataEvent D (U \ A) ∩ H ∩ I) := by
  have hmeas_sdiff : MeasurableSet (dataEvent D (U \ A)) :=
    measurableSet_dataEvent (fun j hj ↦ hD j (Finset.sdiff_subset hj))
  refine condProb_pos μ ((hmeas_sdiff.inter hH).inter hI) ?_
  intro h0
  apply hU
  refine measure_mono_null ?_ h0
  intro x hx
  have hx' : x ∈ (dataEvent D (U \ A) ∩ dataEvent D A) ∩ H ∩ I := by
    rwa [dataEvent_sdiff_inter_self D hAU]
  exact ⟨⟨⟨hx'.1.1.1, hx'.1.2⟩, hx'.2⟩, hx'.1.1.2⟩

/-- **One-step leave-$r$-out logarithmic recurrence** (Section 3, lines 1149–1153):
for any $r \ge 1$ and non-empty subset $U$, with $m = \min(r, \lvert U \rvert)$,
$$\log_b \mathrm{P}(D_U \mid H \cap I) =
  \mathrm{leaveROutLogScore}(r, b, \mu, D, H, I, U) +
    \binom{\lvert U \rvert}{m}^{-1}
      \sum_{A \in U.\mathrm{powersetCard}\, m}
        \log_b \mathrm{P}(D_{U \setminus A} \mid H \cap I).$$ -/
theorem leaveROut_oneStep_expansion {α : Type*} [DecidableEq α]
    (r : ℕ) (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {U : Finset α}
    (hD : ∀ j ∈ U, MeasurableSet (D j)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hU : μ (dataEvent D U ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (dataEvent D U) H I =
      leaveROutLogScore r b μ D H I U +
        (Nat.choose U.card (min r U.card) : ℝ)⁻¹ *
          ∑ A ∈ U.powersetCard (min r U.card),
            logLikelihood b μ (dataEvent D (U \ A)) H I := by
  have hchoose_ne : (Nat.choose U.card (min r U.card) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.min_le_right r U.card)).ne'
  have hterm : ∀ A ∈ U.powersetCard (min r U.card),
      logLikelihood b μ (dataEvent D U) H I =
        Real.logb b (condProb μ (dataEvent D A) (dataEvent D (U \ A) ∩ H ∩ I)) +
          logLikelihood b μ (dataEvent D (U \ A)) H I := by
    intro A hA
    have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
    have hpos1 := condProb_block_given_sdiff_pos μ hAU hD hH hI hU
    have hpos2 := condProb_dataEvent_pos μ (Finset.sdiff_subset (s := U) (t := A)) hH hI hU
    rw [logLikelihood_def, blockDataProductRule μ hAU hD hH hI hU,
      Real.logb, Real.log_mul hpos1.ne' hpos2.ne', add_div, ← Real.logb, ← Real.logb,
      logLikelihood_def]
  have hsum :
      ∑ _ ∈ U.powersetCard (min r U.card), logLikelihood b μ (dataEvent D U) H I =
        ∑ A ∈ U.powersetCard (min r U.card),
          (Real.logb b (condProb μ (dataEvent D A) (dataEvent D (U \ A) ∩ H ∩ I)) +
            logLikelihood b μ (dataEvent D (U \ A)) H I) :=
    Finset.sum_congr rfl hterm
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  have hmul := congrArg (fun x ↦ (Nat.choose U.card (min r U.card) : ℝ)⁻¹ * x) hsum
  rw [← mul_assoc, inv_mul_cancel₀ hchoose_ne, one_mul, mul_add] at hmul
  simpa only [leaveROutLogScore_def] using hmul

/-- Recursive weights $w_r(S, U)$ expressing the log-likelihood of $S$ as a linear
combination of leave-$r$-out cross-validation log-scores over all non-empty subsets
$U \subseteq S$. -/
noncomputable def leaveROutWeight {α : Type*} (r : ℕ) (S U : Finset α) : ℝ :=
  if h : 1 ≤ r ∧ S.Nonempty then
    let _ := Classical.decEq α
    (if S = U then 1 else 0) +
      (Nat.choose S.card (min r S.card) : ℝ)⁻¹ *
        ∑ A ∈ (S.powersetCard (min r S.card)).attach,
          have : (S \ A.1).card < S.card := by
            have hA := Finset.mem_powersetCard.mp A.2
            have hpos : 0 < A.1.card := by
              rw [hA.2]
              exact lt_min (by omega) (Finset.card_pos.mpr h.2)
            rw [Finset.card_sdiff_of_subset hA.1]
            omega
          leaveROutWeight r (S \ A.1) U
  else
    0
termination_by S.card

private lemma leaveROutWeight_unfold {α : Type*} [inst : DecidableEq α]
    {r : ℕ} (hr : 1 ≤ r) {S : Finset α} (hS : S.Nonempty) (U : Finset α) :
    leaveROutWeight r S U =
      (if S = U then 1 else 0) +
        (Nat.choose S.card (min r S.card) : ℝ)⁻¹ *
          ∑ A ∈ S.powersetCard (min r S.card), leaveROutWeight r (S \ A) U := by
  rw [leaveROutWeight, dite_eq_left_of_eq_true (eq_true ⟨hr, hS⟩)]
  dsimp only
  have hdec : Classical.decEq α = inst := Subsingleton.elim _ _
  rw [hdec]
  exact congrArg _ (congrArg _
    (Finset.sum_attach (S.powersetCard (min r S.card)) (fun A ↦ leaveROutWeight r (S \ A) U)))

/-- Every recursive weight `leaveROutWeight r S U` is non-negative. -/
theorem leaveROutWeight_nonneg {α : Type*} (r : ℕ) (S U : Finset α) :
    0 ≤ leaveROutWeight r S U := by
  classical
  have hind : ∀ (n : ℕ) (T : Finset α), T.card = n → 0 ≤ leaveROutWeight r T U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard
      by_cases hcond : 1 ≤ r ∧ T.Nonempty
      · rw [leaveROutWeight_unfold hcond.1 hcond.2]
        refine add_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by positivity) ?_)
        refine Finset.sum_nonneg fun A hA ↦ ?_
        have hAT := Finset.mem_powersetCard.mp hA
        have hpos : 0 < A.card := by
          rw [hAT.2]
          exact lt_min (by omega) (Finset.card_pos.mpr hcond.2)
        refine ih (T \ A).card ?_ (T \ A) rfl
        rw [← hcard, Finset.card_sdiff_of_subset hAT.1]
        omega
      · rw [leaveROutWeight, dite_eq_right_of_eq_false (eq_false hcond)]
  exact hind S.card S rfl

/-- `leaveROutWeight r S U` vanishes whenever `U` is not a subset of `S` or `U = ∅`. -/
theorem leaveROutWeight_eq_zero_of_not_subset {α : Type*} (r : ℕ) (S U : Finset α)
    (h : ¬ U ⊆ S ∨ U = ∅) :
    leaveROutWeight r S U = 0 := by
  classical
  have hind : ∀ (n : ℕ) (T : Finset α), T.card = n →
      (¬ U ⊆ T ∨ U = ∅) → leaveROutWeight r T U = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard hT
      by_cases hcond : 1 ≤ r ∧ T.Nonempty
      · rw [leaveROutWeight_unfold hcond.1 hcond.2]
        have hneq : T ≠ U := by
          rintro rfl
          rcases hT with hsub | hemp
          · exact hsub (Finset.Subset.refl T)
          · exact hcond.2.ne_empty hemp
        simp only [hneq, ↓reduceIte, zero_add]
        have hsum0 : ∑ A ∈ T.powersetCard (min r T.card), leaveROutWeight r (T \ A) U = 0 := by
          refine Finset.sum_eq_zero fun A hA ↦ ?_
          have hAT := Finset.mem_powersetCard.mp hA
          have hpos : 0 < A.card := by
            rw [hAT.2]
            exact lt_min (by omega) (Finset.card_pos.mpr hcond.2)
          refine ih (T \ A).card ?_ (T \ A) rfl ?_
          · rw [← hcard, Finset.card_sdiff_of_subset hAT.1]
            omega
          · rcases hT with hsub | hemp
            · exact Or.inl (fun hU ↦ hsub (hU.trans Finset.sdiff_subset))
            · exact Or.inr hemp
        rw [hsum0, mul_zero]
      · rw [leaveROutWeight, dite_eq_right_of_eq_false (eq_false hcond)]
  exact hind S.card S rfl h

/-- **General Leave-$r$-Out / $k$-Fold Cross-Validation Equivalence** (Section 3,
lines 1149–1156): for any $r \ge 1$ and non-empty finite dataset $S$,
the base-$b$ log-likelihood $\log_b \mathrm{P}(D_S \mid H \cap I)$ equals the non-negative
weighted sum of leave-$r$-out cross-validation log-scores over all subsets $U \subseteq S$:
$$\log_b \mathrm{P}(D_S \mid H \cap I) =
  \sum_{U \in S.\mathrm{powerset}}
    \mathrm{leaveROutWeight}(r, S, U) \cdot
    \mathrm{leaveROutLogScore}(r, b, \mu, D, H, I, U).$$ -/
theorem logLikelihood_eq_weighted_leaveROutLogScore {α : Type*}
    {r : ℕ} (hr : 1 ≤ r) (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α}
    (hD : ∀ i ∈ S, MeasurableSet (D i)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (dataEvent D S) H I =
      ∑ U ∈ S.powerset,
        leaveROutWeight r S U * leaveROutLogScore r b μ D H I U := by
  classical
  have hind : ∀ (n : ℕ) (T : Finset α), T.card = n → T ⊆ S →
      logLikelihood b μ (dataEvent D T) H I =
        ∑ U ∈ T.powerset,
          leaveROutWeight r T U * leaveROutLogScore r b μ D H I U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard hTS
      by_cases hT_empty : T = ∅
      · subst hT_empty
        have hHI_ne : μ (H ∩ I) ≠ 0 := by
          have hsub := dataEvent_inter_measure_ne_zero μ (Finset.empty_subset S) hS
          simpa using hsub
        rw [dataEvent_empty, logLikelihood_def, condProb_univ μ hHI_ne, Real.logb_one,
          Finset.powerset_empty, Finset.sum_singleton,
          leaveROutWeight_eq_zero_of_not_subset r ∅ ∅ (Or.inr rfl), zero_mul]
      · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
        have hT_meas : μ (dataEvent D T ∩ H ∩ I) ≠ 0 :=
          dataEvent_inter_measure_ne_zero μ hTS hS
        have hstep := leaveROut_oneStep_expansion r b μ
          (fun j hj ↦ hD j (hTS hj)) hH hI hT_meas
        rw [hstep]
        have hih_sum :
            ∑ A ∈ T.powersetCard (min r T.card),
              logLikelihood b μ (dataEvent D (T \ A)) H I =
            ∑ A ∈ T.powersetCard (min r T.card),
              ∑ U ∈ T.powerset,
                leaveROutWeight r (T \ A) U * leaveROutLogScore r b μ D H I U := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hAT := Finset.mem_powersetCard.mp hA
          have hpos : 0 < A.card := by
            rw [hAT.2]
            exact lt_min (by omega) (Finset.card_pos.mpr hT_ne)
          have hrec := ih (T \ A).card
            (by rw [← hcard, Finset.card_sdiff_of_subset hAT.1]; omega)
            (T \ A) rfl (Finset.sdiff_subset.trans hTS)
          rw [hrec]
          refine Finset.sum_subset (Finset.powerset_mono.mpr Finset.sdiff_subset) ?_
          intro U _ hU_not
          rw [leaveROutWeight_eq_zero_of_not_subset r (T \ A) U
            (Or.inl (Finset.mem_powerset.not.mp hU_not)), zero_mul]
        rw [hih_sum, Finset.sum_comm, Finset.mul_sum]
        have hself :
            leaveROutLogScore r b μ D H I T =
              ∑ U ∈ T.powerset,
                (if T = U then 1 else 0) * leaveROutLogScore r b μ D H I U := by
          simp
        rw [hself, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [leaveROutWeight_unfold hr hT_ne U, add_mul, mul_assoc, Finset.sum_mul]
  exact hind S.card S rfl (Finset.Subset.refl S)

private lemma choose_step_nat_aux : ∀ (d k : ℕ), k ≤ d →
    (d + 1) * Nat.choose d k = Nat.choose (d + 1) k * (d + 1 - k)
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp
  | d + 1, 0, _ => by
    simp
  | d + 1, m + 1, hk => by
    rw [Nat.choose_succ_succ (d + 1) m, Nat.choose_succ_succ d m]
    have h1 := choose_step_nat_aux d m (by omega)
    have hsub1 : d + 1 - m = (d - m) + 1 := by omega
    have hsub2 : d + 1 + 1 - (m + 1) = (d - m) + 1 := by omega
    rw [hsub1] at h1
    rw [hsub2]
    by_cases hm1 : m + 1 ≤ d
    · have h2 := choose_step_nat_aux d (m + 1) hm1
      have hsub3 : d + 1 - (m + 1) = d - m := by omega
      rw [hsub3, Nat.choose_succ_succ d m] at h2
      simp only [Nat.succ_eq_add_one] at *
      ring_nf at *
      linarith
    · have hdm : d = m := by omega
      subst hdm
      simp

/-- **Recovery of the binomial weights at $r = 1$**: for every non-empty subset $U \subseteq S$,
$$\mathrm{leaveROutWeight}(1, S, U) = \binom{\lvert S \rvert}{\lvert U \rvert}^{-1},$$
so `logLikelihood_eq_weighted_leaveROutLogScore` at $r = 1$ reduces to
`logLikelihood_eq_sum_avg_looLogScore`. -/
theorem leaveROutWeight_one_eq {α : Type*} (S U : Finset α)
    (hU_sub : U ⊆ S) (hU_ne : U.Nonempty) :
    leaveROutWeight 1 S U = ((Nat.choose S.card U.card : ℝ))⁻¹ := by
  classical
  have hind : ∀ (n : ℕ) (T : Finset α), T.card = n → U ⊆ T →
      leaveROutWeight 1 T U = ((Nat.choose T.card U.card : ℝ))⁻¹ := by
    intro n
    induction n with
    | zero =>
      intro T hcard hUT
      have hU_card0 : U.card = 0 := Nat.eq_zero_of_le_zero (hcard ▸ Finset.card_le_card hUT)
      exact absurd (Finset.card_eq_zero.mp hU_card0) hU_ne.ne_empty
    | succ d ih =>
      intro T hcard hUT
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      rw [leaveROutWeight_unfold (le_refl 1) hT_ne U]
      have hmin : min 1 T.card = 1 := Nat.min_eq_left (by omega)
      rw [hmin, Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      by_cases hTU : T = U
      · subst hTU
        simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, inv_one]
        have hsum0 : ∑ i ∈ T, leaveROutWeight 1 (T \ {i}) T = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          refine leaveROutWeight_eq_zero_of_not_subset 1 (T \ {i}) T (Or.inl ?_)
          intro hsub
          exact (Finset.mem_sdiff.mp (hsub hi)).2 (Finset.mem_singleton_self i)
        rw [hsum0, mul_zero, add_zero]
      · simp only [hTU, ↓reduceIte, zero_add]
        have hU_lt : U.card < d + 1 := by
          rw [← hcard]
          exact Finset.card_lt_card (ssubset_of_subset_of_ne hUT (Ne.symm hTU))
        have hsum :
            ∑ i ∈ T, leaveROutWeight 1 (T \ {i}) U =
              ((d + 1 - U.card : ℕ) : ℝ) * ((Nat.choose d U.card : ℝ))⁻¹ := by
          have hterm : ∀ i ∈ T,
              leaveROutWeight 1 (T \ {i}) U =
                if i ∉ U then ((Nat.choose d U.card : ℝ))⁻¹ else 0 := by
            intro i hi
            by_cases hiU : i ∈ U
            · simp only [hiU, not_true_eq_false, ↓reduceIte]
              refine leaveROutWeight_eq_zero_of_not_subset 1 (T \ {i}) U (Or.inl ?_)
              intro hsub
              exact (Finset.mem_sdiff.mp (hsub hiU)).2 (Finset.mem_singleton_self i)
            · simp only [hiU, not_false_eq_true, ↓reduceIte]
              have hcard_sdiff : (T \ {i}).card = d := by
                rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hi, hcard,
                  Nat.add_sub_cancel]
              have hsub_sdiff : U ⊆ T \ {i} := by
                intro x hx
                exact Finset.mem_sdiff.mpr
                  ⟨hUT hx, Finset.notMem_singleton.mpr (by rintro rfl; exact hiU hx)⟩
              rw [ih (T \ {i}) hcard_sdiff hsub_sdiff, hcard_sdiff]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : (T.filter (fun i ↦ i ∉ U)).card = d + 1 - U.card := by
            have hsdiff : T.filter (fun i ↦ i ∉ U) = T \ U := by
              ext x; simp [Finset.mem_sdiff]
            rw [hsdiff, Finset.card_sdiff_of_subset hUT, hcard]
          rw [hfilt]
        rw [hcard, hsum]
        push_cast
        have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
        have hsub_ne : ((d + 1 - U.card : ℕ) : ℝ) ≠ 0 := by
          have : 0 < d + 1 - U.card := by omega
          exact Nat.cast_ne_zero.mpr this.ne'
        have hc1 : (Nat.choose d U.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hc2 : (Nat.choose (d + 1) U.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hnat : ((d : ℝ) + 1) * (Nat.choose d U.card : ℝ) =
            (Nat.choose (d + 1) U.card : ℝ) * ((d + 1 - U.card : ℕ) : ℝ) := by
          exact_mod_cast choose_step_nat_aux d U.card (by omega)
        field_simp [hd1, hsub_ne, hc1, hc2]
        linarith
  exact hind S.card S rfl hU_sub

end KFold

end Papers.arxiv_1908_08741
