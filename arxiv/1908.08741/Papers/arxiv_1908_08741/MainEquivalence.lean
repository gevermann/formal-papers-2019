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

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_1908_08741.LogScores
import Mathlib.Data.Fintype.Perm

/-!
# Main Identities Relating Log-Likelihood and Cross-Validation Log-Scores

This module formalizes the central equivalence theorems of Section 2 of PierGianLuca Porta Mana,
*A relation between log-likelihood and cross-validation log-scores* (`arXiv:1908.08741v1`),
expressing the base-$b$ log-likelihood $\log_b \mathrm{P}(D \mid H \cap I)$ in both
subset-averaged and datum-centric cross-validation forms, together with all-injective-$k$-tuple
+ cyclic-permutation formulations, specializations to `Fin d`, and a non-vacuity verification on
a finite probability space.

## Main declarations

* `Papers.arxiv_1908_08741.logLikelihood_eq_sum_avg_looLogScore`: subset-averaged form of
  Equations (10) and (11):
  $$\log_b \mathrm{P}(D_S \mid H \cap I) =
    \sum_{k=1}^{\lvert S \rvert} \binom{\lvert S \rvert}{k}^{-1}
      \sum_{U \in S.\mathrm{powersetCard}\, k} \mathrm{looLogScore}(b, \mu, D, H, I, U).$$
* `Papers.arxiv_1908_08741.injTuples`: `Finset` of injective $k$-tuples in a finite set `S`.
* `Papers.arxiv_1908_08741.logLikelihood_eq_orderedTuple_cyclic`: all-injective-$k$-tuple
  and cyclic-permutation formulation of Equation (11) with the $(k!)^{-1}$ normalization factor.
* `Papers.arxiv_1908_08741.logLikelihood_eq_datumCentric_subset` and
  `Papers.arxiv_1908_08741.logLikelihood_eq_datumCentric_orderedTuple`: datum-centric
  cross-validation equivalence (Equation (12)) in both $k$-subset and all-injective-$k$-tuple
  forms.
* `Papers.arxiv_1908_08741.logLikelihood_fin_eq_compact` and
  `Papers.arxiv_1908_08741.logLikelihood_fin_eq_alternative`: `Fin d` specializations.
* `Papers.arxiv_1908_08741.threePoint_nonvacuous_instantiation`: intended-domain joint
  satisfiability of the measurability and positivity hypotheses on a 3-outcome probability space
  with correlated events.
* `Papers.arxiv_1908_08741.orderedTuple_unnormalized_counterexample`: finite probability-space
  illustration showing that summing over all $\binom{d}{k} \cdot k!$ (respectively
  $\binom{d-1}{k} \cdot k!$) injective $k$-tuples without the $(k!)^{-1}$ factor differs from
  the log-likelihood for $d \ge 2$, confirming that the $\binom{d}{k}^{-1}$ and
  $\binom{d-1}{k}^{-1}$ prefactors in Equations (11) and (12) correspond to strictly increasing
  $k$-tuples ($k$-subsets).

## Source correspondence

* Equations (10) and (11) (`pglpm190808-evidence_vs_scores.tex`, lines 1066, 1087–1103):
  `logLikelihood_eq_sum_avg_looLogScore` (exact $k$-subset average) and
  `logLikelihood_eq_orderedTuple_cyclic` (all-injective-$k$-tuple form with the $(k!)^{-1}$
  normalization factor).
* Equation (12) (lines 1105–1120):
  `logLikelihood_eq_datumCentric_subset` (exact $k$-subset average) and
  `logLikelihood_eq_datumCentric_orderedTuple` (all-injective-$k$-tuple form with the
  $(k!)^{-1}$ normalization factor).

## Formalization notes

* In Equations (11) and (12), "ordered $k$-tuples" denotes strictly increasing $k$-tuples
  $i_1 < \dots < i_k$ (matching Equation (10)'s $i < j$ indexing, the binomial prefactors, the
  cyclic-permutation sum in Equation (11), and the prose at lines 1100–1110); summing over all
  injective $k$-tuples (`injTuples`) introduces an additional $(k!)^{-1}$ factor, as illustrated
  in `orderedTuple_unnormalized_counterexample` and discussed in `README.md`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1908_08741

section Combinatorics

private lemma powersetCard_erase_eq_filter {α : Type*} [DecidableEq α]
    (S : Finset α) (i : α) (k : ℕ) :
    (S.erase i).powersetCard k = (S.powersetCard k).filter (fun U ↦ i ∉ U) := by
  ext U
  simp only [Finset.mem_powersetCard, Finset.subset_erase, Finset.mem_filter]
  tauto

private lemma sum_erase_powersetCard_eq {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    ∑ i ∈ S, ∑ U ∈ (S.erase i).powersetCard k, f U =
      ((S.card - k : ℕ) : ℝ) * ∑ U ∈ S.powersetCard k, f U := by
  have hfilter :
      ∑ i ∈ S, ∑ U ∈ (S.erase i).powersetCard k, f U =
        ∑ i ∈ S, ∑ U ∈ S.powersetCard k, if i ∉ U then f U else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [powersetCard_erase_eq_filter, Finset.sum_filter]
  rw [hfilter, Finset.sum_comm]
  have hinner : ∀ U ∈ S.powersetCard k,
      (∑ i ∈ S, if i ∉ U then f U else 0) = ((S.card - k : ℕ) : ℝ) * f U := by
    intro U hU
    rw [Finset.mem_powersetCard] at hU
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun i ↦ i ∉ U)).card = S.card - k := by
      have hsdiff : S.filter (fun i ↦ i ∉ U) = S \ U := by
        ext x
        simp [Finset.mem_sdiff]
      rw [hsdiff, Finset.card_sdiff_of_subset hU.1, hU.2]
    rw [hcard]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

private lemma choose_step_nat : ∀ (d k : ℕ), k ≤ d →
    (d + 1) * Nat.choose d k = Nat.choose (d + 1) k * (d + 1 - k)
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp
  | d + 1, 0, _ => by
    simp
  | d + 1, m + 1, hk => by
    rw [Nat.choose_succ_succ (d + 1) m, Nat.choose_succ_succ d m]
    have h1 := choose_step_nat d m (by omega)
    have hsub1 : d + 1 - m = (d - m) + 1 := by omega
    have hsub2 : d + 1 + 1 - (m + 1) = (d - m) + 1 := by omega
    rw [hsub1] at h1
    rw [hsub2]
    by_cases hm1 : m + 1 ≤ d
    · have h2 := choose_step_nat d (m + 1) hm1
      have hsub3 : d + 1 - (m + 1) = d - m := by omega
      rw [hsub3, Nat.choose_succ_succ d m] at h2
      simp only [Nat.succ_eq_add_one] at *
      ring_nf at *
      linarith
    · have hdm : d = m := by omega
      subst hdm
      simp

private lemma choose_step_coeff_eq {d k : ℕ} (hk : k ≤ d) :
    ((d + 1 : ℝ))⁻¹ * ((d + 1 - k : ℕ) : ℝ) * ((Nat.choose d k : ℝ))⁻¹ =
      ((Nat.choose (d + 1) k : ℝ))⁻¹ := by
  have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
  have hsub : ((d + 1 - k : ℕ) : ℝ) ≠ 0 := by
    have : 0 < d + 1 - k := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hc1 : (Nat.choose d k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hc2 : (Nat.choose (d + 1) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_succ_of_le hk)).ne'
  have hnat : ((d + 1 : ℝ)) * (Nat.choose d k : ℝ) =
      (Nat.choose (d + 1) k : ℝ) * ((d + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast choose_step_nat d k hk
  field_simp [hd1, hsub, hc1, hc2]
  linarith

private lemma choose_datum_centric_nat {d k : ℕ} (hd : 1 ≤ d) (hk : k < d) :
    (k + 1) * Nat.choose d (k + 1) = d * Nat.choose (d - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h1 := choose_step_nat m k (by omega)
  have h2 := Nat.choose_succ_right_eq (m + 1) k
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  linarith

private lemma choose_datum_centric_coeff_eq {d k : ℕ} (hd : 1 ≤ d) (hk : k < d) :
    ((Nat.choose d (k + 1) : ℝ))⁻¹ * ((k + 1 : ℝ))⁻¹ =
      (d : ℝ)⁻¹ * ((Nat.choose (d - 1) k : ℝ))⁻¹ := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  have hc1 : (Nat.choose d (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (Nat.choose (d - 1) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hnat : ((k + 1 : ℝ)) * (Nat.choose d (k + 1) : ℝ) =
      (d : ℝ) * (Nat.choose (d - 1) k : ℝ) := by
    exact_mod_cast choose_datum_centric_nat hd hk
  field_simp [hd_ne, hk1_ne, hc1, hc2]
  linarith

private lemma sum_powersetCard_succ_sum_mem {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) (f : α → Finset α → ℝ) :
    ∑ V ∈ S.powersetCard (k + 1), ∑ j ∈ V, f j (V.erase j) =
      ∑ j ∈ S, ∑ U ∈ (S.erase j).powersetCard k, f j U := by
  have h1 :
      ∑ V ∈ S.powersetCard (k + 1), ∑ j ∈ V, f j (V.erase j) =
        ∑ p ∈ (S.powersetCard (k + 1)).sigma (fun V ↦ V), f p.2 (p.1.erase p.2) := by
    rw [Finset.sum_sigma]
  have h2 :
      ∑ j ∈ S, ∑ U ∈ (S.erase j).powersetCard k, f j U =
        ∑ q ∈ S.sigma (fun j ↦ (S.erase j).powersetCard k), f q.1 q.2 := by
    rw [Finset.sum_sigma]
  rw [h1, h2]
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1.erase p.2⟩ : (_ : α) × Finset α)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard]
    refine ⟨hp.1.1 hp.2, ?_, ?_⟩
    · exact Finset.erase_subset_erase p.2 hp.1.1
    · rw [Finset.card_erase_of_mem hp.2, hp.1.2, Nat.add_sub_cancel]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_sigma] at hp₁ hp₂
    have hj : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have herase : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := by
      cases p₁ with
      | mk V₁ j₁ =>
        cases p₂ with
        | mk V₂ j₂ =>
          simp only [Sigma.mk.inj_iff] at heq
          rcases heq with ⟨rfl, h2'⟩
          exact eq_of_heq h2'
    rw [hj] at herase
    have hV : p₁.1 = p₂.1 := by
      calc p₁.1 = insert p₁.2 (p₁.1.erase p₁.2) := (Finset.insert_erase hp₁.2).symm
        _ = insert p₂.2 (p₂.1.erase p₂.2) := by rw [hj, herase]
        _ = p₂.1 := Finset.insert_erase hp₂.2
    exact Sigma.ext hV (heq_of_eq hj)
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    have hnotmem : q.1 ∉ q.2 := fun hm ↦ (Finset.notMem_erase q.1 S) (hq.2.1 hm)
    refine ⟨⟨insert q.1 q.2, q.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset hq.1 (hq.2.1.trans (Finset.erase_subset _ _)), ?_⟩,
        Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hnotmem, hq.2.2]
    · exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hnotmem))
  · intro p _
    rfl

end Combinatorics

section MainIdentities

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Main Subset-Averaged Equivalence** (Equation (10) and subset form of Equation (11),
Section 2, lines 1066–1103):
for any finite dataset $S$ of cardinality $d = \lvert S \rvert$, the base-$b$ log-likelihood
$\log_b \mathrm{P}(D_S \mid H \cap I)$ equals the sum over subset sizes $k = 1, \dots, d$ of
the average of all leave-one-out cross-validation log-scores formed from the $\binom{d}{k}$
subsets of $S$ of cardinality $k$:
$$\log_b \mathrm{P}(D_S \mid H \cap I) =
  \sum_{k=1}^{\lvert S \rvert} \binom{\lvert S \rvert}{k}^{-1}
    \sum_{U \in S.\mathrm{powersetCard}\, k} \mathrm{looLogScore}(b, \mu, D, H, I, U).$$ -/
theorem logLikelihood_eq_sum_avg_looLogScore {α : Type*}
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α}
    (hD : ∀ i ∈ S, MeasurableSet (D i)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (dataEvent D S) H I =
      ∑ k ∈ Finset.Icc 1 S.card,
        ((Nat.choose S.card k : ℝ))⁻¹ *
          ∑ U ∈ S.powersetCard k, looLogScore b μ D H I U := by
  classical
  have hind : ∀ (n : ℕ) (T : Finset α), T.card = n → T ⊆ S →
      logLikelihood b μ (dataEvent D T) H I =
        ∑ k ∈ Finset.Icc 1 T.card,
          ((Nat.choose T.card k : ℝ))⁻¹ *
            ∑ U ∈ T.powersetCard k, looLogScore b μ D H I U := by
    intro n
    induction n with
    | zero =>
      intro T hcard hTS
      have hT_empty : T = ∅ := Finset.card_eq_zero.mp hcard
      subst hT_empty
      have hHI_ne : μ (H ∩ I) ≠ 0 := by
        have hsub := dataEvent_inter_measure_ne_zero μ (Finset.empty_subset S) hS
        simpa using hsub
      rw [dataEvent_empty, logLikelihood_def, condProb_univ μ hHI_ne, Real.logb_one]
      simp
    | succ d ih =>
      intro T hcard hTS
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hT_meas : μ (dataEvent D T ∩ H ∩ I) ≠ 0 :=
        dataEvent_inter_measure_ne_zero μ hTS hS
      have hstep := oneStepLogExpansion b μ hT_ne
        (fun j hj ↦ hD j (hTS hj)) hH hI hT_meas
      rw [hstep, hcard]
      have hih_sum :
          ∑ i ∈ T, logLikelihood b μ (dataEvent D (T.erase i)) H I =
            ∑ i ∈ T, ∑ k ∈ Finset.Icc 1 d,
              ((Nat.choose d k : ℝ))⁻¹ *
                ∑ U ∈ (T.erase i).powersetCard k, looLogScore b μ D H I U := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hcard_er : (T.erase i).card = d := by
          rw [Finset.card_erase_of_mem hi, hcard, Nat.add_sub_cancel]
        have hsub_er : T.erase i ⊆ S := (Finset.erase_subset i T).trans hTS
        have hrec := ih (T.erase i) hcard_er hsub_er
        rwa [hcard_er] at hrec
      rw [hih_sum, Finset.sum_comm]
      have hswap :
          ((d + 1 : ℕ) : ℝ)⁻¹ *
            ∑ k ∈ Finset.Icc 1 d, ∑ i ∈ T,
              ((Nat.choose d k : ℝ))⁻¹ *
                ∑ U ∈ (T.erase i).powersetCard k, looLogScore b μ D H I U =
          ∑ k ∈ Finset.Icc 1 d,
            ((Nat.choose (d + 1) k : ℝ))⁻¹ *
              ∑ U ∈ T.powersetCard k, looLogScore b μ D H I U := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [← Finset.mul_sum, sum_erase_powersetCard_eq, hcard]
        push_cast
        have hcoeff := choose_step_coeff_eq (d := d) (k := k) hk.2
        calc ((d : ℝ) + 1)⁻¹ *
              (((Nat.choose d k : ℝ))⁻¹ *
                (((d + 1 - k : ℕ) : ℝ) *
                  ∑ U ∈ T.powersetCard k, looLogScore b μ D H I U))
            = (((d : ℝ) + 1)⁻¹ * ((d + 1 - k : ℕ) : ℝ) *
                ((Nat.choose d k : ℝ))⁻¹) *
                ∑ U ∈ T.powersetCard k, looLogScore b μ D H I U := by ring
          _ = ((Nat.choose (d + 1) k : ℝ))⁻¹ *
                ∑ U ∈ T.powersetCard k, looLogScore b μ D H I U := by rw [hcoeff]
      rw [hswap, Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1), add_comm]
      congr 1
      have hpow_self : T.powersetCard (d + 1) = {T} := by
        rw [← hcard, Finset.powersetCard_self]
      rw [hpow_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, inv_one, one_mul]
  exact hind S.card S rfl (Finset.Subset.refl S)

/-- Finite set of all injective $k$-tuples $(i_1, \dots, i_k)$ of elements of `S : Finset α`.
There are $\lvert S \rvert^{\underline{k}} = \binom{\lvert S \rvert}{k} \cdot k!$ such tuples. -/
def injTuples {α : Type*} [DecidableEq α] (S : Finset α) (k : ℕ) :
    Finset (Fin k → α) :=
  (Fintype.piFinset (fun _ : Fin k ↦ S)).filter Function.Injective

@[simp]
theorem mem_injTuples {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ}
    {t : Fin k → α} :
    t ∈ injTuples S k ↔ Function.Injective t ∧ ∀ m : Fin k, t m ∈ S := by
  simp [injTuples, Fintype.mem_piFinset, and_comm]

private lemma image_univ_eq_of_mem_injTuples {α : Type*} [DecidableEq α]
    {S : Finset α} {k : ℕ} {t : Fin k → α} (ht : t ∈ injTuples S k) :
    Finset.univ.image t ∈ S.powersetCard k := by
  rw [mem_injTuples] at ht
  rw [Finset.mem_powersetCard, Finset.card_image_of_injective _ ht.1, Finset.card_fin]
  refine ⟨?_, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
  exact ht.2 m

private lemma image_erase_zero_add_eq {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {t : Fin k → α} (hinj : Function.Injective t) (r : Fin k) :
    (Finset.univ.erase (0 : Fin k)).image (fun m : Fin k ↦ t (m + r)) =
      (Finset.univ.image t).erase (t r) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
  constructor
  · rintro ⟨m, hm0, rfl⟩
    refine ⟨fun heq ↦ hm0 ?_, m + r, trivial, rfl⟩
    have hmr : m + r = r := hinj heq
    simpa using hmr
  · rintro ⟨hxr, s, _, rfl⟩
    refine ⟨s - r, ?_, by simp⟩
    intro h0
    have hsr : s = r := sub_eq_zero.mp h0
    exact hxr (congrArg t hsr)

private lemma cyclic_avg_eq_looLogScore {α : Type*} [DecidableEq α]
    (b : ℝ) (μ : Measure Ω) (D : α → Set Ω) (H I : Set Ω)
    {k : ℕ} [NeZero k] {t : Fin k → α} (hinj : Function.Injective t) :
    (k : ℝ)⁻¹ *
      ∑ r : Fin k,
        Real.logb b
          (condProb μ (D (t r))
            ((⋂ m ∈ (Finset.univ.erase (0 : Fin k)), D (t (m + r))) ∩ H ∩ I)) =
      looLogScore b μ D H I (Finset.univ.image t) := by
  have hcard : (Finset.univ.image t).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rw [looLogScore_def, hcard]
  congr 1
  have hterm : ∀ r : Fin k,
      Real.logb b
        (condProb μ (D (t r))
          ((⋂ m ∈ (Finset.univ.erase (0 : Fin k)), D (t (m + r))) ∩ H ∩ I)) =
      Real.logb b
        (condProb μ (D (t r))
          (dataEvent D ((Finset.univ.image t).erase (t r)) ∩ H ∩ I)) := by
    intro r
    have hset :
        (⋂ m ∈ (Finset.univ.erase (0 : Fin k)), D (t (m + r))) =
          dataEvent D ((Finset.univ.image t).erase (t r)) := by
      rw [← image_erase_zero_add_eq hinj r]
      ext x
      simp [dataEvent_def]
    rw [hset]
  rw [Finset.sum_congr rfl (fun r _ ↦ hterm r)]
  exact (Finset.sum_image
    (f := fun i ↦ Real.logb b
      (condProb μ (D i) (dataEvent D ((Finset.univ.image t).erase i) ∩ H ∩ I)))
    (fun a _ b' _ hab ↦ hinj hab)).symm

private lemma card_fiber_injTuples {α : Type*} [DecidableEq α]
    {S U : Finset α} {k : ℕ} (hU : U ∈ S.powersetCard k) :
    ((injTuples S k).filter (fun t ↦ Finset.univ.image t = U)).card = Nat.factorial k := by
  rw [Finset.mem_powersetCard] at hU
  have hequiv :
      ((injTuples S k).filter (fun t ↦ Finset.univ.image t = U)).card =
        (Finset.univ : Finset (Fin k ≃ U)).card := by
    refine Finset.card_bij
      (fun t ht ↦
        Equiv.ofBijective
          (fun m : Fin k ↦
            ⟨t m, by
              have hmem : Finset.univ.image t = U := (Finset.mem_filter.mp ht).2
              rw [← hmem]
              exact Finset.mem_image_of_mem t (Finset.mem_univ m)⟩)
          ⟨fun m₁ m₂ hm ↦
              (mem_injTuples.mp (Finset.mem_filter.mp ht).1).1 (Subtype.ext_iff.mp hm),
            fun u ↦ by
              have hmem : Finset.univ.image t = U := (Finset.mem_filter.mp ht).2
              have hu : u.1 ∈ Finset.univ.image t := hmem.symm ▸ u.2
              rcases Finset.mem_image.mp hu with ⟨m, _, hm⟩
              exact ⟨m, Subtype.ext hm⟩⟩)
      ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro t₁ _ t₂ _ heq
      ext m
      exact congrArg (fun e : Fin k ≃ U ↦ (e m).1) heq
    · intro e _
      refine ⟨fun m ↦ (e m).1, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_injTuples]
        refine ⟨⟨fun m₁ m₂ hm ↦ e.injective (Subtype.ext hm),
          fun m ↦ hU.1 (e m).2⟩, ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨m, rfl⟩
          exact (e m).2
        · intro hx
          exact ⟨e.symm ⟨x, hx⟩, by simp⟩
      · ext m
        simp
  have hU_card : Fintype.card U = k := by simp [hU.2]
  rw [hequiv, Finset.card_univ,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k))
      (Fintype.equivFinOfCardEq hU_card)),
    Fintype.card_perm, Fintype.card_fin]

/-- **Main All-Injective-$k$-Tuple and Cyclic-Permutation Equivalence**
(Equation (11), Section 2, lines 1087–1096):
summing over all $\binom{\lvert S \rvert}{k} \cdot k!$ injective $k$-tuples
$(i_1, \dots, i_k)$ in $S$ and averaging over cyclic permutations gives
$$\log_b \mathrm{P}(D_S \mid H \cap I) =
  \sum_{k=1}^{\lvert S \rvert} \Bigl(\binom{\lvert S \rvert}{k} \cdot k!\Bigr)^{-1}
    \sum_{t \in \mathrm{injTuples}\, S\, k}
      \frac{1}{k} \sum_{r : \mathrm{Fin}\, k}
        \log_b \mathrm{P}\Bigl(D_{t(r)} \;\Big|\;
          \Bigl(\bigcap_{m \neq 0} D_{t(m + r)}\Bigr) \cap H \cap I\Bigr).$$ -/
theorem logLikelihood_eq_orderedTuple_cyclic {α : Type*} [DecidableEq α]
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α}
    (hD : ∀ i ∈ S, MeasurableSet (D i)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (dataEvent D S) H I =
      ∑ k ∈ (Finset.Icc 1 S.card).attach,
        ((Nat.choose S.card k.1 * Nat.factorial k.1 : ℝ))⁻¹ *
          ∑ t ∈ injTuples S k.1,
            (k.1 : ℝ)⁻¹ *
              ∑ r : Fin k.1,
                Real.logb b
                  (condProb μ (D (t r))
                    ((⋂ m ∈ (Finset.univ.erase (⟨0, (Finset.mem_Icc.mp k.2).1⟩ : Fin k.1)),
                      D (t (m + r))) ∩ H ∩ I)) := by
  rw [logLikelihood_eq_sum_avg_looLogScore b μ hD hH hI hS, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_pos : 0 < k.1 := (Finset.mem_Icc.mp k.2).1
  have hne_k : NeZero k.1 := ⟨hk_pos.ne'⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := injTuples S k.1) (t := S.powersetCard k.1)
    (g := fun t ↦ Finset.univ.image t)
    (fun t ht ↦ image_univ_eq_of_mem_injTuples ht)
    (fun t ↦ looLogScore b μ D H I (Finset.univ.image t))
  have hsum_eq :
      ∑ t ∈ injTuples S k.1,
        (k.1 : ℝ)⁻¹ *
          ∑ r : Fin k.1,
            Real.logb b
              (condProb μ (D (t r))
                ((⋂ m ∈ (Finset.univ.erase (⟨0, hk_pos⟩ : Fin k.1)),
                  D (t (m + r))) ∩ H ∩ I)) =
      (Nat.factorial k.1 : ℝ) *
        ∑ U ∈ S.powersetCard k.1, looLogScore b μ D H I U := by
    have h1 :
        ∑ t ∈ injTuples S k.1,
          (k.1 : ℝ)⁻¹ *
            ∑ r : Fin k.1,
              Real.logb b
                (condProb μ (D (t r))
                  ((⋂ m ∈ (Finset.univ.erase (⟨0, hk_pos⟩ : Fin k.1)),
                    D (t (m + r))) ∩ H ∩ I)) =
        ∑ t ∈ injTuples S k.1, looLogScore b μ D H I (Finset.univ.image t) :=
      Finset.sum_congr rfl fun t ht ↦
        @cyclic_avg_eq_looLogScore Ω _ α _ b μ D H I k.1 hne_k t (mem_injTuples.mp ht).1
    rw [h1, ← hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hconst :
        ∑ t ∈ (injTuples S k.1).filter (fun t ↦ Finset.univ.image t = U),
          looLogScore b μ D H I (Finset.univ.image t) =
        ∑ _ ∈ (injTuples S k.1).filter (fun t ↦ Finset.univ.image t = U),
          looLogScore b μ D H I U :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hconst, Finset.sum_const, card_fiber_injTuples hU, nsmul_eq_mul]
  have hfact_ne : (Nat.factorial k.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
  rw [hsum_eq, mul_inv, mul_assoc, ← mul_assoc ((Nat.factorial k.1 : ℝ)⁻¹),
    inv_mul_cancel₀ hfact_ne, one_mul]

/-- **Alternative Datum-Centric Cross-Validation Equivalence**
(Equation (12), subset form, Section 2, lines 1105–1120):
for any non-empty finite dataset $S$,
$$\log_b \mathrm{P}(D_S \mid H \cap I) =
  \frac{1}{\lvert S \rvert} \sum_{j \in S} \sum_{k=0}^{\lvert S \rvert - 1}
    \binom{\lvert S \rvert - 1}{k}^{-1}
    \sum_{U \in (S.\mathrm{erase}\, j).\mathrm{powersetCard}\, k}
      \log_b \mathrm{P}(D_j \mid D_U \cap H \cap I).$$ -/
theorem logLikelihood_eq_datumCentric_subset {α : Type*} [DecidableEq α]
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α} (hS_ne : S.Nonempty)
    (hD : ∀ i ∈ S, MeasurableSet (D i)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (dataEvent D S) H I =
      (S.card : ℝ)⁻¹ *
        ∑ j ∈ S, ∑ k ∈ Finset.Icc 0 (S.card - 1),
          ((Nat.choose (S.card - 1) k : ℝ))⁻¹ *
            ∑ U ∈ (S.erase j).powersetCard k,
              Real.logb b (condProb μ (D j) (dataEvent D U ∩ H ∩ I)) := by
  have hd : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  rw [logLikelihood_eq_sum_avg_looLogScore b μ hD hH hI hS]
  have hshift :
      ∑ m ∈ Finset.Icc 1 S.card,
        ((Nat.choose S.card m : ℝ))⁻¹ *
          ∑ V ∈ S.powersetCard m, looLogScore b μ D H I V =
      ∑ k ∈ Finset.range S.card,
        ((Nat.choose S.card (k + 1) : ℝ))⁻¹ *
          ∑ V ∈ S.powersetCard (k + 1), looLogScore b μ D H I V := by
    have hIcc : Finset.Icc 1 S.card = (Finset.range S.card).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hm1, hmd⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨k, hkd, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun a _ b' _ hab ↦ by omega)]
  rw [hshift]
  have hterm : ∀ k ∈ Finset.range S.card,
      ((Nat.choose S.card (k + 1) : ℝ))⁻¹ *
        ∑ V ∈ S.powersetCard (k + 1), looLogScore b μ D H I V =
      (S.card : ℝ)⁻¹ *
        ∑ j ∈ S,
          ((Nat.choose (S.card - 1) k : ℝ))⁻¹ *
            ∑ U ∈ (S.erase j).powersetCard k,
              Real.logb b (condProb μ (D j) (dataEvent D U ∩ H ∩ I)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hinner :
        ∑ V ∈ S.powersetCard (k + 1), looLogScore b μ D H I V =
          ((k + 1 : ℝ))⁻¹ *
            ∑ j ∈ S, ∑ U ∈ (S.erase j).powersetCard k,
              Real.logb b (condProb μ (D j) (dataEvent D U ∩ H ∩ I)) := by
      have hV : ∀ V ∈ S.powersetCard (k + 1),
          looLogScore b μ D H I V =
            ((k + 1 : ℝ))⁻¹ *
              ∑ j ∈ V, Real.logb b (condProb μ (D j) (dataEvent D (V.erase j) ∩ H ∩ I)) := by
        intro V hV
        rw [Finset.mem_powersetCard] at hV
        rw [looLogScore_def, hV.2]
        push_cast
        rfl
      rw [Finset.sum_congr rfl hV, ← Finset.mul_sum,
        sum_powersetCard_succ_sum_mem S k
          (fun j U ↦ Real.logb b (condProb μ (D j) (dataEvent D U ∩ H ∩ I)))]
    rw [hinner, ← mul_assoc, choose_datum_centric_coeff_eq hd hk, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrange : Finset.range S.card = Finset.Icc 0 (S.card - 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]
    omega
  rw [hrange]

/-- **Alternative Datum-Centric All-Injective-$k$-Tuple Equivalence**
(Equation (12), injective $k$-tuple form, Section 2, lines 1112–1120):
for any non-empty finite dataset $S$,
$$\log_b \mathrm{P}(D_S \mid H \cap I) =
  \frac{1}{\lvert S \rvert} \sum_{j \in S} \sum_{k=0}^{\lvert S \rvert - 1}
    \Bigl(\binom{\lvert S \rvert - 1}{k} \cdot k!\Bigr)^{-1}
    \sum_{t \in \mathrm{injTuples}\, (S.\mathrm{erase}\, j)\, k}
      \log_b \mathrm{P}\Bigl(D_j \;\Big|\;
        \Bigl(\bigcap_{m : \mathrm{Fin}\, k} D_{t(m)}\Bigr) \cap H \cap I\Bigr).$$ -/
theorem logLikelihood_eq_datumCentric_orderedTuple {α : Type*} [DecidableEq α]
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : α → Set Ω} {H I : Set Ω} {S : Finset α} (hS_ne : S.Nonempty)
    (hD : ∀ i ∈ S, MeasurableSet (D i)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ (dataEvent D S ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (dataEvent D S) H I =
      (S.card : ℝ)⁻¹ *
        ∑ j ∈ S, ∑ k ∈ Finset.Icc 0 (S.card - 1),
          ((Nat.choose (S.card - 1) k * Nat.factorial k : ℝ))⁻¹ *
            ∑ t ∈ injTuples (S.erase j) k,
              Real.logb b
                (condProb μ (D j)
                  ((⋂ m : Fin k, D (t m)) ∩ H ∩ I)) := by
  rw [logLikelihood_eq_datumCentric_subset b μ hS_ne hD hH hI hS]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := injTuples (S.erase j) k) (t := (S.erase j).powersetCard k)
    (g := fun t ↦ Finset.univ.image t)
    (fun t ht ↦ image_univ_eq_of_mem_injTuples ht)
    (fun t ↦ Real.logb b (condProb μ (D j) (dataEvent D (Finset.univ.image t) ∩ H ∩ I)))
  have hsum_eq :
      ∑ t ∈ injTuples (S.erase j) k,
        Real.logb b (condProb μ (D j) ((⋂ m : Fin k, D (t m)) ∩ H ∩ I)) =
      (Nat.factorial k : ℝ) *
        ∑ U ∈ (S.erase j).powersetCard k,
          Real.logb b (condProb μ (D j) (dataEvent D U ∩ H ∩ I)) := by
    have h1 :
        ∑ t ∈ injTuples (S.erase j) k,
          Real.logb b (condProb μ (D j) ((⋂ m : Fin k, D (t m)) ∩ H ∩ I)) =
        ∑ t ∈ injTuples (S.erase j) k,
          Real.logb b (condProb μ (D j) (dataEvent D (Finset.univ.image t) ∩ H ∩ I)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hset : (⋂ m : Fin k, D (t m)) = dataEvent D (Finset.univ.image t) := by
        ext x
        simp [dataEvent_def]
      rw [hset]
    rw [h1, ← hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hconst :
        ∑ t ∈ (injTuples (S.erase j) k).filter (fun t ↦ Finset.univ.image t = U),
          Real.logb b (condProb μ (D j) (dataEvent D (Finset.univ.image t) ∩ H ∩ I)) =
        ∑ _ ∈ (injTuples (S.erase j) k).filter (fun t ↦ Finset.univ.image t = U),
          Real.logb b (condProb μ (D j) (dataEvent D U ∩ H ∩ I)) :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hconst, Finset.sum_const, card_fiber_injTuples hU, nsmul_eq_mul]
  have hfact_ne : (Nat.factorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hsum_eq, mul_inv, mul_assoc, ← mul_assoc ((Nat.factorial k : ℝ)⁻¹),
    inv_mul_cancel₀ hfact_ne, one_mul]

/-- Specialization of `logLikelihood_eq_sum_avg_looLogScore` to `Fin d`. -/
theorem logLikelihood_fin_eq_compact {d : ℕ}
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : Fin d → Set Ω} {H I : Set Ω}
    (hD : ∀ i : Fin d, MeasurableSet (D i)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ ((⋂ i : Fin d, D i) ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (⋂ i : Fin d, D i) H I =
      ∑ k ∈ Finset.Icc 1 d,
        ((Nat.choose d k : ℝ))⁻¹ *
          ∑ U ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
            looLogScore b μ D H I U := by
  have huniv : dataEvent D Finset.univ = ⋂ i : Fin d, D i := by
    simp [dataEvent_def]
  have h := logLikelihood_eq_sum_avg_looLogScore b μ
    (S := Finset.univ) (fun i _ ↦ hD i) hH hI (by rwa [huniv])
  simpa [huniv] using h

/-- Specialization of `logLikelihood_eq_datumCentric_subset` to `Fin d` ($d \ge 1$). -/
theorem logLikelihood_fin_eq_alternative {d : ℕ} (hd : 1 ≤ d)
    (b : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : Fin d → Set Ω} {H I : Set Ω}
    (hD : ∀ i : Fin d, MeasurableSet (D i)) (hH : MeasurableSet H) (hI : MeasurableSet I)
    (hS : μ ((⋂ i : Fin d, D i) ∩ H ∩ I) ≠ 0) :
    logLikelihood b μ (⋂ i : Fin d, D i) H I =
      (d : ℝ)⁻¹ *
        ∑ j : Fin d, ∑ k ∈ Finset.Icc 0 (d - 1),
          ((Nat.choose (d - 1) k : ℝ))⁻¹ *
            ∑ U ∈ ((Finset.univ : Finset (Fin d)).erase j).powersetCard k,
              Real.logb b (condProb μ (D j) (dataEvent D U ∩ H ∩ I)) := by
  have huniv : dataEvent D Finset.univ = ⋂ i : Fin d, D i := by
    simp [dataEvent_def]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have h := logLikelihood_eq_datumCentric_subset b μ hne
    (fun i _ ↦ hD i) hH hI (by rwa [huniv])
  simpa [huniv] using h

end MainIdentities

section NonVacuity

/-- **Intended-domain joint satisfiability check**: on the 3-outcome discrete measurable space
`Fin 3` equipped with a non-uniform probability measure, non-trivial correlated data events
$D_0, D_1, D_2$, non-trivial hypothesis $H = \{0, 1\}$, and background $I = \{0, 1, 2\}$,
all standing hypotheses of `logLikelihood_eq_sum_avg_looLogScore` and
`logLikelihood_eq_datumCentric_subset` hold jointly and non-degenerately. -/
theorem threePoint_nonvacuous_instantiation :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ)
      (D : Fin 3 → Set (Fin 3)) (H I : Set (Fin 3)),
      (∀ i : Fin 3, MeasurableSet (D i)) ∧
      MeasurableSet H ∧
      MeasurableSet I ∧
      0 < μ (H ∩ I) ∧
      μ (H ∩ I) < 1 ∧
      μ (dataEvent D Finset.univ ∩ H ∩ I) ≠ 0 := by
  let μ : Measure (Fin 3) :=
    (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 2
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let D : Fin 3 → Set (Fin 3) := ![{0, 1}, {0, 2}, {0, 1, 2}]
  let H : Set (Fin 3) := {0, 1}
  let I : Set (Fin 3) := Set.univ
  refine ⟨μ, hprob, D, H, I,
    fun _ ↦ MeasurableSet.of_discrete, MeasurableSet.of_discrete, MeasurableSet.univ, ?_, ?_, ?_⟩
  · have hmem : (0 : Fin 3) ∈ H ∩ I := by simp [H, I]
    have hpos : 0 < μ {(0 : Fin 3)} := by
      simp [μ]
    exact lt_of_lt_of_le hpos (measure_mono (Set.singleton_subset_iff.mpr hmem))
  · have hcompl : (2 : Fin 3) ∈ (H ∩ I)ᶜ := by simp [H, I]
    have hpos : 0 < μ {(2 : Fin 3)} := by
      simp [μ]
    have hadd := measure_add_measure_compl (s := H ∩ I) (μ := μ) MeasurableSet.of_discrete
    rw [measure_univ] at hadd
    have hmono : μ {(2 : Fin 3)} ≤ μ (H ∩ I)ᶜ :=
      measure_mono (Set.singleton_subset_iff.mpr hcompl)
    have hsum_le : μ (H ∩ I) + μ {(2 : Fin 3)} ≤ 1 :=
      hadd ▸ add_le_add_right hmono _
    have hlt1 : μ (H ∩ I) < μ (H ∩ I) + μ {(2 : Fin 3)} :=
      ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_trans le_self_add hsum_le)) hpos.ne'
    exact lt_of_lt_of_le hlt1 hsum_le
  · have h0 : (0 : Fin 3) ∈ dataEvent D Finset.univ ∩ H ∩ I := by
      simp [dataEvent_def, D, H, I, Fin.forall_fin_succ]
    have hpos : 0 < μ {(0 : Fin 3)} := by
      simp [μ]
    exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono (Set.singleton_subset_iff.mpr h0)))

/-- **Normalization illustration for all-injective-$k$-tuple sums (Equations (11) and (12))**:
on a uniform 4-outcome probability space with $d = 3$ correlated data events and logarithm base
$b = 2$, summing over all $\binom{d}{k} \cdot k!$ (respectively $\binom{d-1}{k} \cdot k!$)
injective $k$-tuples (`injTuples`) without the $(k!)^{-1}$ factor differs strictly from
`logLikelihood 2 μ (dataEvent D Finset.univ) H I`, illustrating that the $\binom{d}{k}^{-1}$ and
$\binom{d-1}{k}^{-1}$ prefactors in Equations (11) and (12) correspond to strictly increasing
$k$-tuples ($k$-subsets). -/
theorem orderedTuple_unnormalized_counterexample :
    ∃ (μ : Measure (Fin 4)) (_ : IsProbabilityMeasure μ)
      (D : Fin 3 → Set (Fin 4)) (H I : Set (Fin 4)),
      (∀ i : Fin 3, MeasurableSet (D i)) ∧
      MeasurableSet H ∧
      MeasurableSet I ∧
      μ (dataEvent D Finset.univ ∩ H ∩ I) ≠ 0 ∧
      (∑ k ∈ (Finset.Icc 1 (Finset.univ : Finset (Fin 3)).card).attach,
        ((Nat.choose (Finset.univ : Finset (Fin 3)).card k.1 : ℝ))⁻¹ *
          ∑ t ∈ injTuples (Finset.univ : Finset (Fin 3)) k.1,
            (k.1 : ℝ)⁻¹ *
              ∑ r : Fin k.1,
                Real.logb 2
                  (condProb μ (D (t r))
                    ((⋂ m ∈ (Finset.univ.erase (⟨0, (Finset.mem_Icc.mp k.2).1⟩ : Fin k.1)),
                      D (t (m + r))) ∩ H ∩ I))) ≠
        logLikelihood 2 μ (dataEvent D Finset.univ) H I ∧
      (((Finset.univ : Finset (Fin 3)).card : ℝ)⁻¹ *
        ∑ j ∈ (Finset.univ : Finset (Fin 3)),
          ∑ k ∈ Finset.Icc 0 ((Finset.univ : Finset (Fin 3)).card - 1),
            ((Nat.choose ((Finset.univ : Finset (Fin 3)).card - 1) k : ℝ))⁻¹ *
              ∑ t ∈ injTuples ((Finset.univ : Finset (Fin 3)).erase j) k,
                Real.logb 2 (condProb μ (D j) ((⋂ m : Fin k, D (t m)) ∩ H ∩ I))) ≠
        logLikelihood 2 μ (dataEvent D Finset.univ) H I := by
  let μ : Measure (Fin 4) :=
    (1 / 4 : ENNReal) •
      (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    norm_num [ENNReal.inv_mul_cancel]
  let D : Fin 3 → Set (Fin 4) := ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}]
  let H : Set (Fin 4) := Set.univ
  let I : Set (Fin 4) := Set.univ
  have hS : μ (dataEvent D Finset.univ ∩ H ∩ I) ≠ 0 := by
    have h0 : (0 : Fin 4) ∈ dataEvent D Finset.univ ∩ H ∩ I := by
      simp [dataEvent_def, D, H, I, Fin.forall_fin_succ]
    have hpos : 0 < μ {(0 : Fin 4)} := by simp [μ]
    exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono (Set.singleton_subset_iff.mpr h0)))
  have hleave1 : ∀ j : Fin 3,
      Real.logb 2 (condProb μ (D j) (dataEvent D (Finset.univ.erase j) ∩ H ∩ I)) = -1 := by
    intro j
    have hcp : condProb μ (D j) (dataEvent D (Finset.univ.erase j) ∩ H ∩ I) = 1 / 2 := by
      rw [condProb_eq_div μ MeasurableSet.of_discrete]
      fin_cases j
      · change (μ (dataEvent D (Finset.univ.erase (0 : Fin 3)) ∩ H ∩ I ∩ D 0)).toReal /
            (μ (dataEvent D (Finset.univ.erase (0 : Fin 3)) ∩ H ∩ I)).toReal = 1 / 2
        have hs : dataEvent D (Finset.univ.erase (0 : Fin 3)) ∩ H ∩ I = {0, 3} := by
          ext x; fin_cases x <;> simp [dataEvent_def, D, H, I, Fin.forall_fin_succ]
        have hi : ({0, 3} : Set (Fin 4)) ∩ D 0 = {0} := by
          ext x; fin_cases x <;> simp [D]
        rw [hs, hi]
        have hm1 : μ {0} = 1 / 4 := by simp [μ]
        have hm2 : μ {0, 3} = 1 / 2 := by
          rw [← Set.union_singleton, measure_union (by simp) MeasurableSet.of_discrete]
          simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
            Measure.dirac_apply, Set.mem_singleton_iff, Fin.reduceEq, Set.indicator_of_notMem,
            not_false_eq_true, Set.indicator_of_mem, smul_eq_mul, add_zero, zero_add]
          exact (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
            (by rw [ENNReal.toReal_add (by norm_num) (by norm_num)]; norm_num)
        rw [hm1, hm2]
        norm_num
      · change (μ (dataEvent D (Finset.univ.erase (1 : Fin 3)) ∩ H ∩ I ∩ D 1)).toReal /
            (μ (dataEvent D (Finset.univ.erase (1 : Fin 3)) ∩ H ∩ I)).toReal = 1 / 2
        have hs : dataEvent D (Finset.univ.erase (1 : Fin 3)) ∩ H ∩ I = {0, 2} := by
          ext x; fin_cases x <;> simp [dataEvent_def, D, H, I, Fin.forall_fin_succ]
        have hi : ({0, 2} : Set (Fin 4)) ∩ D 1 = {0} := by
          ext x; fin_cases x <;> simp [D]
        rw [hs, hi]
        have hm1 : μ {0} = 1 / 4 := by simp [μ]
        have hm2 : μ {0, 2} = 1 / 2 := by
          rw [← Set.union_singleton, measure_union (by simp) MeasurableSet.of_discrete]
          simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
            Measure.dirac_apply, Set.mem_singleton_iff, Fin.reduceEq, Set.indicator_of_notMem,
            not_false_eq_true, Set.indicator_of_mem, smul_eq_mul, add_zero, zero_add]
          exact (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
            (by rw [ENNReal.toReal_add (by norm_num) (by norm_num)]; norm_num)
        rw [hm1, hm2]
        norm_num
      · change (μ (dataEvent D (Finset.univ.erase (2 : Fin 3)) ∩ H ∩ I ∩ D 2)).toReal /
            (μ (dataEvent D (Finset.univ.erase (2 : Fin 3)) ∩ H ∩ I)).toReal = 1 / 2
        have hs : dataEvent D (Finset.univ.erase (2 : Fin 3)) ∩ H ∩ I = {0, 1} := by
          ext x; fin_cases x <;> simp [dataEvent_def, D, H, I, Fin.forall_fin_succ]
        have hi : ({0, 1} : Set (Fin 4)) ∩ D 2 = {0} := by
          ext x; fin_cases x <;> simp [D]
        rw [hs, hi]
        have hm1 : μ {0} = 1 / 4 := by simp [μ]
        have hm2 : μ {0, 1} = 1 / 2 := by
          rw [← Set.union_singleton, measure_union (by simp) MeasurableSet.of_discrete]
          simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
            Measure.dirac_apply, Set.mem_singleton_iff, Fin.reduceEq, Set.indicator_of_notMem,
            not_false_eq_true, Set.indicator_of_mem, smul_eq_mul, add_zero, zero_add]
          exact (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
            (by rw [ENNReal.toReal_add (by norm_num) (by norm_num)]; norm_num)
        rw [hm1, hm2]
        norm_num
    rw [hcp]
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [hhalf, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_nonpos : ∀ (t s : Set (Fin 4)), Real.logb 2 (condProb μ t s) ≤ 0 := fun t s ↦
    Real.logb_nonpos (by norm_num) (condProb_nonneg μ t s) (condProb_le_one μ t s)
  have hloo_univ : looLogScore 2 μ D H I (Finset.univ : Finset (Fin 3)) = -1 := by
    rw [looLogScore_def]
    simp only [Finset.card_univ, Fintype.card_fin, hleave1, Finset.sum_const, nsmul_eq_mul]
    norm_num
  refine ⟨μ, hprob, D, H, I,
    fun _ ↦ MeasurableSet.of_discrete, MeasurableSet.of_discrete, MeasurableSet.univ, hS, ?_, ?_⟩
  · have hnorm := logLikelihood_eq_orderedTuple_cyclic 2 μ
      (S := (Finset.univ : Finset (Fin 3)))
      (fun _ _ ↦ MeasurableSet.of_discrete) MeasurableSet.of_discrete MeasurableSet.univ hS
    have hinner_eq : ∀ k ∈ (Finset.Icc 1 (Finset.univ : Finset (Fin 3)).card).attach,
        ∑ t ∈ injTuples (Finset.univ : Finset (Fin 3)) k.1,
          (k.1 : ℝ)⁻¹ *
            ∑ r : Fin k.1,
              Real.logb 2
                (condProb μ (D (t r))
                  ((⋂ m ∈ (Finset.univ.erase (⟨0, (Finset.mem_Icc.mp k.2).1⟩ : Fin k.1)),
                    D (t (m + r))) ∩ H ∩ I)) =
        (Nat.factorial k.1 : ℝ) *
          ∑ U ∈ (Finset.univ : Finset (Fin 3)).powersetCard k.1,
            looLogScore 2 μ D H I U := by
      intro k _
      have hk_pos : 0 < k.1 := (Finset.mem_Icc.mp k.2).1
      have hne_k : NeZero k.1 := ⟨hk_pos.ne'⟩
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := injTuples (Finset.univ : Finset (Fin 3)) k.1)
        (t := (Finset.univ : Finset (Fin 3)).powersetCard k.1)
        (g := fun t ↦ Finset.univ.image t)
        (fun t ht ↦ image_univ_eq_of_mem_injTuples ht)
        (fun t ↦ looLogScore 2 μ D H I (Finset.univ.image t))
      have h1 :
          ∑ t ∈ injTuples (Finset.univ : Finset (Fin 3)) k.1,
            (k.1 : ℝ)⁻¹ *
              ∑ r : Fin k.1,
                Real.logb 2
                  (condProb μ (D (t r))
                    ((⋂ m ∈ (Finset.univ.erase (⟨0, hk_pos⟩ : Fin k.1)),
                      D (t (m + r))) ∩ H ∩ I)) =
          ∑ t ∈ injTuples (Finset.univ : Finset (Fin 3)) k.1,
            looLogScore 2 μ D H I (Finset.univ.image t) :=
        Finset.sum_congr rfl fun t ht ↦
          @cyclic_avg_eq_looLogScore (Fin 4) _ (Fin 3) _ 2 μ D H I k.1 hne_k t
            (mem_injTuples.mp ht).1
      rw [h1, ← hfiber, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hconst :
          ∑ t ∈ (injTuples (Finset.univ : Finset (Fin 3)) k.1).filter
            (fun t ↦ Finset.univ.image t = U),
            looLogScore 2 μ D H I (Finset.univ.image t) =
          ∑ _ ∈ (injTuples (Finset.univ : Finset (Fin 3)) k.1).filter
            (fun t ↦ Finset.univ.image t = U),
            looLogScore 2 μ D H I U :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
      rw [hconst, Finset.sum_const, card_fiber_injTuples hU, nsmul_eq_mul]
    have hdiff_le :
        (∑ k ∈ (Finset.Icc 1 (Finset.univ : Finset (Fin 3)).card).attach,
          ((Nat.choose (Finset.univ : Finset (Fin 3)).card k.1 : ℝ))⁻¹ *
            ∑ t ∈ injTuples (Finset.univ : Finset (Fin 3)) k.1,
              (k.1 : ℝ)⁻¹ *
                ∑ r : Fin k.1,
                  Real.logb 2
                    (condProb μ (D (t r))
                      ((⋂ m ∈ (Finset.univ.erase (⟨0, (Finset.mem_Icc.mp k.2).1⟩ : Fin k.1)),
                        D (t (m + r))) ∩ H ∩ I))) -
        logLikelihood 2 μ (dataEvent D Finset.univ) H I ≤ -5 := by
      rw [hnorm, ← Finset.sum_sub_distrib]
      have hterm_diff :
          ∀ k ∈ (Finset.Icc 1 (Finset.univ : Finset (Fin 3)).card).attach,
            ((Nat.choose (Finset.univ : Finset (Fin 3)).card k.1 : ℝ))⁻¹ *
              ∑ t ∈ injTuples (Finset.univ : Finset (Fin 3)) k.1,
                (k.1 : ℝ)⁻¹ *
                  ∑ r : Fin k.1,
                    Real.logb 2
                      (condProb μ (D (t r))
                        ((⋂ m ∈ (Finset.univ.erase (⟨0, (Finset.mem_Icc.mp k.2).1⟩ : Fin k.1)),
                          D (t (m + r))) ∩ H ∩ I)) -
            ((Nat.choose (Finset.univ : Finset (Fin 3)).card k.1 * Nat.factorial k.1 : ℝ))⁻¹ *
              ∑ t ∈ injTuples (Finset.univ : Finset (Fin 3)) k.1,
                (k.1 : ℝ)⁻¹ *
                  ∑ r : Fin k.1,
                    Real.logb 2
                      (condProb μ (D (t r))
                        ((⋂ m ∈ (Finset.univ.erase (⟨0, (Finset.mem_Icc.mp k.2).1⟩ : Fin k.1)),
                          D (t (m + r))) ∩ H ∩ I)) =
            ((Nat.factorial k.1 : ℝ) - 1) *
              (((Nat.choose (Finset.univ : Finset (Fin 3)).card k.1 : ℝ))⁻¹ *
                ∑ U ∈ (Finset.univ : Finset (Fin 3)).powersetCard k.1,
                  looLogScore 2 μ D H I U) := by
        intro k hk
        rw [hinner_eq k hk]
        have hfact_ne : (Nat.factorial k.1 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
        rw [mul_inv]
        field_simp [hfact_ne]
      rw [Finset.sum_congr rfl hterm_diff]
      have hloo_nonpos : ∀ U : Finset (Fin 3), looLogScore 2 μ D H I U ≤ 0 := by
        intro U
        rw [looLogScore_def]
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        exact Finset.sum_nonpos fun i _ ↦ hlog_nonpos _ _
      rw [Finset.sum_attach (Finset.Icc 1 (Finset.univ : Finset (Fin 3)).card)
        (fun k ↦ ((Nat.factorial k : ℝ) - 1) *
          (((Nat.choose (Finset.univ : Finset (Fin 3)).card k : ℝ))⁻¹ *
            ∑ U ∈ (Finset.univ : Finset (Fin 3)).powersetCard k,
              looLogScore 2 μ D H I U))]
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
        Finset.sum_singleton]
      have hk1 : ((Nat.factorial 1 : ℝ) - 1) *
          (((Nat.choose 3 1 : ℝ))⁻¹ *
            ∑ U ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1,
              looLogScore 2 μ D H I U) = 0 := by
        simp
      have hk2 : ((Nat.factorial 2 : ℝ) - 1) *
          (((Nat.choose 3 2 : ℝ))⁻¹ *
            ∑ U ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
              looLogScore 2 μ D H I U) ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        exact Finset.sum_nonpos fun U _ ↦ hloo_nonpos U
      have hk3 : ((Nat.factorial 3 : ℝ) - 1) *
          (((Nat.choose 3 3 : ℝ))⁻¹ *
            ∑ U ∈ (Finset.univ : Finset (Fin 3)).powersetCard 3,
              looLogScore 2 μ D H I U) = -5 := by
        have hpow3 :
            (Finset.univ : Finset (Fin 3)).powersetCard 3 =
              {(Finset.univ : Finset (Fin 3))} := by
          have hc3 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
          rw [← hc3]
          exact Finset.powersetCard_self (Finset.univ : Finset (Fin 3))
        rw [hpow3, Finset.sum_singleton, hloo_univ]
        norm_num [Nat.choose_self, Nat.factorial]
      linarith
    linarith
  · have hne_univ : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
    have hnorm := logLikelihood_eq_datumCentric_orderedTuple 2 μ hne_univ
      (fun _ _ ↦ MeasurableSet.of_discrete) MeasurableSet.of_discrete MeasurableSet.univ hS
    have hinner_eq : ∀ (j : Fin 3) (k : ℕ),
        ∑ t ∈ injTuples ((Finset.univ : Finset (Fin 3)).erase j) k,
          Real.logb 2 (condProb μ (D j) ((⋂ m : Fin k, D (t m)) ∩ H ∩ I)) =
        (Nat.factorial k : ℝ) *
          ∑ U ∈ ((Finset.univ : Finset (Fin 3)).erase j).powersetCard k,
            Real.logb 2 (condProb μ (D j) (dataEvent D U ∩ H ∩ I)) := by
      intro j k
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := injTuples ((Finset.univ : Finset (Fin 3)).erase j) k)
        (t := ((Finset.univ : Finset (Fin 3)).erase j).powersetCard k)
        (g := fun t ↦ Finset.univ.image t)
        (fun t ht ↦ image_univ_eq_of_mem_injTuples ht)
        (fun t ↦ Real.logb 2 (condProb μ (D j) (dataEvent D (Finset.univ.image t) ∩ H ∩ I)))
      have h1 :
          ∑ t ∈ injTuples ((Finset.univ : Finset (Fin 3)).erase j) k,
            Real.logb 2 (condProb μ (D j) ((⋂ m : Fin k, D (t m)) ∩ H ∩ I)) =
          ∑ t ∈ injTuples ((Finset.univ : Finset (Fin 3)).erase j) k,
            Real.logb 2 (condProb μ (D j) (dataEvent D (Finset.univ.image t) ∩ H ∩ I)) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hset : (⋂ m : Fin k, D (t m)) = dataEvent D (Finset.univ.image t) := by
          ext x; simp [dataEvent_def]
        rw [hset]
      rw [h1, ← hfiber, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hconst :
          ∑ t ∈ (injTuples ((Finset.univ : Finset (Fin 3)).erase j) k).filter
            (fun t ↦ Finset.univ.image t = U),
            Real.logb 2 (condProb μ (D j) (dataEvent D (Finset.univ.image t) ∩ H ∩ I)) =
          ∑ _ ∈ (injTuples ((Finset.univ : Finset (Fin 3)).erase j) k).filter
            (fun t ↦ Finset.univ.image t = U),
            Real.logb 2 (condProb μ (D j) (dataEvent D U ∩ H ∩ I)) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
      rw [hconst, Finset.sum_const, card_fiber_injTuples hU, nsmul_eq_mul]
    have hdiff_eq :
        (((Finset.univ : Finset (Fin 3)).card : ℝ)⁻¹ *
          ∑ j ∈ (Finset.univ : Finset (Fin 3)),
            ∑ k ∈ Finset.Icc 0 ((Finset.univ : Finset (Fin 3)).card - 1),
              ((Nat.choose ((Finset.univ : Finset (Fin 3)).card - 1) k : ℝ))⁻¹ *
                ∑ t ∈ injTuples ((Finset.univ : Finset (Fin 3)).erase j) k,
                  Real.logb 2 (condProb μ (D j) ((⋂ m : Fin k, D (t m)) ∩ H ∩ I))) -
        logLikelihood 2 μ (dataEvent D Finset.univ) H I = -1 := by
      rw [hnorm, ← mul_sub, ← Finset.sum_sub_distrib]
      have hj_diff : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          (∑ k ∈ Finset.Icc 0 ((Finset.univ : Finset (Fin 3)).card - 1),
            ((Nat.choose ((Finset.univ : Finset (Fin 3)).card - 1) k : ℝ))⁻¹ *
              ∑ t ∈ injTuples ((Finset.univ : Finset (Fin 3)).erase j) k,
                Real.logb 2 (condProb μ (D j) ((⋂ m : Fin k, D (t m)) ∩ H ∩ I))) -
          (∑ k ∈ Finset.Icc 0 ((Finset.univ : Finset (Fin 3)).card - 1),
            ((Nat.choose ((Finset.univ : Finset (Fin 3)).card - 1) k * Nat.factorial k : ℝ))⁻¹ *
              ∑ t ∈ injTuples ((Finset.univ : Finset (Fin 3)).erase j) k,
                Real.logb 2 (condProb μ (D j) ((⋂ m : Fin k, D (t m)) ∩ H ∩ I))) = -1 := by
        intro j _
        rw [← Finset.sum_sub_distrib]
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [show Finset.Icc 0 (3 - 1) = {0, 1, 2} by decide]
        simp only [Finset.mem_insert, Finset.mem_singleton, zero_ne_one, OfNat.zero_ne_ofNat,
          or_self, not_false_eq_true, Finset.sum_insert, OfNat.one_ne_ofNat, Finset.sum_singleton]
        rw [hinner_eq j 0, hinner_eq j 1, hinner_eq j 2]
        have hpow2 :
            ((Finset.univ : Finset (Fin 3)).erase j).powersetCard 2 =
              {(Finset.univ : Finset (Fin 3)).erase j} := by
          have herase_card : ((Finset.univ : Finset (Fin 3)).erase j).card = 2 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
          rw [← herase_card, Finset.powersetCard_self]
        rw [hpow2, Finset.sum_singleton, hleave1 j]
        simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, sub_self,
          zero_add]
        norm_num [Nat.choose_self, Nat.factorial]
      rw [Finset.sum_congr rfl hj_diff]
      simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
      norm_num
    linarith

end NonVacuity

end Papers.arxiv_1908_08741
