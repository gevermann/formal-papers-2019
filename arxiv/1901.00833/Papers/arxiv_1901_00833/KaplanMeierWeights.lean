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
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import PaperLib.Algebra.BigOperators.ProdSubProd
import PaperLib.Statistics.Survival.KaplanMeier.Uncensored

/-!
# Kaplan–Meier Integral Weights and Population Censored Subdistribution Measures

Finite-sample Kaplan–Meier jump weights, Stute ordered-sample product representations, and
population right-censored endpoint and subdistribution measures in Lean under standard Lean axioms,
supporting the censored energy-distance and kernel-mean-embedding two-sample tests of
`arXiv:1901.00833v1`.

## Main declarations

- `Papers.arxiv_1901_00833.kmWeight`: tie-safe, permutation-invariant Kaplan–Meier jump weight
  $W_i$ of observation $i$, with finite-sample mass identities (`sum_kmWeight_mul`,
  `sum_leftLim_sub_kaplanMeier_Ioc`, `sum_kmWeight_Ioc`, `sum_kmWeight_Iic`,
  `sum_kmWeight_eq_one_sub_kaplanMeier`, `sum_kmWeight_le_one`, `kmWeight_true`).
- `Papers.arxiv_1901_00833.kmWeight_eq_stute_prod_of_strictMono`,
  `Papers.arxiv_1901_00833.literalPaperKmWeight`,
  `Papers.arxiv_1901_00833.exists_strictMono_literalPaperKmWeight_ne_kmWeight`,
  `Papers.arxiv_1901_00833.exists_continuous_posProb_literalPaperKmWeight_ne_kmWeight`: repaired
  Stute ordered-sample product formula together with both deterministic and continuous-law
  positive-probability witnesses separating it from the literal exponent $\delta_{(i:n)}$.
- `Papers.arxiv_1901_00833.posObsSet`, `Papers.arxiv_1901_00833.censoredEndpoint`,
  `Papers.arxiv_1901_00833.censoredLimitMeasure`, `Papers.arxiv_1901_00833.censoredCondMeasure`,
  `Papers.arxiv_1901_00833.censoredSubdist`: positive-observation region, extended-real right
  endpoint $\tau$, restricted subdistribution measure $P'$, normalized conditional measure $P''$,
  and cumulative subdistribution function.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`):
- Section 5.1, lines 858–902 (Eqs. 21–22): Kaplan–Meier integral weights $W_{i:n}$
  (`kmWeight`, `kmWeight_eq_stute_prod_of_strictMono`, `sum_kmWeight_eq_one_sub_kaplanMeier`,
  `kmWeight_true`).
- Section 5.1, lines 917–922 and Section 5.3.2, lines 1315–1333, 1354: endpoint $\tau_j$,
  subdistribution $P_j'$, and normalized distribution $P_j''$ (`posObsSet`, `censoredEndpoint`,
  `censoredLimitMeasure`, `censoredCondMeasure`, `mem_posObsSet_iff_lt_censoredEndpoint`,
  `censoredSubdist_eq_cdf_of_lt`, `censoredSubdist_eq_leftLim_cdf_of_ge`).

## Formalization notes

- Section 5.1, lines 889 and 897 (Eqs. 21–22 of `arXiv:1901.00833v1`): the product factor exponent
  is printed as $\delta_{0(i:n_0)}$ and $\delta_{1(i:n_1)}$ instead of $\delta_{0(j:n_0)}$ and
  $\delta_{1(j:n_1)}$. With exponent $\delta_{(i:n)}$, the product telescopes identically to
  $\delta_{(i:n)} / n$ regardless of prior censoring (`literalPaperKmWeight_eq_ite_one_div`); on
  `X = ![1, 2]` and `δ = ![false, true]`, this yields $1/2 \ne 1$ at $i = 1$
  (`exists_strictMono_literalPaperKmWeight_ne_kmWeight`), and under independent unit-rate
  exponential lifetime and censoring laws on $(0, \infty)$ with finite second moments, the event
  where $0 < X_0 < X_1$ and the two weights differ at $i = 1$ has strictly positive probability
  (`exists_continuous_posProb_literalPaperKmWeight_ne_kmWeight`). Repaired in
  `kmWeight_eq_stute_prod_of_strictMono`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### 1. Kaplan–Meier Integral Weights and Finite-Sample Identities -/

section KmWeight

/-- Tie-safe, permutation-invariant Kaplan–Meier jump weight $W_i$ assigned to observation $i$:
when $\delta_i = \mathrm{true}$, observations tied at $X_i$ share the downward jump
$\widehat{S}_{\mathrm{KM}}(X_i^-) - \widehat{S}_{\mathrm{KM}}(X_i)$ equally across the
$d(X_i)$ uncensored events at $X_i$; right-censored observations ($\delta_i = \mathrm{false}$)
receive weight $0$. -/
noncomputable def kmWeight {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (i : ι) : ℝ :=
  if δ i = true then
    (leftLim (kaplanMeier X δ) (X i) - kaplanMeier X δ (X i)) / (eventCountAt X δ (X i) : ℝ)
  else 0

/-- Definitional expansion of `kmWeight`. -/
theorem kmWeight_def {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (i : ι) :
    kmWeight X δ i =
      if δ i = true then
        (leftLim (kaplanMeier X δ) (X i) - kaplanMeier X δ (X i)) / (eventCountAt X δ (X i) : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem kmWeight_of_eq_false {ι : Type*} [Fintype ι] {X : ι → ℝ} {δ : ι → Bool} {i : ι}
    (hδ : δ i = false) : kmWeight X δ i = 0 := by simp [kmWeight_def, hδ]

@[grind =]
theorem kmWeight_false {ι : Type*} [Fintype ι] (X : ι → ℝ) (i : ι) :
    kmWeight X (fun _ ↦ false) i = 0 := by simp

/-- For an uncensored observation ($\delta_i = \mathrm{true}$), the multiplicity $d(X_i)$ cancels
against the multiplicative Kaplan–Meier jump, yielding $\widehat{S}_{\mathrm{KM}}(X_i^-) / Y(X_i)$.
-/
theorem kmWeight_eq_leftLim_div_atRiskCount {ι : Type*} [Fintype ι] {X : ι → ℝ} {δ : ι → Bool}
    {i : ι} (hδ : δ i = true) :
    kmWeight X δ i = leftLim (kaplanMeier X δ) (X i) / (atRiskCount X (X i) : ℝ) := by
  have hd_ne : (eventCountAt X δ (X i) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr
      (one_le_eventCountAt_of_mem_eventTimeFinset (mem_eventTimeFinset_iff.mpr ⟨i, hδ, rfl⟩))).ne'
  rw [kmWeight_def, ite_eq_left hδ, kaplanMeier_eq_leftLim_mul X δ (X i)]
  have hsub : leftLim (kaplanMeier X δ) (X i) -
      leftLim (kaplanMeier X δ) (X i) *
        (1 - (eventCountAt X δ (X i) : ℝ) / (atRiskCount X (X i) : ℝ)) =
      leftLim (kaplanMeier X δ) (X i) *
        ((eventCountAt X δ (X i) : ℝ) / (atRiskCount X (X i) : ℝ)) := by ring
  rw [hsub, mul_div_assoc, div_right_comm, div_self hd_ne, one_div, ← div_eq_mul_inv]

/-- Branchwise predictable representation `kmWeight X δ i = S_KM(X_i-) / Y(X_i)` for `δ i = true`
and `0` otherwise. -/
theorem kmWeight_eq_ite_leftLim_div {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (i : ι) :
    kmWeight X δ i =
      if δ i = true then leftLim (kaplanMeier X δ) (X i) / (atRiskCount X (X i) : ℝ) else 0 := by
  by_cases hδ : δ i = true
  · rw [kmWeight_eq_leftLim_div_atRiskCount hδ, ite_eq_left hδ]
  · rw [kmWeight_def, ite_eq_right hδ, ite_eq_right hδ]

private lemma leftLim_kaplanMeier_nonneg {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool)
    (u : ℝ) : 0 ≤ leftLim (kaplanMeier X δ) u := by
  rw [leftLim_kaplanMeier]
  exact Finset.prod_nonneg fun v _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one X δ v)

private lemma leftLim_kaplanMeier_le_one {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool)
    (u : ℝ) : leftLim (kaplanMeier X δ) u ≤ 1 := by
  rw [leftLim_kaplanMeier]
  exact Finset.prod_le_one₀
    (fun v _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one X δ v))
    (fun v _ ↦ sub_le_self 1 (eventCountAt_div_atRiskCount_nonneg X δ v))

/-- Every Kaplan–Meier jump weight is nonnegative. -/
theorem kmWeight_nonneg {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (i : ι) :
    0 ≤ kmWeight X δ i := by
  rw [kmWeight_eq_ite_leftLim_div]; split_ifs
  · exact div_nonneg (leftLim_kaplanMeier_nonneg X δ (X i)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Every Kaplan–Meier weight at observation $i$ is bounded above by $1 / Y(X_i)$. -/
theorem kmWeight_le_inv_atRiskCount {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (i : ι) :
    kmWeight X δ i ≤ (atRiskCount X (X i) : ℝ)⁻¹ := by
  rw [kmWeight_eq_ite_leftLim_div]; split_ifs
  · rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg _))
      (leftLim_kaplanMeier_le_one X δ (X i))
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Every Kaplan–Meier jump weight is bounded above by $1$. -/
theorem kmWeight_le_one {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (i : ι) :
    kmWeight X δ i ≤ 1 := by
  have h1 : 1 ≤ atRiskCount X (X i) := by
    rw [atRiskCount_def]
    exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  exact (kmWeight_le_inv_atRiskCount X δ i).trans (inv_le_one_of_one_le₀ (by exact_mod_cast h1))

/-- Permutation invariance of `kmWeight` under reindexing along an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem kmWeight_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (δ : ι → Bool) (i : ι') :
    kmWeight (X ∘ e) (δ ∘ e) i = kmWeight X δ (e i) := by
  have hll : leftLim (kaplanMeier (X ∘ e) (δ ∘ e)) (X (e i)) =
      leftLim (kaplanMeier X δ) (X (e i)) := by
    congr 1; ext x; exact kaplanMeier_comp_equiv e X δ x
  simp only [kmWeight_eq_ite_leftLim_div, Function.comp_apply, hll, atRiskCount_comp_equiv]

private lemma fin_prod_eventTimeFinset_eq {n : ℕ} (X : Fin n → ℝ) (δ : Fin n → Bool)
    (P : ℝ → Prop) [DecidablePred P] (f : ℝ → ℝ) :
    (∏ u ∈ (eventTimeFinset X δ).filter P, f u) =
      ∏ k : Fin n,
        if δ k = true ∧ P (X k) ∧ ∀ l : Fin n, l < k → ¬(δ l = true ∧ X l = X k) then f (X k)
        else 1 := by
  classical
  have hne_of {u : ℝ} (hu : u ∈ (eventTimeFinset X δ).filter P) :
      (Finset.univ.filter fun k : Fin n ↦ δ k = true ∧ X k = u).Nonempty := by
    obtain ⟨⟨i, hδ, rfl⟩, _⟩ := by simpa only [Finset.mem_filter, mem_eventTimeFinset_iff] using hu
    exact ⟨i, by simp [hδ]⟩
  rw [← Finset.prod_filter]
  refine Finset.prod_bij'
    (fun u hu ↦ (Finset.univ.filter fun k : Fin n ↦ δ k = true ∧ X k = u).min' (hne_of hu))
    (fun k _ ↦ X k)
    (fun u hu ↦ by
      obtain ⟨_, hPu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hδ₀, hX₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ (hne_of hu))).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ₀, hX₀.symm ▸ hPu, fun l hl hc ↦ ?_⟩
      exact hl.not_ge (Finset.min'_le _ l
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2.trans hX₀⟩)))
    (fun k hk ↦ by
      obtain ⟨_, hδk, hPk, _⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨k, hδk, rfl⟩, hPk⟩)
    (fun u hu ↦ (Finset.mem_filter.mp (Finset.min'_mem _ (hne_of hu))).2.2)
    (fun k hk ↦ by
      obtain ⟨_, hδk, _, hmin⟩ := Finset.mem_filter.mp hk
      have hne : (Finset.univ.filter fun l : Fin n ↦ δ l = true ∧ X l = X k).Nonempty :=
        ⟨k, by simp [hδk]⟩
      rcases (Finset.min'_le _ k (by simp [hδk] :
          k ∈ Finset.univ.filter fun l : Fin n ↦ δ l = true ∧ X l = X k)).eq_or_lt with heq | hlt
      · exact heq
      · exact False.elim (hmin _ hlt (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2))
    (fun u hu ↦ by rw [(Finset.mem_filter.mp (Finset.min'_mem _ (hne_of hu))).2.2])

private lemma measurable_atRiskCount_eval {ι : Type*} [Fintype ι] :
    Measurable fun p : (ι → ℝ) × ℝ ↦ (atRiskCount p.1 p.2 : ℝ) := by
  have heq : (fun p : (ι → ℝ) × ℝ ↦ (atRiskCount p.1 p.2 : ℝ)) =
      fun p ↦ ∑ j : ι, if p.2 ≤ p.1 j then (1 : ℝ) else 0 := by
    ext p; rw [atRiskCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
    (measurableSet_le measurable_snd ((measurable_pi_apply j).comp measurable_fst))
    measurable_const measurable_const

private lemma measurable_km_prod_aux {ι : Type*} [Fintype ι]
    {R : ℝ → ℝ → Prop} [∀ a b, Decidable (R a b)]
    (hR : ∀ j : ι, MeasurableSet {p : ((ι → ℝ) × (ι → Bool)) × ℝ | R (p.1.1 j) p.2}) :
    Measurable fun p : ((ι → ℝ) × (ι → Bool)) × ℝ ↦
      ∏ u ∈ (eventTimeFinset p.1.1 p.1.2).filter (fun u ↦ R u p.2),
        (1 - (eventCountAt p.1.1 p.1.2 u : ℝ) / (atRiskCount p.1.1 u : ℝ)) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hev : Measurable fun p : ((ι → ℝ) × (ι → Bool)) × ℝ ↦
      (eventCountAt p.1.1 p.1.2 p.2 : ℝ) := by
    have heq : (fun p : ((ι → ℝ) × (ι → Bool)) × ℝ ↦ (eventCountAt p.1.1 p.1.2 p.2 : ℝ)) =
        fun p ↦ ∑ j : ι, if p.1.1 j = p.2 ∧ p.1.2 j = true then (1 : ℝ) else 0 := by
      ext p; rw [eventCountAt_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hs : MeasurableSet {p : ((ι → ℝ) × (ι → Bool)) × ℝ | p.1.1 j = p.2 ∧ p.1.2 j = true} :=
      MeasurableSet.inter
        (measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
          measurable_snd)
        (measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
          measurable_const)
    exact Measurable.ite hs measurable_const measurable_const
  have heq : (fun p : ((ι → ℝ) × (ι → Bool)) × ℝ ↦
      ∏ u ∈ (eventTimeFinset p.1.1 p.1.2).filter (fun u ↦ R u p.2),
        (1 - (eventCountAt p.1.1 p.1.2 u : ℝ) / (atRiskCount p.1.1 u : ℝ))) =
      fun p ↦ ∏ k : Fin (Fintype.card ι),
        if p.1.2 (e k) = true ∧ R (p.1.1 (e k)) p.2 ∧
            ∀ l : Fin (Fintype.card ι), l < k →
              ¬(p.1.2 (e l) = true ∧ p.1.1 (e l) = p.1.1 (e k)) then
          1 - (eventCountAt p.1.1 p.1.2 (p.1.1 (e k)) : ℝ) /
            (atRiskCount p.1.1 (p.1.1 (e k)) : ℝ)
        else 1 := by
    ext p
    rw [← eventTimeFinset_comp_equiv e p.1.1 p.1.2,
      fin_prod_eventTimeFinset_eq (p.1.1 ∘ e) (p.1.2 ∘ e) (fun u ↦ R u p.2)]; rfl
  rw [heq]
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  have hs₁ : MeasurableSet {p : ((ι → ℝ) × (ι → Bool)) × ℝ | p.1.2 (e k) = true} :=
    measurableSet_eq_fun ((measurable_pi_apply (e k)).comp (measurable_snd.comp measurable_fst))
      measurable_const
  have hs₃ : MeasurableSet {p : ((ι → ℝ) × (ι → Bool)) × ℝ |
      ∀ l : Fin (Fintype.card ι), l < k →
        ¬(p.1.2 (e l) = true ∧ p.1.1 (e l) = p.1.1 (e k))} := by
    have hset : {p : ((ι → ℝ) × (ι → Bool)) × ℝ |
        ∀ l : Fin (Fintype.card ι), l < k →
          ¬(p.1.2 (e l) = true ∧ p.1.1 (e l) = p.1.1 (e k))} =
        ⋂ l ∈ Finset.univ.filter (· < k),
          ({p | p.1.2 (e l) = true} ∩ {p | p.1.1 (e l) = p.1.1 (e k)})ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hset]
    refine Finset.measurableSet_biInter _ fun l _ ↦ MeasurableSet.compl (MeasurableSet.inter
      (measurableSet_eq_fun ((measurable_pi_apply (e l)).comp (measurable_snd.comp measurable_fst))
        measurable_const)
      (measurableSet_eq_fun ((measurable_pi_apply (e l)).comp (measurable_fst.comp measurable_fst))
        ((measurable_pi_apply (e k)).comp (measurable_fst.comp measurable_fst))))
  have hs_all : MeasurableSet {p : ((ι → ℝ) × (ι → Bool)) × ℝ |
      p.1.2 (e k) = true ∧ R (p.1.1 (e k)) p.2 ∧
        ∀ l : Fin (Fintype.card ι), l < k →
          ¬(p.1.2 (e l) = true ∧ p.1.1 (e l) = p.1.1 (e k))} :=
    hs₁.inter ((hR (e k)).inter hs₃)
  have hek : Measurable fun p : ((ι → ℝ) × (ι → Bool)) × ℝ ↦ p.1.1 (e k) :=
    (measurable_pi_apply (e k)).comp (measurable_fst.comp measurable_fst)
  exact Measurable.ite hs_all
    (measurable_const.sub ((hev.comp (measurable_fst.prodMk hek)).div
      (measurable_atRiskCount_eval.comp ((measurable_fst.comp measurable_fst).prodMk hek))))
    measurable_const

/-- Borel measurability of `(X, δ) ↦ kmWeight X δ i` on `(ι → ℝ) × (ι → Bool)`. -/
theorem measurable_kmWeight_pair {ι : Type*} [Fintype ι] (i : ι) :
    Measurable fun p : (ι → ℝ) × (ι → Bool) ↦ kmWeight p.1 p.2 i := by
  have hll : Measurable fun p : ((ι → ℝ) × (ι → Bool)) × ℝ ↦
      leftLim (kaplanMeier p.1.1 p.1.2) p.2 := by
    simp_rw [leftLim_kaplanMeier]
    exact measurable_km_prod_aux fun j ↦
      measurableSet_lt ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
        measurable_snd
  simp_rw [kmWeight_eq_ite_leftLim_div]
  refine Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const)
    ((hll.comp (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_fst))).div
      (measurable_atRiskCount_eval.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_fst))))
    measurable_const

/-- Measurability of `ω ↦ kaplanMeier (fun i ↦ X i ω) (fun i ↦ δ i ω) x` for measurable finite
families `X` and `δ`. -/
@[fun_prop]
theorem measurable_kaplanMeier_sample {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : ι → Ω → ℝ} {δ : ι → Ω → Bool} (hX : ∀ i, Measurable (X i)) (hδ : ∀ i, Measurable (δ i))
    (x : ℝ) :
    Measurable fun ω ↦ kaplanMeier (fun i ↦ X i ω) (fun i ↦ δ i ω) x := by
  have hkm : Measurable fun p : ((ι → ℝ) × (ι → Bool)) × ℝ ↦ kaplanMeier p.1.1 p.1.2 p.2 := by
    simp_rw [kaplanMeier_def]
    exact measurable_km_prod_aux fun j ↦
      measurableSet_le ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
        measurable_snd
  exact hkm.comp (((measurable_pi_iff.mpr hX).prodMk (measurable_pi_iff.mpr hδ)).prodMk
    measurable_const)

/-- Measurability of `ω ↦ kmWeight (fun j ↦ X j ω) (fun j ↦ δ j ω) i` for measurable finite
families `X` and `δ`. -/
@[fun_prop]
theorem measurable_kmWeight_sample {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : ι → Ω → ℝ} {δ : ι → Ω → Bool} (hX : ∀ j, Measurable (X j)) (hδ : ∀ j, Measurable (δ j))
    (i : ι) :
    Measurable fun ω ↦ kmWeight (fun j ↦ X j ω) (fun j ↦ δ j ω) i :=
  (measurable_kmWeight_pair i).comp ((measurable_pi_iff.mpr hX).prodMk (measurable_pi_iff.mpr hδ))

/-- Grouping a `kmWeight`-weighted sum over `ι` by distinct uncensored event times reduces it to
the downward jumps of `kaplanMeier`. -/
theorem sum_kmWeight_mul {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (g : ℝ → ℝ) :
    (∑ i : ι, kmWeight X δ i * g (X i)) =
      ∑ u ∈ eventTimeFinset X δ, (leftLim (kaplanMeier X δ) u - kaplanMeier X δ u) * g u := by
  classical
  let A : Finset ι := Finset.univ.filter fun i ↦ δ i = true
  have hsplit : (∑ i : ι, kmWeight X δ i * g (X i)) = ∑ i ∈ A, kmWeight X δ i * g (X i) := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    intro i _ hiA
    have hδ : δ i = false := by
      cases h : δ i <;> [rfl; exact False.elim (hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
    simp [hδ]
  rw [hsplit, eventTimeFinset_def]
  change ∑ i ∈ A, kmWeight X δ i * g (X i) =
    ∑ u ∈ A.image X, (leftLim (kaplanMeier X δ) u - kaplanMeier X δ u) * g u
  rw [Finset.sum_image']
  intro i hiA
  have hδi : δ i = true := (Finset.mem_filter.mp hiA).2
  have hd_ne : (eventCountAt X δ (X i) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_le_eventCountAt_of_mem_eventTimeFinset
      (mem_eventTimeFinset_iff.mpr ⟨i, hδi, rfl⟩))).ne'
  have hfilter : A.filter (fun j ↦ X j = X i) =
      Finset.univ.filter (fun j ↦ X j = X i ∧ δ j = true) := by
    ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hcongr : ∑ j ∈ A.filter (fun j ↦ X j = X i), kmWeight X δ j * g (X j) =
      ∑ _j ∈ A.filter (fun j ↦ X j = X i),
        ((leftLim (kaplanMeier X δ) (X i) - kaplanMeier X δ (X i)) /
          (eventCountAt X δ (X i) : ℝ)) * g (X i) :=
    Finset.sum_congr rfl fun j hj ↦ by
      obtain ⟨hjA, hXj⟩ := Finset.mem_filter.mp hj
      rw [kmWeight_def, ite_eq_left (Finset.mem_filter.mp hjA).2, hXj]
  rw [hcongr, Finset.sum_const, hfilter, ← eventCountAt_def, nsmul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ hd_ne]

/-- Telescoping sum of Kaplan–Meier downward jumps over `(a, b]` for `a ≤ b`. -/
theorem sum_leftLim_sub_kaplanMeier_Ioc {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool)
    {a b : ℝ} (hab : a ≤ b) :
    (∑ u ∈ (eventTimeFinset X δ).filter (fun u ↦ a < u ∧ u ≤ b),
        (leftLim (kaplanMeier X δ) u - kaplanMeier X δ u)) =
      kaplanMeier X δ a - kaplanMeier X δ b := by
  let S := (eventTimeFinset X δ).filter (fun u ↦ a < u ∧ u ≤ b)
  let p : ℝ → ℝ := fun u ↦ (eventCountAt X δ u : ℝ) / (atRiskCount X u : ℝ)
  have hdiff := Finset.prod_sub_prod_of_linearOrder S (fun u ↦ 1 - p u) (fun _ ↦ (1 : ℝ))
  rw [Finset.prod_const_one] at hdiff
  rw [kaplanMeier_eq_mul_prod_Ioc X δ hab]
  change (∑ u ∈ S, (leftLim (kaplanMeier X δ) u - kaplanMeier X δ u)) =
    kaplanMeier X δ a - kaplanMeier X δ a * ∏ i ∈ S, (1 - p i)
  have hrhs : kaplanMeier X δ a - kaplanMeier X δ a * ∏ i ∈ S, (1 - p i) =
      ∑ u ∈ S, kaplanMeier X δ a * (∏ v ∈ S with v < u, (1 - p v)) * p u := by
    have hsub : kaplanMeier X δ a - kaplanMeier X δ a * ∏ i ∈ S, (1 - p i) =
        -(kaplanMeier X δ a * ((∏ i ∈ S, (1 - p i)) - 1)) := by ring
    rw [hsub, hdiff, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_const_one]; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨_, hau, _⟩ := Finset.mem_filter.mp hu
  have hpre : S.filter (· < u) = (eventTimeFinset X δ).filter (fun v ↦ a < v ∧ v < u) := by
    ext v; simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨⟨hvD, hav, _⟩, hvu⟩ ↦ ⟨hvD, hav, hvu⟩,
      fun ⟨hvD, hav, hvu⟩ ↦ ⟨⟨hvD, hav, hvu.le.trans (Finset.mem_filter.mp hu).2.2⟩, hvu⟩⟩
  have hunion : (eventTimeFinset X δ).filter (· < u) =
      (eventTimeFinset X δ).filter (· ≤ a) ∪
        (eventTimeFinset X δ).filter (fun v ↦ a < v ∧ v < u) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hvD, hvu⟩ ↦ (le_or_gt v a).imp (fun hva ↦ ⟨hvD, hva⟩) (fun hav ↦ ⟨hvD, hav, hvu⟩),
      by rintro (⟨hvD, hva⟩ | ⟨hvD, _, hvu⟩) <;> [exact ⟨hvD, hva.trans_lt hau⟩; exact ⟨hvD, hvu⟩]⟩
  have hdisj : Disjoint ((eventTimeFinset X δ).filter (· ≤ a))
      ((eventTimeFinset X δ).filter fun v ↦ a < v ∧ v < u) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2.1.not_ge
      (Finset.mem_filter.mp h1).2
  have hll_u : leftLim (kaplanMeier X δ) u =
      kaplanMeier X δ a * ∏ v ∈ S.filter (· < u), (1 - p v) := by
    rw [leftLim_kaplanMeier, kaplanMeier_def, hpre, hunion, Finset.prod_union hdisj]
  rw [kaplanMeier_eq_leftLim_mul X δ u]
  change leftLim (kaplanMeier X δ) u - leftLim (kaplanMeier X δ) u * (1 - p u) = _
  rw [hll_u]; ring

/-- Exact interval-mass identity: the sum of `kmWeight X δ i` over observations in `(a, b]`
($a \le b$) equals `kaplanMeier X δ a - kaplanMeier X δ b`. -/
theorem sum_kmWeight_Ioc {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) {a b : ℝ}
    (hab : a ≤ b) :
    (∑ i : ι, if a < X i ∧ X i ≤ b then kmWeight X δ i else 0) =
      kaplanMeier X δ a - kaplanMeier X δ b := by
  let g : ℝ → ℝ := fun u ↦ if a < u ∧ u ≤ b then 1 else 0
  have heq : (∑ i : ι, if a < X i ∧ X i ≤ b then kmWeight X δ i else 0) =
      ∑ i : ι, kmWeight X δ i * g (X i) :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [g]; split_ifs <;> ring
  rw [heq, sum_kmWeight_mul, ← sum_leftLim_sub_kaplanMeier_Ioc X δ hab, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by dsimp [g]; split_ifs <;> ring

/-- Exact cumulative-mass identity: for every real threshold `b`, the sum of `kmWeight X δ i`
over `X i ≤ b` equals `1 - kaplanMeier X δ b`. -/
theorem sum_kmWeight_Iic {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (b : ℝ) :
    (∑ i : ι, if X i ≤ b then kmWeight X δ i else 0) = 1 - kaplanMeier X δ b := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [kaplanMeier_of_isEmpty]
  · let a : ℝ := min b (Finset.univ.inf' Finset.univ_nonempty X) - 1
    have hab : a ≤ b := by linarith [min_le_left b (Finset.univ.inf' Finset.univ_nonempty X)]
    have hgt : ∀ i : ι, a < X i := fun i ↦ by
      have := Finset.inf'_le X (Finset.mem_univ i)
      linarith [min_le_right b (Finset.univ.inf' Finset.univ_nonempty X)]
    have hcongr : (∑ i : ι, if X i ≤ b then kmWeight X δ i else 0) =
        ∑ i : ι, if a < X i ∧ X i ≤ b then kmWeight X δ i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [hgt i]
    rw [hcongr, sum_kmWeight_Ioc X δ hab, kaplanMeier_eq_one_of_forall_gt fun i _ ↦ hgt i]

/-- Total Kaplan–Meier weight identity: whenever every observation satisfies $X_i \le M$,
$\sum_i W_i = 1 - \widehat{S}_{\mathrm{KM}}(M)$. -/
theorem sum_kmWeight_eq_one_sub_kaplanMeier {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool)
    {M : ℝ} (hM : ∀ i, X i ≤ M) :
    (∑ i : ι, kmWeight X δ i) = 1 - kaplanMeier X δ M := by
  rw [← sum_kmWeight_Iic X δ M]
  exact Finset.sum_congr rfl fun i _ ↦ (ite_eq_left (hM i)).symm

/-- On every finite sample `(X, δ)`, the Kaplan–Meier weights sum to at most $1$. -/
theorem sum_kmWeight_le_one {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) :
    (∑ i : ι, kmWeight X δ i) ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
    rw [sum_kmWeight_eq_one_sub_kaplanMeier X δ (M := M)
      (fun i ↦ Finset.le_sup' X (Finset.mem_univ i))]
    linarith [kaplanMeier_nonneg X δ M]

/-- Upper-tail Kaplan–Meier weight bound: for every threshold `b`, the sum of `kmWeight X δ i`
over `b < X i` is at most `kaplanMeier X δ b`. -/
theorem sum_kmWeight_Ioi_le {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool) (b : ℝ) :
    (∑ i : ι, if b < X i then kmWeight X δ i else 0) ≤ kaplanMeier X δ b := by
  have hsplit : (∑ i : ι, kmWeight X δ i) =
      (∑ i : ι, if X i ≤ b then kmWeight X δ i else 0) +
        (∑ i : ι, if b < X i then kmWeight X δ i else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rcases le_or_gt (X i) b with hle | hgt <;> [simp [hle, not_lt.mpr hle];
        simp [not_le.mpr hgt, hgt]]
  linarith [sum_kmWeight_le_one X δ, sum_kmWeight_Iic X δ b]

/-- Uncensored reduction: under complete observation (`δ = fun _ ↦ true`, allowing arbitrary ties),
every Kaplan–Meier jump weight equals $1 / |\iota|$. -/
theorem kmWeight_true {ι : Type*} [Fintype ι] (X : ι → ℝ) (i : ι) :
    kmWeight X (fun _ ↦ true) i = 1 / (Fintype.card ι : ℝ) := by
  let _ : Nonempty ι := ⟨i⟩
  have hll : leftLim (kaplanMeier X (fun _ ↦ true)) (X i) =
      (atRiskCount X (X i) : ℝ) / (Fintype.card ι : ℝ) := by
    refine leftLim_eq_of_tendsto ?_
    let L := Finset.univ.filter fun j : ι ↦ X j < X i
    have hev : ∀ᶠ s : ℝ in 𝓝[<] (X i),
        (Finset.univ.filter fun j : ι ↦ s < X j) = Finset.univ.filter fun j : ι ↦ X i ≤ X j := by
      rcases L.eq_empty_or_nonempty with hLe | hLne
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < X i)
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun _ ↦ le_of_not_gt fun hlt ↦ ?_, fun hle ↦ hs.trans_le hle⟩
        have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        simp [hLe] at hjL
      · let m := (L.image X).max' (hLne.image X)
        obtain ⟨j₀, hj₀L, hXj₀⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hLne.image X))
        change X j₀ = m at hXj₀
        have hm_lt : m < X i := by rw [← hXj₀]; exact (Finset.mem_filter.mp hj₀L).2
        filter_upwards [Ioo_mem_nhdsLT hm_lt] with s ⟨hs₁, hs₂⟩
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hsj ↦ le_of_not_gt fun hlt ↦ hs₁.not_ge (hsj.le.trans (Finset.le_max' _ (X j)
          (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩))),
          fun hle ↦ hs₂.trans_le hle⟩
    exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by
      rw [kaplanMeier_true_eq_card_div, hs, ← atRiskCount_def])
  have h1 : 1 ≤ atRiskCount X (X i) := by
    rw [atRiskCount_def]
    exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hY_ne : (atRiskCount X (X i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kmWeight_eq_leftLim_div_atRiskCount rfl, hll, div_right_comm, div_self hY_ne]

private lemma atRiskCount_of_strictMono {n : ℕ} {X : Fin n → ℝ} (hX : StrictMono X) (i : Fin n) :
    atRiskCount X (X i) = n - i.1 := by
  rw [atRiskCount_def]
  have hset : (Finset.univ.filter fun j : Fin n ↦ X i ≤ X j) = Finset.Ici i := by
    ext j; simp [hX.le_iff_le]
  rw [hset, Fin.card_Ici]

/-- Stute ordered-sample product formula for Kaplan–Meier integral weights: when
$X : \mathrm{Fin}\,n \to \mathbb{R}$ is strictly increasing,
$$W_{i:n} = \frac{\mathbf{1}_{\delta_i}}{n - i}
  \prod_{j < i} \left(\frac{n - j - 1}{n - j}\right)^{\mathbf{1}_{\delta_j}}.$$ -/
theorem kmWeight_eq_stute_prod_of_strictMono {n : ℕ} {X : Fin n → ℝ} (hX : StrictMono X)
    (δ : Fin n → Bool) (i : Fin n) :
    kmWeight X δ i =
      (if δ i then (1 : ℝ) else 0) / (n - i.1 : ℝ) *
        ∏ j ∈ Finset.univ.filter (· < i),
          (((n - j.1 - 1 : ℕ) : ℝ) / (n - j.1 : ℝ)) ^ (if δ j then (1 : ℝ) else 0) := by
  by_cases hδi : δ i = true
  · rw [kmWeight_eq_leftLim_div_atRiskCount hδi, atRiskCount_of_strictMono hX i,
      Nat.cast_sub i.2.le, ite_eq_left hδi]
    have hll_eq : leftLim (kaplanMeier X δ) (X i) =
        ∏ j ∈ Finset.univ.filter (· < i),
          (((n - j.1 - 1 : ℕ) : ℝ) / (n - j.1 : ℝ)) ^ (if δ j then (1 : ℝ) else 0) := by
      rw [leftLim_kaplanMeier]
      have himg : (eventTimeFinset X δ).filter (· < X i) =
          (Finset.univ.filter fun j : Fin n ↦ j < i ∧ δ j = true).image X := by
        ext u; simp only [Finset.mem_filter, mem_eventTimeFinset_iff, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨j, hδj, hXj⟩, hj⟩ ↦ ⟨j, ⟨hX.lt_iff_lt.mp (hXj ▸ hj), hδj⟩, hXj⟩,
          fun ⟨j, ⟨hji, hδj⟩, hXj⟩ ↦ ⟨⟨j, hδj, hXj⟩, hXj ▸ hX hji⟩⟩
      rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ hX.injective h),
        ← Finset.prod_subset (s₁ := Finset.univ.filter fun j : Fin n ↦ j < i ∧ δ j = true)
          (s₂ := Finset.univ.filter (· < i))
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
          (fun j hj hnot ↦ by
            have hδj : δ j = false := by
              cases h : δ j <;> [rfl; exact False.elim (hnot (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, h⟩))]
            simp [hδj])]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      obtain ⟨_, _, hδj⟩ := Finset.mem_filter.mp hj
      have hd1 : eventCountAt X δ (X j) = 1 := by
        rw [eventCountAt_def]
        have hset : (Finset.univ.filter fun k : Fin n ↦ X k = X j ∧ δ k = true) = {j} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            hX.injective.eq_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hδj⟩⟩
        simp [hset]
      have hnj1 : ((n - j.1 - 1 : ℕ) : ℝ) = (n : ℝ) - (j.1 : ℝ) - 1 := by
        have hle1 : j.1 + 1 ≤ n := j.2
        rw [show n - j.1 - 1 = n - (j.1 + 1) by omega, Nat.cast_sub hle1, Nat.cast_add,
          Nat.cast_one]; ring
      have hpos : (n : ℝ) - (j.1 : ℝ) ≠ 0 := by
        linarith [show (j.1 : ℝ) < n from Nat.cast_lt.mpr j.2]
      rw [ite_eq_left hδj, Real.rpow_one, hd1, atRiskCount_of_strictMono hX j, Nat.cast_sub j.2.le,
        hnj1, Nat.cast_one, one_sub_div hpos]
    rw [hll_eq]; ring
  · have hδf : δ i = false := by cases h : δ i <;> [rfl; exact False.elim (hδi h)]
    simp [hδf]

/-- Ordered-sample product expression in which every factor prior to index $i$ carries the outer
exponent $\delta_{(i:n)}$ (`δ i`) rather than the running indicator $\delta_{(j:n)}$ (`δ j`). -/
noncomputable def literalPaperKmWeight {n : ℕ} (δ : Fin n → Bool) (i : Fin n) : ℝ :=
  (if δ i then (1 : ℝ) else 0) / (n - i.1 : ℝ) *
    ∏ j ∈ Finset.univ.filter (· < i),
      (((n - j.1 - 1 : ℕ) : ℝ) / (n - j.1 : ℝ)) ^ (if δ i then (1 : ℝ) else 0)

/-- Definitional expansion of `literalPaperKmWeight`. -/
theorem literalPaperKmWeight_def {n : ℕ} (δ : Fin n → Bool) (i : Fin n) :
    literalPaperKmWeight δ i =
      (if δ i then (1 : ℝ) else 0) / (n - i.1 : ℝ) *
        ∏ j ∈ Finset.univ.filter (· < i),
          (((n - j.1 - 1 : ℕ) : ℝ) / (n - j.1 : ℝ)) ^ (if δ i then (1 : ℝ) else 0) := by rfl

private lemma prod_telescope_fin {n : ℕ} :
    ∀ k : ℕ, (hk : k < n) →
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k),
          (((n - j.1 - 1 : ℕ) : ℝ) / (n - j.1 : ℝ))) = ((n : ℝ) - (k : ℝ)) / (n : ℝ)
  | 0, hk => by
    rw [show (Finset.univ.filter fun j : Fin n ↦ j.1 < 0) = ∅ by simp, Finset.prod_empty,
      Nat.cast_zero, sub_zero, div_self (Nat.cast_ne_zero.mpr (by omega))]
  | k + 1, hk => by
    let kFin : Fin n := ⟨k, by omega⟩
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ j.1 < k + 1) =
        insert kFin (Finset.univ.filter fun j : Fin n ↦ j.1 < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, kFin]
      omega
    have hnk1 : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      rw [show n - k - 1 = n - (k + 1) by omega, Nat.cast_sub hk.le]
    have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
      linarith [show (k : ℝ) < n from Nat.cast_lt.mpr (by omega)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsplit, Finset.prod_insert (by simp [kFin]), prod_telescope_fin k (by omega)]
    change (((n - k - 1 : ℕ) : ℝ) / ((n : ℝ) - (k : ℝ))) * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) =
      ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) / (n : ℝ)
    rw [hnk1]; field_simp [hnk_ne, hn_ne]

/-- With the outer exponent `δ i` on every product factor, the product telescopes identically to
`1 / n` whenever `δ i = true`, ignoring all censoring indicators prior to `i`. -/
theorem literalPaperKmWeight_eq_ite_one_div {n : ℕ} (δ : Fin n → Bool) (i : Fin n) :
    literalPaperKmWeight δ i = if δ i then 1 / (n : ℝ) else 0 := by
  rw [literalPaperKmWeight_def]
  by_cases hδ : δ i = true
  · rw [ite_eq_left hδ, ite_eq_left hδ]
    have hi_lt : i.1 < n := i.2
    have hni_ne : (n : ℝ) - (i.1 : ℝ) ≠ 0 := by
      linarith [show (i.1 : ℝ) < n from Nat.cast_lt.mpr hi_lt]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (∏ j ∈ Finset.univ.filter (· < i),
          (((n - j.1 - 1 : ℕ) : ℝ) / (n - j.1 : ℝ)) ^ (1 : ℝ)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
          (((n - j.1 - 1 : ℕ) : ℝ) / (n - j.1 : ℝ)) from
        Finset.prod_congr rfl fun _ _ ↦ Real.rpow_one _,
      prod_telescope_fin i.1 hi_lt]
    field_simp [hni_ne, hn_ne]
  · simp [hδ]

/-- Concrete `Fin 2` discrepancy witness: on strictly positive ordered observations `X = ![1, 2]`
with first observation right-censored and second uncensored (`δ = ![false, true]`),
`literalPaperKmWeight δ 1 = 1 / 2` whereas `kmWeight X δ 1 = 1`. -/
theorem exists_strictMono_literalPaperKmWeight_ne_kmWeight :
    ∃ (X : Fin 2 → ℝ) (δ : Fin 2 → Bool),
      (∀ i, 0 < X i) ∧ StrictMono X ∧
        literalPaperKmWeight δ 1 = 1 / 2 ∧ kmWeight X δ 1 = 1 ∧
        literalPaperKmWeight δ 1 ≠ kmWeight X δ 1 := by
  let X : Fin 2 → ℝ := ![1, 2]
  let δ : Fin 2 → Bool := ![false, true]
  have hmono : StrictMono X := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [X] at hij ⊢
  have hlit : literalPaperKmWeight δ 1 = 1 / 2 := by
    rw [literalPaperKmWeight_eq_ite_one_div]; norm_num [δ]
  have hkm : kmWeight X δ 1 = 1 := by
    rw [kmWeight_eq_stute_prod_of_strictMono hmono,
      show (Finset.univ.filter fun j : Fin 2 ↦ j < 1) = {0} by ext j; fin_cases j <;> simp,
      Finset.prod_singleton]; norm_num [δ]
  exact ⟨X, δ, fun i ↦ by fin_cases i <;> norm_num [X], hmono, hlit, hkm, by linarith⟩

/-- Continuous-law positive-probability discrepancy witness under independent atomless lifetime and
censoring laws `P = expMeasure 1` and `Q = expMeasure 1` on `(0, ∞)` with finite second moments:
on the canonical `n = 2` product probability space, the event where all observed times are strictly
positive, strictly increasing, and `literalPaperKmWeight δ 1 ≠ kmWeight X δ 1` has strictly
positive probability. -/
theorem exists_continuous_posProb_literalPaperKmWeight_ne_kmWeight :
    ∃ (P Q : Measure ℝ) (μ : Measure (Fin 2 → ℝ × ℝ))
      (T C : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ),
      P = expMeasure 1 ∧ Q = expMeasure 1 ∧
      μ = Measure.pi (fun _ : Fin 2 ↦ P.prod Q) ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      NullSingletonClass P ∧ NullSingletonClass Q ∧
      P (Set.Iic 0) = 0 ∧ Q (Set.Iic 0) = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ 2) P ∧ Integrable (fun x : ℝ ↦ x ^ 2) Q ∧
      IsProbabilityMeasure μ ∧
      iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ ∧
      (∀ i, IndepFun (T i) (C i) μ) ∧
      (∀ i, HasLaw (T i) P μ) ∧ (∀ i, HasLaw (C i) Q μ) ∧
      0 < μ {ω | (∀ i : Fin 2, 0 < censoredTime (T i) (C i) ω) ∧
        StrictMono (fun i : Fin 2 ↦ censoredTime (T i) (C i) ω) ∧
        literalPaperKmWeight (fun i : Fin 2 ↦ eventIndicator (T i) (C i) ω) 1 ≠
          kmWeight (fun i : Fin 2 ↦ censoredTime (T i) (C i) ω)
            (fun i : Fin 2 ↦ eventIndicator (T i) (C i) ω) 1} := by
  let P : Measure ℝ := expMeasure 1
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_expMeasure one_pos
  let ν : Measure (ℝ × ℝ) := P.prod P
  let μ : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ ↦ ν
  let T : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1
  let C : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hP0 : P (Set.Iic 0) = 0 := by
    change P {a | a ≤ 0} = 0
    simpa only [not_lt] using ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
  have hP2 : Integrable (fun x : ℝ ↦ x ^ 2) P :=
    TauCeti.Probability.integrable_pow_expMeasure one_pos 2
  have hiid : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have heval : ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → ℝ × ℝ ↦ ω i) ν μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ ν) i).hasLaw
  have hT : ∀ i : Fin 2, HasLaw (T i) P μ := fun i ↦
    measurePreserving_fst.fun_comp_hasLaw (heval i)
  have hC : ∀ i : Fin 2, HasLaw (C i) P μ := fun i ↦
    measurePreserving_snd.fun_comp_hasLaw (heval i)
  have hTC : ∀ i : Fin 2, IndepFun (T i) (C i) μ := fun i ↦
    (indepFun_iff_hasLaw_prodMk_prod (hT i) (hC i)).mpr (heval i)
  have hIoc : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < P (Set.Ioc a b) := fun {a b} ha hab ↦ by
    have hb : 0 ≤ b := ha.trans hab.le
    have hdiff_eq : Set.Ioc a b = Set.Ioi a \ Set.Ioi b := by ext x; simp
    rw [hdiff_eq, measure_sdiff (Set.Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet
      (measure_ne_top P _), TauCeti.Probability.measure_Ioi_expMeasure one_pos a,
      TauCeti.Probability.measure_Ioi_expMeasure one_pos b, ite_eq_left ha, ite_eq_left hb,
      one_mul, one_mul]
    exact tsub_pos_of_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (Real.exp_lt_exp.mpr (neg_lt_neg hab)))
  let S : Fin 2 → Set (ℝ × ℝ) :=
    ![Set.Ioc 1 2 ×ˢ Set.Ioc (1 / 2) 1, Set.Ioc 2 3 ×ˢ Set.Ioc 3 4]
  have hpos_R : 0 < μ (Set.univ.pi S) := by
    rw [Measure.pi_pi, Fin.prod_univ_two]
    have hS0 : 0 < ν (S 0) := by
      dsimp [ν, S]; rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hIoc (by norm_num) (by norm_num)).ne'
        (hIoc (by norm_num) (by norm_num)).ne'
    have hS1 : 0 < ν (S 1) := by
      dsimp [ν, S]; rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hIoc (by norm_num) (by norm_num)).ne'
        (hIoc (by norm_num) (by norm_num)).ne'
    exact ENNReal.mul_pos hS0.ne' hS1.ne'
  refine ⟨P, P, μ, T, C, rfl, rfl, rfl, inferInstance, inferInstance, inferInstance,
    inferInstance, hP0, hP0, hP2, hP2, inferInstance, hiid, hTC, hT, hC,
    hpos_R.trans_le (measure_mono fun ω hω ↦ ?_)⟩
  have hω0 : ω 0 ∈ S 0 := hω 0 (Set.mem_univ 0)
  have hω1 : ω 1 ∈ S 1 := hω 1 (Set.mem_univ 1)
  dsimp [S] at hω0 hω1
  obtain ⟨⟨ht0_gt, _⟩, ⟨hc0_gt, hc0_le⟩⟩ := hω0
  obtain ⟨⟨ht1_gt, ht1_le⟩, ⟨hc1_gt, _⟩⟩ := hω1
  let Xω : Fin 2 → ℝ := fun i ↦ censoredTime (T i) (C i) ω
  let δω : Fin 2 → Bool := fun i ↦ eventIndicator (T i) (C i) ω
  have hX0 : Xω 0 = (ω 0).2 := by
    dsimp [Xω, T, C]; rw [censoredTime_apply]; exact min_eq_right (hc0_le.trans ht0_gt.le)
  have hX1 : Xω 1 = (ω 1).1 := by
    dsimp [Xω, T, C]; rw [censoredTime_apply]; exact min_eq_left (ht1_le.trans hc1_gt.le)
  have hδ0 : δω 0 = false := by
    dsimp [δω, T, C]; rw [eventIndicator_apply]
    exact decide_eq_false (not_le.mpr (hc0_le.trans_lt ht0_gt))
  have hδ1 : δω 1 = true := by
    dsimp [δω, T, C]; rw [eventIndicator_apply]; exact decide_eq_true (ht1_le.trans hc1_gt.le)
  have hpos : ∀ i : Fin 2, 0 < Xω i := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [hX0]; linarith
    · rw [hX1]; linarith
  have hmono : StrictMono Xω := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    · exact False.elim (lt_irrefl _ hij)
    · rw [hX0, hX1]; linarith
    · exact False.elim (Nat.not_lt_zero _ hij)
    · exact False.elim (lt_irrefl _ hij)
  have hlit : literalPaperKmWeight δω 1 = 1 / 2 := by
    rw [literalPaperKmWeight_eq_ite_one_div, ite_eq_left hδ1]; norm_num
  have hkm : kmWeight Xω δω 1 = 1 := by
    rw [kmWeight_eq_stute_prod_of_strictMono hmono,
      show (Finset.univ.filter fun j : Fin 2 ↦ j < 1) = {0} by ext j; fin_cases j <;> simp,
      Finset.prod_singleton, ite_eq_left hδ1, ite_eq_right (by simp [hδ0])]; norm_num
  exact ⟨hpos, hmono, by rw [hlit, hkm]; norm_num⟩

end KmWeight

/-! ### 2. Population Censored Endpoint and Subdistribution Measures -/

section PopulationEndpoint

/-- Region of strictly positive joint survival
$\mathrm{posObsSet}(P, Q) = \{x \in \mathbb{R} : S_P(x) S_Q(x) > 0\}$. -/
def posObsSet (P Q : Measure ℝ) : Set ℝ := {x : ℝ | 0 < survivalFun P x * survivalFun Q x}

theorem posObsSet_def (P Q : Measure ℝ) :
    posObsSet P Q = {x : ℝ | 0 < survivalFun P x * survivalFun Q x} := by rfl

@[simp, grind =]
theorem mem_posObsSet_iff {P Q : Measure ℝ} {x : ℝ} :
    x ∈ posObsSet P Q ↔ 0 < survivalFun P x ∧ 0 < survivalFun Q x := by
  rw [posObsSet_def, Set.mem_ofPred_eq]
  exact ⟨fun h ↦
    ⟨by_contra fun hP ↦ by simp [le_antisymm (not_lt.mp hP) (survivalFun_nonneg P x)] at h,
     by_contra fun hQ ↦ by simp [le_antisymm (not_lt.mp hQ) (survivalFun_nonneg Q x)] at h⟩,
    fun ⟨hP, hQ⟩ ↦ mul_pos hP hQ⟩

theorem notMem_posObsSet_iff {P Q : Measure ℝ} {x : ℝ} :
    x ∉ posObsSet P Q ↔ survivalFun P x * survivalFun Q x = 0 := by
  rw [posObsSet_def, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ le_antisymm h (mul_nonneg (survivalFun_nonneg P x) (survivalFun_nonneg Q x)),
    fun h ↦ h.le⟩

/-- `posObsSet P Q` is downward-closed (`IsLowerSet`). -/
theorem isLowerSet_posObsSet (P Q : Measure ℝ) : IsLowerSet (posObsSet P Q) := fun _ _ hyx hx ↦
  mem_posObsSet_iff.mpr ⟨(mem_posObsSet_iff.mp hx).1.trans_le (antitone_survivalFun P hyx),
    (mem_posObsSet_iff.mp hx).2.trans_le (antitone_survivalFun Q hyx)⟩

/-- `posObsSet P Q` is Borel measurable. -/
theorem measurableSet_posObsSet (P Q : Measure ℝ) : MeasurableSet (posObsSet P Q) :=
  measurableSet_lt measurable_const ((measurable_survivalFun P).mul (measurable_survivalFun Q))

/-- For atomless probability measures `P` and `Q`, `posObsSet P Q` is an open subset of `ℝ`. -/
theorem isOpen_posObsSet (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] : IsOpen (posObsSet P Q) :=
  isOpen_lt continuous_const
    ((continuous_survivalFun_of_noAtoms P).mul (continuous_survivalFun_of_noAtoms Q))

/-- `posObsSet P Q` contains a neighborhood of $-\infty$, hence is always nonempty. -/
theorem eventually_atBot_mem_posObsSet (P Q : Measure ℝ) :
    ∀ᶠ x : ℝ in atBot, x ∈ posObsSet P Q :=
  (show Tendsto (fun x ↦ survivalFun P x * survivalFun Q x) atBot (𝓝 1) by
    simpa using (tendsto_survivalFun_atBot P).mul (tendsto_survivalFun_atBot Q)).eventually
      (lt_mem_nhds zero_lt_one)

theorem posObsSet_nonempty (P Q : Measure ℝ) : (posObsSet P Q).Nonempty :=
  (eventually_atBot_mem_posObsSet P Q).exists

/-- Restricted subdistribution measure $P' = P|_{\mathrm{posObsSet}(P, Q)}$. -/
noncomputable def censoredLimitMeasure (P Q : Measure ℝ) : Measure ℝ :=
  P.restrict (posObsSet P Q)

theorem censoredLimitMeasure_def (P Q : Measure ℝ) :
    censoredLimitMeasure P Q = P.restrict (posObsSet P Q) := by rfl

/-- `censoredLimitMeasure P Q` inherits `IsFiniteMeasure` from `P`. -/
instance instIsFiniteMeasureCensoredLimitMeasure (P Q : Measure ℝ) [IsFiniteMeasure P] :
    IsFiniteMeasure (censoredLimitMeasure P Q) := by rw [censoredLimitMeasure_def]; infer_instance

/-- Normalized conditional probability measure $P'' = P(\cdot \mid \mathrm{posObsSet}(P, Q))$. -/
noncomputable def censoredCondMeasure (P Q : Measure ℝ) : Measure ℝ :=
  ProbabilityTheory.cond P (posObsSet P Q)

theorem censoredCondMeasure_def (P Q : Measure ℝ) :
    censoredCondMeasure P Q = ProbabilityTheory.cond P (posObsSet P Q) := by rfl

/-- Cumulative subdistribution function $P'(x) = P'((-\infty, x])$ of `censoredLimitMeasure P Q`. -/
noncomputable def censoredSubdist (P Q : Measure ℝ) (x : ℝ) : ℝ :=
  (censoredLimitMeasure P Q).real (Set.Iic x)

theorem censoredSubdist_def (P Q : Measure ℝ) (x : ℝ) :
    censoredSubdist P Q x = (censoredLimitMeasure P Q).real (Set.Iic x) := by rfl

/-- Extended-real right endpoint $\tau_{P, Q} = \inf\{x \in \mathbb{R} : S_P(x) S_Q(x) = 0\}$. -/
noncomputable def censoredEndpoint (P Q : Measure ℝ) : EReal :=
  sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | survivalFun P x * survivalFun Q x = 0})

theorem censoredEndpoint_def (P Q : Measure ℝ) :
    censoredEndpoint P Q =
      sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | survivalFun P x * survivalFun Q x = 0}) := by rfl

theorem bot_lt_censoredEndpoint (P Q : Measure ℝ) : (⊥ : EReal) < censoredEndpoint P Q := by
  obtain ⟨x₀, hx₀⟩ := posObsSet_nonempty P Q
  refine (EReal.bot_lt_coe x₀).trans_le (le_sInf ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hzx ↦
    (notMem_posObsSet_iff.mpr hz) (isLowerSet_posObsSet P Q hzx.le hx₀))

/-- Under atomless probability measures `P` and `Q`, $x \in \mathrm{posObsSet}(P, Q)$ holds if and
only if $(x : \overline{\mathbb{R}}) < \tau_{P, Q}$. -/
theorem mem_posObsSet_iff_lt_censoredEndpoint (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] (x : ℝ) :
    x ∈ posObsSet P Q ↔ (x : EReal) < censoredEndpoint P Q := by
  refine ⟨fun hx ↦ ?_, fun hlt ↦
    by_contra fun hx ↦ hlt.not_ge (sInf_le ⟨x, notMem_posObsSet_iff.mp hx, rfl⟩)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_posObsSet P Q) x hx
  have hxε : x + ε / 2 ∈ posObsSet P Q := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
  refine (EReal.coe_lt_coe_iff.mpr (by linarith : x < x + ε / 2)).trans_le (le_sInf ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hlt ↦
    (notMem_posObsSet_iff.mpr hz) (isLowerSet_posObsSet P Q hlt.le hxε))

/-- Below `censoredEndpoint P Q`, `censoredSubdist P Q x` coincides with `cdf P x`. -/
theorem censoredSubdist_eq_cdf_of_lt (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] {x : ℝ}
    (hx : (x : EReal) < censoredEndpoint P Q) :
    censoredSubdist P Q x = cdf P x := by
  have hx_mem : x ∈ posObsSet P Q := (mem_posObsSet_iff_lt_censoredEndpoint P Q x).mpr hx
  rw [censoredSubdist_def, censoredLimitMeasure_def, measureReal_def,
    Measure.restrict_apply measurableSet_Iic,
    Set.inter_eq_left.mpr (fun y hy ↦ isLowerSet_posObsSet P Q hy hx_mem), ← measureReal_def,
    cdf_eq_real]

/-- At or above `censoredEndpoint P Q`, `censoredSubdist P Q x` equals `P.real (posObsSet P Q)`. -/
theorem censoredSubdist_eq_measureReal_posObsSet_of_ge (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] {x : ℝ}
    (hx : censoredEndpoint P Q ≤ (x : EReal)) :
    censoredSubdist P Q x = P.real (posObsSet P Q) := by
  rw [censoredSubdist_def, censoredLimitMeasure_def, measureReal_def,
    Measure.restrict_apply measurableSet_Iic,
    Set.inter_eq_right.mpr (fun y hy ↦ (EReal.coe_lt_coe_iff.mp
      (((mem_posObsSet_iff_lt_censoredEndpoint P Q y).mp hy).trans_le hx)).le), ← measureReal_def]

/-- When `censoredEndpoint P Q = (τ : EReal)` is finite, `posObsSet P Q = Set.Iio τ`, and for all
`x ≥ τ`, `censoredSubdist P Q x = leftLim (cdf P) τ`. -/
theorem censoredSubdist_eq_leftLim_cdf_of_ge (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] [NullSingletonClass Q] {τ x : ℝ}
    (hτ : censoredEndpoint P Q = (τ : EReal)) (hx : τ ≤ x) :
    censoredSubdist P Q x = leftLim (cdf P) τ := by
  have hset : posObsSet P Q = Set.Iio τ := by
    ext y; rw [mem_posObsSet_iff_lt_censoredEndpoint P Q y, hτ, EReal.coe_lt_coe_iff]; rfl
  rw [censoredSubdist_eq_measureReal_posObsSet_of_ge P Q (hτ ▸ EReal.coe_le_coe_iff.mpr hx),
    hset, ← Measure.leftLim_cdf]

/-- When $P((-\infty, 0]) = 0$, the mass of $(0, x]$ under `censoredLimitMeasure P Q` equals
`censoredSubdist P Q x` for every $x \ge 0$. -/
theorem censoredLimitMeasure_real_Ioc_zero (P Q : Measure ℝ) [IsFiniteMeasure P]
    (hP0 : P (Set.Iic 0) = 0) {x : ℝ} (hx : 0 ≤ x) :
    (censoredLimitMeasure P Q).real (Set.Ioc 0 x) = censoredSubdist P Q x := by
  have hnull : (censoredLimitMeasure P Q).real (Set.Iic 0) = 0 := by
    rw [measureReal_def, censoredLimitMeasure_def, Measure.restrict_apply measurableSet_Iic,
      measure_mono_null Set.inter_subset_left hP0, ENNReal.toReal_zero]
  rw [censoredSubdist_def, ← Set.Iic_union_Ioc_eq_Iic hx,
    measureReal_union (Set.disjoint_left.mpr fun _ (h1 : _ ≤ 0) (h2 : 0 < _ ∧ _) ↦ h2.1.not_ge h1)
      measurableSet_Ioc, hnull, zero_add]

/-- Under an atomless probability measure `P`, `{x | survivalFun P x = 0}` has `P`-measure zero. -/
theorem measure_survivalFun_eq_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] : P {x : ℝ | survivalFun P x = 0} = 0 := by
  let S0 : Set ℝ := {x : ℝ | survivalFun P x = 0}
  rcases S0.eq_empty_or_nonempty with hemp | hne
  · simp [S0, hemp]
  · obtain ⟨L, hL⟩ := ((tendsto_survivalFun_atBot P).eventually (lt_mem_nhds zero_lt_one)).exists
    have hbdd : BddBelow S0 := ⟨L, fun x hx ↦ le_of_not_gt fun hxl ↦ by
      have hpos := hL.trans_le (antitone_survivalFun P hxl.le); simp [S0] at hx; linarith⟩
    let a := sInf S0
    have ha_zero : survivalFun P a = 0 := by
      refine le_antisymm (by_contra fun hpos' ↦ ?_) (survivalFun_nonneg P a)
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const (continuous_survivalFun_of_noAtoms P))
          a (lt_of_not_ge hpos')
      obtain ⟨z, hzS0, hza⟩ := exists_lt_of_csInf_lt hne (show a < a + δ / 2 by linarith)
      have hale : a ≤ z := csInf_le hbdd hzS0
      have hz_pos : 0 < survivalFun P z :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
      simp [S0] at hzS0; linarith
    have hIoi : P (Set.Ioi a) = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top P _)).mp
        (by rw [← survivalFun_eq_measureReal_Ioi, ha_zero])
    have hIci_eq : Set.Ici a = {a} ∪ Set.Ioi a := by ext y; simp [le_iff_eq_or_lt, eq_comm]
    exact measure_mono_null (t := Set.Ici a) (fun z hz ↦ csInf_le hbdd hz)
      (hIci_eq ▸ measure_union_null (measure_singleton a) hIoi)

theorem isProbabilityMeasure_censoredCondMeasure {P Q : Measure ℝ} [IsFiniteMeasure P]
    (hpos : 0 < P.real (posObsSet P Q)) :
    IsProbabilityMeasure (censoredCondMeasure P Q) :=
  cond_isProbabilityMeasure fun h0 ↦ by simp [measureReal_def, h0] at hpos

/-- `censoredCondMeasure P Q` inherits `NullSingletonClass` from `P`. -/
instance instNullSingletonClassCensoredCondMeasure (P Q : Measure ℝ) [NullSingletonClass P] :
    NullSingletonClass (censoredCondMeasure P Q) :=
  ⟨fun x ↦ by
    rw [censoredCondMeasure_def, ProbabilityTheory.cond, smul_apply,
      Measure.restrict_apply (MeasurableSet.singleton x), smul_eq_mul,
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩

theorem integral_censoredCondMeasure {P Q : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x, f x ∂(censoredCondMeasure P Q) =
      (∫ x, f x ∂(censoredLimitMeasure P Q)) / P.real (posObsSet P Q) := by
  rw [censoredCondMeasure_def, ProbabilityTheory.cond, censoredLimitMeasure_def,
    integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div, measureReal_def]

theorem integral_integral_censoredCondMeasure {P₀ Q₀ P₁ Q₁ : Measure ℝ} (h : ℝ → ℝ → ℝ) :
    (∫ x, ∫ y, h x y ∂(censoredCondMeasure P₁ Q₁) ∂(censoredCondMeasure P₀ Q₀)) =
      (∫ x, ∫ y, h x y ∂(censoredLimitMeasure P₁ Q₁) ∂(censoredLimitMeasure P₀ Q₀)) /
        (P₀.real (posObsSet P₀ Q₀) * P₁.real (posObsSet P₁ Q₁)) := by
  simp_rw [integral_censoredCondMeasure]; rw [integral_div, div_div]; ring

end PopulationEndpoint

end Papers.arxiv_1901_00833
