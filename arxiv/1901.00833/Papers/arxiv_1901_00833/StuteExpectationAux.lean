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

public import Papers.arxiv_1901_00833.KaplanMeierConsistency

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Auxiliary Stute Kaplan–Meier Sub-Probability Factor Bounds

Measurability, pointwise bounds, and the finite-sample inductive expectation inequality for the
auxiliary Kaplan–Meier sub-probability factor `auxKmFactor` under independent atomless right
censoring in Lean under standard Lean axioms, supporting
`Papers.arxiv_1901_00833.integral_sum_kmWeight_mul_le`.

## Main declarations

- `Papers.arxiv_1901_00833.auxKmFactor`: Stute's sub-probability factor for a single censored
  observation at time `t` given the remaining censored sample.
- `Papers.arxiv_1901_00833.kmWeight_eq_auxKmFactor`: factorization of `kmWeight` in terms of
  `auxKmFactor`.
- `Papers.arxiv_1901_00833.integral_auxKmFactor_le`: inductive expectation upper bound on
  `auxKmFactor` over independent atomless failure times given fixed censoring times.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`):
- Section 5.1 and Stute's (1994) finite-sample Kaplan–Meier moment bound supporting Section 5.3.2
  consistency theorems.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### 1. Stute's Finite-Sample Kaplan–Meier Expectation Bound -/

section StuteExpectationAux

/-- Auxiliary Stute finite-sample product factor at time `t` on an `m`-observation background
sample `(X, δ)` with denominator `1 + Y(u)`. -/
noncomputable def auxKmFactor {m : ℕ} (t : ℝ) (X : Fin m → ℝ) (δ : Fin m → Bool) : ℝ :=
  (1 / (1 + (atRiskCount X t : ℝ))) *
    ∏ u ∈ (eventTimeFinset X δ).filter (· < t),
      (1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ)))

theorem auxKmFactor_def {m : ℕ} (t : ℝ) (X : Fin m → ℝ) (δ : Fin m → Bool) :
    auxKmFactor t X δ =
      (1 / (1 + (atRiskCount X t : ℝ))) *
        ∏ u ∈ (eventTimeFinset X δ).filter (· < t),
          (1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ))) := by rfl

private lemma eventCountAt_le_atRiskCount_aux {ι : Type*} [Fintype ι] (X : ι → ℝ) (δ : ι → Bool)
    (u : ℝ) : eventCountAt X δ u ≤ atRiskCount X u := by
  rw [eventCountAt_def, atRiskCount_def]
  exact Finset.card_le_card fun j hj ↦ by
    obtain ⟨_, hX, _⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX.ge⟩

private lemma auxKmFactor_term_nonneg {m : ℕ} (X : Fin m → ℝ) (δ : Fin m → Bool) (u : ℝ) :
    0 ≤ 1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ)) := by
  refine sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_)
  have hle : (eventCountAt X δ u : ℝ) ≤ (atRiskCount X u : ℝ) :=
    Nat.cast_le.mpr (eventCountAt_le_atRiskCount_aux X δ u)
  linarith

private lemma auxKmFactor_term_le_one {m : ℕ} (X : Fin m → ℝ) (δ : Fin m → Bool) (u : ℝ) :
    1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ)) ≤ 1 :=
  sub_le_self 1 (by positivity)

lemma auxKmFactor_nonneg {m : ℕ} (t : ℝ) (X : Fin m → ℝ) (δ : Fin m → Bool) :
    0 ≤ auxKmFactor t X δ :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun u _ ↦ auxKmFactor_term_nonneg X δ u)

lemma auxKmFactor_le_one {m : ℕ} (t : ℝ) (X : Fin m → ℝ) (δ : Fin m → Bool) :
    auxKmFactor t X δ ≤ 1 := by
  have h1 : 1 / (1 + (atRiskCount X t : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ atRiskCount X t by positivity])
  have h2 : (∏ u ∈ (eventTimeFinset X δ).filter (· < t),
      (1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ)))) ≤ 1 :=
    Finset.prod_le_one₀ (fun u _ ↦ auxKmFactor_term_nonneg X δ u)
      (fun u _ ↦ auxKmFactor_term_le_one X δ u)
  exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun u _ ↦ auxKmFactor_term_nonneg X δ u)
    zero_le_one).trans (one_mul 1).le

private lemma fin_prod_eventTimeFinset_lt_eq {m : ℕ} (X : Fin m → ℝ) (δ : Fin m → Bool)
    (t : ℝ) (f : ℝ → ℝ) :
    (∏ u ∈ (eventTimeFinset X δ).filter (· < t), f u) =
      ∏ k : Fin m,
        if δ k = true ∧ X k < t ∧ ∀ l : Fin m, l < k → ¬(δ l = true ∧ X l = X k) then f (X k)
        else 1 := by
  classical
  have hne_of {u : ℝ} (hu : u ∈ (eventTimeFinset X δ).filter (· < t)) :
      (Finset.univ.filter fun k : Fin m ↦ δ k = true ∧ X k = u).Nonempty := by
    obtain ⟨⟨i, hδ, rfl⟩, _⟩ := by simpa only [Finset.mem_filter, mem_eventTimeFinset_iff] using hu
    exact ⟨i, by simp [hδ]⟩
  rw [← Finset.prod_filter]
  refine Finset.prod_bij'
    (fun u hu ↦ (Finset.univ.filter fun k : Fin m ↦ δ k = true ∧ X k = u).min' (hne_of hu))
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
      have hne : (Finset.univ.filter fun l : Fin m ↦ δ l = true ∧ X l = X k).Nonempty :=
        ⟨k, by simp [hδk]⟩
      rcases (Finset.min'_le _ k (by simp [hδk] :
          k ∈ Finset.univ.filter fun l : Fin m ↦ δ l = true ∧ X l = X k)).eq_or_lt with heq | hlt
      · exact heq
      · exact False.elim (hmin _ hlt (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2))
    (fun u hu ↦ by rw [(Finset.mem_filter.mp (Finset.min'_mem _ (hne_of hu))).2.2])

lemma measurable_auxKmFactor {m : ℕ} :
    Measurable fun p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ ↦
      auxKmFactor p.2 p.1.1 p.1.2 := by
  classical
  have hatRisk : Measurable fun q : (Fin m → ℝ) × ℝ ↦ (atRiskCount q.1 q.2 : ℝ) := by
    have heq : (fun q : (Fin m → ℝ) × ℝ ↦ (atRiskCount q.1 q.2 : ℝ)) =
        fun q ↦ ∑ j : Fin m, if q.2 ≤ q.1 j then (1 : ℝ) else 0 := by
      ext q; rw [atRiskCount_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
      (measurableSet_le measurable_snd ((measurable_pi_apply j).comp measurable_fst))
      measurable_const measurable_const
  have hev : Measurable fun p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ ↦
      (eventCountAt p.1.1 p.1.2 p.2 : ℝ) := by
    have heq : (fun p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ ↦
        (eventCountAt p.1.1 p.1.2 p.2 : ℝ)) =
        fun p ↦ ∑ j : Fin m, if p.1.1 j = p.2 ∧ p.1.2 j = true then (1 : ℝ) else 0 := by
      ext p; rw [eventCountAt_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite (MeasurableSet.inter
      (measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
        measurable_snd)
      (measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
        measurable_const)) measurable_const measurable_const
  have hprod : Measurable fun p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ ↦
      ∏ u ∈ (eventTimeFinset p.1.1 p.1.2).filter (· < p.2),
        (1 - (eventCountAt p.1.1 p.1.2 u : ℝ) / (1 + (atRiskCount p.1.1 u : ℝ))) := by
    have heq : (fun p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ ↦
        ∏ u ∈ (eventTimeFinset p.1.1 p.1.2).filter (· < p.2),
          (1 - (eventCountAt p.1.1 p.1.2 u : ℝ) / (1 + (atRiskCount p.1.1 u : ℝ)))) =
        fun p ↦ ∏ k : Fin m,
          if p.1.2 k = true ∧ p.1.1 k < p.2 ∧
              ∀ l : Fin m, l < k → ¬(p.1.2 l = true ∧ p.1.1 l = p.1.1 k) then
            1 - (eventCountAt p.1.1 p.1.2 (p.1.1 k) : ℝ) /
              (1 + (atRiskCount p.1.1 (p.1.1 k) : ℝ))
          else 1 := by
      ext p; exact fin_prod_eventTimeFinset_lt_eq p.1.1 p.1.2 p.2 _
    rw [heq]
    refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
    have hs₁ : MeasurableSet {p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ | p.1.2 k = true} :=
      measurableSet_eq_fun ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))
        measurable_const
    have hs₂ : MeasurableSet {p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ | p.1.1 k < p.2} :=
      measurableSet_lt ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))
        measurable_snd
    have hs₃ : MeasurableSet {p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ |
        ∀ l : Fin m, l < k → ¬(p.1.2 l = true ∧ p.1.1 l = p.1.1 k)} := by
      have hset : {p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ |
          ∀ l : Fin m, l < k → ¬(p.1.2 l = true ∧ p.1.1 l = p.1.1 k)} =
          ⋂ l ∈ Finset.univ.filter (· < k),
            ({p | p.1.2 l = true} ∩ {p | p.1.1 l = p.1.1 k})ᶜ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
          Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hset]
      exact Finset.measurableSet_biInter _ fun l _ ↦ MeasurableSet.compl (MeasurableSet.inter
        (measurableSet_eq_fun ((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst))
          measurable_const)
        (measurableSet_eq_fun ((measurable_pi_apply l).comp (measurable_fst.comp measurable_fst))
          ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))))
    have hk : Measurable fun p : ((Fin m → ℝ) × (Fin m → Bool)) × ℝ ↦ p.1.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
    exact Measurable.ite (hs₁.inter (hs₂.inter hs₃))
      (measurable_const.sub ((hev.comp (measurable_fst.prodMk hk)).div
        (measurable_const.add
          (hatRisk.comp ((measurable_fst.comp measurable_fst).prodMk hk)))))
      measurable_const
  exact (measurable_const.div (measurable_const.add
    (hatRisk.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).mul hprod

lemma measurable_auxKmFactor_censored {m : ℕ} (t : ℝ) (c : Fin m → ℝ) :
    Measurable fun T : Fin m → ℝ ↦
      auxKmFactor t (fun j ↦ min (T j) (c j)) (fun j ↦ decide (T j ≤ c j)) := by
  have hm1 : Measurable fun T : Fin m → ℝ ↦ fun j : Fin m ↦ min (T j) (c j) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).min measurable_const
  have hm2 : Measurable fun T : Fin m → ℝ ↦ fun j : Fin m ↦ decide (T j ≤ c j) :=
    measurable_pi_iff.mpr fun j ↦ by
      have heq : (fun T : Fin m → ℝ ↦ decide (T j ≤ c j)) =
          fun T ↦ if T j ≤ c j then true else false := by
        ext T; by_cases h : T j ≤ c j <;> simp [h]
      rw [heq]
      exact Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const
  exact measurable_auxKmFactor.comp ((hm1.prodMk hm2).prodMk measurable_const)

private lemma atRiskCount_succAbove_add {m : ℕ} (X : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (u : ℝ) :
    atRiskCount X u = (if u ≤ X i then 1 else 0) + atRiskCount (X ∘ i.succAbove) u := by
  simp only [atRiskCount_def, Finset.card_filter, Function.comp_apply]
  exact Fin.sum_univ_succAbove (fun k ↦ if u ≤ X k then 1 else 0) i

private lemma eventCountAt_succAbove_add {m : ℕ} (X : Fin (m + 1) → ℝ) (δ : Fin (m + 1) → Bool)
    (i : Fin (m + 1)) (u : ℝ) :
    eventCountAt X δ u =
      (if X i = u ∧ δ i = true then 1 else 0) +
        eventCountAt (X ∘ i.succAbove) (δ ∘ i.succAbove) u := by
  simp only [eventCountAt_def, Finset.card_filter, Function.comp_apply]
  exact Fin.sum_univ_succAbove (fun k ↦ if X k = u ∧ δ k = true then 1 else 0) i

lemma kmWeight_eq_auxKmFactor {m : ℕ} (X : Fin (m + 1) → ℝ) (δ : Fin (m + 1) → Bool)
    (i : Fin (m + 1)) :
    kmWeight X δ i =
      (if δ i then (1 : ℝ) else 0) *
        auxKmFactor (X i) (X ∘ i.succAbove) (δ ∘ i.succAbove) := by
  by_cases hδ : δ i = true
  · rw [kmWeight_eq_leftLim_div_atRiskCount hδ, ite_eq_left hδ, one_mul, leftLim_kaplanMeier]
    dsimp [auxKmFactor]
    have hY_Xi : (atRiskCount X (X i) : ℝ) = 1 + (atRiskCount (X ∘ i.succAbove) (X i) : ℝ) := by
      rw [atRiskCount_succAbove_add X i (X i), ite_eq_left le_rfl]; push_cast; rfl
    have hev_set : (eventTimeFinset X δ).filter (· < X i) =
        (eventTimeFinset (X ∘ i.succAbove) (δ ∘ i.succAbove)).filter (· < X i) := by
      ext u; simp only [Finset.mem_filter, mem_eventTimeFinset_iff, Function.comp_apply]
      refine ⟨fun ⟨⟨k, hδk, hXk⟩, hu⟩ ↦ ⟨?_, hu⟩,
        fun ⟨⟨j, hδj, hXj⟩, hu⟩ ↦ ⟨⟨i.succAbove j, hδj, hXj⟩, hu⟩⟩
      rcases eq_or_ne k i with rfl | hne
      · exact False.elim (hu.ne' hXk)
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, hj ▸ hδk, hj ▸ hXk⟩
    rw [hY_Xi, hev_set, div_eq_inv_mul, one_div]
    congr 1; refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hu_lt : u < X i := (Finset.mem_filter.mp hu).2
    have hd_u : eventCountAt X δ u = eventCountAt (X ∘ i.succAbove) (δ ∘ i.succAbove) u := by
      rw [eventCountAt_succAbove_add X δ i u, ite_eq_right (fun h ↦ hu_lt.ne' h.1), zero_add]
    have hY_u : (atRiskCount X u : ℝ) = 1 + (atRiskCount (X ∘ i.succAbove) u : ℝ) := by
      rw [atRiskCount_succAbove_add X i u, ite_eq_left hu_lt.le]; push_cast; rfl
    rw [hd_u, hY_u]
  · simp [hδ]

private lemma prod_telescope_auxKm {m : ℕ} :
    ∀ r : ℕ, r ≤ m →
      (∏ l : Fin r, (((m - l.1 : ℕ) : ℝ) / (1 + ((m - l.1 : ℕ) : ℝ)))) =
        (((m - r : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)
  | 0, _ => by simp only [Fin.prod_univ_zero, Nat.sub_zero]; rw [div_self (by positivity)]
  | r + 1, hr => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_telescope_auxKm r (by omega)]
    have hmr : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    have hmr1 : ((m - (r + 1) : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr, Nat.cast_add, Nat.cast_one]; ring
    have hpos1 : 1 + ((m - r : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hmr1]; rw [hmr] at hpos1 ⊢
    field_simp [hpos1, hpos2]; ring

private def genericTimeSet {m : ℕ} (t : ℝ) (c : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {T | Pairwise (fun j k ↦ T j ≠ T k) ∧ (∀ j k, T j ≠ c k) ∧ ∀ j, T j ≠ t}

private lemma auxKmFactor_eq_one_div_of_forall_le {m : ℕ} {t : ℝ} {c T : Fin m → ℝ}
    (hc : ∀ j, t ≤ c j) (hT : T ∈ genericTimeSet t c) :
    auxKmFactor t (fun j ↦ min (T j) (c j)) (fun j ↦ decide (T j ≤ c j)) =
      1 / ((m : ℝ) + 1) := by
  classical
  obtain ⟨hT_pair, _, _⟩ := hT
  have hT_inj : Function.Injective T := fun j k hjk ↦ by_contra fun hne ↦ hT_pair hne hjk
  let X : Fin m → ℝ := fun j ↦ min (T j) (c j)
  let δ : Fin m → Bool := fun j ↦ decide (T j ≤ c j)
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ T j < t
  let U : Finset ℝ := (eventTimeFinset X δ).filter (· < t)
  have hU_eq : U = S.image T := by
    ext u; simp only [U, S, Finset.mem_filter, mem_eventTimeFinset_iff, Finset.mem_image,
      Finset.mem_univ, true_and, X, δ, decide_eq_true_eq]
    refine ⟨fun ⟨⟨j, hle, hmin⟩, hlt⟩ ↦ ⟨j, ?_, ?_⟩, fun ⟨j, hlt, hTj⟩ ↦ ?_⟩
    · rw [← hmin, min_eq_left hle] at hlt; exact hlt
    · rw [← hmin, min_eq_left hle]
    · have hle : T j ≤ c j := hlt.le.trans (hc j)
      exact ⟨⟨j, hle, by rw [min_eq_left hle, hTj]⟩, hTj ▸ hlt⟩
  have hU_card : U.card = S.card := by
    rw [hU_eq]; exact Finset.card_image_of_injective S hT_inj
  have hS_le : S.card ≤ m := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
  have hAtRisk_t : atRiskCount X t = m - S.card := by
    have hset : (Finset.univ.filter fun j : Fin m ↦ t ≤ X j) = Finset.univ \ S := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_lt,
        X, le_min_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hc j⟩⟩
    rw [atRiskCount_def, hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin]
  let e := U.orderIsoOfFin hU_card
  let f : ℝ → ℝ := fun u ↦ 1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ))
  have hprod_reindex : (∏ u ∈ U, f u) =
      ∏ l : Fin S.card, (((m - l.1 : ℕ) : ℝ) / (1 + ((m - l.1 : ℕ) : ℝ))) := by
    rw [← Finset.prod_attach U f, ← Finset.univ_eq_attach,
      ← e.toEquiv.prod_comp (fun u : U ↦ f u.1)]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hel_mem : (e l).1 ∈ S.image T := hU_eq ▸ (e l).2
    obtain ⟨j₀, hj₀S, hTj₀⟩ := Finset.mem_image.mp hel_mem
    have hj₀_lt : T j₀ < t := (Finset.mem_filter.mp hj₀S).2
    have hj₀_le : T j₀ ≤ c j₀ := hj₀_lt.le.trans (hc j₀)
    have hd_one : eventCountAt X δ (e l).1 = 1 := by
      rw [eventCountAt_def]
      have hset : (Finset.univ.filter fun k : Fin m ↦ X k = (e l).1 ∧ δ k = true) = {j₀} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          X, δ, decide_eq_true_eq]
        refine ⟨fun ⟨hXk, hlec⟩ ↦ hT_inj ?_, fun hk ↦ ?_⟩
        · rw [min_eq_left hlec] at hXk; exact hXk.trans hTj₀.symm
        · subst hk; exact ⟨by rw [min_eq_left hj₀_le, hTj₀], hj₀_le⟩
      simp [hset]
    have hY_l : atRiskCount X (e l).1 = m - l.1 := by
      have hpart : (Finset.univ.filter fun k : Fin m ↦ (e l).1 ≤ X k) =
          (Finset.univ \ S) ∪ S.filter (fun k ↦ (e l).1 ≤ T k) := by
        ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, not_lt, X, le_min_iff]
        by_cases htk : T k < t
        · have hkc : T k ≤ c k := htk.le.trans (hc k)
          have hntk : ¬t ≤ T k := not_le.mpr htk
          exact ⟨fun h ↦ Or.inr ⟨htk, h.1⟩, fun h ↦ h.elim (fun h1 ↦ False.elim (hntk h1))
            (fun h2 ↦ ⟨h2.2, h2.2.trans hkc⟩)⟩
        · have hge : t ≤ T k := not_lt.mp htk
          have huel : (e l).1 < t := hTj₀ ▸ hj₀_lt
          exact ⟨fun _ ↦ Or.inl hge, fun _ ↦ ⟨huel.le.trans hge, huel.le.trans (hc k)⟩⟩
      have hdisj : Disjoint (Finset.univ \ S) (S.filter fun k ↦ (e l).1 ≤ T k) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦
          (Finset.mem_sdiff.mp hk1).2 (Finset.mem_filter.mp hk2).1
      have hcard_S : (S.filter fun k ↦ (e l).1 ≤ T k).card = S.card - l.1 := by
        rw [← Finset.card_image_of_injective _ hT_inj]
        have himg : (S.filter fun k ↦ (e l).1 ≤ T k).image T =
            (Finset.Ici l).image (fun r : Fin S.card ↦ (e r).1) := by
          ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ici]
          refine ⟨fun ⟨k, ⟨hkS, hle⟩, hTk⟩ ↦ ?_, fun ⟨r, hlr, her⟩ ↦ ?_⟩
          · have hvU : v ∈ U := hU_eq ▸ Finset.mem_image.mpr ⟨k, hkS, hTk⟩
            let r : Fin S.card := e.symm ⟨v, hvU⟩
            have her : (e r).1 = v := congr_arg Subtype.val (e.apply_symm_apply ⟨v, hvU⟩)
            refine ⟨r, e.le_iff_le.mp ?_, her⟩
            change (e l).1 ≤ (e r).1; rw [her, ← hTk]; exact hle
          · have her_mem : (e r).1 ∈ S.image T := hU_eq ▸ (e r).2
            obtain ⟨k, hkS, hTk⟩ := Finset.mem_image.mp her_mem
            have hle : (e l).1 ≤ T k := by
              rw [hTk]; exact e.le_iff_le.mpr hlr
            exact ⟨k, ⟨hkS, hle⟩, hTk.trans her⟩
        rw [himg, Finset.card_image_of_injective _
          (fun a b hab ↦ e.injective (Subtype.ext hab)), Fin.card_Ici]
      rw [atRiskCount_def, hpart, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_S]
      have hlS : l.1 < S.card := l.2
      omega
    dsimp [f]
    rw [hd_one, hY_l, Nat.cast_one]
    have hpos : 1 + ((m - l.1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; ring
  dsimp [auxKmFactor]
  change (1 / (1 + (atRiskCount X t : ℝ))) * (∏ u ∈ U, f u) = 1 / ((m : ℝ) + 1)
  rw [hAtRisk_t, hprod_reindex, prod_telescope_auxKm S.card hS_le]
  have hpos1 : 1 + ((m - S.card : ℕ) : ℝ) ≠ 0 := by positivity
  have hpos2 : ((m - S.card : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hpos3 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos1, hpos2, hpos3]; ring

private lemma auxKmFactor_eq_succAbove_of_lt {n : ℕ} {t : ℝ} {c T : Fin (n + 1) → ℝ}
    {j₀ : Fin (n + 1)} (hc₀ : c j₀ < t) (hT : ∀ j, c j₀ < T j) :
    auxKmFactor t (fun j ↦ min (T j) (c j)) (fun j ↦ decide (T j ≤ c j)) =
      auxKmFactor t (fun r ↦ min (T (j₀.succAbove r)) (c (j₀.succAbove r)))
        (fun r ↦ decide (T (j₀.succAbove r) ≤ c (j₀.succAbove r))) := by
  let X : Fin (n + 1) → ℝ := fun j ↦ min (T j) (c j)
  let δ : Fin (n + 1) → Bool := fun j ↦ decide (T j ≤ c j)
  have hXj₀ : X j₀ = c j₀ := min_eq_right (hT j₀).le
  have hδj₀ : δ j₀ = false := decide_eq_false (not_le.mpr (hT j₀))
  have hY_t : atRiskCount X t = atRiskCount (X ∘ j₀.succAbove) t := by
    rw [atRiskCount_succAbove_add X j₀ t, hXj₀, ite_eq_right (not_le.mpr hc₀), zero_add]
  have hev_set : (eventTimeFinset X δ).filter (· < t) =
      (eventTimeFinset (X ∘ j₀.succAbove) (δ ∘ j₀.succAbove)).filter (· < t) := by
    ext u; simp only [Finset.mem_filter, mem_eventTimeFinset_iff, Function.comp_apply]
    refine ⟨fun ⟨⟨k, hδk, hXk⟩, hu⟩ ↦ ⟨?_, hu⟩,
      fun ⟨⟨r, hδr, hXr⟩, hu⟩ ↦ ⟨⟨j₀.succAbove r, hδr, hXr⟩, hu⟩⟩
    rcases eq_or_ne k j₀ with rfl | hne
    · simp [hδj₀] at hδk
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
      exact ⟨r, hr ▸ hδk, hr ▸ hXk⟩
  dsimp [auxKmFactor]
  change (1 / (1 + (atRiskCount X t : ℝ))) *
      (∏ u ∈ (eventTimeFinset X δ).filter (· < t),
        (1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ)))) =
    (1 / (1 + (atRiskCount (X ∘ j₀.succAbove) t : ℝ))) *
      (∏ u ∈ (eventTimeFinset (X ∘ j₀.succAbove) (δ ∘ j₀.succAbove)).filter (· < t),
        (1 - (eventCountAt (X ∘ j₀.succAbove) (δ ∘ j₀.succAbove) u : ℝ) /
          (1 + (atRiskCount (X ∘ j₀.succAbove) u : ℝ))))
  rw [hY_t, hev_set]
  congr 1; refine Finset.prod_congr rfl fun u hu ↦ ?_
  obtain ⟨⟨r, hδr, hXr⟩, _⟩ := by
    simpa only [Finset.mem_filter, mem_eventTimeFinset_iff, Function.comp_apply] using hu
  have hTr_le : T (j₀.succAbove r) ≤ c (j₀.succAbove r) := of_decide_eq_true hδr
  have hcj₀_lt_u : c j₀ < u := by
    rw [← hXr]; dsimp [X]; rw [min_eq_left hTr_le]; exact hT (j₀.succAbove r)
  have hd_u : eventCountAt X δ u = eventCountAt (X ∘ j₀.succAbove) (δ ∘ j₀.succAbove) u := by
    rw [eventCountAt_succAbove_add X δ j₀ u, ite_eq_right (by simp [hδj₀]), zero_add]
  have hY_u : atRiskCount X u = atRiskCount (X ∘ j₀.succAbove) u := by
    rw [atRiskCount_succAbove_add X j₀ u, hXj₀, ite_eq_right (not_le.mpr hcj₀_lt_u), zero_add]
  rw [hd_u, hY_u]

private lemma auxKmFactor_eq_mul_succAbove_of_min {n : ℕ} {t : ℝ} {c T : Fin (n + 1) → ℝ}
    {j₀ k : Fin (n + 1)} (hc₀ : c j₀ < t) (hc_min : ∀ j, c j₀ ≤ c j) (hTk : T k < c j₀)
    (hT_min : ∀ j ≠ k, T k < T j) :
    auxKmFactor t (fun j ↦ min (T j) (c j)) (fun j ↦ decide (T j ≤ c j)) =
      (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) *
        auxKmFactor t (fun r ↦ min (T (k.succAbove r)) (c (k.succAbove r)))
          (fun r ↦ decide (T (k.succAbove r) ≤ c (k.succAbove r))) := by
  classical
  let X : Fin (n + 1) → ℝ := fun j ↦ min (T j) (c j)
  let δ : Fin (n + 1) → Bool := fun j ↦ decide (T j ≤ c j)
  let X' : Fin n → ℝ := X ∘ k.succAbove
  let δ' : Fin n → Bool := δ ∘ k.succAbove
  have hTk_ck : T k ≤ c k := (hTk.trans_le (hc_min k)).le
  have hXk : X k = T k := min_eq_left hTk_ck
  have hδk : δ k = true := decide_eq_true hTk_ck
  have hXk_lt_t : X k < t := (hXk ▸ hTk).trans hc₀
  have hXk_lt_X' : ∀ r : Fin n, X k < X' r := fun r ↦ by
    change min (T k) (c k) < min (T (k.succAbove r)) (c (k.succAbove r))
    rw [min_eq_left hTk_ck, lt_min_iff]
    exact ⟨hT_min _ (Fin.succAbove_ne k r), hTk.trans_le (hc_min _)⟩
  have hY_t : atRiskCount X t = atRiskCount X' t := by
    rw [atRiskCount_succAbove_add X k t, ite_eq_right (not_le.mpr hXk_lt_t), zero_add]
  have hnot_mem : X k ∉ (eventTimeFinset X' δ').filter (· < t) := fun hmem ↦ by
    obtain ⟨⟨r, _, hXr⟩, _⟩ := by
      simpa only [Finset.mem_filter, mem_eventTimeFinset_iff] using hmem
    exact (hXk_lt_X' r).ne' hXr
  have hev_set : (eventTimeFinset X δ).filter (· < t) =
      insert (X k) ((eventTimeFinset X' δ').filter (· < t)) := by
    ext u; simp only [Finset.mem_filter, mem_eventTimeFinset_iff, Finset.mem_insert, X', δ',
      Function.comp_apply]
    refine ⟨fun ⟨⟨j, hδj, hXj⟩, hu⟩ ↦ ?_, ?_⟩
    · rcases eq_or_ne j k with rfl | hne
      · exact Or.inl hXj.symm
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
        exact Or.inr ⟨⟨r, hr ▸ hδj, hr ▸ hXj⟩, hu⟩
    · rintro (rfl | ⟨⟨r, hδr, hXr⟩, hu⟩)
      · exact ⟨⟨k, hδk, rfl⟩, hXk_lt_t⟩
      · exact ⟨⟨k.succAbove r, hδr, hXr⟩, hu⟩
  have hd_Xk : eventCountAt X δ (X k) = 1 := by
    rw [eventCountAt_succAbove_add X δ k (X k), ite_eq_left ⟨rfl, hδk⟩]
    have h0 : eventCountAt X' δ' (X k) = 0 := by
      rw [eventCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ h; exact (hXk_lt_X' r).ne' h.1
    rw [h0, add_zero]
  have hY_Xk : atRiskCount X (X k) = n + 1 := by
    rw [atRiskCount_def]
    have huniv : (Finset.univ.filter fun j : Fin (n + 1) ↦ X k ≤ X j) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases eq_or_ne j k with rfl | hne
      · exact le_rfl
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
        exact (hXk_lt_X' r).le
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  dsimp [auxKmFactor]
  change (1 / (1 + (atRiskCount X t : ℝ))) *
      (∏ u ∈ (eventTimeFinset X δ).filter (· < t),
        (1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ)))) =
    (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) *
      ((1 / (1 + (atRiskCount X' t : ℝ))) *
        (∏ u ∈ (eventTimeFinset X' δ').filter (· < t),
          (1 - (eventCountAt X' δ' u : ℝ) / (1 + (atRiskCount X' u : ℝ)))))
  rw [hY_t, hev_set, Finset.prod_insert hnot_mem, hd_Xk, hY_Xk, Nat.cast_one]
  have hprod_eq :
      (∏ u ∈ (eventTimeFinset X' δ').filter (· < t),
          (1 - (eventCountAt X δ u : ℝ) / (1 + (atRiskCount X u : ℝ)))) =
        ∏ u ∈ (eventTimeFinset X' δ').filter (· < t),
          (1 - (eventCountAt X' δ' u : ℝ) / (1 + (atRiskCount X' u : ℝ))) := by
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    obtain ⟨⟨r, _, hXr⟩, _⟩ := by
      simpa only [Finset.mem_filter, mem_eventTimeFinset_iff] using hu
    have hXk_lt_u : X k < u := hXr ▸ hXk_lt_X' r
    have hd_u : eventCountAt X δ u = eventCountAt X' δ' u := by
      rw [eventCountAt_succAbove_add X δ k u, ite_eq_right (fun h ↦ hXk_lt_u.ne h.1), zero_add]
    have hY_u : atRiskCount X u = atRiskCount X' u := by
      rw [atRiskCount_succAbove_add X k u, ite_eq_right (not_le.mpr hXk_lt_u), zero_add]
    rw [hd_u, hY_u]
  rw [hprod_eq]
  have hfac : 1 - (1 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ)) =
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
    have hpos : 1 + ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos' : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos, hpos']; ring
  rw [hfac]; ring

private lemma measure_pi_genericTimeSet_compl {m : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] (t : ℝ) (c : Fin m → ℝ) :
    (Measure.pi fun _ : Fin m ↦ P) (genericTimeSet t c)ᶜ = 0 := by
  let μ_pi := Measure.pi fun _ : Fin m ↦ P
  have hsing : ∀ (j : Fin m) (x : ℝ), μ_pi {T | T j = x} = 0 := fun j x ↦ by
    change μ_pi ((fun T : Fin m → ℝ ↦ T j) ⁻¹' {x}) = 0
    rw [← Measure.map_apply (measurable_pi_apply j) (MeasurableSet.singleton x),
      (measurePreserving_eval (fun _ : Fin m ↦ P) j).map_eq, measure_singleton]
  have hpair : ∀ (j k : Fin m), j ≠ k → μ_pi {T | T j = T k} = 0 := by
    cases m with
    | zero => intro j; exact Fin.elim0 j
    | succ n =>
      intro j k hjk
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk.symm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) j
      have hset : {T : Fin (n + 1) → ℝ | T j = T (j.succAbove r)} =
          e ⁻¹' {q : ℝ × (Fin n → ℝ) | q.1 = q.2 r} := by ext T; rfl
      have hmeas : MeasurableSet {q : ℝ × (Fin n → ℝ) | q.1 = q.2 r} :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply r).comp measurable_snd)
      rw [hset, ← Measure.map_apply e.measurable hmeas, hmp.map_eq, Measure.prod_apply hmeas]
      have hinner : ∀ x : ℝ,
          (Measure.pi fun _ : Fin n ↦ P) (Prod.mk x ⁻¹' {q : ℝ × (Fin n → ℝ) | q.1 = q.2 r}) =
            0 := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' {q : ℝ × (Fin n → ℝ) | q.1 = q.2 r} =
            (fun y : Fin n → ℝ ↦ y r) ⁻¹' {x} := by
          ext y; simp [eq_comm]
        rw [hpre, ← Measure.map_apply (measurable_pi_apply r) (MeasurableSet.singleton x),
          (measurePreserving_eval (fun _ : Fin n ↦ P) r).map_eq, measure_singleton]
      have hinner' : ∀ x : ℝ, (Measure.pi fun _ : Fin n ↦ P) {y : Fin n → ℝ | x = y r} = 0 :=
        fun x ↦ by simpa using hinner x
      simp [hinner']
  have hsub : (genericTimeSet t c)ᶜ ⊆
      (⋃ j : Fin m, ⋃ k : Fin m, if j = k then ∅ else {T | T j = T k}) ∪
        (⋃ j : Fin m, ⋃ k : Fin m, {T | T j = c k}) ∪ (⋃ j : Fin m, {T | T j = t}) := by
    intro T hT
    simp only [genericTimeSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, Pairwise,
      not_forall, not_not] at hT
    rcases hT with ⟨j, k, hjk, heq⟩ | ⟨j, k, heq⟩ | ⟨j, heq⟩
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, by
        rw [ite_eq_right hjk]; exact heq⟩⟩))
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, heq⟩⟩))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, heq⟩)
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
  · refine measure_iUnion_null fun j ↦ measure_iUnion_null fun k ↦ ?_
    by_cases hjk : j = k <;> [simp [hjk]; simpa [hjk] using hpair j k hjk]
  · exact measure_iUnion_null fun j ↦ measure_iUnion_null fun k ↦ hsing j (c k)
  · exact measure_iUnion_null fun j ↦ hsing j t

private lemma nullSingletonClass_cond {P : Measure ℝ} [NullSingletonClass P] (s : Set ℝ) :
    NullSingletonClass (ProbabilityTheory.cond P s) :=
  ⟨fun x ↦ by
    rw [ProbabilityTheory.cond_apply' (MeasurableSet.singleton x) P,
      measure_mono_null Set.inter_subset_right (measure_singleton x), mul_zero]⟩

private lemma restrict_pi_eq_smul_pi_cond {n : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    {s : Set ℝ} (_hs : MeasurableSet s) (hPs : P s ≠ 0) :
    (Measure.pi fun _ : Fin n ↦ P).restrict (Set.univ.pi fun _ ↦ s) =
      (P s ^ n) • Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.cond P s) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond P s) := cond_isProbabilityMeasure hPs
  have hPs_top : P s ≠ ⊤ := measure_ne_top P s
  have hpow_ne : P s ^ n ≠ 0 := pow_ne_zero n hPs
  have hpow_top : P s ^ n ≠ ⊤ := ENNReal.pow_ne_top hPs_top
  have hinv : ((P s)⁻¹ ^ n) • ((Measure.pi fun _ : Fin n ↦ P).restrict (Set.univ.pi fun _ ↦ s)) =
      Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.cond P s) := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    have hinter : (Set.univ.pi t) ∩ (Set.univ.pi fun _ : Fin n ↦ s) =
        Set.univ.pi (fun r : Fin n ↦ s ∩ t r) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun ⟨ht, hs⟩ i ↦ ⟨hs i, ht i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi ht), hinter,
      Measure.pi_pi, smul_eq_mul]
    calc (P s)⁻¹ ^ n * ∏ i : Fin n, P (s ∩ t i)
        = (∏ _i : Fin n, (P s)⁻¹) * ∏ i : Fin n, P (s ∩ t i) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ i : Fin n, ProbabilityTheory.cond P s (t i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun r _ ↦ (ProbabilityTheory.cond_apply' (ht r) P).symm
  rw [← hinv, smul_smul, ← mul_pow, ENNReal.mul_inv_cancel hPs hPs_top, one_pow, one_smul]

private lemma setIntegral_pi_eq_pow_mul_cond {n : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    {s : Set ℝ} (hs : MeasurableSet s) (hPs : P s ≠ 0) (G : (Fin n → ℝ) → ℝ) :
    ∫ y in Set.univ.pi (fun _ : Fin n ↦ s), G y ∂(Measure.pi fun _ : Fin n ↦ P) =
      (P.real s) ^ n *
        ∫ y, G y ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.cond P s) := by
  rw [restrict_pi_eq_smul_pi_cond P hs hPs, integral_smul_measure, ENNReal.toReal_pow,
    smul_eq_mul, measureReal_def]

private lemma card_filter_succAbove {n : ℕ} (c : Fin (n + 1) → ℝ) (t : ℝ) (k : Fin (n + 1)) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦ t ≤ c j).card =
      (if t ≤ c k then 1 else 0) +
        (Finset.univ.filter fun r : Fin n ↦ t ≤ c (k.succAbove r)).card := by
  simp only [Finset.card_filter]
  exact Fin.sum_univ_succAbove (fun j ↦ if t ≤ c j then 1 else 0) k

lemma integral_auxKmFactor_le :
    ∀ (m : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P]
      (t : ℝ) (c : Fin m → ℝ),
      ∫ T, auxKmFactor t (fun j ↦ min (T j) (c j)) (fun j ↦ decide (T j ≤ c j))
          ∂(Measure.pi fun _ : Fin m ↦ P) ≤
        1 / (((Finset.univ.filter fun j : Fin m ↦ t ≤ c j).card : ℝ) + 1)
  | 0, P, _, _, t, c => by
    have h1 : ∀ T : Fin 0 → ℝ,
        auxKmFactor t (fun j ↦ min (T j) (c j)) (fun j ↦ decide (T j ≤ c j)) = 1 := fun T ↦ by
      simp [auxKmFactor]
    simp [h1]
  | n + 1, P, _, _, t, c => by
    let μ_pi := Measure.pi fun _ : Fin (n + 1) ↦ P
    let a : ℕ := (Finset.univ.filter fun j : Fin (n + 1) ↦ t ≤ c j).card
    let F : (Fin (n + 1) → ℝ) → ℝ := fun T ↦
      auxKmFactor t (fun j ↦ min (T j) (c j)) (fun j ↦ decide (T j ≤ c j))
    have hF_meas : Measurable F := measurable_auxKmFactor_censored t c
    have hF_int : Integrable F μ_pi :=
      (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable
        (ae_of_all _ fun T ↦ by
          rw [Real.norm_of_nonneg (auxKmFactor_nonneg _ _ _)]; exact auxKmFactor_le_one _ _ _)
    by_cases hall : ∀ j : Fin (n + 1), t ≤ c j
    · have ha_eq : a = n + 1 := by
        dsimp [a]; rw [Finset.filter_true_of_mem (fun j _ ↦ hall j), Finset.card_univ,
          Fintype.card_fin]
      have hae : F =ᵐ[μ_pi] fun _ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_pi_genericTimeSet_compl P t c)] with T hT
        have hT' : T ∈ genericTimeSet t c := by simpa using hT
        exact auxKmFactor_eq_one_div_of_forall_le hall hT'
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
      change _ ≤ 1 / ((a : ℝ) + 1)
      rw [ha_eq]
    · push Not at hall
      obtain ⟨j₁, hj₁⟩ := hall
      obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
      have hc_min : ∀ j, c j₀ ≤ c j := fun j ↦ hj₀_min j (Finset.mem_univ j)
      have hc₀ : c j₀ < t := (hc_min j₁).trans_lt hj₁
      let A₀ : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (c j₀)
      let A₁ : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun k ↦
        {T | T k < c j₀ ∧ ∀ j ≠ k, T k < T j}
      have hA₀_meas : MeasurableSet A₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
      have hA₁_meas : ∀ k, MeasurableSet (A₁ k) := fun k ↦ by
        have hset : A₁ k = {T | T k < c j₀} ∩
            ⋂ j ∈ Finset.univ.erase k, {T | T k < T j} := by
          ext T; simp [A₁, and_comm, eq_comm]
        rw [hset]
        exact (measurableSet_lt (measurable_pi_apply k) measurable_const).inter
          (Finset.measurableSet_biInter _ fun j _ ↦
            measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j))
      have hdisj₀₁ : ∀ k, Disjoint A₀ (A₁ k) := fun k ↦
        Set.disjoint_left.mpr fun T h0 h1 ↦ (h0 k (Set.mem_univ k)).not_gt h1.1
      have hdisj₁₁ : Pairwise fun k₁ k₂ ↦ Disjoint (A₁ k₁) (A₁ k₂) := fun k₁ k₂ hne ↦
        Set.disjoint_left.mpr fun T h1 h2 ↦ (h1.2 k₂ hne.symm).not_gt (h2.2 k₁ hne)
      have hcover : genericTimeSet t c ⊆ A₀ ∪ ⋃ k, A₁ k := fun T ⟨hT_pair, hT_ne_c, _⟩ ↦ by
        obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image Finset.univ T Finset.univ_nonempty
        rcases lt_or_gt_of_ne (hT_ne_c k j₀) with hlt | hgt
        · refine Or.inr (Set.mem_iUnion.mpr ⟨k, hlt, fun j hjk ↦ ?_⟩)
          exact lt_of_le_of_ne (hk_min j (Finset.mem_univ j)) (hT_pair hjk.symm)
        · exact Or.inl fun j _ ↦ hgt.trans_le (hk_min j (Finset.mem_univ j))
      have hcompl_zero : μ_pi (A₀ ∪ ⋃ k, A₁ k)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hcover)
          (measure_pi_genericTimeSet_compl P t c)
      have huniv_ae : (A₀ ∪ ⋃ k, A₁ k : Set (Fin (n + 1) → ℝ)) =ᵐ[μ_pi] Set.univ :=
        ae_eq_univ.mpr hcompl_zero
      have hsplit_int : ∫ T, F T ∂μ_pi =
          (∫ T in A₀, F T ∂μ_pi) + ∑ k : Fin (n + 1), ∫ T in A₁ k, F T ∂μ_pi := by
        rw [← setIntegral_univ,
          ← setIntegral_congr_set (f := F) (μ := μ_pi) (s := A₀ ∪ ⋃ k, A₁ k) (t := Set.univ)
            huniv_ae,
          setIntegral_union (Set.disjoint_iUnion_right.mpr hdisj₀₁)
            (MeasurableSet.iUnion hA₁_meas) hF_int.integrableOn hF_int.integrableOn,
          integral_iUnion_fintype hA₁_meas hdisj₁₁ (fun _ ↦ hF_int.integrableOn)]
      have hsplit_mass : 1 = μ_pi.real A₀ + ∑ k : Fin (n + 1), μ_pi.real (A₁ k) := by
        have h1 := probReal_univ (μ := μ_pi)
        have h_one_eq : μ_pi.real Set.univ = ∫ _ in Set.univ, (1 : ℝ) ∂μ_pi := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [← h1, h_one_eq,
          ← setIntegral_congr_set (f := fun _ ↦ (1 : ℝ)) (μ := μ_pi) (s := A₀ ∪ ⋃ k, A₁ k)
            (t := Set.univ) huniv_ae,
          setIntegral_union (Set.disjoint_iUnion_right.mpr hdisj₀₁)
            (MeasurableSet.iUnion hA₁_meas) (integrableOn_const (hs := measure_ne_top _ _))
            (integrableOn_const (hs := measure_ne_top _ _)),
          integral_iUnion_fintype hA₁_meas hdisj₁₁
            (fun _ ↦ integrableOn_const (hs := measure_ne_top _ _))]
        simp
      have hbound₀ : ∫ T in A₀, F T ∂μ_pi ≤ μ_pi.real A₀ / ((a : ℝ) + 1) := by
        by_cases hP₀ : P (Set.Ioi (c j₀)) = 0
        · have hA₀_zero : μ_pi A₀ = 0 := by
            dsimp [A₀, μ_pi]; rw [Measure.pi_pi]; simp [hP₀]
          simp [Measure.restrict_eq_zero.mpr hA₀_zero, measureReal_def, hA₀_zero]
        · let _ : IsProbabilityMeasure (ProbabilityTheory.cond P (Set.Ioi (c j₀))) :=
            cond_isProbabilityMeasure hP₀
          let _ : NullSingletonClass (ProbabilityTheory.cond P (Set.Ioi (c j₀))) :=
            nullSingletonClass_cond _
          let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j₀
          have hmp₀ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) j₀
          let F'₀ : (Fin n → ℝ) → ℝ := fun T' ↦
            auxKmFactor t (fun r ↦ min (T' r) (c (j₀.succAbove r)))
              (fun r ↦ decide (T' r ≤ c (j₀.succAbove r)))
          have hA₀_eq : ∫ T in A₀, F T ∂μ_pi =
              P.real (Set.Ioi (c j₀)) *
                ∫ T' in Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (c j₀)), F'₀ T'
                  ∂(Measure.pi fun _ : Fin n ↦ P) := by
            have hcongr : EqOn F (fun T ↦ F'₀ (T ∘ j₀.succAbove)) A₀ := fun T hT ↦
              auxKmFactor_eq_succAbove_of_lt hc₀ (fun j ↦ hT j (Set.mem_univ j))
            rw [setIntegral_congr_fun hA₀_meas hcongr, ← integral_indicator hA₀_meas]
            let g₀ : ℝ × (Fin n → ℝ) → ℝ := fun q ↦
              (Set.Ioi (c j₀)).indicator (1 : ℝ → ℝ) q.1 *
                (Set.univ.pi fun _ : Fin n ↦ Set.Ioi (c j₀)).indicator F'₀ q.2
            have hind_eq : ∀ T, A₀.indicator (fun T ↦ F'₀ (T ∘ j₀.succAbove)) T = g₀ (e₀ T) := by
              intro T
              have he₀1 : (e₀ T).1 = T j₀ := rfl
              have he₀2 : (e₀ T).2 = fun r ↦ T (j₀.succAbove r) := rfl
              have hmem : T ∈ A₀ ↔ (e₀ T).1 ∈ Set.Ioi (c j₀) ∧
                  (e₀ T).2 ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (c j₀)) := by
                simp only [A₀, Set.mem_pi, Set.mem_univ, forall_true_left, he₀1, he₀2]
                exact Fin.forall_iff_succAbove (P := fun j ↦ T j ∈ Set.Ioi (c j₀)) j₀
              by_cases h1 : (e₀ T).1 ∈ Set.Ioi (c j₀) <;>
                by_cases h2 : (e₀ T).2 ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (c j₀))
              · have hTA : T ∈ A₀ := hmem.mpr ⟨h1, h2⟩
                rw [Set.indicator_of_mem hTA]; dsimp [g₀]
                rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, one_mul]; rfl
              · have hTA : T ∉ A₀ := fun hTA ↦ h2 (hmem.mp hTA).2
                rw [Set.indicator_of_notMem hTA]; dsimp [g₀]
                rw [Set.indicator_of_notMem h2, mul_zero]
              · have hTA : T ∉ A₀ := fun hTA ↦ h1 (hmem.mp hTA).1
                rw [Set.indicator_of_notMem hTA]; dsimp [g₀]
                rw [Set.indicator_of_notMem h1, zero_mul]
              · have hTA : T ∉ A₀ := fun hTA ↦ h1 (hmem.mp hTA).1
                rw [Set.indicator_of_notMem hTA]; dsimp [g₀]
                rw [Set.indicator_of_notMem h1, zero_mul]
            simp_rw [hind_eq]
            rw [hmp₀.integral_comp' g₀]
            dsimp [g₀]
            rw [integral_prod_mul, integral_indicator_one measurableSet_Ioi,
              integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
          have ha₀ : (Finset.univ.filter fun r : Fin n ↦ t ≤ c (j₀.succAbove r)).card = a := by
            have h := card_filter_succAbove c t j₀
            rw [ite_eq_right (not_le.mpr hc₀), zero_add] at h
            exact h.symm
          have hmass₀ : μ_pi.real A₀ = P.real (Set.Ioi (c j₀)) ^ (n + 1) := by
            dsimp [A₀, μ_pi]; rw [measureReal_def, Measure.pi_pi]
            simp [ENNReal.toReal_pow, measureReal_def]
          rw [hA₀_eq, setIntegral_pi_eq_pow_mul_cond P measurableSet_Ioi hP₀ F'₀, ← mul_assoc,
            ← pow_succ', ← hmass₀, div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          rw [← ha₀]
          exact integral_auxKmFactor_le n (ProbabilityTheory.cond P (Set.Ioi (c j₀))) t
            (c ∘ j₀.succAbove)
      let I_val : ℝ := ∫ x in Set.Iio (c j₀), P.real (Set.Ioi x) ^ n ∂P
      have hI_nn : 0 ≤ I_val :=
        setIntegral_nonneg measurableSet_Iio fun x _ ↦ pow_nonneg measureReal_nonneg n
      have hmass₁ : ∀ k : Fin (n + 1), μ_pi.real (A₁ k) = I_val := fun k ↦ by
        let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
        have hmpk := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) k
        have hreal1 : μ_pi.real (A₁ k) = ∫ T in A₁ k, (1 : ℝ) ∂μ_pi := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [hreal1, ← integral_indicator (hA₁_meas k)]
        let gq : ℝ × (Fin n → ℝ) → ℝ := fun q ↦
          if q.1 < c j₀ ∧ ∀ r : Fin n, q.1 < q.2 r then (1 : ℝ) else 0
        have hind_eq : ∀ T, (A₁ k).indicator (fun _ ↦ (1 : ℝ)) T = gq (ek T) := fun T ↦ by
          dsimp [gq]
          simp only [Set.indicator_apply, A₁, Set.mem_ofPred_eq]
          congr 1; refine propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun r ↦ h2 _ (Fin.succAbove_ne k r)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hjk ↦ ?_⟩⟩
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
          exact h2 r
        have hmeas_q :
            MeasurableSet {q : ℝ × (Fin n → ℝ) | q.1 < c j₀ ∧ ∀ r : Fin n, q.1 < q.2 r} := by
          have hset : {q : ℝ × (Fin n → ℝ) | q.1 < c j₀ ∧ ∀ r : Fin n, q.1 < q.2 r} =
              {q | q.1 < c j₀} ∩ ⋂ r : Fin n, {q | q.1 < q.2 r} := by ext q; simp
          rw [hset]
          exact (measurableSet_lt measurable_fst measurable_const).inter
            (MeasurableSet.iInter fun r ↦
              measurableSet_lt measurable_fst ((measurable_pi_apply r).comp measurable_snd))
        have hint_q : Integrable gq (P.prod (Measure.pi fun _ : Fin n ↦ P)) := by
          have heq : gq =
              {q : ℝ × (Fin n → ℝ) | q.1 < c j₀ ∧ ∀ r : Fin n, q.1 < q.2 r}.indicator 1 := by
            ext q; simp [gq, Set.indicator_apply]
          rw [heq]; exact (integrable_const (1 : ℝ)).indicator hmeas_q
        simp_rw [hind_eq]
        rw [hmpk.integral_comp' gq, integral_prod _ hint_q]
        refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans
          (integral_indicator measurableSet_Iio)
        by_cases hx : x < c j₀
        · rw [Set.indicator_of_mem hx]
          have hinner : (fun y : Fin n → ℝ ↦ gq (x, y)) =
              (Set.univ.pi fun _ : Fin n ↦ Set.Ioi x).indicator 1 := by
            ext y; by_cases hy : ∀ r : Fin n, x < y r
            · simp [gq, hx, hy, Set.mem_pi]
            · simp [gq, hx, hy]
          rw [hinner, integral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
            measureReal_def, Measure.pi_pi]
          simp [ENNReal.toReal_pow, measureReal_def]
        · rw [Set.indicator_of_notMem hx]
          convert integral_zero (Fin n → ℝ) ℝ using 2 with y; simp [gq, hx]
      have hbound₁ : ∀ k : Fin (n + 1),
          ∫ T in A₁ k, F T ∂μ_pi ≤
            (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) *
              (1 / (((Finset.univ.filter fun r : Fin n ↦ t ≤ c (k.succAbove r)).card : ℝ) + 1)) *
                I_val := fun k ↦ by
        let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
        have hmpk := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) k
        let F'k : (Fin n → ℝ) → ℝ := fun T' ↦
          auxKmFactor t (fun r ↦ min (T' r) (c (k.succAbove r)))
            (fun r ↦ decide (T' r ≤ c (k.succAbove r)))
        let ak : ℕ := (Finset.univ.filter fun r : Fin n ↦ t ≤ c (k.succAbove r)).card
        let c_mult : ℝ := (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))
        have hcongr : EqOn F (fun T ↦ c_mult * F'k (T ∘ k.succAbove)) (A₁ k) := fun T hT ↦
          auxKmFactor_eq_mul_succAbove_of_min hc₀ hc_min hT.1 hT.2
        rw [setIntegral_congr_fun (hA₁_meas k) hcongr, ← integral_indicator (hA₁_meas k)]
        let gq : ℝ × (Fin n → ℝ) → ℝ := fun q ↦
          if q.1 < c j₀ ∧ ∀ r : Fin n, q.1 < q.2 r then c_mult * F'k q.2 else 0
        have hind_eq : ∀ T, (A₁ k).indicator (fun T ↦ c_mult * F'k (T ∘ k.succAbove)) T =
            gq (ek T) := fun T ↦ by
          dsimp [gq]
          simp only [Set.indicator_apply, A₁, Set.mem_ofPred_eq]
          congr 1; refine propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun r ↦ h2 _ (Fin.succAbove_ne k r)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hjk ↦ ?_⟩⟩
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
          exact h2 r
        have hmeas_S :
            MeasurableSet {q : ℝ × (Fin n → ℝ) | q.1 < c j₀ ∧ ∀ r : Fin n, q.1 < q.2 r} := by
          have hset : {q : ℝ × (Fin n → ℝ) | q.1 < c j₀ ∧ ∀ r : Fin n, q.1 < q.2 r} =
              {q | q.1 < c j₀} ∩ ⋂ r : Fin n, {q | q.1 < q.2 r} := by ext q; simp
          rw [hset]
          exact (measurableSet_lt measurable_fst measurable_const).inter
            (MeasurableSet.iInter fun r ↦
              measurableSet_lt measurable_fst ((measurable_pi_apply r).comp measurable_snd))
        have hmeas_rhs : Measurable gq :=
          Measurable.ite hmeas_S
            (measurable_const.mul ((measurable_auxKmFactor_censored t (c ∘ k.succAbove)).comp
              measurable_snd))
            measurable_const
        have hint_rhs : Integrable gq (P.prod (Measure.pi fun _ : Fin n ↦ P)) := by
          refine (integrable_const (1 : ℝ)).mono' hmeas_rhs.aestronglyMeasurable
            (ae_of_all _ fun q ↦ ?_)
          dsimp [gq]; split_ifs
          · have hcm_nn : 0 ≤ c_mult := by dsimp [c_mult]; positivity
            have hcm_le : c_mult ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            have hFk_nn : 0 ≤ F'k q.2 := auxKmFactor_nonneg _ _ _
            have hFk_le : F'k q.2 ≤ 1 := auxKmFactor_le_one _ _ _
            change |c_mult * F'k q.2| ≤ 1
            rw [abs_of_nonneg (mul_nonneg hcm_nn hFk_nn)]
            exact (mul_le_mul hcm_le hFk_le hFk_nn zero_le_one).trans (one_mul 1).le
          · simp
        simp_rw [hind_eq]
        rw [hmpk.integral_comp' gq, integral_prod _ hint_rhs]
        have hpt : ∀ x : ℝ,
            (∫ y : Fin n → ℝ, gq (x, y) ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
              (Set.Iio (c j₀)).indicator
                (fun x ↦ c_mult * (1 / ((ak : ℝ) + 1)) * P.real (Set.Ioi x) ^ n) x := fun x ↦ by
          by_cases hx : x < c j₀
          · rw [Set.indicator_of_mem hx]
            have hinner : (fun y : Fin n → ℝ ↦ gq (x, y)) =
                (Set.univ.pi fun _ : Fin n ↦ Set.Ioi x).indicator (fun y ↦ c_mult * F'k y) := by
              ext y; by_cases hy : ∀ r : Fin n, x < y r
              · simp [gq, hx, hy, Set.mem_pi]
              · simp [gq, hx, hy]
            rw [hinner, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
              integral_const_mul]
            by_cases hPx : P (Set.Ioi x) = 0
            · cases n with
              | zero =>
                have hF0 : ∀ y : Fin 0 → ℝ, F'k y = 1 := fun y ↦ by
                  simp [F'k, auxKmFactor]
                have hak0 : ak = 0 := by simp [ak]
                have huniv0 : (Measure.pi fun _ : Fin 0 ↦ P).real
                    (Set.univ.pi fun _ : Fin 0 ↦ Set.Ioi x) ≤ 1 := measureReal_le_one
                have hcm_nn : 0 ≤ c_mult := by dsimp [c_mult]; positivity
                simp only [hF0, hak0, setIntegral_const, smul_eq_mul, mul_one, pow_zero,
                  Nat.cast_zero, zero_add, div_one]
                exact (mul_le_mul_of_nonneg_left huniv0 hcm_nn).trans_eq (mul_one _)
              | succ n' =>
                have hzero : (Measure.pi fun _ : Fin (n' + 1) ↦ P)
                    (Set.univ.pi fun _ ↦ Set.Ioi x) = 0 := by
                  rw [Measure.pi_pi]; simp [hPx]
                simp [Measure.restrict_eq_zero.mpr hzero, measureReal_def, hPx]
            · let _ : IsProbabilityMeasure (ProbabilityTheory.cond P (Set.Ioi x)) :=
                cond_isProbabilityMeasure hPx
              let _ : NullSingletonClass (ProbabilityTheory.cond P (Set.Ioi x)) :=
                nullSingletonClass_cond _
              rw [setIntegral_pi_eq_pow_mul_cond P measurableSet_Ioi hPx F'k]
              have hih := integral_auxKmFactor_le n (ProbabilityTheory.cond P (Set.Ioi x)) t
                (c ∘ k.succAbove)
              change ∫ T', F'k T' ∂(Measure.pi fun _ ↦ ProbabilityTheory.cond P (Set.Ioi x)) ≤
                1 / ((ak : ℝ) + 1) at hih
              have hcm_nn : 0 ≤ c_mult := by dsimp [c_mult]; positivity
              calc c_mult * (P.real (Set.Ioi x) ^ n *
                    ∫ y, F'k y ∂(Measure.pi fun _ ↦ ProbabilityTheory.cond P (Set.Ioi x)))
                  ≤ c_mult * (P.real (Set.Ioi x) ^ n * (1 / ((ak : ℝ) + 1))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hih (pow_nonneg measureReal_nonneg n)) hcm_nn
                _ = c_mult * (1 / ((ak : ℝ) + 1)) * P.real (Set.Ioi x) ^ n := by ring
          · rw [Set.indicator_of_notMem hx]
            have h0 : (∫ y : Fin n → ℝ, gq (x, y) ∂(Measure.pi fun _ : Fin n ↦ P)) = 0 := by
              convert integral_zero (Fin n → ℝ) ℝ using 2 with y; simp [gq, hx]
            rw [h0]
        have hint_dom : Integrable
            ((Set.Iio (c j₀)).indicator
              (fun x ↦ c_mult * (1 / ((ak : ℝ) + 1)) * P.real (Set.Ioi x) ^ n)) P := by
          refine (((integrable_const (c_mult * (1 / ((ak : ℝ) + 1)))).indicator
            measurableSet_Iio) : Integrable
              ((Set.Iio (c j₀)).indicator (fun _ : ℝ ↦ c_mult * (1 / ((ak : ℝ) + 1)))) P).mono'
            ?_ (ae_of_all _ fun x ↦ ?_)
          · have hm_surv : Measurable fun x ↦
                c_mult * (1 / ((ak : ℝ) + 1)) * P.real (Set.Ioi x) ^ n := by
              have heq_surv : (fun x ↦ c_mult * (1 / ((ak : ℝ) + 1)) * P.real (Set.Ioi x) ^ n) =
                  fun x ↦ c_mult * (1 / ((ak : ℝ) + 1)) * survivalFun P x ^ n := by
                ext x; rw [survivalFun_eq_measureReal_Ioi]
              rw [heq_surv]
              exact measurable_const.mul ((measurable_survivalFun P).pow_const n)
            exact (hm_surv.indicator measurableSet_Iio).aestronglyMeasurable
          · have hcm_nn : 0 ≤ c_mult * (1 / ((ak : ℝ) + 1)) := by dsimp [c_mult]; positivity
            by_cases hx : x < c j₀
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
                Real.norm_of_nonneg (mul_nonneg hcm_nn (pow_nonneg measureReal_nonneg n))]
              simpa [mul_one] using mul_le_mul_of_nonneg_left
                (pow_le_one₀ measureReal_nonneg measureReal_le_one : P.real (Set.Ioi x) ^ n ≤ 1)
                hcm_nn
            · simp [hx]
        refine (integral_mono hint_rhs.integral_prod_left hint_dom hpt).trans_eq ?_
        rw [integral_indicator measurableSet_Iio, integral_const_mul]
      have hsum_bound₁ : (∑ k : Fin (n + 1), ∫ T in A₁ k, F T ∂μ_pi) ≤
          (∑ k : Fin (n + 1), μ_pi.real (A₁ k)) / ((a : ℝ) + 1) := by
        have hmass_sum : (∑ k : Fin (n + 1), μ_pi.real (A₁ k)) = ((n + 1 : ℕ) : ℝ) * I_val := by
          simp [hmass₁]
        rw [hmass_sum]
        refine (Finset.sum_le_sum fun k _ ↦ hbound₁ k).trans ?_
        rw [← Finset.sum_mul, mul_div_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ hI_nn
        rw [← Finset.mul_sum]
        have ha_le_n : a ≤ n := by
          have h := card_filter_succAbove c t j₀
          rw [ite_eq_right (not_le.mpr hc₀), zero_add] at h
          exact h.le.trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))
        have hsum_ak : (∑ k : Fin (n + 1),
            1 / (((Finset.univ.filter fun r : Fin n ↦ t ≤ c (k.succAbove r)).card : ℝ) + 1)) =
            ∑ k : Fin (n + 1),
              if t ≤ c k then 1 / (a : ℝ) else 1 / ((a : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk := card_filter_succAbove c t k
          by_cases htk : t ≤ c k
          · rw [ite_eq_left htk] at hk ⊢
            have ha1 : 1 ≤ a := by omega
            have heq : ((Finset.univ.filter fun r : Fin n ↦ t ≤ c (k.succAbove r)).card : ℝ) + 1 =
                (a : ℝ) := by
              have hk' : (Finset.univ.filter fun r : Fin n ↦ t ≤ c (k.succAbove r)).card =
                  a - 1 := by omega
              rw [hk', Nat.cast_sub ha1, Nat.cast_one, sub_add_cancel]
            rw [heq]
          · rw [ite_eq_right htk] at hk ⊢
            have hk' : (Finset.univ.filter fun r : Fin n ↦ t ≤ c (k.succAbove r)).card = a := by
              omega
            rw [hk']
        rw [hsum_ak]
        have hsplit_sum : (∑ k : Fin (n + 1),
            if t ≤ c k then 1 / (a : ℝ) else 1 / ((a : ℝ) + 1)) =
            (a : ℝ) * (1 / (a : ℝ)) + (((n + 1 - a : ℕ) : ℝ)) * (1 / ((a : ℝ) + 1)) := by
          let S_ge := Finset.univ.filter fun k : Fin (n + 1) ↦ t ≤ c k
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n + 1) ↦ t ≤ c k)]
          have h1 : (∑ x ∈ S_ge, if t ≤ c x then 1 / (a : ℝ) else 1 / ((a : ℝ) + 1)) =
              (a : ℝ) * (1 / (a : ℝ)) := by
            rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_filter.mp hk).2,
              Finset.sum_const, nsmul_eq_mul]
          have h2 : (∑ x ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬t ≤ c k),
              if t ≤ c x then 1 / (a : ℝ) else 1 / ((a : ℝ) + 1)) =
              (((n + 1 - a : ℕ) : ℝ)) * (1 / ((a : ℝ) + 1)) := by
            rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_filter.mp hk).2,
              Finset.sum_const, nsmul_eq_mul]
            have hc_not : (Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬t ≤ c k)).card =
                n + 1 - a := by
              have htot := Finset.card_filter_add_card_filter_not
                (s := Finset.univ) (p := fun k : Fin (n + 1) ↦ t ≤ c k)
              rw [Finset.card_univ, Fintype.card_fin] at htot
              change a + _ = n + 1 at htot; omega
            rw [hc_not]
          rw [h1, h2]
        rw [hsplit_sum]
        rcases eq_zero_or_pos a with ha0 | ha_pos
        · rw [ha0]
          simp only [Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero, one_div, inv_one, mul_one]
          have hle1 : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith)
          nlinarith
        · have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
          have ha1_ne : (a : ℝ) + 1 ≠ 0 := by positivity
          have hn2_ne : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          have hsub : ((n + 1 - a : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - (a : ℝ) :=
            Nat.cast_sub (by omega)
          rw [hsub]
          apply le_of_eq
          field_simp [ha_ne, ha1_ne, hn2_ne]; ring
      rw [hsplit_int]
      calc (∫ T in A₀, F T ∂μ_pi) + ∑ k : Fin (n + 1), ∫ T in A₁ k, F T ∂μ_pi
          ≤ μ_pi.real A₀ / ((a : ℝ) + 1) +
              (∑ k : Fin (n + 1), μ_pi.real (A₁ k)) / ((a : ℝ) + 1) :=
            add_le_add hbound₀ hsum_bound₁
        _ = (μ_pi.real A₀ + ∑ k : Fin (n + 1), μ_pi.real (A₁ k)) / ((a : ℝ) + 1) :=
            (add_div _ _ _).symm
        _ = 1 / ((a : ℝ) + 1) := by rw [← hsplit_mass]


end StuteExpectationAux

end Papers.arxiv_1901_00833
