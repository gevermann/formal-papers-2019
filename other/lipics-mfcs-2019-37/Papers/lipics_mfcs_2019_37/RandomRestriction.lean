module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Garlík, "Resolution Lower Bounds for
   Refutation Statements", lipics-mfcs-2019-37, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2019.37. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_37.Parameters
public import Papers.lipics_mfcs_2019_37.ProbTools
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random restriction probability bounds: Lemma 11 and repaired Lemma 13

Proves Lemma 11 (level-slice cardinality bounds via Chernoff) and repaired Lemma 13 (top-clause
exclusion, no bad connected triple of `≥ 3` memberships in `G_ρ`, and `B₁ ∩ A_I = ∅`) under
`restrictionPMF`.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL
open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Chernoff upper tails and Lemma 11 -/

/-- Chernoff upper tail on `Fin t` Bernoulli(`p`) trials. -/
theorem bernoulli_card_gt_floor_le {t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1).toOuterMeasure
        {f | Nat.floor (2 * p * (t : ℝ)) < (Finset.univ.filter fun j => f j = true).card}).toReal ≤
      Real.exp (-(p * (t : ℝ) / 3)) := by
  let score : Fin t → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ j b, b ∈ (bernoulliPMF p hp0 hp1).support → score j b ∈ Set.Icc 0 1 := by
    intro _ b _; cases b <;> simp [score]
  have hmean : ∑ j : Fin t, ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * score j b ≤
      p * (t : ℝ) := by
    have h1 : ∀ j : Fin t,
        ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * score j b = p := fun _ => by
      rw [Fintype.sum_bool]
      simp [score, bernoulliPMF_true_toReal hp0 hp1]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact le_rfl
  have hsub : {f : Fin t → Bool |
      Nat.floor (2 * p * (t : ℝ)) < (Finset.univ.filter fun j => f j = true).card} ⊆
      {f : Fin t → Bool | (1 + 1) * (p * (t : ℝ)) ≤ ∑ j : Fin t, score j (f j)} := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    have hlt : 2 * p * (t : ℝ) < ((Finset.univ.filter fun j => f j = true).card : ℝ) :=
      (Nat.floor_lt (by positivity)).1 hf
    have hsum : ∑ j : Fin t, score j (f j) =
        ((Finset.univ.filter fun j => f j = true).card : ℝ) := by
      simp [score, Finset.sum_boole]
    rw [hsum]
    linarith
  have hch := pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin t => bernoulliPMF p hp0 hp1)
    score hscore hmean (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (1 : ℝ) ≤ 1)
  simpa using (toOuterMeasure_mono_toReal _ hsub).trans hch

private theorem prodSlice_card_gt_floor_le {m t : ℕ} {α : Type*} [Finite α]
    (q : PMF α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i₀ : Fin m) :
    ((pi fun _ : Fin m × Fin t => prodPMF (bernoulliPMF p hp0 hp1) q).toOuterMeasure
        {f | Nat.floor (2 * p * (t : ℝ)) <
          (Finset.univ.filter fun j : Fin t => (f (i₀, j)).1 = true).card}).toReal ≤
      Real.exp (-(p * (t : ℝ) / 3)) := by
  let : Fintype α := Fintype.ofFinite α
  let score : Fin m × Fin t → Bool × α → ℝ := fun u x => if u.1 = i₀ ∧ x.1 = true then 1 else 0
  have hscore : ∀ u x, x ∈ (prodPMF (bernoulliPMF p hp0 hp1) q).support →
      score u x ∈ Set.Icc 0 1 := by
    intro u x _; dsimp only [score]; split_ifs <;> simp
  have hsumQ : ∑ a : α, (q a).toReal = 1 := by
    have h := congrArg ENNReal.toReal q.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      ENNReal.toReal_one] at h
  have hmean : ∑ u : Fin m × Fin t, ∑ x : Bool × α,
      (prodPMF (bernoulliPMF p hp0 hp1) q x).toReal * score u x ≤ p * (t : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin m,
        ∑ j : Fin t, ∑ x : Bool × α,
          (prodPMF (bernoulliPMF p hp0 hp1) q x).toReal * score (i, j) x =
        if i = i₀ then p * (t : ℝ) else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hcell : ∀ j : Fin t,
            ∑ x : Bool × α,
              (prodPMF (bernoulliPMF p hp0 hp1) q x).toReal * score (i, j) x = p := fun _ => by
          rw [sum_prodPMF_mul, Fintype.sum_bool]
          simp [score, bernoulliPMF_true_toReal hp0 hp1, hsumQ]
        simp_rw [hcell]; simp [mul_comm]
      · simp [score, hi]
    simp_rw [hrow]; simp
  have hsub : {f : Fin m × Fin t → Bool × α |
      Nat.floor (2 * p * (t : ℝ)) <
        (Finset.univ.filter fun j : Fin t => (f (i₀, j)).1 = true).card} ⊆
      {f : Fin m × Fin t → Bool × α |
        (1 + 1) * (p * (t : ℝ)) ≤ ∑ u : Fin m × Fin t, score u (f u)} := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    have hlt : 2 * p * (t : ℝ) <
        ((Finset.univ.filter fun j : Fin t => (f (i₀, j)).1 = true).card : ℝ) :=
      (Nat.floor_lt (by positivity)).1 hf
    have hsum : ∑ u : Fin m × Fin t, score u (f u) =
        ((Finset.univ.filter fun j : Fin t => (f (i₀, j)).1 = true).card : ℝ) := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i : Fin m,
          ∑ j : Fin t, score (i, j) (f (i, j)) =
            if i = i₀ then ((Finset.univ.filter fun j : Fin t => (f (i₀, j)).1 = true).card : ℝ)
            else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp [score, Finset.sum_boole]
        · simp [score, hi]
      simp_rw [hrow]; simp
    rw [hsum]; linarith
  have hch := pi_sum_ge_one_add_mul_of_le_one
    (fun _ : Fin m × Fin t => prodPMF (bernoulliPMF p hp0 hp1) q)
    score hscore hmean (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (1 : ℝ) ≤ 1)
  simpa using (toOuterMeasure_mono_toReal _ hsub).trans hch

/-- **Lemma 11**: Failure probability of `GoodLemma11 ⌊2 p t⌋` is at most
`3 * s * exp (-p * t / 3)`. -/
theorem lemma11_prob_bound {n r s t : ℕ} {p : ℝ}
    (hs : 1 ≤ s) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ¬ ω.GoodLemma11 (Nat.floor (2 * p * (t : ℝ)))}).toReal ≤
      3 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by
  classical
  let M := Nat.floor (2 * p * (t : ℝ))
  let μ := restrictionPMF n r s t p hp0 hp1 hn hr
  change (μ.toOuterMeasure {ω | ¬ ω.GoodLemma11 M}).toReal ≤ _
  have hsub : {ω : RestrictionSample n r s t | ¬ ω.GoodLemma11 M} ⊆
      (⋃ i ∈ (Finset.univ : Finset (Fin s)),
        {ω | M < (Finset.univ.filter fun j => ω.aD i j = true).card}) ∪
      ((⋃ i ∈ (Finset.univ : Finset (Fin (s - 1))), {ω | M < (ω.levelA i).card}) ∪
      ((⋃ i ∈ (Finset.univ : Finset (Fin (s - 1))),
        {ω | M < (Finset.univ.filter fun j => ω.aV i j = true).card}) ∪
      {ω | M < (Finset.univ.filter fun j => ω.aI j = true).card})) := by
    intro ω hω
    by_cases h1 : ∀ i : Fin s, (Finset.univ.filter fun j => ω.aD i j = true).card ≤ M
    · by_cases h2 : ∀ i : Fin (s - 1), (ω.levelA i).card ≤ M
      · by_cases h3 : ∀ i : Fin (s - 1), (Finset.univ.filter fun j => ω.aV i j = true).card ≤ M
        · have h4 : M < (Finset.univ.filter fun j => ω.aI j = true).card := by
            have : ¬ (Finset.univ.filter fun j => ω.aI j = true).card ≤ M :=
              fun h4 => hω (RestrictionSample.goodLemma11_of_bounds h1 h2 h3 h4)
            omega
          exact Or.inr (Or.inr (Or.inr h4))
        · push Not at h3; obtain ⟨i, hi⟩ := h3
          exact Or.inr (Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_univ i) hi)))
      · push Not at h2; obtain ⟨i, hi⟩ := h2
        exact Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_univ i) hi))
    · push Not at h1; obtain ⟨i, hi⟩ := h1
      exact Or.inl (Set.mem_biUnion (Finset.mem_univ i) hi)
  have hD : ∀ i : Fin s,
      (μ.toOuterMeasure {ω | M < (Finset.univ.filter fun j => ω.aD i j = true).card}).toReal ≤
        Real.exp (-(p * (t : ℝ) / 3)) := by
    intro i
    have heq : {ω : RestrictionSample n r s t |
        M < (Finset.univ.filter fun j => ω.aD i j = true).card} =
        {ω | ω.dSamp ∈ {d | M < (Finset.univ.filter fun j => (d (i, j)).1 = true).card}} := rfl
    rw [heq, restrictionPMF_toOuterMeasure_d, dSampPMF_eq_pi hp0 hp1 hn]
    have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
    exact prodSlice_card_gt_floor_le (uniformOfFintype (NonConstSign n)) hp0 hp1 i
  have hRL : ∀ i : Fin (s - 1),
      (μ.toOuterMeasure {ω | M < (ω.levelA i).card}).toReal ≤ Real.exp (-(p * (t : ℝ) / 3)) := by
    intro i
    have heq : {ω : RestrictionSample n r s t | M < (ω.levelA i).card} =
        {ω | ω.aRL ∈ {rl | rl i ∈ {f : Fin t → Bool |
          M < (Finset.univ.filter fun j => f j = true).card}}} := rfl
    rw [heq, restrictionPMF_toOuterMeasure_aRL, aRLPMF_eval]
    exact bernoulli_card_gt_floor_le hp0 hp1
  have hV : ∀ i : Fin (s - 1),
      (μ.toOuterMeasure {ω | M < (Finset.univ.filter fun j => ω.aV i j = true).card}).toReal ≤
        Real.exp (-(p * (t : ℝ) / 3)) := by
    intro i
    have heq : {ω : RestrictionSample n r s t |
        M < (Finset.univ.filter fun j => ω.aV i j = true).card} =
        {ω | ω.vSamp ∈ {v | M < (Finset.univ.filter fun j => (v (i, j)).1 = true).card}} := rfl
    rw [heq, restrictionPMF_toOuterMeasure_v, vSampPMF_eq_pi hp0 hp1 (by omega)]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact prodSlice_card_gt_floor_le (uniformOfFintype (Fin n)) hp0 hp1 i
  have hI :
      (μ.toOuterMeasure {ω | M < (Finset.univ.filter fun j => ω.aI j = true).card}).toReal ≤
        Real.exp (-(p * (t : ℝ) / 3)) := by
    have heq0 : {ω : RestrictionSample n r s t |
        M < (Finset.univ.filter fun j => ω.aI j = true).card} =
        {ω | ω.iSamp ∈ {iS | M < (Finset.univ.filter fun j => (iS j).1 = true).card}} := rfl
    rw [heq0, restrictionPMF_toOuterMeasure_i]
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have h1 := prodSlice_card_gt_floor_le (m := 1) (t := t) (uniformOfFintype (Fin r)) hp0 hp1 0
    have heq : ((iSampPMF r t p hp0 hp1 hr).toOuterMeasure
        {iS | M < (Finset.univ.filter fun j => (iS j).1 = true).card}).toReal =
        ((pi fun _ : Fin 1 × Fin t => prodPMF (bernoulliPMF p hp0 hp1)
            (uniformOfFintype (Fin r))).toOuterMeasure
          {f | M < (Finset.univ.filter fun j => (f (0, j)).1 = true).card}).toReal := by
      let e : (Fin t → Bool × Fin r) ≃ (Fin 1 × Fin t → Bool × Fin r) :=
        { toFun := fun f u => f u.2
          invFun := fun g j => g (0, j)
          left_inv := fun _ => rfl
          right_inv := fun g => by funext ⟨i, j⟩; fin_cases i; rfl }
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
      refine Fintype.sum_equiv e _ _ fun f => ?_
      have hmass : iSampPMF r t p hp0 hp1 hr f =
          (pi fun _ : Fin 1 × Fin t =>
            prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin r))) (e f) := by
        rw [iSampPMF_eq_pi hp0 hp1 hr]
        simp only [pi_apply, e, Equiv.coe_fn_mk, Fintype.prod_prod_type, Fin.prod_univ_one]
      rw [hmass]; simp [e]
    rw [heq]; exact h1
  let U_D := ⋃ i ∈ (Finset.univ : Finset (Fin s)),
    {ω : RestrictionSample n r s t | M < (Finset.univ.filter fun j => ω.aD i j = true).card}
  let U_RL := ⋃ i ∈ (Finset.univ : Finset (Fin (s - 1))),
    {ω : RestrictionSample n r s t | M < (ω.levelA i).card}
  let U_V := ⋃ i ∈ (Finset.univ : Finset (Fin (s - 1))),
    {ω : RestrictionSample n r s t | M < (Finset.univ.filter fun j => ω.aV i j = true).card}
  let U_I := {ω : RestrictionSample n r s t | M < (Finset.univ.filter fun j => ω.aI j = true).card}
  have hu1 := toOuterMeasure_mono_toReal μ hsub
  have hu2 := toOuterMeasure_union_toReal_le μ U_D (U_RL ∪ (U_V ∪ U_I))
  have hu3 := toOuterMeasure_union_toReal_le μ U_RL (U_V ∪ U_I)
  have hu4 := toOuterMeasure_union_toReal_le μ U_V U_I
  have hbD : (μ.toOuterMeasure U_D).toReal ≤ (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    calc ∑ i : Fin s, _ ≤ ∑ _i : Fin s, Real.exp (-(p * (t : ℝ) / 3)) :=
          Finset.sum_le_sum fun i _ => hD i
      _ = (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by simp
  have hbRL : (μ.toOuterMeasure U_RL).toReal ≤
      ((s - 1 : ℕ) : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    calc ∑ i : Fin (s - 1), _ ≤ ∑ _i : Fin (s - 1), Real.exp (-(p * (t : ℝ) / 3)) :=
          Finset.sum_le_sum fun i _ => hRL i
      _ = ((s - 1 : ℕ) : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by simp
  have hbV : (μ.toOuterMeasure U_V).toReal ≤
      ((s - 1 : ℕ) : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    calc ∑ i : Fin (s - 1), _ ≤ ∑ _i : Fin (s - 1), Real.exp (-(p * (t : ℝ) / 3)) :=
          Finset.sum_le_sum fun i _ => hV i
      _ = ((s - 1 : ℕ) : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by simp
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  rw [hs1] at hbRL hbV
  have hexp_pos : 0 ≤ Real.exp (-(p * (t : ℝ) / 3)) := (Real.exp_pos _).le
  linarith

/-! ### Single-level child-edge events and bounds -/

private def levelHasChild {t : ℕ} (M : ℕ) (hM : 2 * M ≤ t) (j₁ j₂ : Fin t) :
    Set ((Fin t → Bool) × Equiv.Perm (Fin t)) :=
  {x | ∃ (hc : (Finset.univ.filter fun j => x.1 j = true).card ≤ M)
      (hj : j₁ ∈ Finset.univ.filter fun j => x.1 j = true),
      x.2 (slotOfMem (Finset.univ.filter fun j => x.1 j = true) (by omega) j₁ hj false) = j₂ ∨
      x.2 (slotOfMem (Finset.univ.filter fun j => x.1 j = true) (by omega) j₁ hj true) = j₂}

private def levelHasChildrenPair {t : ℕ} (M : ℕ) (hM : 2 * M ≤ t) (j₁ j₂ j₃ : Fin t) :
    Set ((Fin t → Bool) × Equiv.Perm (Fin t)) :=
  {x | ∃ (hc : (Finset.univ.filter fun j => x.1 j = true).card ≤ M)
      (hj : j₁ ∈ Finset.univ.filter fun j => x.1 j = true),
      (x.2 (slotOfMem (Finset.univ.filter fun j => x.1 j = true) (by omega) j₁ hj false) = j₂ ∧
       x.2 (slotOfMem (Finset.univ.filter fun j => x.1 j = true) (by omega) j₁ hj true) = j₃) ∨
      (x.2 (slotOfMem (Finset.univ.filter fun j => x.1 j = true) (by omega) j₁ hj false) = j₃ ∧
       x.2 (slotOfMem (Finset.univ.filter fun j => x.1 j = true) (by omega) j₁ hj true) = j₂)}

private theorem prob_levelHasChild_le {t : ℕ} {p : ℝ} (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ) (hM : 2 * M ≤ t) (j₁ j₂ : Fin t) :
    ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure
      (levelHasChild M hM j₁ j₂)).toReal ≤ 2 * p / (t : ℝ) := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite, sum_prodPMF_mul]
  have hinner : ∀ f : Fin t → Bool,
      ∑ π : Equiv.Perm (Fin t),
        (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
          (if (f, π) ∈ levelHasChild M hM j₁ j₂ then (1 : ℝ) else 0) ≤
      (if f j₁ = true then (2 / (t : ℝ)) else 0) := by
    intro f
    let A := Finset.univ.filter fun j => f j = true
    by_cases hcond : A.card ≤ M ∧ j₁ ∈ A
    · obtain ⟨hc, hj⟩ := hcond
      have hf1 : f j₁ = true := (Finset.mem_filter.1 hj).2
      rw [ite_eq_left hf1]
      let xL := slotOfMem A (by omega) j₁ hj false
      let xR := slotOfMem A (by omega) j₁ hj true
      have heq : ∑ π : Equiv.Perm (Fin t),
          (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
            (if (f, π) ∈ levelHasChild M hM j₁ j₂ then (1 : ℝ) else 0) =
          ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure
            ({π | π xL = j₂} ∪ {π | π xR = j₂})).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun π _ => ?_
        have hiff : ((f, π) ∈ levelHasChild M hM j₁ j₂) ↔
            (π ∈ ({π : Equiv.Perm (Fin t) | π xL = j₂} ∪ {π | π xR = j₂})) := by
          simp [levelHasChild, A, hc, hf1, xL, xR]
        simp [hiff]
      rw [heq]
      have hu := toOuterMeasure_union_toReal_le (uniformOfFintype (Equiv.Perm (Fin t)))
        {π | π xL = j₂} {π | π xR = j₂}
      have h1 := uniformPerm_prob_apply_eq_le ht xL j₂
      have h2 := uniformPerm_prob_apply_eq_le ht xR j₂
      have hadd : 1 / (t : ℝ) + 1 / (t : ℝ) = 2 / (t : ℝ) := by ring
      linarith
    · have hzero : ∀ π : Equiv.Perm (Fin t), (f, π) ∉ levelHasChild M hM j₁ j₂ := by
        intro π ⟨hc, hj, _⟩; exact hcond ⟨hc, hj⟩
      simp only [hzero, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      split_ifs <;> positivity
  calc ∑ f : Fin t → Bool,
        ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1) f).toReal *
          ∑ π : Equiv.Perm (Fin t), (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
            (if (f, π) ∈ levelHasChild M hM j₁ j₂ then (1 : ℝ) else 0)
      ≤ ∑ f : Fin t → Bool,
        ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1) f).toReal *
          (if f j₁ = true then (2 / (t : ℝ)) else 0) :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hinner f) ENNReal.toReal_nonneg
    _ = ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1).toOuterMeasure
          {f | f j₁ ∈ ({true} : Set Bool)}).toReal * (2 / (t : ℝ)) := by
        rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : f j₁ = true <;> simp [hf]
    _ = 2 * p / (t : ℝ) := by
        rw [pi_toOuterMeasure_eval, toOuterMeasure_apply_toReal, Fintype.sum_bool]
        simp [bernoulliPMF_true_toReal hp0 hp1]; ring

private theorem prob_levelHasChildrenPair_le {t : ℕ} {p : ℝ} (ht : 2 ≤ t)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℕ) (hM : 2 * M ≤ t) (j₁ j₂ j₃ : Fin t) :
    ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure
      (levelHasChildrenPair M hM j₁ j₂ j₃)).toReal ≤ 2 * p / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite, sum_prodPMF_mul]
  have hinner : ∀ f : Fin t → Bool,
      ∑ π : Equiv.Perm (Fin t),
        (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
          (if (f, π) ∈ levelHasChildrenPair M hM j₁ j₂ j₃ then (1 : ℝ) else 0) ≤
      (if f j₁ = true then (2 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ))) else 0) := by
    intro f
    let A := Finset.univ.filter fun j => f j = true
    by_cases hcond : A.card ≤ M ∧ j₁ ∈ A
    · obtain ⟨hc, hj⟩ := hcond
      have hf1 : f j₁ = true := (Finset.mem_filter.1 hj).2
      rw [ite_eq_left hf1]
      let xL := slotOfMem A (by omega) j₁ hj false
      let xR := slotOfMem A (by omega) j₁ hj true
      have hne : xL ≠ xR := fun heq =>
        Bool.noConfusion (slotOfMem_injective A (by omega) hj hj heq).2
      have heq : ∑ π : Equiv.Perm (Fin t),
          (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
            (if (f, π) ∈ levelHasChildrenPair M hM j₁ j₂ j₃ then (1 : ℝ) else 0) =
          ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure
            ({π | π xL = j₂ ∧ π xR = j₃} ∪ {π | π xL = j₃ ∧ π xR = j₂})).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun π _ => ?_
        have hiff : ((f, π) ∈ levelHasChildrenPair M hM j₁ j₂ j₃) ↔
            (π ∈ ({π : Equiv.Perm (Fin t) | π xL = j₂ ∧ π xR = j₃} ∪
              {π | π xL = j₃ ∧ π xR = j₂})) := by
          simp [levelHasChildrenPair, A, hc, hf1, xL, xR]
        simp [hiff]
      rw [heq]
      have hu := toOuterMeasure_union_toReal_le (uniformOfFintype (Equiv.Perm (Fin t)))
        {π | π xL = j₂ ∧ π xR = j₃} {π | π xL = j₃ ∧ π xR = j₂}
      have h1 := uniformPerm_prob_pair_eq_le ht hne j₂ j₃
      have h2 := uniformPerm_prob_pair_eq_le ht hne j₃ j₂
      have hadd : 1 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) + 1 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) =
          2 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) := by ring
      linarith
    · have hzero : ∀ π : Equiv.Perm (Fin t), (f, π) ∉ levelHasChildrenPair M hM j₁ j₂ j₃ := by
        intro π ⟨hc, hj, _⟩; exact hcond ⟨hc, hj⟩
      simp only [hzero, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      split_ifs <;> positivity
  calc ∑ f : Fin t → Bool,
        ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1) f).toReal *
          ∑ π : Equiv.Perm (Fin t), (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
            (if (f, π) ∈ levelHasChildrenPair M hM j₁ j₂ j₃ then (1 : ℝ) else 0)
      ≤ ∑ f : Fin t → Bool,
        ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1) f).toReal *
          (if f j₁ = true then (2 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ))) else 0) :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hinner f) ENNReal.toReal_nonneg
    _ = ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1).toOuterMeasure
          {f | f j₁ ∈ ({true} : Set Bool)}).toReal * (2 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ))) := by
        rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : f j₁ = true <;> simp [hf]
    _ = 2 * p / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
        rw [pi_toOuterMeasure_eval, toOuterMeasure_apply_toReal, Fintype.sum_bool]
        simp [bernoulliPMF_true_toReal hp0 hp1]; ring

private theorem child_mem_levelHasChild {n r s t : ℕ} {ω : RestrictionSample n r s t}
    {M : ℕ} {hM : 2 * M ≤ t} {i : Fin (s - 1)} {j₁ j₂ : Fin t}
    (h : ω.leftChild M hM i j₁ = some j₂ ∨ ω.rightChild M hM i j₁ = some j₂) :
    (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₁ j₂ := by
  rcases h with h | h
  · obtain ⟨hc, hj, heq⟩ := (ω.leftChild_eq_some_iff M hM i j₁ j₂).1 h
    exact ⟨hc, hj, Or.inl heq⟩
  · obtain ⟨hc, hj, heq⟩ := (ω.rightChild_eq_some_iff M hM i j₁ j₂).1 h
    exact ⟨hc, hj, Or.inr heq⟩

private theorem childrenPair_mem_levelHasChildrenPair {n r s t : ℕ} {ω : RestrictionSample n r s t}
    {M : ℕ} {hM : 2 * M ≤ t} {i : Fin (s - 1)} {j₁ j₂ j₃ : Fin t}
    (h : (ω.leftChild M hM i j₁ = some j₂ ∧ ω.rightChild M hM i j₁ = some j₃) ∨
         (ω.leftChild M hM i j₁ = some j₃ ∧ ω.rightChild M hM i j₁ = some j₂)) :
    (ω.aRL i, ω.perm i) ∈ levelHasChildrenPair M hM j₁ j₂ j₃ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hc, hj, heq1⟩ := (ω.leftChild_eq_some_iff M hM i j₁ j₂).1 h1
    obtain ⟨_, _, heq2⟩ := (ω.rightChild_eq_some_iff M hM i j₁ j₃).1 h2
    exact ⟨hc, hj, Or.inl ⟨heq1, heq2⟩⟩
  · obtain ⟨hc, hj, heq1⟩ := (ω.leftChild_eq_some_iff M hM i j₁ j₃).1 h1
    obtain ⟨_, _, heq2⟩ := (ω.rightChild_eq_some_iff M hM i j₁ j₂).1 h2
    exact ⟨hc, hj, Or.inr ⟨heq1, heq2⟩⟩

/-! ### Factored case bounds for repaired Lemma 13 -/

private theorem lemma13_c2a_pt {n r s t : ℕ} {p : ℝ} (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (M : ℕ) (hM : 2 * M ≤ t) (i : Fin (s - 1)) (j₁ j₂ : Fin t) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω : RestrictionSample n r s t |
          (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₁ j₂ ∧
          ∃ X₁ X₂ : RestrictionSample.MemKind, X₁ ≠ X₂ ∧
            ω.inAX (finLevelPred i) j₂ X₁ ∧ ω.inAX (finLevelPred i) j₂ X₂}).toReal ≤
      6 * p ^ 3 / (t : ℝ) := by
  let μ := restrictionPMF n r s t p hp0 hp1 hn hr
  change (μ.toOuterMeasure _).toReal ≤ _
  have hch := prob_levelHasChild_le ht hp0 hp1 M hM j₁ j₂
  by_cases hi0 : i.val = 0
  · have hsub : {ω : RestrictionSample n r s t |
        (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₁ j₂ ∧
        ∃ X₁ X₂, X₁ ≠ X₂ ∧ ω.inAX (finLevelPred i) j₂ X₁ ∧ ω.inAX (finLevelPred i) j₂ X₂} ⊆
        {ω | ω.dSamp ∈ {d | (d (finLevelPred i, j₂)).1 = true} ∧
          ω.iSamp ∈ {iS | (iS j₂).1 = true} ∧ ω.vSamp ∈ Set.univ ∧
          ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
            (ω.aRL i', ω.perm i') ∈ levelHasChild M hM j₁ j₂} := by
      intro ω ⟨hch', X₁, X₂, hne, h1, h2⟩
      rcases (ω.inAX_finLevelPred_zero hi0 j₂ X₁).1 h1 with ⟨rfl, h1'⟩ | ⟨rfl, h1'⟩ <;>
        rcases (ω.inAX_finLevelPred_zero hi0 j₂ X₂).1 h2 with ⟨rfl, h2'⟩ | ⟨rfl, h2'⟩
      · exact absurd rfl hne
      · exact ⟨h1', h2', trivial, by simpa using hch'⟩
      · exact ⟨h2', h1', trivial, by simpa using hch'⟩
      · exact absurd rfl hne
    refine (toOuterMeasure_mono_toReal μ hsub).trans ?_
    rw [restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true, prob_iSamp_true,
      toOuterMeasure_univ_toReal, Finset.prod_singleton, mul_one]
    have hle1 : p * p * ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure
        (levelHasChild M hM j₁ j₂)).toReal ≤ 2 * p ^ 3 / (t : ℝ) := by
      calc p * p * _ ≤ p * p * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
        _ = 2 * p ^ 3 / (t : ℝ) := by ring
    have hp3 : 0 ≤ p ^ 3 / (t : ℝ) := by positivity
    linarith [show 2 * p ^ 3 / (t : ℝ) = 2 * (p ^ 3 / (t : ℝ)) by ring,
      show 6 * p ^ 3 / (t : ℝ) = 6 * (p ^ 3 / (t : ℝ)) by ring]
  · let ip : Fin (s - 1) := ⟨i.val - 1, by omega⟩
    have hip_ne : i ≠ ip := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
    let A_DV := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ {d | (d (finLevelPred i, j₂)).1 = true} ∧ ω.iSamp ∈ Set.univ ∧
      ω.vSamp ∈ {v | (v (ip, j₂)).1 = true} ∧
      ∀ i' ∈ ({i} : Finset (Fin (s - 1))), (ω.aRL i', ω.perm i') ∈ levelHasChild M hM j₁ j₂}
    let A_DRL := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ {d | (d (finLevelPred i, j₂)).1 = true} ∧ ω.iSamp ∈ Set.univ ∧
      ω.vSamp ∈ Set.univ ∧
      ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ (if i' = i then levelHasChild M hM j₁ j₂ else {x | x.1 j₂ = true})}
    let A_VRL := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ {v | (v (ip, j₂)).1 = true} ∧
      ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ (if i' = i then levelHasChild M hM j₁ j₂ else {x | x.1 j₂ = true})}
    have hsub : {ω : RestrictionSample n r s t |
        (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₁ j₂ ∧
        ∃ X₁ X₂, X₁ ≠ X₂ ∧ ω.inAX (finLevelPred i) j₂ X₁ ∧ ω.inAX (finLevelPred i) j₂ X₂} ⊆
        A_DV ∪ (A_DRL ∪ A_VRL) := by
      intro ω ⟨hch', X₁, X₂, hne, h1, h2⟩
      have hrlOf : ω.aRL ip j₂ = true →
          ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))),
            (ω.aRL i', ω.perm i') ∈
              (if i' = i then levelHasChild M hM j₁ j₂ else {x | x.1 j₂ = true}) := by
        intro hrl i' hi'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with rfl | rfl
        · simpa using hch'
        · simpa [Ne.symm hip_ne] using hrl
      rcases (ω.inAX_finLevelPred_pos hi0 j₂ X₁).1 h1 with ⟨rfl, h1'⟩ | ⟨rfl, h1'⟩ | ⟨rfl, h1'⟩ <;>
        rcases (ω.inAX_finLevelPred_pos hi0 j₂ X₂).1 h2 with ⟨rfl, h2'⟩ | ⟨rfl, h2'⟩ | ⟨rfl, h2'⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨h1', trivial, h2', by simpa using hch'⟩
      · exact Or.inr (Or.inl ⟨h1', trivial, trivial, hrlOf h2'⟩)
      · exact Or.inl ⟨h2', trivial, h1', by simpa using hch'⟩
      · exact absurd rfl hne
      · exact Or.inr (Or.inr ⟨trivial, trivial, h1', hrlOf h2'⟩)
      · exact Or.inr (Or.inl ⟨h2', trivial, trivial, hrlOf h1'⟩)
      · exact Or.inr (Or.inr ⟨trivial, trivial, h2', hrlOf h1'⟩)
      · exact absurd rfl hne
    have hbDV : (μ.toOuterMeasure A_DV).toReal ≤ 2 * p ^ 3 / (t : ℝ) := by
      rw [show A_DV = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
        toOuterMeasure_univ_toReal, prob_vSamp_true, Finset.prod_singleton, mul_one]
      calc p * p * _ ≤ p * p * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
        _ = 2 * p ^ 3 / (t : ℝ) := by ring
    have hbDRL : (μ.toOuterMeasure A_DRL).toReal ≤ 2 * p ^ 3 / (t : ℝ) := by
      rw [show A_DRL = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
        toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, Finset.prod_pair hip_ne]
      simp only [↓reduceIte, hip_ne.symm, prob_single_aRL_true, mul_one]
      calc p * (_ * p) ≤ p * ((2 * p / (t : ℝ)) * p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch hp0) hp0
        _ = 2 * p ^ 3 / (t : ℝ) := by ring
    have hbVRL : (μ.toOuterMeasure A_VRL).toReal ≤ 2 * p ^ 3 / (t : ℝ) := by
      rw [show A_VRL = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm,
        toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, prob_vSamp_true,
        Finset.prod_pair hip_ne]
      simp only [↓reduceIte, hip_ne.symm, prob_single_aRL_true, one_mul]
      calc p * (_ * p) ≤ p * ((2 * p / (t : ℝ)) * p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch hp0) hp0
        _ = 2 * p ^ 3 / (t : ℝ) := by ring
    have hu1 := toOuterMeasure_mono_toReal μ hsub
    have hu2 := toOuterMeasure_union_toReal_le μ A_DV (A_DRL ∪ A_VRL)
    have hu3 := toOuterMeasure_union_toReal_le μ A_DRL A_VRL
    linarith [show 6 * p ^ 3 / (t : ℝ) = 3 * (2 * p ^ 3 / (t : ℝ)) by ring]

private theorem lemma13_c2b_branch {n r s t : ℕ} {p : ℝ} (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (M : ℕ) (hM : 2 * M ≤ t) (i : Fin (s - 1)) (j₁ j₂ : Fin t)
    (isD : Bool) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω : RestrictionSample n r s t |
          (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₂ j₁ ∧
          (if isD then ω.aD (finLevelSucc i) j₂ = true else ω.aV i j₂ = true) ∧
          ∃ X, ω.inAX (finLevelPred i) j₁ X}).toReal ≤ 6 * p ^ 3 / (t : ℝ) := by
  let μ := restrictionPMF n r s t p hp0 hp1 hn hr
  change (μ.toOuterMeasure _).toReal ≤ _
  have hch := prob_levelHasChild_le ht hp0 hp1 M hM j₂ j₁
  have hne_d : (finLevelSucc i, j₂) ≠ (finLevelPred i, j₁) := fun h => by
    have := congrArg (fun x : Fin s × Fin t => x.1.val) h; simp at this
  let ED_D : Set (Fin s × Fin t → Bool × NonConstSign n) :=
    if isD then {d | (d (finLevelSucc i, j₂)).1 = true ∧ (d (finLevelPred i, j₁)).1 = true}
    else {d | (d (finLevelPred i, j₁)).1 = true}
  let ED_0 : Set (Fin s × Fin t → Bool × NonConstSign n) :=
    if isD then {d | (d (finLevelSucc i, j₂)).1 = true} else Set.univ
  let EV_0 : Set (Fin (s - 1) × Fin t → Bool × Fin n) :=
    if isD then Set.univ else {v | (v (i, j₂)).1 = true}
  have hbD : (μ.toOuterMeasure {ω | ω.dSamp ∈ ED_D ∧ ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ EV_0 ∧
      ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ levelHasChild M hM j₂ j₁}).toReal ≤ 2 * p ^ 3 / (t : ℝ) := by
    rw [restrictionPMF_toOuterMeasure_dIV_rlPerm, toOuterMeasure_univ_toReal, Finset.prod_singleton]
    cases isD
    · simp only [ED_D, EV_0, Bool.false_eq_true, ↓reduceIte, prob_dSamp_true, prob_vSamp_true,
        mul_one]
      calc p * p * _ ≤ p * p * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
        _ = 2 * p ^ 3 / (t : ℝ) := by ring
    · simp only [ED_D, EV_0, ↓reduceIte, prob_dSamp_pair_true hp0 hp1 hn hne_d,
        toOuterMeasure_univ_toReal, mul_one]
      calc p ^ 2 * _ ≤ p ^ 2 * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
        _ = 2 * p ^ 3 / (t : ℝ) := by ring
  by_cases hi0 : i.val = 0
  · let B_D := {ω : RestrictionSample n r s t | ω.dSamp ∈ ED_D ∧ ω.iSamp ∈ Set.univ ∧
      ω.vSamp ∈ EV_0 ∧ ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ levelHasChild M hM j₂ j₁}
    let B_I := {ω : RestrictionSample n r s t | ω.dSamp ∈ ED_0 ∧
      ω.iSamp ∈ {iS | (iS j₁).1 = true} ∧ ω.vSamp ∈ EV_0 ∧
      ∀ i' ∈ ({i} : Finset (Fin (s - 1))), (ω.aRL i', ω.perm i') ∈ levelHasChild M hM j₂ j₁}
    have hsub : {ω : RestrictionSample n r s t |
        (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₂ j₁ ∧
        (if isD then ω.aD (finLevelSucc i) j₂ = true else ω.aV i j₂ = true) ∧
        ∃ X, ω.inAX (finLevelPred i) j₁ X} ⊆ B_D ∪ B_I := by
      intro ω ⟨hch', hdv, X, hX⟩
      rcases (ω.inAX_finLevelPred_zero hi0 j₁ X).1 hX with ⟨rfl, hX'⟩ | ⟨rfl, hX'⟩
      · refine Or.inl ⟨?_, trivial, ?_, by simpa using hch'⟩
        · cases isD <;> simp_all [ED_D, RestrictionSample.aD_eq_true_iff]
        · cases isD <;> simp_all [EV_0, RestrictionSample.aV_eq_true_iff]
      · refine Or.inr ⟨?_, hX', ?_, by simpa using hch'⟩
        · cases isD <;> simp_all [ED_0, RestrictionSample.aD_eq_true_iff]
        · cases isD <;> simp_all [EV_0, RestrictionSample.aV_eq_true_iff]
    have hbI : (μ.toOuterMeasure B_I).toReal ≤ 2 * p ^ 3 / (t : ℝ) := by
      rw [show B_I = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_iSamp_true,
        Finset.prod_singleton]
      cases isD
      · simp only [ED_0, EV_0, Bool.false_eq_true, ↓reduceIte, toOuterMeasure_univ_toReal,
          prob_vSamp_true, one_mul]
        calc p * p * _ ≤ p * p * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
          _ = 2 * p ^ 3 / (t : ℝ) := by ring
      · simp only [ED_0, EV_0, ↓reduceIte, prob_dSamp_true, toOuterMeasure_univ_toReal, mul_one]
        calc p * p * _ ≤ p * p * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
          _ = 2 * p ^ 3 / (t : ℝ) := by ring
    have hu := (toOuterMeasure_mono_toReal μ hsub).trans (toOuterMeasure_union_toReal_le μ B_D B_I)
    have hp3 : 0 ≤ p ^ 3 / (t : ℝ) := by positivity
    linarith [show 2 * p ^ 3 / (t : ℝ) = 2 * (p ^ 3 / (t : ℝ)) by ring,
      show 6 * p ^ 3 / (t : ℝ) = 6 * (p ^ 3 / (t : ℝ)) by ring]
  · let ip : Fin (s - 1) := ⟨i.val - 1, by omega⟩
    have hip_ne : i ≠ ip := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
    have hne_v : (i, j₂) ≠ (ip, j₁) := fun h => hip_ne (Prod.mk.inj h).1
    let EV_V : Set (Fin (s - 1) × Fin t → Bool × Fin n) :=
      if isD then {v | (v (ip, j₁)).1 = true}
      else {v | (v (i, j₂)).1 = true ∧ (v (ip, j₁)).1 = true}
    let B_D := {ω : RestrictionSample n r s t | ω.dSamp ∈ ED_D ∧ ω.iSamp ∈ Set.univ ∧
      ω.vSamp ∈ EV_0 ∧ ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ levelHasChild M hM j₂ j₁}
    let B_V := {ω : RestrictionSample n r s t | ω.dSamp ∈ ED_0 ∧ ω.iSamp ∈ Set.univ ∧
      ω.vSamp ∈ EV_V ∧ ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ levelHasChild M hM j₂ j₁}
    let B_RL := {ω : RestrictionSample n r s t | ω.dSamp ∈ ED_0 ∧ ω.iSamp ∈ Set.univ ∧
      ω.vSamp ∈ EV_0 ∧ ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ (if i' = i then levelHasChild M hM j₂ j₁ else {x | x.1 j₁ = true})}
    have hsub : {ω : RestrictionSample n r s t |
        (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₂ j₁ ∧
        (if isD then ω.aD (finLevelSucc i) j₂ = true else ω.aV i j₂ = true) ∧
        ∃ X, ω.inAX (finLevelPred i) j₁ X} ⊆ B_D ∪ (B_V ∪ B_RL) := by
      intro ω ⟨hch', hdv, X, hX⟩
      rcases (ω.inAX_finLevelPred_pos hi0 j₁ X).1 hX with ⟨rfl, hX'⟩ | ⟨rfl, hX'⟩ | ⟨rfl, hX'⟩
      · refine Or.inl ⟨?_, trivial, ?_, by simpa using hch'⟩
        · cases isD <;> simp_all [ED_D, RestrictionSample.aD_eq_true_iff]
        · cases isD <;> simp_all [EV_0, RestrictionSample.aV_eq_true_iff]
      · refine Or.inr (Or.inl ⟨?_, trivial, ?_, by simpa using hch'⟩)
        · cases isD <;> simp_all [ED_0, RestrictionSample.aD_eq_true_iff]
        · cases isD
          · exact ⟨hdv, hX'⟩
          · exact hX'
      · refine Or.inr (Or.inr ⟨?_, trivial, ?_, ?_⟩)
        · cases isD <;> simp_all [ED_0, RestrictionSample.aD_eq_true_iff]
        · cases isD <;> simp_all [EV_0, RestrictionSample.aV_eq_true_iff]
        · intro i' hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
          rcases hi' with rfl | rfl
          · simpa using hch'
          · simpa [Ne.symm hip_ne] using hX'
    have hbV : (μ.toOuterMeasure B_V).toReal ≤ 2 * p ^ 3 / (t : ℝ) := by
      rw [show B_V = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm,
        toOuterMeasure_univ_toReal, Finset.prod_singleton]
      cases isD
      · simp only [ED_0, EV_V, Bool.false_eq_true, ↓reduceIte, toOuterMeasure_univ_toReal, one_mul]
        rw [prob_vSamp_pair_true hp0 hp1 (by omega) hne_v]
        calc p ^ 2 * _ ≤ p ^ 2 * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
          _ = 2 * p ^ 3 / (t : ℝ) := by ring
      · simp only [ED_0, EV_V, ↓reduceIte, prob_dSamp_true, prob_vSamp_true, mul_one]
        calc p * p * _ ≤ p * p * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
          _ = 2 * p ^ 3 / (t : ℝ) := by ring
    have hbRL : (μ.toOuterMeasure B_RL).toReal ≤ 2 * p ^ 3 / (t : ℝ) := by
      rw [show B_RL = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm,
        toOuterMeasure_univ_toReal, Finset.prod_pair hip_ne]
      simp only [↓reduceIte, hip_ne.symm, prob_single_aRL_true]
      cases isD
      · simp only [ED_0, EV_0, Bool.false_eq_true, ↓reduceIte, toOuterMeasure_univ_toReal,
          prob_vSamp_true, one_mul]
        calc p * (_ * p) ≤ p * ((2 * p / (t : ℝ)) * p) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch hp0) hp0
          _ = 2 * p ^ 3 / (t : ℝ) := by ring
      · simp only [ED_0, EV_0, ↓reduceIte, prob_dSamp_true, toOuterMeasure_univ_toReal, mul_one]
        calc p * (_ * p) ≤ p * ((2 * p / (t : ℝ)) * p) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch hp0) hp0
          _ = 2 * p ^ 3 / (t : ℝ) := by ring
    have hu1 := toOuterMeasure_mono_toReal μ hsub
    have hu2 := toOuterMeasure_union_toReal_le μ B_D (B_V ∪ B_RL)
    have hu3 := toOuterMeasure_union_toReal_le μ B_V B_RL
    linarith [show 6 * p ^ 3 / (t : ℝ) = 3 * (2 * p ^ 3 / (t : ℝ)) by ring]

private theorem lemma13_c3a_pt {n r s t : ℕ} {p : ℝ} (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (M : ℕ) (hM : 2 * M ≤ t)
    (i₁ i₂ : Fin (s - 1)) (hi12 : i₁.val = i₂.val + 1) (j₁ j₂ j₃ : Fin t) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω : RestrictionSample n r s t |
          (ω.aRL i₁, ω.perm i₁) ∈ levelHasChild M hM j₁ j₂ ∧
          (ω.aRL i₂, ω.perm i₂) ∈ levelHasChild M hM j₂ j₃ ∧
          ∃ X, ω.inAX (finLevelPred i₂) j₃ X}).toReal ≤
      12 * p ^ 3 / ((t : ℝ) ^ 2) := by
  let μ := restrictionPMF n r s t p hp0 hp1 hn hr
  change (μ.toOuterMeasure _).toReal ≤ _
  have hne12 : i₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; omega
  have hch1 := prob_levelHasChild_le ht hp0 hp1 M hM j₁ j₂
  have hch2 := prob_levelHasChild_le ht hp0 hp1 M hM j₂ j₃
  have hprod12 :
      ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure
        (levelHasChild M hM j₁ j₂)).toReal *
      ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure
        (levelHasChild M hM j₂ j₃)).toReal ≤ 4 * p ^ 2 / (t : ℝ) ^ 2 := by
    calc _ ≤ (2 * p / (t : ℝ)) * (2 * p / (t : ℝ)) :=
          mul_le_mul hch1 hch2 ENNReal.toReal_nonneg (by positivity)
      _ = 4 * p ^ 2 / (t : ℝ) ^ 2 := by ring
  let C_D := {ω : RestrictionSample n r s t |
    ω.dSamp ∈ {d | (d (finLevelPred i₂, j₃)).1 = true} ∧ ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧
    ∀ i' ∈ ({i₁, i₂} : Finset (Fin (s - 1))),
      (ω.aRL i', ω.perm i') ∈
        (if i' = i₁ then levelHasChild M hM j₁ j₂ else levelHasChild M hM j₂ j₃)}
  have hbD : (μ.toOuterMeasure C_D).toReal ≤ 4 * p ^ 3 / (t : ℝ) ^ 2 := by
    rw [show C_D = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
      toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, Finset.prod_pair hne12]
    simp only [↓reduceIte, hne12.symm, mul_one]
    calc p * _ ≤ p * (4 * p ^ 2 / (t : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hprod12 hp0
      _ = 4 * p ^ 3 / (t : ℝ) ^ 2 := by ring
  by_cases hi20 : i₂.val = 0
  · let C_I := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ {iS | (iS j₃).1 = true} ∧ ω.vSamp ∈ Set.univ ∧
      ∀ i' ∈ ({i₁, i₂} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈
          (if i' = i₁ then levelHasChild M hM j₁ j₂ else levelHasChild M hM j₂ j₃)}
    have hsub : {ω : RestrictionSample n r s t |
        (ω.aRL i₁, ω.perm i₁) ∈ levelHasChild M hM j₁ j₂ ∧
        (ω.aRL i₂, ω.perm i₂) ∈ levelHasChild M hM j₂ j₃ ∧
        ∃ X, ω.inAX (finLevelPred i₂) j₃ X} ⊆ C_D ∪ C_I := by
      intro ω ⟨h1, h2, X, hX⟩
      have hrl : ∀ i' ∈ ({i₁, i₂} : Finset (Fin (s - 1))),
          (ω.aRL i', ω.perm i') ∈
            (if i' = i₁ then levelHasChild M hM j₁ j₂ else levelHasChild M hM j₂ j₃) := by
        intro i' hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with rfl | rfl
        · simpa using h1
        · simpa [Ne.symm hne12] using h2
      rcases (ω.inAX_finLevelPred_zero hi20 j₃ X).1 hX with ⟨rfl, hX'⟩ | ⟨rfl, hX'⟩
      · exact Or.inl ⟨hX', trivial, trivial, hrl⟩
      · exact Or.inr ⟨trivial, hX', trivial, hrl⟩
    have hbI : (μ.toOuterMeasure C_I).toReal ≤ 4 * p ^ 3 / (t : ℝ) ^ 2 := by
      rw [show C_I = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm,
        toOuterMeasure_univ_toReal, prob_iSamp_true, toOuterMeasure_univ_toReal,
        Finset.prod_pair hne12]
      simp only [↓reduceIte, hne12.symm, one_mul, mul_one]
      calc p * _ ≤ p * (4 * p ^ 2 / (t : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hprod12 hp0
        _ = 4 * p ^ 3 / (t : ℝ) ^ 2 := by ring
    have hu := (toOuterMeasure_mono_toReal μ hsub).trans (toOuterMeasure_union_toReal_le μ C_D C_I)
    have hp3 : 0 ≤ p ^ 3 / (t : ℝ) ^ 2 := by positivity
    linarith [show 4 * p ^ 3 / (t : ℝ) ^ 2 = 4 * (p ^ 3 / (t : ℝ) ^ 2) by ring,
      show 12 * p ^ 3 / (t : ℝ) ^ 2 = 12 * (p ^ 3 / (t : ℝ) ^ 2) by ring]
  · let ip : Fin (s - 1) := ⟨i₂.val - 1, by omega⟩
    have hne1p : i₁ ≠ ip := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
    have hne2p : i₂ ≠ ip := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
    let C_V := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ {v | (v (ip, j₃)).1 = true} ∧
      ∀ i' ∈ ({i₁, i₂} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈
          (if i' = i₁ then levelHasChild M hM j₁ j₂ else levelHasChild M hM j₂ j₃)}
    let C_RL := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧
      ∀ i' ∈ ({i₁, i₂, ip} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈
          (if i' = i₁ then levelHasChild M hM j₁ j₂
          else if i' = i₂ then levelHasChild M hM j₂ j₃ else {x | x.1 j₃ = true})}
    have hsub : {ω : RestrictionSample n r s t |
        (ω.aRL i₁, ω.perm i₁) ∈ levelHasChild M hM j₁ j₂ ∧
        (ω.aRL i₂, ω.perm i₂) ∈ levelHasChild M hM j₂ j₃ ∧
        ∃ X, ω.inAX (finLevelPred i₂) j₃ X} ⊆ C_D ∪ (C_V ∪ C_RL) := by
      intro ω ⟨h1, h2, X, hX⟩
      have hrl2 : ∀ i' ∈ ({i₁, i₂} : Finset (Fin (s - 1))),
          (ω.aRL i', ω.perm i') ∈
            (if i' = i₁ then levelHasChild M hM j₁ j₂ else levelHasChild M hM j₂ j₃) := by
        intro i' hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with rfl | rfl
        · simpa using h1
        · simpa [Ne.symm hne12] using h2
      rcases (ω.inAX_finLevelPred_pos hi20 j₃ X).1 hX with ⟨rfl, hX'⟩ | ⟨rfl, hX'⟩ | ⟨rfl, hX'⟩
      · exact Or.inl ⟨hX', trivial, trivial, hrl2⟩
      · exact Or.inr (Or.inl ⟨trivial, trivial, hX', hrl2⟩)
      · refine Or.inr (Or.inr ⟨trivial, trivial, trivial, ?_⟩)
        intro i' hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with rfl | rfl | rfl
        · simpa using h1
        · simpa [Ne.symm hne12] using h2
        · simpa [Ne.symm hne1p, Ne.symm hne2p] using hX'
    have hbV : (μ.toOuterMeasure C_V).toReal ≤ 4 * p ^ 3 / (t : ℝ) ^ 2 := by
      rw [show C_V = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm,
        toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, prob_vSamp_true,
        Finset.prod_pair hne12]
      simp only [↓reduceIte, hne12.symm, one_mul]
      calc p * _ ≤ p * (4 * p ^ 2 / (t : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hprod12 hp0
        _ = 4 * p ^ 3 / (t : ℝ) ^ 2 := by ring
    have hbRL : (μ.toOuterMeasure C_RL).toReal ≤ 4 * p ^ 3 / (t : ℝ) ^ 2 := by
      rw [show C_RL = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm,
        toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal,
        one_mul, one_mul, one_mul,
        Finset.prod_insert (by simp [hne12, hne1p]), Finset.prod_pair hne2p]
      simp only [↓reduceIte, hne12.symm, hne1p.symm, hne2p.symm, prob_single_aRL_true]
      calc _ * (_ * p) = (_ * _) * p := by ring
        _ ≤ (4 * p ^ 2 / (t : ℝ) ^ 2) * p := mul_le_mul_of_nonneg_right hprod12 hp0
        _ = 4 * p ^ 3 / (t : ℝ) ^ 2 := by ring
    have hu1 := toOuterMeasure_mono_toReal μ hsub
    have hu2 := toOuterMeasure_union_toReal_le μ C_D (C_V ∪ C_RL)
    have hu3 := toOuterMeasure_union_toReal_le μ C_V C_RL
    linarith [show 12 * p ^ 3 / (t : ℝ) ^ 2 = 3 * (4 * p ^ 3 / (t : ℝ) ^ 2) by ring]

private theorem lemma13_c3b_pt {n r s t : ℕ} {p : ℝ} (ht : 2 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (M : ℕ) (hM : 2 * M ≤ t) (i : Fin (s - 1))
    {j₁ j₂ j₃ : Fin t} (hne : j₂ ≠ j₃) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω : RestrictionSample n r s t |
          (ω.aRL i, ω.perm i) ∈ levelHasChildrenPair M hM j₁ j₂ j₃ ∧
          (∃ X₂, ω.inAX (finLevelPred i) j₂ X₂) ∧
          (∃ X₃, ω.inAX (finLevelPred i) j₃ X₃)}).toReal ≤
      18 * p ^ 3 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
  let μ := restrictionPMF n r s t p hp0 hp1 hn hr
  change (μ.toOuterMeasure _).toReal ≤ _
  let Q := 2 * p ^ 3 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ))
  have hQ0 : 0 ≤ Q := by positivity
  have hpair := prob_levelHasChildrenPair_le ht hp0 hp1 M hM j₁ j₂ j₃
  have hne_d : (finLevelPred i, j₂) ≠ (finLevelPred i, j₃) := fun h => hne (Prod.mk.inj h).2
  -- Generic helper: any independent combination with probability `p^2` on lower level gives `≤ Q`.
  have hmulQ : ∀ (a : ℝ), a ≤ 2 * p / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) → p ^ 2 * a ≤ Q :=
    fun a ha => by
    calc p ^ 2 * a ≤ p ^ 2 * (2 * p / ((t : ℝ) * ((t - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = Q := by dsimp [Q]; ring
  by_cases hi0 : i.val = 0
  · -- Only 4 pairs `(X₂, X₃) ∈ {D, I} × {D, I}` (`4 * Q ≤ 9 * Q = 18 p^3 / (t(t-1))`).
    let P_DD := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ {d | (d (finLevelPred i, j₂)).1 = true ∧ (d (finLevelPred i, j₃)).1 = true} ∧
      ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧
      ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ levelHasChildrenPair M hM j₁ j₂ j₃}
    let P_DI := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ {d | (d (finLevelPred i, j₂)).1 = true} ∧ ω.iSamp ∈ {iS | (iS j₃).1 = true} ∧
      ω.vSamp ∈ Set.univ ∧ ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ levelHasChildrenPair M hM j₁ j₂ j₃}
    let P_ID := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ {d | (d (finLevelPred i, j₃)).1 = true} ∧ ω.iSamp ∈ {iS | (iS j₂).1 = true} ∧
      ω.vSamp ∈ Set.univ ∧ ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ levelHasChildrenPair M hM j₁ j₂ j₃}
    let P_II := {ω : RestrictionSample n r s t |
      ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ {iS | (iS j₂).1 = true ∧ (iS j₃).1 = true} ∧
      ω.vSamp ∈ Set.univ ∧ ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
        (ω.aRL i', ω.perm i') ∈ levelHasChildrenPair M hM j₁ j₂ j₃}
    have hsub : {ω : RestrictionSample n r s t |
        (ω.aRL i, ω.perm i) ∈ levelHasChildrenPair M hM j₁ j₂ j₃ ∧
        (∃ X₂, ω.inAX (finLevelPred i) j₂ X₂) ∧
        (∃ X₃, ω.inAX (finLevelPred i) j₃ X₃)} ⊆ P_DD ∪ (P_DI ∪ (P_ID ∪ P_II)) := by
      intro ω ⟨hp', ⟨X₂, h2⟩, ⟨X₃, h3⟩⟩
      have hbad : ∀ {j : Fin t} {X : RestrictionSample.MemKind},
          ω.inAX (finLevelPred i) j X →
            (X = .D ∧ (ω.dSamp (finLevelPred i, j)).1 = true) ∨
            (X = .I ∧ (ω.iSamp j).1 = true) := by
        intro j X hX
        cases X with
        | D => exact Or.inl ⟨rfl, hX⟩
        | I => exact Or.inr ⟨rfl, hX.2⟩
        | V => obtain ⟨h0, _⟩ := hX; simp [val_finLevelPred, hi0] at h0
        | RL => obtain ⟨h0, _⟩ := hX; simp [val_finLevelPred, hi0] at h0
      rcases hbad h2 with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> rcases hbad h3 with ⟨_, h3'⟩ | ⟨_, h3'⟩
      · exact Or.inl ⟨⟨h2', h3'⟩, trivial, trivial, by simpa using hp'⟩
      · exact Or.inr (Or.inl ⟨h2', h3', trivial, by simpa using hp'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3', h2', trivial, by simpa using hp'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨trivial, ⟨h2', h3'⟩, trivial, by simpa using hp'⟩))
    have bDD : (μ.toOuterMeasure P_DD).toReal ≤ Q := by
      rw [show P_DD = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm,
        prob_dSamp_pair_true hp0 hp1 hn hne_d, toOuterMeasure_univ_toReal,
        toOuterMeasure_univ_toReal, Finset.prod_singleton, mul_one, mul_one]
      exact hmulQ _ hpair
    have bDI : (μ.toOuterMeasure P_DI).toReal ≤ Q := by
      rw [show P_DI = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
        prob_iSamp_true, toOuterMeasure_univ_toReal, Finset.prod_singleton, mul_one, ← sq]
      exact hmulQ _ hpair
    have bID : (μ.toOuterMeasure P_ID).toReal ≤ Q := by
      rw [show P_ID = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
        prob_iSamp_true, toOuterMeasure_univ_toReal, Finset.prod_singleton, mul_one, ← sq]
      exact hmulQ _ hpair
    have bII : (μ.toOuterMeasure P_II).toReal ≤ Q := by
      rw [show P_II = _ from rfl, restrictionPMF_toOuterMeasure_dIV_rlPerm,
        toOuterMeasure_univ_toReal, prob_iSamp_pair_true hp0 hp1 hr hne,
        toOuterMeasure_univ_toReal, Finset.prod_singleton, one_mul, mul_one]
      exact hmulQ _ hpair
    have u0 := toOuterMeasure_mono_toReal μ hsub
    have u1 := toOuterMeasure_union_toReal_le μ P_DD (P_DI ∪ (P_ID ∪ P_II))
    have u2 := toOuterMeasure_union_toReal_le μ P_DI (P_ID ∪ P_II)
    have u3 := toOuterMeasure_union_toReal_le μ P_ID P_II
    have h9 : 9 * Q = 18 * p ^ 3 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) := by dsimp [Q]; ring
    linarith
  · -- `i.val > 0`: 9 pairs in `{D, V, RL} × {D, V, RL}` (`ip = i - 1 ≠ i`).
    let ip : Fin (s - 1) := ⟨i.val - 1, by omega⟩
    have hip_ne : i ≠ ip := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
    have hne_v : (ip, j₂) ≠ (ip, j₃) := fun h => hne (Prod.mk.inj h).2
    -- Index the 3 choices by `Fin 3`: `0 = D`, `1 = V`, `2 = RL`.
    let E9 (a b : Fin 3) : Set (RestrictionSample n r s t) :=
      {ω | (ω.aRL i, ω.perm i) ∈ levelHasChildrenPair M hM j₁ j₂ j₃ ∧
        (match a.val with
          | 0 => ω.aD (finLevelPred i) j₂ = true
          | 1 => ω.aV ip j₂ = true
          | _ => ω.aRL ip j₂ = true) ∧
        (match b.val with
          | 0 => ω.aD (finLevelPred i) j₃ = true
          | 1 => ω.aV ip j₃ = true
          | _ => ω.aRL ip j₃ = true)}
    have hsub : {ω : RestrictionSample n r s t |
        (ω.aRL i, ω.perm i) ∈ levelHasChildrenPair M hM j₁ j₂ j₃ ∧
        (∃ X₂, ω.inAX (finLevelPred i) j₂ X₂) ∧
        (∃ X₃, ω.inAX (finLevelPred i) j₃ X₃)} ⊆
        ⋃ ab ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), E9 ab.1 ab.2 := by
      intro ω ⟨hp', ⟨X₂, h2⟩, ⟨X₃, h3⟩⟩
      have h2' : ∃ a : Fin 3, match a.val with
          | 0 => ω.aD (finLevelPred i) j₂ = true
          | 1 => ω.aV ip j₂ = true
          | _ => ω.aRL ip j₂ = true := by
        rcases (ω.inAX_finLevelPred_pos hi0 j₂ X₂).1 h2 with ⟨rfl, h2'⟩ | ⟨rfl, h2'⟩ | ⟨rfl, h2'⟩
        · exact ⟨0, h2'⟩
        · exact ⟨1, h2'⟩
        · exact ⟨2, h2'⟩
      have h3' : ∃ b : Fin 3, match b.val with
          | 0 => ω.aD (finLevelPred i) j₃ = true
          | 1 => ω.aV ip j₃ = true
          | _ => ω.aRL ip j₃ = true := by
        rcases (ω.inAX_finLevelPred_pos hi0 j₃ X₃).1 h3 with ⟨rfl, h3'⟩ | ⟨rfl, h3'⟩ | ⟨rfl, h3'⟩
        · exact ⟨0, h3'⟩
        · exact ⟨1, h3'⟩
        · exact ⟨2, h3'⟩
      obtain ⟨a, ha⟩ := h2'; obtain ⟨b, hb⟩ := h3'
      exact Set.mem_biUnion (Finset.mem_univ (a, b)) ⟨hp', ha, hb⟩
    have hE9 : ∀ ab : Fin 3 × Fin 3, (μ.toOuterMeasure (E9 ab.1 ab.2)).toReal ≤ Q := by
      rintro ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · -- (0, 0): D, D
        change (μ.toOuterMeasure (E9 0 0)).toReal ≤ Q
        have hs' : E9 0 0 = {ω | ω.dSamp ∈ {d | (d (finLevelPred i, j₂)).1 = true ∧
            (d (finLevelPred i, j₃)).1 = true} ∧ ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧
            ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
              (ω.aRL i', ω.perm i') ∈ levelHasChildrenPair M hM j₁ j₂ j₃} := by
          ext ω; simp [E9]; tauto
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_pair_true hp0 hp1 hn hne_d,
          toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, Finset.prod_singleton,
          mul_one, mul_one]; exact hmulQ _ hpair
      · -- (0, 1): D, V
        change (μ.toOuterMeasure (E9 0 1)).toReal ≤ Q
        have hs' : E9 0 1 = {ω | ω.dSamp ∈ {d | (d (finLevelPred i, j₂)).1 = true} ∧
            ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ {v | (v (ip, j₃)).1 = true} ∧
            ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
              (ω.aRL i', ω.perm i') ∈ levelHasChildrenPair M hM j₁ j₂ j₃} := by
          ext ω; simp [E9]; tauto
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
          toOuterMeasure_univ_toReal, prob_vSamp_true, Finset.prod_singleton, mul_one, ← sq]
        exact hmulQ _ hpair
      · -- (0, 2): D, RL
        change (μ.toOuterMeasure (E9 0 2)).toReal ≤ Q
        have hs' : E9 0 2 = {ω | ω.dSamp ∈ {d | (d (finLevelPred i, j₂)).1 = true} ∧
            ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧
            ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))), (ω.aRL i', ω.perm i') ∈
              (if i' = i then levelHasChildrenPair M hM j₁ j₂ j₃ else {x | x.1 j₃ = true})} := by
          ext ω; simp [E9, hip_ne.symm]; tauto
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
          toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, Finset.prod_pair hip_ne]
        simp only [↓reduceIte, hip_ne.symm, prob_single_aRL_true, mul_one]
        calc p * (_ * p) = p ^ 2 * _ := by ring
          _ ≤ Q := hmulQ _ hpair
      · -- (1, 0): V, D
        change (μ.toOuterMeasure (E9 1 0)).toReal ≤ Q
        have hs' : E9 1 0 = {ω | ω.dSamp ∈ {d | (d (finLevelPred i, j₃)).1 = true} ∧
            ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ {v | (v (ip, j₂)).1 = true} ∧
            ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
              (ω.aRL i', ω.perm i') ∈ levelHasChildrenPair M hM j₁ j₂ j₃} := by
          ext ω; simp [E9]; tauto
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
          toOuterMeasure_univ_toReal, prob_vSamp_true, Finset.prod_singleton, mul_one, ← sq]
        exact hmulQ _ hpair
      · -- (1, 1): V, V
        change (μ.toOuterMeasure (E9 1 1)).toReal ≤ Q
        have hs' : E9 1 1 = {ω | ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ Set.univ ∧
            ω.vSamp ∈ {v | (v (ip, j₂)).1 = true ∧ (v (ip, j₃)).1 = true} ∧
            ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
              (ω.aRL i', ω.perm i') ∈ levelHasChildrenPair M hM j₁ j₂ j₃} := by
          ext ω; simp [E9]; tauto
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, toOuterMeasure_univ_toReal,
          toOuterMeasure_univ_toReal, prob_vSamp_pair_true hp0 hp1 (by omega) hne_v,
          Finset.prod_singleton, one_mul, one_mul]; exact hmulQ _ hpair
      · -- (1, 2): V, RL
        change (μ.toOuterMeasure (E9 1 2)).toReal ≤ Q
        have hs' : E9 1 2 = {ω | ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ Set.univ ∧
            ω.vSamp ∈ {v | (v (ip, j₂)).1 = true} ∧
            ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))), (ω.aRL i', ω.perm i') ∈
              (if i' = i then levelHasChildrenPair M hM j₁ j₂ j₃ else {x | x.1 j₃ = true})} := by
          ext ω; simp [E9, hip_ne.symm]; tauto
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, toOuterMeasure_univ_toReal,
          toOuterMeasure_univ_toReal, prob_vSamp_true, Finset.prod_pair hip_ne]
        simp only [↓reduceIte, hip_ne.symm, prob_single_aRL_true, one_mul]
        calc p * (_ * p) = p ^ 2 * _ := by ring
          _ ≤ Q := hmulQ _ hpair
      · -- (2, 0): RL, D
        change (μ.toOuterMeasure (E9 2 0)).toReal ≤ Q
        have hs' : E9 2 0 = {ω | ω.dSamp ∈ {d | (d (finLevelPred i, j₃)).1 = true} ∧
            ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧
            ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))), (ω.aRL i', ω.perm i') ∈
              (if i' = i then levelHasChildrenPair M hM j₁ j₂ j₃ else {x | x.1 j₂ = true})} := by
          ext ω; simp [E9, hip_ne.symm]; tauto
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
          toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, Finset.prod_pair hip_ne]
        simp only [↓reduceIte, hip_ne.symm, prob_single_aRL_true, mul_one]
        calc p * (_ * p) = p ^ 2 * _ := by ring
          _ ≤ Q := hmulQ _ hpair
      · -- (2, 1): RL, V
        change (μ.toOuterMeasure (E9 2 1)).toReal ≤ Q
        have hs' : E9 2 1 = {ω | ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ Set.univ ∧
            ω.vSamp ∈ {v | (v (ip, j₃)).1 = true} ∧
            ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))), (ω.aRL i', ω.perm i') ∈
              (if i' = i then levelHasChildrenPair M hM j₁ j₂ j₃ else {x | x.1 j₂ = true})} := by
          ext ω; simp [E9, hip_ne.symm]; tauto
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, toOuterMeasure_univ_toReal,
          toOuterMeasure_univ_toReal, prob_vSamp_true, Finset.prod_pair hip_ne]
        simp only [↓reduceIte, hip_ne.symm, prob_single_aRL_true, one_mul]
        calc p * (_ * p) = p ^ 2 * _ := by ring
          _ ≤ Q := hmulQ _ hpair
      · -- (2, 2): RL, RL
        change (μ.toOuterMeasure (E9 2 2)).toReal ≤ Q
        have hs' : E9 2 2 = {ω | ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧
            ∀ i' ∈ ({i, ip} : Finset (Fin (s - 1))), (ω.aRL i', ω.perm i') ∈
              (if i' = i then levelHasChildrenPair M hM j₁ j₂ j₃
              else {x | x.1 j₂ = true ∧ x.1 j₃ = true})} := by
          ext ω; simp [E9, hip_ne.symm]
        rw [hs', restrictionPMF_toOuterMeasure_dIV_rlPerm, toOuterMeasure_univ_toReal,
          toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, one_mul, one_mul, one_mul,
          Finset.prod_pair hip_ne]
        simp only [↓reduceIte, hip_ne.symm, prob_single_aRL_pair_true hp0 hp1 hne]
        rw [mul_comm]; exact hmulQ _ hpair
    refine ((toOuterMeasure_mono_toReal μ hsub).trans
      (toOuterMeasure_biUnion_toReal_le μ _ _)).trans ?_
    calc ∑ ab : Fin 3 × Fin 3, _ ≤ ∑ _ab : Fin 3 × Fin 3, Q := Finset.sum_le_sum fun ab _ => hE9 ab
      _ = 18 * p ^ 3 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) := by simp [Q]; ring

/-! ### Repaired Lemma 13 -/

/-- **Repaired Lemma 13**: Failure probability of `GoodLemma13Repaired` (top vertex unset, no bad
connected triple of `≥ 3` memberships in `G_ρ`, and `B₁ ∩ A_I = ∅`) is at most
`3 * p + 67 * p ^ 3 * s * t + 2 * p ^ 2 * t`. -/
theorem lemma13_repaired_prob_bound {n r s t : ℕ} {p : ℝ}
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (M : ℕ) (hM : 2 * M ≤ t) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ¬ ω.GoodLemma13Repaired hs (by omega) M hM}).toReal ≤
      3 * p + 67 * p ^ 3 * (s : ℝ) * (t : ℝ) + 2 * p ^ 2 * (t : ℝ) := by
  classical
  let μ := restrictionPMF n r s t p hp0 hp1 hn hr
  change (μ.toOuterMeasure _).toReal ≤ _
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
  have ht1pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hp3t : 0 ≤ p ^ 3 * (t : ℝ) := by positivity
  let E_top :=
    {ω : RestrictionSample n r s t | ω.aD ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ = true} ∪
    ({ω | ω.aRL ⟨s - 2, by omega⟩ ⟨t - 1, by omega⟩ = true} ∪
     {ω | ω.aV ⟨s - 2, by omega⟩ ⟨t - 1, by omega⟩ = true})
  let E_c1 := ⋃ u ∈ (Finset.univ : Finset (Fin (s - 1) × Fin t)),
    {ω : RestrictionSample n r s t |
      ω.aD (finLevelSucc u.1) u.2 = true ∧ ω.aV u.1 u.2 = true ∧ ω.aRL u.1 u.2 = true}
  let E_c2a := ⋃ u ∈ (Finset.univ : Finset (Fin (s - 1) × Fin t × Fin t)),
    {ω : RestrictionSample n r s t |
      (ω.aRL u.1, ω.perm u.1) ∈ levelHasChild M hM u.2.1 u.2.2 ∧
      ∃ X₁ X₂ : RestrictionSample.MemKind, X₁ ≠ X₂ ∧
        ω.inAX (finLevelPred u.1) u.2.2 X₁ ∧ ω.inAX (finLevelPred u.1) u.2.2 X₂}
  let E_c2b := ⋃ u ∈ (Finset.univ : Finset (Fin (s - 1) × Fin t × Fin t)),
    {ω : RestrictionSample n r s t |
      (ω.aRL u.1, ω.perm u.1) ∈ levelHasChild M hM u.2.2 u.2.1 ∧
      (ω.aD (finLevelSucc u.1) u.2.2 = true ∨ ω.aV u.1 u.2.2 = true) ∧
      ∃ X : RestrictionSample.MemKind, ω.inAX (finLevelPred u.1) u.2.1 X}
  let S3a := (Finset.univ : Finset (Fin (s - 1) × Fin (s - 1) × Fin t × Fin t × Fin t)).filter
    fun u => u.1.val = u.2.1.val + 1
  let E_c3a := ⋃ u ∈ S3a,
    {ω : RestrictionSample n r s t |
      (ω.aRL u.1, ω.perm u.1) ∈ levelHasChild M hM u.2.2.1 u.2.2.2.1 ∧
      (ω.aRL u.2.1, ω.perm u.2.1) ∈ levelHasChild M hM u.2.2.2.1 u.2.2.2.2 ∧
      ∃ X : RestrictionSample.MemKind, ω.inAX (finLevelPred u.2.1) u.2.2.2.2 X}
  let S3b := (Finset.univ : Finset (Fin (s - 1) × Fin t × Fin t × Fin t)).filter
    fun u => u.2.2.1 ≠ u.2.2.2
  let E_c3b := ⋃ u ∈ S3b,
    {ω : RestrictionSample n r s t |
      (ω.aRL u.1, ω.perm u.1) ∈ levelHasChildrenPair M hM u.2.1 u.2.2.1 u.2.2.2 ∧
      (∃ X₂, ω.inAX (finLevelPred u.1) u.2.2.1 X₂) ∧
      (∃ X₃, ω.inAX (finLevelPred u.1) u.2.2.2 X₃)}
  let E_b1 := ⋃ u ∈ (Finset.univ : Finset (Fin t × Fin t)),
    {ω : RestrictionSample n r s t |
      (ω.aRL ⟨0, by omega⟩, ω.perm ⟨0, by omega⟩) ∈ levelHasChild M hM u.1 u.2 ∧
      ω.aI u.2 = true}
  have hcover : {ω : RestrictionSample n r s t | ¬ ω.GoodLemma13Repaired hs (by omega) M hM} ⊆
      E_top ∪ (E_c1 ∪ (E_c2a ∪ (E_c2b ∪ (E_c3a ∪ (E_c3b ∪ E_b1))))) := by
    intro ω hω
    by_contra hnot
    apply hω
    have hn_top : ω ∉ E_top := fun h => hnot (Or.inl h)
    have hn_c1 : ω ∉ E_c1 := fun h => hnot (Or.inr (Or.inl h))
    have hn_c2a : ω ∉ E_c2a := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
    have hn_c2b : ω ∉ E_c2b := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hn_c3a : ω ∉ E_c3a := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hn_c3b : ω ∉ E_c3b := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hn_b1 : ω ∉ E_b1 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · cases h : ω.aD ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩
      · rfl
      · exact absurd (Or.inl h) hn_top
    · cases h : ω.aRL ⟨s - 2, by omega⟩ ⟨t - 1, by omega⟩
      · rfl
      · exact absurd (Or.inr (Or.inl h)) hn_top
    · cases h : ω.aV ⟨s - 2, by omega⟩ ⟨t - 1, by omega⟩
      · rfl
      · exact absurd (Or.inr (Or.inr h)) hn_top
    · intro i j h; exact hn_c1 (Set.mem_biUnion (Finset.mem_univ (i, j)) h)
    · intro i j₁ j₂ hch X₁ X₂ hne ⟨h1, h2⟩
      exact hn_c2a (Set.mem_biUnion (Finset.mem_univ (i, j₁, j₂))
        ⟨child_mem_levelHasChild hch, X₁, X₂, hne, h1, h2⟩)
    · intro i j₁ j₂ hch hdv X hX
      exact hn_c2b (Set.mem_biUnion (Finset.mem_univ (i, j₁, j₂))
        ⟨child_mem_levelHasChild hch, hdv, X, hX⟩)
    · intro i₁ i₂ hi j₁ j₂ j₃ h1 h2 X hX
      exact hn_c3a (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ (i₁, i₂, j₁, j₂, j₃), hi⟩)
        ⟨child_mem_levelHasChild h1, child_mem_levelHasChild h2, X, hX⟩)
    · intro i j₁ j₂ j₃ hne hpair X₂ X₃ ⟨h2, h3⟩
      exact hn_c3b (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j₁, j₂, j₃), hne⟩)
        ⟨childrenPair_mem_levelHasChildrenPair hpair, ⟨X₂, h2⟩, ⟨X₃, h3⟩⟩)
    · intro j₂ ⟨j₁, hch⟩
      cases h : ω.aI j₂
      · rfl
      · exact absurd (show ω ∈ E_b1 from
          Set.mem_biUnion (Finset.mem_univ (j₁, j₂)) ⟨child_mem_levelHasChild hch, h⟩) hn_b1
  -- 1. `E_top ≤ 3 * p`
  have htop_le : (μ.toOuterMeasure E_top).toReal ≤ 3 * p := by
    let T1 := {ω : RestrictionSample n r s t | ω.aD ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ = true}
    let T2 := {ω : RestrictionSample n r s t | ω.aRL ⟨s - 2, by omega⟩ ⟨t - 1, by omega⟩ = true}
    let T3 := {ω : RestrictionSample n r s t | ω.aV ⟨s - 2, by omega⟩ ⟨t - 1, by omega⟩ = true}
    have h1 := toOuterMeasure_union_toReal_le μ T1 (T2 ∪ T3)
    have h2 := toOuterMeasure_union_toReal_le μ T2 T3
    have p1 : (μ.toOuterMeasure T1).toReal = p := by
      have heq : T1 =
          {ω | ω.dSamp ∈ {d | (d (⟨s - 1, by omega⟩, ⟨t - 1, by omega⟩)).1 = true}} := rfl
      rw [heq, restrictionPMF_toOuterMeasure_d, prob_dSamp_true]
    have p2 : (μ.toOuterMeasure T2).toReal = p := by
      have heq : T2 = {ω | ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧
            ∀ i' ∈ ({⟨s - 2, by omega⟩} : Finset (Fin (s - 1))),
              (ω.aRL i', ω.perm i') ∈
                {x : (Fin t → Bool) × Equiv.Perm (Fin t) | x.1 ⟨t - 1, by omega⟩ = true}} := by
        ext ω; simp [T2]
      rw [heq, restrictionPMF_toOuterMeasure_dIV_rlPerm, toOuterMeasure_univ_toReal,
        toOuterMeasure_univ_toReal, toOuterMeasure_univ_toReal, Finset.prod_singleton,
        prob_single_aRL_true]; ring
    have p3 : (μ.toOuterMeasure T3).toReal = p := by
      have heq : T3 =
          {ω | ω.vSamp ∈ {v | (v (⟨s - 2, by omega⟩, ⟨t - 1, by omega⟩)).1 = true}} := rfl
      rw [heq, restrictionPMF_toOuterMeasure_v, prob_vSamp_true]
    linarith
  -- 2. `E_c1 ≤ p^3 s t`
  have hc1_le : (μ.toOuterMeasure E_c1).toReal ≤ p ^ 3 * (s : ℝ) * (t : ℝ) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    have hpt : ∀ u : Fin (s - 1) × Fin t,
        (μ.toOuterMeasure {ω | ω.aD (finLevelSucc u.1) u.2 = true ∧
          ω.aV u.1 u.2 = true ∧ ω.aRL u.1 u.2 = true}).toReal = p ^ 3 := by
      rintro ⟨i, j⟩
      have hset : {ω : RestrictionSample n r s t | ω.aD (finLevelSucc i) j = true ∧
          ω.aV i j = true ∧ ω.aRL i j = true} =
          {ω | ω.dSamp ∈ {d | (d (finLevelSucc i, j)).1 = true} ∧ ω.iSamp ∈ Set.univ ∧
            ω.vSamp ∈ {v | (v (i, j)).1 = true} ∧
            ∀ i' ∈ ({i} : Finset (Fin (s - 1))),
              (ω.aRL i', ω.perm i') ∈
                {x : (Fin t → Bool) × Equiv.Perm (Fin t) | x.1 j = true}} := by
        ext ω; simp [RestrictionSample.aD_eq_true_iff, RestrictionSample.aV_eq_true_iff]
      rw [hset, restrictionPMF_toOuterMeasure_dIV_rlPerm, prob_dSamp_true,
        toOuterMeasure_univ_toReal, prob_vSamp_true, Finset.prod_singleton, prob_single_aRL_true]
      ring
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    have hsle : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
    nlinarith [hp3t]
  -- 3. `E_c2a ≤ 6 p^3 s t`
  have hc2a_le : (μ.toOuterMeasure E_c2a).toReal ≤ 6 * p ^ 3 * (s : ℝ) * (t : ℝ) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    calc ∑ u : Fin (s - 1) × Fin t × Fin t, _
        ≤ ∑ _u : Fin (s - 1) × Fin t × Fin t, (6 * p ^ 3 / (t : ℝ)) :=
          Finset.sum_le_sum fun u _ => lemma13_c2a_pt (by omega) hp0 hp1 hn hr M hM u.1 u.2.1 u.2.2
      _ = ((s - 1 : ℕ) : ℝ) * (t : ℝ) * (t : ℝ) * (6 * p ^ 3 / (t : ℝ)) := by
          simp [Fintype.card_prod, mul_assoc]
      _ = 6 * p ^ 3 * ((s - 1 : ℕ) : ℝ) * (t : ℝ) := by field_simp
      _ ≤ 6 * p ^ 3 * (s : ℝ) * (t : ℝ) := by
          have hsle : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
          nlinarith [hp3t]
  -- 4. `E_c2b ≤ 12 p^3 s t`
  have hc2b_le : (μ.toOuterMeasure E_c2b).toReal ≤ 12 * p ^ 3 * (s : ℝ) * (t : ℝ) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    have hpt : ∀ u : Fin (s - 1) × Fin t × Fin t,
        (μ.toOuterMeasure {ω : RestrictionSample n r s t |
          (ω.aRL u.1, ω.perm u.1) ∈ levelHasChild M hM u.2.2 u.2.1 ∧
          (ω.aD (finLevelSucc u.1) u.2.2 = true ∨ ω.aV u.1 u.2.2 = true) ∧
          ∃ X, ω.inAX (finLevelPred u.1) u.2.1 X}).toReal ≤ 12 * p ^ 3 / (t : ℝ) := by
      rintro ⟨i, j₁, j₂⟩
      dsimp only
      have hsplit : {ω : RestrictionSample n r s t |
          (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₂ j₁ ∧
          (ω.aD (finLevelSucc i) j₂ = true ∨ ω.aV i j₂ = true) ∧
          ∃ X, ω.inAX (finLevelPred i) j₁ X} ⊆
          {ω | (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₂ j₁ ∧
            (if true then ω.aD (finLevelSucc i) j₂ = true else ω.aV i j₂ = true) ∧
            ∃ X, ω.inAX (finLevelPred i) j₁ X} ∪
          {ω | (ω.aRL i, ω.perm i) ∈ levelHasChild M hM j₂ j₁ ∧
            (if false then ω.aD (finLevelSucc i) j₂ = true else ω.aV i j₂ = true) ∧
            ∃ X, ω.inAX (finLevelPred i) j₁ X} := by
        rintro ω ⟨h1, h2 | h2, h3⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3⟩
      have hu := (toOuterMeasure_mono_toReal μ hsplit).trans (toOuterMeasure_union_toReal_le μ _ _)
      have hbt := lemma13_c2b_branch (by omega) hp0 hp1 hn hr M hM i j₁ j₂ true
      have hbf := lemma13_c2b_branch (by omega) hp0 hp1 hn hr M hM i j₁ j₂ false
      change (μ.toOuterMeasure _).toReal ≤ _ at hbt hbf
      calc (μ.toOuterMeasure _).toReal
          ≤ _ + _ := hu
        _ ≤ 6 * p ^ 3 / (t : ℝ) + 6 * p ^ 3 / (t : ℝ) := add_le_add hbt hbf
        _ = 12 * p ^ 3 / (t : ℝ) := by ring
    calc ∑ u : Fin (s - 1) × Fin t × Fin t, _
        ≤ ∑ _u : Fin (s - 1) × Fin t × Fin t, (12 * p ^ 3 / (t : ℝ)) :=
          Finset.sum_le_sum fun u _ => hpt u
      _ = ((s - 1 : ℕ) : ℝ) * (t : ℝ) * (t : ℝ) * (12 * p ^ 3 / (t : ℝ)) := by
          simp [Fintype.card_prod, mul_assoc]
      _ = 12 * p ^ 3 * ((s - 1 : ℕ) : ℝ) * (t : ℝ) := by field_simp
      _ ≤ 12 * p ^ 3 * (s : ℝ) * (t : ℝ) := by
          have hsle : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
          nlinarith [hp3t]
  -- 5. `E_c3a ≤ 12 p^3 s t`
  have hc3a_le : (μ.toOuterMeasure E_c3a).toReal ≤ 12 * p ^ 3 * (s : ℝ) * (t : ℝ) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    have hcard_S3a : S3a.card ≤ s * t ^ 3 := by
      have hinj : S3a.card ≤ (Finset.univ : Finset (Fin (s - 1) × Fin t × Fin t × Fin t)).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u.2.1, u.2.2))
          (fun _ _ => Finset.mem_univ _) ?_
        intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_coe, S3a, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        obtain ⟨hi2, hjj⟩ := Prod.mk.inj heq
        exact Prod.ext (Fin.ext (by rw [hu₁, hu₂, hi2])) (Prod.ext hi2 hjj)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hinj
      calc S3a.card ≤ (s - 1) * (t * (t * t)) := hinj
        _ ≤ s * (t * (t * t)) := Nat.mul_le_mul_right _ (Nat.sub_le s 1)
        _ = s * t ^ 3 := by ring
    calc ∑ u ∈ S3a, _ ≤ ∑ _u ∈ S3a, (12 * p ^ 3 / (t : ℝ) ^ 2) :=
          Finset.sum_le_sum fun u hu => lemma13_c3a_pt (by omega) hp0 hp1 hn hr M hM u.1 u.2.1
            (Finset.mem_filter.1 hu).2 u.2.2.1 u.2.2.2.1 u.2.2.2.2
      _ = (S3a.card : ℝ) * (12 * p ^ 3 / (t : ℝ) ^ 2) := by simp
      _ ≤ ((s : ℝ) * (t : ℝ) ^ 3) * (12 * p ^ 3 / (t : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S3a) (by positivity)
      _ = 12 * p ^ 3 * (s : ℝ) * (t : ℝ) := by field_simp
  -- 6. `E_c3b ≤ 36 p^3 s t`
  have hc3b_le : (μ.toOuterMeasure E_c3b).toReal ≤ 36 * p ^ 3 * (s : ℝ) * (t : ℝ) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    have hcard_S3b : S3b.card = (s - 1) * t * (t * (t - 1)) := by
      have hpair_card : ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => p.1 ≠ p.2).card =
          t * (t - 1) := by
        have hcompl :
            ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => p.1 = p.2).card = t := by
          have : (Finset.univ : Finset (Fin t × Fin t)).filter (fun p => p.1 = p.2) =
              Finset.univ.image (fun j : Fin t => (j, j)) := by
            ext ⟨a, b⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_fin]
        have htot : ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => p.1 = p.2).card +
            ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => p.1 ≠ p.2).card = t * t := by
          rw [← Finset.card_union_of_disjoint]
          · have hun : ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => p.1 = p.2) ∪
                ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => p.1 ≠ p.2) =
                Finset.univ := by
              ext ⟨a, b⟩; simp [em]
            rw [hun, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro p h1 h2
            exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
        have hmul : t * (t - 1) + t = t * t := by
          cases t with
          | zero => simp
          | succ t' => simp [Nat.mul_succ]
        omega
      let e : Fin (s - 1) × Fin t × Fin t × Fin t ≃ (Fin (s - 1) × Fin t) × (Fin t × Fin t) :=
        { toFun := fun ⟨i, j₁, j₂, j₃⟩ => ((i, j₁), (j₂, j₃))
          invFun := fun ⟨⟨i, j₁⟩, ⟨j₂, j₃⟩⟩ => (i, j₁, j₂, j₃)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      have heq : S3b.card =
          ((Finset.univ : Finset (Fin (s - 1) × Fin t)) ×ˢ
            ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => p.1 ≠ p.2)).card := by
        refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
        · intro ⟨i, j₁, j₂, j₃⟩ hu
          simp only [S3b, Finset.mem_filter, Finset.mem_univ, true_and] at hu; simp [e, hu]
        · intro u₁ _ u₂ _ h; exact e.injective h
        · intro v hv
          refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
          rcases v with ⟨⟨i, j₁⟩, ⟨j₂, j₃⟩⟩
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hv
          simp [S3b, e, hv]
      rw [heq, Finset.card_product, hpair_card]; simp [Fintype.card_prod]
    calc ∑ u ∈ S3b, _ ≤ ∑ _u ∈ S3b, (18 * p ^ 3 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun u hu => lemma13_c3b_pt ht hp0 hp1 hn hr M hM u.1
            (Finset.mem_filter.1 hu).2
      _ = (S3b.card : ℝ) * (18 * p ^ 3 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ))) := by simp
      _ = (((s - 1 : ℕ) : ℝ) * (t : ℝ) * ((t : ℝ) * ((t - 1 : ℕ) : ℝ))) *
            (18 * p ^ 3 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ))) := by
          rw [hcard_S3b]; push_cast; ring
      _ = 18 * p ^ 3 * ((s - 1 : ℕ) : ℝ) * (t : ℝ) := by field_simp
      _ ≤ 36 * p ^ 3 * (s : ℝ) * (t : ℝ) := by
          have hsle : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
          nlinarith [hp3t]
  -- 7. `E_b1 ≤ 2 p^2 t`
  have hb1_le : (μ.toOuterMeasure E_b1).toReal ≤ 2 * p ^ 2 * (t : ℝ) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    have hpt : ∀ u : Fin t × Fin t,
        (μ.toOuterMeasure {ω : RestrictionSample n r s t |
          (ω.aRL ⟨0, by omega⟩, ω.perm ⟨0, by omega⟩) ∈ levelHasChild M hM u.1 u.2 ∧
          ω.aI u.2 = true}).toReal ≤ 2 * p ^ 2 / (t : ℝ) := by
      rintro ⟨j₁, j₂⟩
      have hset : {ω : RestrictionSample n r s t |
          (ω.aRL ⟨0, by omega⟩, ω.perm ⟨0, by omega⟩) ∈ levelHasChild M hM j₁ j₂ ∧
          ω.aI j₂ = true} =
          {ω | ω.dSamp ∈ Set.univ ∧ ω.iSamp ∈ {iS | (iS j₂).1 = true} ∧ ω.vSamp ∈ Set.univ ∧
            ∀ i' ∈ ({⟨0, by omega⟩} : Finset (Fin (s - 1))),
              (ω.aRL i', ω.perm i') ∈ levelHasChild M hM j₁ j₂} := by
        ext ω; simp [RestrictionSample.aI_eq_true_iff, and_comm]
      rw [hset, restrictionPMF_toOuterMeasure_dIV_rlPerm, toOuterMeasure_univ_toReal,
        prob_iSamp_true, toOuterMeasure_univ_toReal, Finset.prod_singleton, one_mul, mul_one]
      have hch := prob_levelHasChild_le (by omega) hp0 hp1 M hM j₁ j₂
      calc p * _ ≤ p * (2 * p / (t : ℝ)) := mul_le_mul_of_nonneg_left hch hp0
        _ = 2 * p ^ 2 / (t : ℝ) := by ring
    calc ∑ u : Fin t × Fin t, _ ≤ ∑ _u : Fin t × Fin t, (2 * p ^ 2 / (t : ℝ)) :=
          Finset.sum_le_sum fun u _ => hpt u
      _ = (t : ℝ) * (t : ℝ) * (2 * p ^ 2 / (t : ℝ)) := by simp [Fintype.card_prod, mul_assoc]
      _ = 2 * p ^ 2 * (t : ℝ) := by field_simp
  have hu0 := toOuterMeasure_mono_toReal μ hcover
  have hu1 := toOuterMeasure_union_toReal_le μ E_top
    (E_c1 ∪ (E_c2a ∪ (E_c2b ∪ (E_c3a ∪ (E_c3b ∪ E_b1)))))
  have hu2 := toOuterMeasure_union_toReal_le μ E_c1 (E_c2a ∪ (E_c2b ∪ (E_c3a ∪ (E_c3b ∪ E_b1))))
  have hu3 := toOuterMeasure_union_toReal_le μ E_c2a (E_c2b ∪ (E_c3a ∪ (E_c3b ∪ E_b1)))
  have hu4 := toOuterMeasure_union_toReal_le μ E_c2b (E_c3a ∪ (E_c3b ∪ E_b1))
  have hu5 := toOuterMeasure_union_toReal_le μ E_c3a (E_c3b ∪ E_b1)
  have hu6 := toOuterMeasure_union_toReal_le μ E_c3b E_b1
  linarith

end Papers.lipics_mfcs_2019_37
