module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.PrimalFeasibilityAux

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Sample Primal Feasibility (Theorem 4 / `thm:primalFeas`)

This module formalizes **Theorem 4 (`thm:primalFeas`, `20-1143.tex:619-634`)** for both Mean Score
Parity (MSP) and Generalized Equalized Odds (GEO), along with **unconstrained** variants derived via
convex boundary localization (`R_1 = log 2 / ε + ρ`) in `Theorem6DualConsistency.lean` (avoiding the
false empirical Lemma 9 $\Lambda_0$-inclusion).

## Main declarations

- `Papers.arxiv_1906_00066.thm_primalFeas_msp`: finite-sample MSP fairness violation bound on
  $\Lambda_0$.
- `Papers.arxiv_1906_00066.thm_primalFeas_msp_unconstrained`: unconditional finite-sample MSP
  fairness violation bound without a priori $\ell_1$-ball restriction.
- `Papers.arxiv_1906_00066.thm_primalFeas_geo`: finite-sample GEO fairness violation bound on
  $\Lambda_0$.
- `Papers.arxiv_1906_00066.thm_primalFeas_geo_unconstrained`: unconditional finite-sample GEO
  fairness violation bound without a priori $\ell_1$-ball restriction.
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### Theorem 4 (`thm:primalFeas`, `20-1143.tex:619-634`) -/
section Theorem4_PrimalFeasibility

private lemma measureReal_prod_fst_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] (S : Set α) :
    (μ.prod ν).real (S ×ˢ (Set.univ : Set β)) = μ.real S := by
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

private lemma measureReal_prod_snd_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] (T : Set β) :
    (μ.prod ν).real ((Set.univ : Set α) ×ˢ T) = ν.real T := by
  rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]

private lemma measureReal_pi_forall_ae_eq_one {Ω 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {f g : Ω → 𝒜}
    (hfg : f =ᵐ[P] g) (hmeas : MeasurableSet {ω | f ω = g ω}) :
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → Ω | ∀ i : Fin n, f (x i) = g (x i)} = 1 := by
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  have hae : ∀ᵐ x ∂Pn, ∀ i : Fin n, f (x i) = g (x i) := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hfg)
  have hset_meas : MeasurableSet {x : Fin n → Ω | ∀ i : Fin n, f (x i) = g (x i)} := by
    have heq : {x : Fin n → Ω | ∀ i : Fin n, f (x i) = g (x i)} =
        ⋂ i : Fin n, (fun x : Fin n → Ω ↦ x i) ⁻¹' {ω | f ω = g ω} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i hmeas
  rw [measureReal_def, (mem_ae_iff_prob_eq_one hset_meas).mp hae, ENNReal.toReal_one]

private lemma thm_primalFeas_msp_core {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A) {m n : ℕ} (hn : 0 < n)
    {rHat : (Fin m → Ω) → 𝒳 → ℝ} (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1) {ε R η δ₁ δ₂ δ_b : ℝ} (hε : 0 ≤ ε)
    (hR : 0 ≤ R) (hη : 0 < η) (hA_ge : ∀ a, η ≤ P.real {ω | A ω = a})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hm : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁) < (m : ℝ))
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 → ℝ}
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) a) ε)
      Set.univ (lamHat ω_m x_n))
    (hHat_ball : 1 - δ_b ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) | lamHat p.1 p.2 ∈ l1ClosedBall R}) :
    1 - δ₁ - δ₂ - δ_b ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          lamHat p.1 p.2 ∈ l1ClosedBall R ∧
          let r' : 𝒳 → ℝ := fun x ↦
            rStar (∑ j : 𝒜, lamHat p.1 p.2 j *
              mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η p.1) (attr x) j) (rHat p.1 x)
          ∀ a : 𝒜, |condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - ∫ ω, r' (X ω) ∂P| ≤
            ε + √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁)) /
                (√((m : ℝ) * P.real {ω | A ω = a}) -
                  √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁))) +
              (1 / η - 1) * (4 * R * (1 / η - 1) *
                  √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₂) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  have hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1 := by
    have hs_meas : ∀ a : 𝒜, MeasurableSet {ω | A ω = a} := fun a ↦ hA (measurableSet_singleton a)
    have hs_disj : Pairwise fun a₁ a₂ : 𝒜 ↦ Disjoint {ω | A ω = a₁} {ω | A ω = a₂} :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hun : (⋃ a : 𝒜, {ω | A ω = a}) = Set.univ := by ext ω; simp
    calc (Fintype.card 𝒜 : ℝ) * η = ∑ _a : 𝒜, η := by simp
      _ ≤ ∑ a : 𝒜, P.real {ω | A ω = a} := Finset.sum_le_sum fun a _ ↦ hA_ge a
      _ = P.real (⋃ a : 𝒜, {ω | A ω = a}) := (measureReal_iUnion_fintype hs_disj hs_meas).symm
      _ = 1 := by rw [hun, probReal_univ]
  have hη1 : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    nlinarith
  have hf_meas : ∀ a : 𝒜, Measurable (fun q : (Fin m → Ω) × 𝒳 ↦
      mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η q.1) (attr q.2) a) := fun a ↦ by
    have heq : (fun q : (Fin m → Ω) × 𝒳 ↦
        mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η q.1) (attr q.2) a) =
        fun q ↦ if attr q.2 = a then (1 : ℝ) / truncEmpiricalProbA A η q.1 a - 1 else -1 := by
      ext q
      have hp_pos : ∀ a', 0 < truncEmpiricalProbA A η q.1 a' := fun a' ↦
        hη.trans_le (truncEmpiricalProbA_mem A hη1 q.1 a').1
      have h := sum_mul_mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η q.1)
        (fun a' ↦ (hp_pos a').ne') (fun b ↦ if b = a then (1 : ℝ) else 0) (attr q.2)
      have hlhs : ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) *
          mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η q.1) (attr q.2) b =
          mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η q.1) (attr q.2) a := by simp
      rw [hlhs] at h
      have hsum : ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) = 1 := by simp
      rw [hsum] at h
      by_cases hqa : attr q.2 = a
      · simp only [hqa, ↓reduceIte] at h ⊢
        exact h
      · simp only [hqa, ↓reduceIte, zero_div, zero_sub] at h
        simp [hqa, h]
    rw [heq]
    have hm_set : MeasurableSet {q : (Fin m → Ω) × 𝒳 | attr q.2 = a} :=
      (hattr.comp measurable_snd) (measurableSet_singleton a)
    exact Measurable.ite hm_set
      ((measurable_const.div ((measurable_truncEmpiricalProbA hA η a).comp measurable_fst)).sub
        measurable_const)
      measurable_const
  obtain ⟨hE₂_meas, hE₂_prob⟩ := lem_fairConsistency0_prod P hX hn hR hη hη1 hδ₂ hδ₂1 hf_meas
    (fun ω_m x a ↦ abs_mspEmpiricalFeatureKnownA_le_of_eta hη hη_card
      (truncEmpiricalProbA_mem A hη1 ω_m) (attr x) a)
    hrHat_meas hrHat_mem
  obtain ⟨hE₁_meas, hE₁_prob⟩ := lem_chernoffRel_msp_all P hA hη hA_ge hδ₁ hδ₁1 hm
  let E₄_n : Set (Fin n → Ω) := {x_n | ∀ i : Fin n, attr (X (x_n i)) = A (x_n i)}
  have hdiag : MeasurableSet {ω | attr (X ω) = A ω} := measurableSet_eq_fun (hattr.comp hX) hA
  have hE₄_meas : MeasurableSet E₄_n := by
    have heq : E₄_n = ⋂ i : Fin n, (fun x : Fin n → Ω ↦ x i) ⁻¹' {ω | attr (X ω) = A ω} := by
      ext x; simp [E₄_n]
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i hdiag
  have hE₄_prob : 1 - 0 ≤ (Pm.prod Pn).real ((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n) := by
    rw [sub_zero, measureReal_prod_snd_preimage]
    exact (measureReal_pi_forall_ae_eq_one P hA_eq hdiag).ge
  have hE₁_prod_prob : 1 - δ₁ ≤ (Pm.prod Pn).real
      ({ω_m | ∀ a : 𝒜, |P.real {ω | A ω = a} / truncEmpiricalProbA A η ω_m a - 1| ≤
        √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁)) /
          (√((m : ℝ) * P.real {ω | A ω = a}) -
            √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁)))} ×ˢ
        (Set.univ : Set (Fin n → Ω))) := by
    rw [measureReal_prod_fst_preimage]; exact hE₁_prob
  have h12 := measureReal_inter_ge_of_ge (Pm.prod Pn) (hE₁_meas.prod MeasurableSet.univ)
    hE₁_prod_prob hE₂_prob
  rw [← sub_add_eq_sub_sub] at h12
  have h124 := measureReal_inter_ge_of_ge (Pm.prod Pn)
    ((hE₁_meas.prod MeasurableSet.univ).inter hE₂_meas) h12 hE₄_prob
  rw [← sub_add_eq_sub_sub] at h124
  have hall := measureReal_inter_ge_of_ge (Pm.prod Pn)
    (((hE₁_meas.prod MeasurableSet.univ).inter hE₂_meas).inter
      (MeasurableSet.univ.prod hE₄_meas))
    h124 hHat_ball
  refine (hall.trans' (by linarith)).trans (measureReal_mono fun ⟨ω_m, x_n⟩ hp ↦ ?_)
  rcases hp with ⟨⟨⟨⟨h1, _⟩, h2⟩, _, h4⟩, hball⟩
  simp only [Set.mem_ofPred_eq] at h1 h2 h4 hball ⊢
  refine ⟨hball, fun a ↦ ?_⟩
  let r' : 𝒳 → ℝ := fun x ↦
    rStar (∑ j : 𝒜, lamHat ω_m x_n j *
      mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr x) j) (rHat ω_m x)
  have hr'_meas : Measurable r' := by
    have hm_lin : Measurable (fun x ↦ ∑ j : 𝒜, lamHat ω_m x_n j *
        mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr x) j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        ((hf_meas j).comp (measurable_const.prodMk measurable_id))
    exact measurable_rStar_prod.comp
      (hm_lin.prodMk (hrHat_meas.comp (measurable_const.prodMk measurable_id)))
  have hr'_bdd : ∀ x, |r' x| ≤ 1 := fun x ↦ by
    have hq := rStar_mem_Icc (∑ j : 𝒜, lamHat ω_m x_n j *
      mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr x) j) (hrHat_mem ω_m x)
    rw [abs_of_nonneg hq.1]; exact hq.2
  have hkkt := abs_empiricalExpectation_mul_rStar_le_of_isMinOn hn
    (fun i : Fin n ↦ rHat ω_m (X (x_n i))) (fun i ↦ hrHat_mem ω_m (X (x_n i)))
    (fun i a' ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) a')
    hε (hHat_min ω_m x_n) a
  have hkkt' : |empiricalExpectation x_n (fun ω ↦
      mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) a * r' (X ω))| ≤
      ε := by
    have heq : empiricalExpectation x_n (fun ω ↦
        mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) a * r' (X ω)) =
        ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ i) (fun i : Fin n ↦
          mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) a *
            rStar (∑ j : 𝒜, lamHat ω_m x_n j *
              mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) j)
              (rHat ω_m (X (x_n i)))) := by
      rw [empiricalExpectation_def, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [r']; simp only [h4 i]
    rw [heq]; exact hkkt
  have hfc0_sup := h2 a
  have hbdd : BddAbove ((fun lam : 𝒜 → ℝ ↦
      |empiricalExpectation x_n (fun ω ↦
          mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) a *
            rStar (∑ j : 𝒜, lam j *
              mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) j)
              (rHat ω_m (X ω))) -
        ∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) a *
            rStar (∑ j : 𝒜, lam j *
              mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) j)
              (rHat ω_m (X ω)) ∂P|) '' l1ClosedBall R) := by
    refine ⟨2 * (1 / η - 1), ?_⟩
    rintro _ ⟨lam, _, rfl⟩
    have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
    have hbd_pt : ∀ ω, |mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) a *
        rStar (∑ j : 𝒜, lam j *
          mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) j)
          (rHat ω_m (X ω))| ≤ 1 / η - 1 := fun ω ↦ by
      rw [abs_mul]
      have hq := rStar_mem_Icc (∑ j : 𝒜, lam j *
        mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) j)
        (hrHat_mem ω_m (X ω))
      have hq1 : |rStar (∑ j : 𝒜, lam j *
          mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) j)
          (rHat ω_m (X ω))| ≤ 1 := by
        rw [abs_of_nonneg hq.1]; exact hq.2
      exact (mul_le_mul_of_nonneg_right (abs_mspEmpiricalFeatureKnownA_le_of_eta hη hη_card
        (truncEmpiricalProbA_mem A hη1 ω_m) (attr (X ω)) a) (abs_nonneg _)).trans
        (mul_le_of_le_one_right hF hq1)
    have h_emp : |empiricalExpectation x_n (fun ω ↦
        mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) a *
          rStar (∑ j : 𝒜, lam j *
            mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) j)
            (rHat ω_m (X ω)))| ≤ 1 / η - 1 := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have h1 : |∑ i : Fin n, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m)
          (attr (X (x_n i))) a * rStar (∑ j : 𝒜, lam j *
            mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X (x_n i))) j)
            (rHat ω_m (X (x_n i)))| ≤ ∑ _i : Fin n, (1 / η - 1) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hbd_pt (x_n i))
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _)
    have hint_bd : |∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) a *
        rStar (∑ j : 𝒜, lam j *
          mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) j)
          (rHat ω_m (X ω)) ∂P| ≤ 1 / η - 1 := by
      have hm_lam : Measurable (fun ω ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m)
          (attr (X ω)) a * rStar (∑ j : 𝒜, lam j *
            mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) j)
            (rHat ω_m (X ω))) := by
        have hf_w := fun j ↦ (hf_meas j).comp ((measurable_const (a := ω_m)).prodMk hX)
        exact (hf_w a).mul (measurable_rStar_prod.comp
          ((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hf_w j)).prodMk
            (hrHat_meas.comp ((measurable_const (a := ω_m)).prodMk hX))))
      exact abs_integral_le_integral_abs.trans ((integral_mono
        (Integrable.of_bound hm_lam.aestronglyMeasurable (1 / η - 1)
          (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd_pt ω)).abs
        (integrable_const _) hbd_pt).trans_eq (by simp))
    exact (abs_sub _ _).trans (by linarith)
  have ht2 := (le_csSup hbdd ⟨lamHat ω_m x_n, hball, rfl⟩).trans hfc0_sup
  have hpop_eq : ∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (attr (X ω)) a *
      r' (X ω) ∂P =
      ∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a * r' (X ω) ∂P :=
    integral_congr_ae (hA_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hA_pos : ∀ a', 0 < P.real {ω | A ω = a'} := fun a' ↦ hη.trans_le (hA_ge a')
  have ht3 := (abs_integral_mspKnownA_pHat_sub_condMean_le (X := X) (r' := r') P hA hA_pos
    (fun a' ↦ hη.trans_le (truncEmpiricalProbA_mem A hη1 ω_m a').1)
    (show Measurable (fun ω ↦ r' (X ω)) from hr'_meas.comp hX) hr'_bdd a).trans (h1 a)
  dsimp only [r'] at hpop_eq
  dsimp only at ht2
  rw [hpop_eq] at ht2
  rw [condMean_univ] at ht3
  have htri : |condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - ∫ ω, r' (X ω) ∂P| ≤
      |empiricalExpectation x_n (fun ω ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m)
          (attr (X ω)) a * r' (X ω))| +
      |empiricalExpectation x_n (fun ω ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m)
          (attr (X ω)) a * r' (X ω)) -
        ∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a * r' (X ω) ∂P| +
      |(∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a * r' (X ω) ∂P) -
        (condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - ∫ ω, r' (X ω) ∂P)| := by
    have h1 := abs_sub_le (condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - ∫ ω, r' (X ω) ∂P)
      (∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a * r' (X ω) ∂P) 0
    have h2 := abs_sub_le
      (∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a * r' (X ω) ∂P)
      (empiricalExpectation x_n (fun ω ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m)
        (attr (X ω)) a * r' (X ω))) 0
    simp only [sub_zero] at h1 h2
    rw [abs_sub_comm (condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - ∫ ω, r' (X ω) ∂P)] at h1
    rw [abs_sub_comm
      (∫ ω, mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a * r' (X ω) ∂P)] at h2
    linarith
  linarith

/-- **Theorem 4 (`thm:primalFeas`, `20-1143.tex:620-625`)** for MSP on $\Lambda_0$:
with probability at least $1 - \delta_1 - \delta_2$, every unconstrained empirical dual minimizer
`lamHat ω_m x_n ∈ l1ClosedBall (log 2 / ε)` produces a plug-in predictor satisfying the exact
finite-sample MSP fairness violation bound across all groups `a : 𝒜`. -/
theorem thm_primalFeas_msp {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A) {m n : ℕ} (hn : 0 < n)
    {rHat : (Fin m → Ω) → 𝒳 → ℝ} (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1) {ε η δ₁ δ₂ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hA_ge : ∀ a, η ≤ P.real {ω | A ω = a}) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1)
    (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hm : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁) < (m : ℝ))
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 → ℝ}
    (hHat_mem : ∀ ω_m x_n, lamHat ω_m x_n ∈ l1ClosedBall (Real.log 2 / ε))
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) a) ε)
      Set.univ (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          let r' : 𝒳 → ℝ := fun x ↦
            rStar (∑ j : 𝒜, lamHat p.1 p.2 j *
              mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η p.1) (attr x) j) (rHat p.1 x)
          ∀ a : 𝒜, |condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - ∫ ω, r' (X ω) ∂P| ≤
            ε + √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁)) /
                (√((m : ℝ) * P.real {ω | A ω = a}) -
                  √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁))) +
              (1 / η - 1) * ((4 * Real.log 2 / ε) * (1 / η - 1) *
                  √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₂) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  have hR : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_pos one_lt_two).le hε.le
  have hball : 1 - 0 ≤ ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
      {p : (Fin m → Ω) × (Fin n → Ω) | lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε)} := by
    have huniv : {p : (Fin m → Ω) × (Fin n → Ω) |
        lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε)} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun p ↦ hHat_mem p.1 p.2
    rw [huniv, probReal_univ, sub_zero]
  have h := thm_primalFeas_msp_core P hX hA hattr hA_eq hn hrHat_meas hrHat_mem hε.le hR hη hA_ge
    hδ₁ hδ₁1 hδ₂ hδ₂1 hm hHat_min hball
  refine (by linarith : 1 - δ₁ - δ₂ ≤ _).trans (measureReal_mono fun p hp ↦ ?_)
  have h4 : 4 * (Real.log 2 / ε) = 4 * Real.log 2 / ε := by ring
  simpa only [Set.mem_ofPred_eq, h4] using hp.2

/-- **Unconstrained Finite-Sample Theorem 4 (MSP, convex boundary localization repair)**:
replaces the false empirical Lemma 9 $\Lambda_0$-inclusion with convex boundary localization at
radius $R_1 = \log 2 / \varepsilon + \rho$, yielding an unconditional finite-sample MSP
feasibility guarantee without restricting `lamHat` a priori. -/
theorem thm_primalFeas_msp_unconstrained {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {m n : ℕ} (hn : 0 < n)
    {rHat : (Fin m → Ω) → 𝒳 → ℝ} (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε ρ η δ₁ δ₂ δ₃ δ₄ δ₅ E_TV : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η)
    (hA_ge : ∀ a, η ≤ P.real {ω | A ω = a}) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1)
    (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1) (hδ₅ : 0 < δ₅) (hδ₅1 : δ₅ ≤ 1)
    (hm₁ : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁) < (m : ℝ))
    (hm₅ : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₅) < (m : ℝ))
    (hTV : 1 - δ₄ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV})
    (hU_lt : (Real.log 2 + (Real.log 2 / ε + ρ) * (1 / η - 1)) *
        (4 * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 / δ₃) / (n : ℝ)) + E_TV) +
      (Real.log 2 / ε + ρ) * ∑ a : 𝒜,
        √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₅)) /
          (√((m : ℝ) * P.real {ω | A ω = a}) -
            √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₅))) < ε * ρ / 2)
    {lamStar : 𝒜 → ℝ} (hStar_min : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar)
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 → ℝ}
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) a) ε)
      Set.univ (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - (δ₃ + δ₄ + δ₅) ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε + ρ) ∧
          let r' : 𝒳 → ℝ := fun x ↦
            rStar (∑ j : 𝒜, lamHat p.1 p.2 j *
              mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η p.1) (attr x) j) (rHat p.1 x)
          ∀ a : 𝒜, |condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - ∫ ω, r' (X ω) ∂P| ≤
            ε + √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁)) /
                (√((m : ℝ) * P.real {ω | A ω = a}) -
                  √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₁))) +
              (1 / η - 1) * (4 * (Real.log 2 / ε + ρ) * (1 / η - 1) *
                  √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₂) / (n : ℝ)) + 2 / √(n : ℝ))} := by
  have hR₁ : 0 ≤ Real.log 2 / ε + ρ := add_nonneg (div_nonneg (Real.log_pos one_lt_two).le hε.le)
    hρ.le
  have hdual := thm_dualConsistency_msp_unconstrained P hX hA hattr hA_eq hr_meas hr_mem hn
    hrHat_meas hrHat_mem hε hρ hη hA_ge hδ₃ hδ₃1 hδ₅ hδ₅1 hm₅ hTV hU_lt hStar_min hHat_min
  have hball : 1 - (δ₃ + δ₄ + δ₅) ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) | lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε + ρ)} :=
    (by linarith : 1 - (δ₃ + δ₄ + δ₅) ≤ _).trans
      (hdual.trans (measureReal_mono fun _ hp ↦ hp.1))
  exact thm_primalFeas_msp_core P hX hA hattr hA_eq hn hrHat_meas hrHat_mem hε.le hR₁ hη hA_ge
    hδ₁ hδ₁1 hδ₂ hδ₂1 hm₁ hHat_min hball

private lemma thm_primalFeas_geo_core {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε R η δ₁ δ₂ δ₃ δ_b E_L1 : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁) < (m : ℝ))
    (hL1 : 1 - δ₃ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | ∫ ω, |rHat ω_m (X ω) - origScore P X Y (X ω)| ∂P ≤ E_L1})
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 × Fin 2 → ℝ}
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
          (A (x_n i)) (rHat ω_m (X (x_n i))) ay) ε)
      Set.univ (lamHat ω_m x_n))
    (hHat_ball : 1 - δ_b ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) | lamHat p.1 p.2 ∈ l1ClosedBall R}) :
    1 - δ₁ - δ₂ - δ₃ - δ_b ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          lamHat p.1 p.2 ∈ l1ClosedBall R ∧
          let r' : 𝒳 → ℝ := fun x ↦
            rStar (∑ j : 𝒜 × Fin 2, lamHat p.1 p.2 j *
              geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1)
                (fun a y ↦ truncEmpiricalProbAY A Y η p.1 a y /
                  truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1 y)
                (attr x) (rHat p.1 x) j) (rHat p.1 x)
          ∀ a : 𝒜, ∀ y : Fin 2,
            |condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
              condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω))| ≤
            ε + √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)) /
                (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁))) +
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)) /
                (√((m : ℝ) * P.real {ω | Y ω = y}) -
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁))) +
              (1 / η - 1) * (4 * R * (1 / η - 1) *
                  √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ) / δ₂) / (n : ℝ)) +
                  2 / √(n : ℝ)) +
              (1 / η - 1) * E_L1} := by
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  have hY_ge_card : ∀ y : Fin 2, (Fintype.card 𝒜 : ℝ) * η ≤ P.real {ω | Y ω = y} := fun y ↦ by
    have hs_meas : ∀ a : 𝒜, MeasurableSet {ω | A ω = a ∧ Y ω = y} := fun a ↦
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
    have hs_disj : Pairwise fun a₁ a₂ : 𝒜 ↦
        Disjoint {ω | A ω = a₁ ∧ Y ω = y} {ω | A ω = a₂ ∧ Y ω = y} :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hun : (⋃ a : 𝒜, {ω | A ω = a ∧ Y ω = y}) = {ω | Y ω = y} := by ext ω; simp
    rw [← hun, measureReal_iUnion_fintype hs_disj hs_meas]
    calc (Fintype.card 𝒜 : ℝ) * η = ∑ _a : 𝒜, η := by simp
      _ ≤ ∑ a : 𝒜, P.real {ω | A ω = a ∧ Y ω = y} := Finset.sum_le_sum fun a _ ↦ hAY_ge a y
  have hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1 :=
    (hY_ge_card 0).trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hη1 : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    nlinarith
  have hf_meas : ∀ ay : 𝒜 × Fin 2, Measurable (fun q : (Fin m → Ω) × 𝒳 ↦
      geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1)
        (fun a y ↦ truncEmpiricalProbAY A Y η q.1 a y /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1 y)
        (attr q.2) (rHat q.1 q.2) ay) := fun ⟨a, y⟩ ↦ by
    have heq : (fun q : (Fin m → Ω) × 𝒳 ↦
        geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η q.1 a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1 y')
          (attr q.2) (rHat q.1 q.2) (a, y)) =
        fun q ↦ (if y = 1 then rHat q.1 q.2 else 1 - rHat q.1 q.2) *
          ((if attr q.2 = a then (1 : ℝ) else 0) / truncEmpiricalProbAY A Y η q.1 a y -
            1 / truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1 y) := by
      ext q
      have hpAY_pos : ∀ a' y', 0 < truncEmpiricalProbAY A Y η q.1 a' y' := fun a' y' ↦
        hη.trans_le (truncEmpiricalProbAY_ge A Y η q.1 a' y')
      have hpY_pos : ∀ y', 0 < truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1 y' := fun y' ↦
        (hpAY_pos a y').trans_le (truncEmpiricalProbAY_le_Y A Y hη.le q.1 a y')
      have h := sum_mul_geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η q.1 a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1 y')
        (fun y' ↦ (hpY_pos y').ne')
        (fun a' y' ↦ div_ne_zero (hpAY_pos a' y').ne' (hpY_pos y').ne')
        (fun p : 𝒜 × Fin 2 ↦ if p = (a, y) then (1 : ℝ) else 0) (attr q.2) (rHat q.1 q.2)
      have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (a, y) then (1 : ℝ) else 0) *
          geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η q.1 a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1 y') (attr q.2) (rHat q.1 q.2) p =
          geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η q.1 a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1 y') (attr q.2) (rHat q.1 q.2) (a, y) := by
        simp
      rw [hlhs, Fin.sum_univ_two] at h
      fin_cases y <;> by_cases ha : attr q.2 = a <;>
        simp only [ha, ↓reduceIte, Prod.ext_iff, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          zero_ne_one, one_ne_zero, and_false, and_true, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.sum_const_zero, zero_div] at h ⊢
      all_goals
        have := (hpAY_pos a 0).ne'; have := (hpY_pos 0).ne'
        have := (hpAY_pos a 1).ne'; have := (hpY_pos 1).ne'
        rw [h]; field_simp; ring
    rw [heq]
    have hm_s : Measurable (fun q : (Fin m → Ω) × 𝒳 ↦
        if y = 1 then rHat q.1 q.2 else 1 - rHat q.1 q.2) := by
      split_ifs
      · exact hrHat_meas
      · exact measurable_const.sub hrHat_meas
    have hm_set : MeasurableSet {q : (Fin m → Ω) × 𝒳 | attr q.2 = a} :=
      (hattr.comp measurable_snd) (measurableSet_singleton a)
    have hm_c : Measurable (fun q : (Fin m → Ω) × 𝒳 ↦
        (if attr q.2 = a then (1 : ℝ) else 0) / truncEmpiricalProbAY A Y η q.1 a y -
          1 / truncEmpiricalProbY (𝒜 := 𝒜) Y η q.1 y) :=
      ((Measurable.ite hm_set measurable_const measurable_const).div
        ((measurable_truncEmpiricalProbAY hA hY η a y).comp measurable_fst)).sub
        (measurable_const.div ((measurable_truncEmpiricalProbY (𝒜 := 𝒜) hY η y).comp
          measurable_fst))
    exact hm_s.mul hm_c
  obtain ⟨hE₂_meas, hE₂_prob⟩ := lem_fairConsistency0_prod P hX hn hR hη hη1 hδ₂ hδ₂1 hf_meas
    (fun ω_m x ay ↦ abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη
      (truncEmpiricalProbAY_ge A Y η ω_m) (fun a y ↦ truncEmpiricalProbAY_le_Y A Y hη.le ω_m a y)
      (truncEmpiricalProbY_ge Y η ω_m) (truncEmpiricalProbY_le Y hη_card ω_m)
      (attr x) (hrHat_mem ω_m x) ay)
    hrHat_meas hrHat_mem
  obtain ⟨hE₁_meas, hE₁_prob⟩ := lem_chernoffRel_geo_all P hY hA hη hAY_ge hδ₁ hδ₁1 hm
  let E₃_m : Set (Fin m → Ω) :=
    {ω_m | ∫ ω, |rHat ω_m (X ω) - origScore P X Y (X ω)| ∂P ≤ E_L1}
  have hE₃_meas : MeasurableSet E₃_m := by
    have hm_int : Measurable (fun q : (Fin m → Ω) × Ω ↦
        |rHat q.1 (X q.2) - origScore P X Y (X q.2)|) :=
      continuous_abs.measurable.comp ((hrHat_meas.comp (measurable_fst.prodMk
        (hX.comp measurable_snd))).sub ((origScore_measurable P X Y).comp
          (hX.comp measurable_snd)))
    exact measurableSet_le (hm_int.stronglyMeasurable.integral_prod_right (ν := P)).measurable
      measurable_const
  let E₄_n : Set (Fin n → Ω) := {x_n | ∀ i : Fin n, attr (X (x_n i)) = A (x_n i)}
  have hdiag : MeasurableSet {ω | attr (X ω) = A ω} := measurableSet_eq_fun (hattr.comp hX) hA
  have hE₄_meas : MeasurableSet E₄_n := by
    have heq : E₄_n = ⋂ i : Fin n, (fun x : Fin n → Ω ↦ x i) ⁻¹' {ω | attr (X ω) = A ω} := by
      ext x; simp [E₄_n]
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i hdiag
  have hE₁_prod_prob : 1 - δ₁ ≤ (Pm.prod Pn).real
      ({ω_m |
        (∀ a : 𝒜, ∀ y : Fin 2,
          |P.real {ω | A ω = a ∧ Y ω = y} / truncEmpiricalProbAY A Y η ω_m a y - 1| ≤
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)) /
            (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)))) ∧
        (∀ y : Fin 2, |P.real {ω | Y ω = y} / truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y - 1| ≤
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)) /
            (√((m : ℝ) * P.real {ω | Y ω = y}) -
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁))))} ×ˢ
        (Set.univ : Set (Fin n → Ω))) := by
    rw [measureReal_prod_fst_preimage]; exact hE₁_prob
  have hE₃_prod_prob : 1 - δ₃ ≤ (Pm.prod Pn).real (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω))) := by
    rw [measureReal_prod_fst_preimage]; exact hL1
  have hE₄_prob : 1 - 0 ≤ (Pm.prod Pn).real ((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n) := by
    rw [sub_zero, measureReal_prod_snd_preimage]
    exact (measureReal_pi_forall_ae_eq_one P hA_eq hdiag).ge
  have h12 := measureReal_inter_ge_of_ge (Pm.prod Pn) (hE₁_meas.prod MeasurableSet.univ)
    hE₁_prod_prob hE₂_prob
  rw [← sub_add_eq_sub_sub] at h12
  have h123 := measureReal_inter_ge_of_ge (Pm.prod Pn) (hE₃_meas.prod MeasurableSet.univ)
    hE₃_prod_prob h12
  rw [← sub_add_eq_sub_sub] at h123
  have h1234 := measureReal_inter_ge_of_ge (Pm.prod Pn) (MeasurableSet.univ.prod hE₄_meas)
    hE₄_prob h123
  rw [← sub_add_eq_sub_sub] at h1234
  have h1234_meas : MeasurableSet (((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n) ∩
      ((E₃_m ×ˢ (Set.univ : Set (Fin n → Ω))) ∩
        ((_ ×ˢ (Set.univ : Set (Fin n → Ω))) ∩ _))) :=
    (MeasurableSet.univ.prod hE₄_meas).inter ((hE₃_meas.prod MeasurableSet.univ).inter
      ((hE₁_meas.prod MeasurableSet.univ).inter hE₂_meas))
  have h_all := measureReal_inter_ge_of_ge (Pm.prod Pn) h1234_meas h1234 hHat_ball
  refine (h_all.trans' (by linarith)).trans (measureReal_mono fun ⟨ω_m, x_n⟩ hp ↦ ?_)
  rcases hp with ⟨⟨⟨_, h4⟩, ⟨h3, _⟩, ⟨⟨h1AY, h1Y⟩, _⟩, h2⟩, hball⟩
  simp only [E₃_m, E₄_n, Set.mem_ofPred_eq] at h1AY h1Y h2 h3 h4 hball ⊢
  refine ⟨hball, fun a y ↦ ?_⟩
  let r' : 𝒳 → ℝ := fun x ↦
    rStar (∑ j : 𝒜 × Fin 2, lamHat ω_m x_n j *
      geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (attr x) (rHat ω_m x) j) (rHat ω_m x)
  have hr'_meas : Measurable r' := by
    have hm_lin : Measurable (fun x ↦ ∑ j : 𝒜 × Fin 2, lamHat ω_m x_n j *
        geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr x) (rHat ω_m x) j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        ((hf_meas j).comp (measurable_const.prodMk measurable_id))
    exact measurable_rStar_prod.comp
      (hm_lin.prodMk (hrHat_meas.comp (measurable_const.prodMk measurable_id)))
  have hr'_bdd : ∀ x, |r' x| ≤ 1 := fun x ↦ by
    have hq := rStar_mem_Icc (∑ j : 𝒜 × Fin 2, lamHat ω_m x_n j *
      geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (attr x) (rHat ω_m x) j) (hrHat_mem ω_m x)
    rw [abs_of_nonneg hq.1]; exact hq.2
  have hkkt := abs_empiricalExpectation_mul_rStar_le_of_isMinOn hn
    (fun i : Fin n ↦ rHat ω_m (X (x_n i))) (fun i ↦ hrHat_mem ω_m (X (x_n i)))
    (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
      (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
        truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
      (A (x_n i)) (rHat ω_m (X (x_n i))) ay)
    hε (hHat_min ω_m x_n) (a, y)
  have hkkt' : |empiricalExpectation x_n (fun ω ↦
      geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (attr (X ω)) (rHat ω_m (X ω)) (a, y) * r' (X ω))| ≤ ε := by
    have heq : empiricalExpectation x_n (fun ω ↦
        geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X ω)) (rHat ω_m (X ω)) (a, y) * r' (X ω)) =
        ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ i) (fun i : Fin n ↦
          geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
            (A (x_n i)) (rHat ω_m (X (x_n i))) (a, y) *
            rStar (∑ j : 𝒜 × Fin 2, lamHat ω_m x_n j *
              geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
                (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                  truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
                (A (x_n i)) (rHat ω_m (X (x_n i))) j) (rHat ω_m (X (x_n i)))) := by
      rw [empiricalExpectation_def, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [r']; simp only [h4 i]
    rw [heq]; exact hkkt
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hbdd : BddAbove ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |empiricalExpectation x_n (fun ω ↦
          geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
            (attr (X ω)) (rHat ω_m (X ω)) (a, y) *
            rStar (∑ j : 𝒜 × Fin 2, lam j *
              geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
                (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                  truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
                (attr (X ω)) (rHat ω_m (X ω)) j) (rHat ω_m (X ω))) -
        ∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
            (attr (X ω)) (rHat ω_m (X ω)) (a, y) *
            rStar (∑ j : 𝒜 × Fin 2, lam j *
              geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
                (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                  truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
                (attr (X ω)) (rHat ω_m (X ω)) j) (rHat ω_m (X ω)) ∂P|) '' l1ClosedBall R) := by
    refine ⟨2 * (1 / η - 1), ?_⟩
    rintro _ ⟨lam, _, rfl⟩
    have hbd_pt : ∀ ω, |geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X ω)) (rHat ω_m (X ω)) (a, y) *
        rStar (∑ j : 𝒜 × Fin 2, lam j *
          geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
            (attr (X ω)) (rHat ω_m (X ω)) j) (rHat ω_m (X ω))| ≤ 1 / η - 1 := fun ω ↦ by
      rw [abs_mul]
      have hq := rStar_mem_Icc (∑ j : 𝒜 × Fin 2, lam j *
        geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X ω)) (rHat ω_m (X ω)) j) (hrHat_mem ω_m (X ω))
      have hq1 : |rStar (∑ j : 𝒜 × Fin 2, lam j *
          geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
            (attr (X ω)) (rHat ω_m (X ω)) j) (rHat ω_m (X ω))| ≤ 1 := by
        rw [abs_of_nonneg hq.1]; exact hq.2
      exact (mul_le_mul_of_nonneg_right (abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη
        (truncEmpiricalProbAY_ge A Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY_le_Y A Y hη.le ω_m a' y')
        (truncEmpiricalProbY_ge Y η ω_m) (truncEmpiricalProbY_le Y hη_card ω_m)
        (attr (X ω)) (hrHat_mem ω_m (X ω)) (a, y)) (abs_nonneg _)).trans
        (mul_le_of_le_one_right hF hq1)
    have h_emp : |empiricalExpectation x_n (fun ω ↦
        geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X ω)) (rHat ω_m (X ω)) (a, y) *
          rStar (∑ j : 𝒜 × Fin 2, lam j *
            geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
              (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
              (attr (X ω)) (rHat ω_m (X ω)) j) (rHat ω_m (X ω)))| ≤ 1 / η - 1 := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have h1 : |∑ i : Fin n, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X (x_n i))) (rHat ω_m (X (x_n i))) (a, y) *
          rStar (∑ j : 𝒜 × Fin 2, lam j *
            geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
              (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
              (attr (X (x_n i))) (rHat ω_m (X (x_n i))) j) (rHat ω_m (X (x_n i)))| ≤
          ∑ _i : Fin n, (1 / η - 1) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hbd_pt (x_n i))
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _)
    have hint_bd : |∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X ω)) (rHat ω_m (X ω)) (a, y) *
        rStar (∑ j : 𝒜 × Fin 2, lam j *
          geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
            (attr (X ω)) (rHat ω_m (X ω)) j) (rHat ω_m (X ω)) ∂P| ≤ 1 / η - 1 := by
      have hm_lam : Measurable (fun ω ↦
          geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
            (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
            (attr (X ω)) (rHat ω_m (X ω)) (a, y) *
          rStar (∑ j : 𝒜 × Fin 2, lam j *
            geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
              (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
                truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
              (attr (X ω)) (rHat ω_m (X ω)) j) (rHat ω_m (X ω))) := by
        have hf_w := fun j ↦ (hf_meas j).comp ((measurable_const (a := ω_m)).prodMk hX)
        exact (hf_w (a, y)).mul (measurable_rStar_prod.comp
          ((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hf_w j)).prodMk
            (hrHat_meas.comp ((measurable_const (a := ω_m)).prodMk hX))))
      exact abs_integral_le_integral_abs.trans ((integral_mono
        (Integrable.of_bound hm_lam.aestronglyMeasurable (1 / η - 1)
          (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd_pt ω)).abs
        (integrable_const _) hbd_pt).trans_eq (by simp))
    exact (abs_sub _ _).trans (by linarith)
  have ht2 := (le_csSup hbdd ⟨lamHat ω_m x_n, hball, rfl⟩).trans (h2 (a, y))
  have hpop_eq : ∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
      (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
        truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
      (attr (X ω)) (rHat ω_m (X ω)) (a, y) * r' (X ω) ∂P =
      ∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (A ω) (rHat ω_m (X ω)) (a, y) * r' (X ω) ∂P :=
    integral_congr_ae (hA_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  dsimp only [r'] at hpop_eq
  dsimp only at ht2
  rw [hpop_eq] at ht2
  have ht3 := (abs_integral_geoKnownA_rHat_sub_r_mul_le P hX hA
    (hrHat_meas.comp ((measurable_const (a := ω_m)).prodMk measurable_id)) (hrHat_mem ω_m)
    (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hr'_bdd hr'_meas hη
    (truncEmpiricalProbAY_ge A Y η ω_m) (fun a' y' ↦ truncEmpiricalProbAY_le_Y A Y hη.le ω_m a' y')
    (truncEmpiricalProbY_ge Y η ω_m) (truncEmpiricalProbY_le Y hη_card ω_m) a y).trans
    (mul_le_mul_of_nonneg_left h3 hF)
  dsimp only [Function.comp_def, Function.uncurry_apply_pair, id_eq] at ht3
  have hAY_pos : ∀ a' y', 0 < P.real {ω | A ω = a' ∧ Y ω = y'} := fun a' y' ↦
    hη.trans_le (hAY_ge a' y')
  have ht4 := (abs_integral_geoKnownA_pHat_sub_condMean_le P hX hY hA hattr hA_eq hAY_pos
    (fun y' ↦ lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := 𝒜))) hη)
      (truncEmpiricalProbY_ge Y η ω_m y'))
    (fun a' y' ↦ hη.trans_le (truncEmpiricalProbAY_ge A Y η ω_m a' y'))
    a y hr'_meas hr'_bdd).trans (add_le_add (h1AY a y) (h1Y y))
  have htri : |condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
        condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω))| ≤
      |empiricalExpectation x_n (fun ω ↦
        geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X ω)) (rHat ω_m (X ω)) (a, y) * r' (X ω))| +
      |empiricalExpectation x_n (fun ω ↦
        geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X ω)) (rHat ω_m (X ω)) (a, y) * r' (X ω)) -
        ∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (A ω) (rHat ω_m (X ω)) (a, y) * r' (X ω) ∂P| +
      |(∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (A ω) (rHat ω_m (X ω)) (a, y) * r' (X ω) ∂P) -
        (∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω) ∂P)| +
      |(∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω) ∂P) -
        (condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
          condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)))| := by
    have ha1 := abs_sub_le (condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
        condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)))
      (∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω) ∂P) 0
    have ha2 := abs_sub_le (∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω) ∂P)
      (∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (A ω) (rHat ω_m (X ω)) (a, y) * r' (X ω) ∂P) 0
    have ha3 := abs_sub_le (∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (A ω) (rHat ω_m (X ω)) (a, y) * r' (X ω) ∂P)
      (empiricalExpectation x_n (fun ω ↦
        geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
          (attr (X ω)) (rHat ω_m (X ω)) (a, y) * r' (X ω))) 0
    simp only [sub_zero] at ha1 ha2 ha3
    rw [abs_sub_comm (condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
        condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω))) _] at ha1
    rw [abs_sub_comm (∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (A ω) (origScore P X Y (X ω)) (a, y) * r' (X ω) ∂P) _] at ha2
    rw [abs_sub_comm (∫ ω, geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a' y' ↦ truncEmpiricalProbAY A Y η ω_m a' y' /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y')
        (A ω) (rHat ω_m (X ω)) (a, y) * r' (X ω) ∂P) _] at ha3
    linarith
  linarith

/-- **Theorem 4 (`thm:primalFeas`, `20-1143.tex:626-633`)** for GEO on $\Lambda_0$:
with probability at least $1 - \delta_1 - \delta_2 - \delta_3$, every unconstrained empirical dual
minimizer `lamHat ω_m x_n ∈ l1ClosedBall (log 2 / ε)` produces a plug-in predictor satisfying the
exact finite-sample GEO fairness violation bound across all `(a, y) : 𝒜 × Fin 2`. -/
theorem thm_primalFeas_geo {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε η δ₁ δ₂ δ₃ E_L1 : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁) < (m : ℝ))
    (hL1 : 1 - δ₃ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | ∫ ω, |rHat ω_m (X ω) - origScore P X Y (X ω)| ∂P ≤ E_L1})
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 × Fin 2 → ℝ}
    (hHat_mem : ∀ ω_m x_n, lamHat ω_m x_n ∈ l1ClosedBall (Real.log 2 / ε))
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
          (A (x_n i)) (rHat ω_m (X (x_n i))) ay) ε)
      Set.univ (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          let r' : 𝒳 → ℝ := fun x ↦
            rStar (∑ j : 𝒜 × Fin 2, lamHat p.1 p.2 j *
              geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1)
                (fun a y ↦ truncEmpiricalProbAY A Y η p.1 a y /
                  truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1 y)
                (attr x) (rHat p.1 x) j) (rHat p.1 x)
          ∀ a : 𝒜, ∀ y : Fin 2,
            |condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
              condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω))| ≤
            ε + √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)) /
                (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁))) +
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)) /
                (√((m : ℝ) * P.real {ω | Y ω = y}) -
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁))) +
              (1 / η - 1) * ((4 * Real.log 2 / ε) * (1 / η - 1) *
                  √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ) / δ₂) / (n : ℝ)) +
                  2 / √(n : ℝ)) +
              (1 / η - 1) * E_L1} := by
  have hR : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_pos one_lt_two).le hε.le
  have hball : 1 - 0 ≤ ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
      {p : (Fin m → Ω) × (Fin n → Ω) | lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε)} := by
    have huniv : {p : (Fin m → Ω) × (Fin n → Ω) |
        lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε)} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun p ↦ hHat_mem p.1 p.2
    rw [huniv, probReal_univ, sub_zero]
  have h := thm_primalFeas_geo_core P hX hY hA hattr hA_eq hn hrHat_meas hrHat_mem hε.le hR hη
    hAY_ge hδ₁ hδ₁1 hδ₂ hδ₂1 hm hL1 hHat_min hball
  refine (by linarith : 1 - δ₁ - δ₂ - δ₃ ≤ _).trans (measureReal_mono fun p hp ↦ ?_)
  have h4 : 4 * (Real.log 2 / ε) = 4 * Real.log 2 / ε := by ring
  simpa only [Set.mem_ofPred_eq, h4] using hp.2

/-- **Unconstrained Finite-Sample Theorem 4 (GEO, convex boundary localization repair)**:
replaces the false empirical Lemma 9 $\Lambda_0$-inclusion with convex boundary localization at
radius $R_1 = \log 2 / \varepsilon + \rho$, yielding an unconditional finite-sample GEO
feasibility guarantee without restricting `lamHat` a priori. -/
theorem thm_primalFeas_geo_unconstrained {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε ρ η δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ E_L1 E_TV : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hδ₄ : 0 < δ₄) (hδ₄1 : δ₄ ≤ 1) (hδ₆ : 0 < δ₆) (hδ₆1 : δ₆ ≤ 1)
    (hm₁ : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁) < (m : ℝ))
    (hm₆ : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₆) < (m : ℝ))
    (hL1 : 1 - δ₃ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | ∫ ω, |rHat ω_m (X ω) - origScore P X Y (X ω)| ∂P ≤ E_L1})
    (hTV : 1 - δ₅ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) (origScore P X Y) ≤ E_TV})
    (hU_lt : (Real.log 2 + (Real.log 2 / ε + ρ) * (1 / η - 1)) *
        (4 * √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 / δ₄) / (n : ℝ)) + E_TV) +
      (Real.log 2 / ε + ρ) * ((∑ y : Fin 2, ∑ a : 𝒜,
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₆)) /
            (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₆)))) +
        ∑ y : Fin 2,
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₆)) /
            (√((m : ℝ) * P.real {ω | Y ω = y}) -
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₆)))) < ε * ρ / 2)
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hStar_min : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar)
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 × Fin 2 → ℝ}
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
          (A (x_n i)) (rHat ω_m (X (x_n i))) ay) ε)
      Set.univ (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - δ₃ - (δ₄ + δ₅ + δ₆) ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε + ρ) ∧
          let r' : 𝒳 → ℝ := fun x ↦
            rStar (∑ j : 𝒜 × Fin 2, lamHat p.1 p.2 j *
              geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1)
                (fun a y ↦ truncEmpiricalProbAY A Y η p.1 a y /
                  truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1 y)
                (attr x) (rHat p.1 x) j) (rHat p.1 x)
          ∀ a : 𝒜, ∀ y : Fin 2,
            |condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
              condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω))| ≤
            ε + √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)) /
                (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁))) +
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁)) /
                (√((m : ℝ) * P.real {ω | Y ω = y}) -
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₁))) +
              (1 / η - 1) * (4 * (Real.log 2 / ε + ρ) * (1 / η - 1) *
                  √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ) / δ₂) / (n : ℝ)) +
                  2 / √(n : ℝ)) +
              (1 / η - 1) * E_L1} := by
  have hR₁ : 0 ≤ Real.log 2 / ε + ρ := add_nonneg (div_nonneg (Real.log_pos one_lt_two).le hε.le)
    hρ.le
  have hdual := thm_dualConsistency_geo_unconstrained P hX hY hA hattr hA_eq hn hrHat_meas
    hrHat_mem hε hρ hη hAY_ge hδ₄ hδ₄1 hδ₆ hδ₆1 hm₆ hTV hU_lt hStar_min hHat_min
  have hball : 1 - (δ₄ + δ₅ + δ₆) ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) | lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε + ρ)} :=
    (by linarith : 1 - (δ₄ + δ₅ + δ₆) ≤ _).trans
      (hdual.trans (measureReal_mono fun _ hp ↦ hp.1))
  exact thm_primalFeas_geo_core P hX hY hA hattr hA_eq hn hrHat_meas hrHat_mem hε.le hR₁ hη
    hAY_ge hδ₁ hδ₁1 hδ₂ hδ₂1 hm₁ hL1 hHat_min hball

end Theorem4_PrimalFeasibility

end Papers.arxiv_1906_00066
