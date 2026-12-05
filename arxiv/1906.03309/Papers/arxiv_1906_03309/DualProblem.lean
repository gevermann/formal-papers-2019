module

public import Papers.arxiv_1906_03309.PrimalPlan

import Mathlib.Topology.Instances.EReal.Lemmas

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Yan Xu, "An optimal
   transport problem with backward martingale constraints motivated by insider trading",
   arXiv:1906.03309, https://arxiv.org/abs/1906.03309, DOI: https://doi.org/10.1214/21-aap1678.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Dual Problem for Backward Martingale Optimal Transport (`arXiv:1906.03309`, §3)

Formalizes §3 (`Kyle-one-period.tex` lines 825–923, `\label{lem:9}` and `\label{th:2}`):
- `lemma_9` (`\label{lem:9}`): characterization of functions dominated by `phiG G` for some
  maximal monotone `G ∈ 𝔐` via the convexity-type four-point inequality `(19)`.
- `convex_dualDomFunctions`: convexity of the family of nonpositive Borel functions satisfying
  `(19)`.
- `IsDualMaximizer`, `isDualMaximizer_def`: maximizers of `∫ φ_G dν` over `G ∈ 𝔐`.
- `theorem_2_duality`, `theorem_2_char`, `theorem_2_marginal_subset`, `theorem_2_unique`,
  `theorem_2_unique_univ`, `theorem_2` (`\label{th:2}`): strong duality, attainment, support
  characterization, marginal containment, and uniqueness on `supp ν` and `ℝ²`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### 1. Lemma 9: Convexity and Characterization of Dominated Dual Functions (`lem:9`) -/

section Lemma9

private theorem exists_cost_eq_ereal {φ : ℝ × ℝ → EReal} (hφ_le : ∀ y, φ y ≤ 0)
    {y : ℝ × ℝ} (hy : φ y ≠ ⊥) : ∃ x : ℝ × ℝ, (cost x y : EReal) = φ y := by
  have hy_top : φ y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) (hφ_le y)
  refine ⟨(y.1 + 1, y.2 + (φ y).toReal), ?_⟩
  rw [cost_apply, add_sub_cancel_left, add_sub_cancel_left, one_mul, EReal.coe_toReal hy_top hy]

private theorem ereal_mul_nonpos_nonpos {t : ℝ} (ht : 0 ≤ t) {a : EReal} (ha : a ≤ 0) :
    (t : EReal) * a ≤ 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 ht_pos.le) ha

private theorem ereal_coe_mul_bot {t : ℝ} (ht : 0 < t) : (t : EReal) * ⊥ = ⊥ :=
  EReal.mul_bot_of_pos (EReal.coe_pos.2 ht)

private theorem ereal_nonpos_ne_top {a : EReal} (ha : a ≤ 0) : a ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top 0) ha

/-- **Lemma 9 (`\label{lem:9}`)**: a nonpositive function `φ : ℝ² → [-∞, 0]` satisfies
`φ ≤ φ_G` for some maximal monotone set `G ∈ 𝔐` iff `(1 - t) φ(y₀) + t φ(y₁) ≤ t(1 - t) c(y₀, y₁)`
for all `y₀, y₁ ∈ ℝ²` and `t ∈ [0, 1]`. -/
theorem lemma_9 {φ : ℝ × ℝ → EReal} (hφ_le : ∀ y, φ y ≤ 0) :
    (∃ G : Set (ℝ × ℝ), IsMaximalMonotoneSet G ∧ ∀ y, φ y ≤ phiG G y) ↔
      ∀ y₀ y₁ : ℝ × ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t : ℝ) : EReal) * φ y₀ + (t : EReal) * φ y₁ ≤
          ((t * (1 - t) * cost y₀ y₁ : ℝ) : EReal) := by
  let A : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | (cost z.1 z.2 : EReal) = φ z.2}
  constructor
  · rintro ⟨G, hG, hle⟩ y₀ y₁ t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [sub_zero, EReal.coe_one, one_mul, EReal.coe_zero, zero_mul, add_zero,
        zero_mul, zero_mul, EReal.coe_zero]
      exact hφ_le y₀
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [sub_self, EReal.coe_zero, zero_mul, EReal.coe_one, one_mul, zero_add,
          mul_zero, zero_mul, EReal.coe_zero]
        exact hφ_le y₁
      · have ht1' : 0 < 1 - t := sub_pos.2 ht1
        by_cases hy0 : φ y₀ = ⊥
        · rw [hy0, ereal_coe_mul_bot ht1', EReal.bot_add]
          exact bot_le
        · by_cases hy1 : φ y₁ = ⊥
          · rw [hy1, ereal_coe_mul_bot ht0, EReal.add_bot]
            exact bot_le
          · obtain ⟨x₀, hx₀⟩ := exists_cost_eq_ereal hφ_le hy0
            obtain ⟨x₁, hx₁⟩ := exists_cost_eq_ereal hφ_le hy1
            have h6 := (lemma_6 A).2 ⟨G, hG, fun z hz ↦ hz.symm ▸ hle z.2⟩
              (x₀, y₀) hx₀ (x₁, y₁) hx₁ t ht
            rw [← hx₀, ← hx₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
              EReal.coe_le_coe_iff]
            exact h6
  · intro hineq
    have h6 : ∃ G : Set (ℝ × ℝ), IsMaximalMonotoneSet G ∧
        ∀ z ∈ A, (cost z.1 z.2 : EReal) ≤ phiG G z.2 := (lemma_6 A).1 fun z₀ hz₀ z₁ hz₁ t ht ↦ by
      have h := hineq z₀.2 z₁.2 t ht
      change (cost z₀.1 z₀.2 : EReal) = φ z₀.2 at hz₀
      change (cost z₁.1 z₁.2 : EReal) = φ z₁.2 at hz₁
      rwa [← hz₀, ← hz₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h
    obtain ⟨G, hG, hGA⟩ := h6
    refine ⟨G, hG, fun y ↦ ?_⟩
    by_cases hy : φ y = ⊥
    · rw [hy]; exact bot_le
    · obtain ⟨x, hx⟩ := exists_cost_eq_ereal hφ_le hy
      exact hx.symm.le.trans (hGA (x, y) hx)

/-- **Lemma 9 (convexity, `\label{lem:9}`)**: the family of nonpositive Borel functions satisfying
inequality `(19)` (equivalently, dominated by `φ_G` for some `G ∈ 𝔐`) is convex. -/
theorem convex_dualDomFunctions {φ₀ φ₁ : ℝ × ℝ → EReal}
    (hφ₀_meas : Measurable φ₀) (hφ₀_le : ∀ y, φ₀ y ≤ 0)
    (hφ₀_ineq : ∀ y₀ y₁ : ℝ × ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((1 - s : ℝ) : EReal) * φ₀ y₀ + (s : EReal) * φ₀ y₁ ≤
        ((s * (1 - s) * cost y₀ y₁ : ℝ) : EReal))
    (hφ₁_meas : Measurable φ₁) (hφ₁_le : ∀ y, φ₁ y ≤ 0)
    (hφ₁_ineq : ∀ y₀ y₁ : ℝ × ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((1 - s : ℝ) : EReal) * φ₁ y₀ + (s : EReal) * φ₁ y₁ ≤
        ((s * (1 - s) * cost y₀ y₁ : ℝ) : EReal))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (fun y ↦ ((1 - t : ℝ) : EReal) * φ₀ y + (t : EReal) * φ₁ y) ∧
      (∀ y, ((1 - t : ℝ) : EReal) * φ₀ y + (t : EReal) * φ₁ y ≤ 0) ∧
      ∀ y₀ y₁ : ℝ × ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ((1 - s : ℝ) : EReal) * (((1 - t : ℝ) : EReal) * φ₀ y₀ + (t : EReal) * φ₁ y₀) +
            (s : EReal) * (((1 - t : ℝ) : EReal) * φ₀ y₁ + (t : EReal) * φ₁ y₁) ≤
          ((s * (1 - s) * cost y₀ y₁ : ℝ) : EReal) := by
  have hm0 : Measurable (fun y ↦ ((1 - t : ℝ) : EReal) * φ₀ y) :=
    measurable_const.mul hφ₀_meas
  have hm1 : Measurable (fun y ↦ (t : EReal) * φ₁ y) :=
    measurable_const.mul hφ₁_meas
  have hle0 : ∀ y, ((1 - t : ℝ) : EReal) * φ₀ y ≤ 0 := fun y ↦
    ereal_mul_nonpos_nonpos (sub_nonneg.2 ht.2) (hφ₀_le y)
  have hle1 : ∀ y, (t : EReal) * φ₁ y ≤ 0 := fun y ↦ ereal_mul_nonpos_nonpos ht.1 (hφ₁_le y)
  have hle_comb : ∀ y, ((1 - t : ℝ) : EReal) * φ₀ y + (t : EReal) * φ₁ y ≤ 0 := fun y ↦
    add_nonpos (hle0 y) (hle1 y)
  refine ⟨hm0.add hm1, hle_comb, fun y₀ y₁ s hs ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [sub_zero, EReal.coe_one, one_mul, EReal.coe_zero, zero_mul, add_zero]
    exact hφ₀_ineq y₀ y₁ s hs
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp only [sub_self, EReal.coe_zero, zero_mul, EReal.coe_one, one_mul, zero_add]
      exact hφ₁_ineq y₀ y₁ s hs
    · rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · rw [sub_zero, EReal.coe_one, one_mul, EReal.coe_zero, zero_mul, add_zero,
          zero_mul, zero_mul, EReal.coe_zero]
        exact hle_comb y₀
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · rw [sub_self, EReal.coe_zero, zero_mul, EReal.coe_one, one_mul, zero_add,
            mul_zero, zero_mul, EReal.coe_zero]
          exact hle_comb y₁
        · have ht1' : 0 < 1 - t := sub_pos.2 ht1
          have hs1' : 0 < 1 - s := sub_pos.2 hs1
          by_cases h00 : φ₀ y₀ = ⊥
          · rw [h00, ereal_coe_mul_bot ht1', EReal.bot_add, ereal_coe_mul_bot hs1', EReal.bot_add]
            exact bot_le
          · by_cases h10 : φ₁ y₀ = ⊥
            · rw [h10, ereal_coe_mul_bot ht0, EReal.add_bot, ereal_coe_mul_bot hs1',
                EReal.bot_add]
              exact bot_le
            · by_cases h01 : φ₀ y₁ = ⊥
              · rw [h01, ereal_coe_mul_bot ht1', EReal.bot_add, ereal_coe_mul_bot hs0,
                  EReal.add_bot]
                exact bot_le
              · by_cases h11 : φ₁ y₁ = ⊥
                · rw [h11, ereal_coe_mul_bot ht0, EReal.add_bot, ereal_coe_mul_bot hs0,
                    EReal.add_bot]
                  exact bot_le
                · have i0 := hφ₀_ineq y₀ y₁ s hs
                  have i1 := hφ₁_ineq y₀ y₁ s hs
                  rw [← EReal.coe_toReal (ereal_nonpos_ne_top (hφ₀_le y₀)) h00,
                    ← EReal.coe_toReal (ereal_nonpos_ne_top (hφ₀_le y₁)) h01] at i0 ⊢
                  rw [← EReal.coe_toReal (ereal_nonpos_ne_top (hφ₁_le y₀)) h10,
                    ← EReal.coe_toReal (ereal_nonpos_ne_top (hφ₁_le y₁)) h11] at i1 ⊢
                  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at i0 i1 ⊢
                  nlinarith

end Lemma9

/-! ### 2. Dual Maximizers and Theorem 2 (`th:2`) -/

section Theorem2

/-- A maximal monotone set `G ∈ 𝔐` is a dual maximizer for problem (18) with target marginal
`ν` if it maximizes `∫ φ_G dν` over all maximal monotone sets `G' ∈ 𝔐`. -/
def IsDualMaximizer (ν : Measure (ℝ × ℝ)) (G : Set (ℝ × ℝ)) : Prop :=
  IsMaximalMonotoneSet G ∧
    ∀ G' : Set (ℝ × ℝ), IsMaximalMonotoneSet G' →
      negERealIntegral ν (phiG G') ≤ negERealIntegral ν (phiG G)

/-- Definitional unfolding of `IsDualMaximizer`. -/
theorem isDualMaximizer_def (ν : Measure (ℝ × ℝ)) (G : Set (ℝ × ℝ)) :
    IsDualMaximizer ν G ↔
      IsMaximalMonotoneSet G ∧
        ∀ G' : Set (ℝ × ℝ), IsMaximalMonotoneSet G' →
          negERealIntegral ν (phiG G') ≤ negERealIntegral ν (phiG G) :=
  Iff.rfl

private theorem isProb_snd_of_gamma {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) : IsProbabilityMeasure ν :=
  have _ := (mem_Gamma_iff.1 hγ).1.isProbabilityMeasure
  (mem_Gamma_iff.1 hγ).2 ▸
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

private theorem hasFiniteMoment_snd_of_gamma {ν : Measure (ℝ × ℝ)}
    {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))} (hγ : γ ∈ Gamma ν) : TauCeti.HasFiniteMoment 2 ν := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure
  have hmem : MemLp (id : (ℝ × ℝ) → (ℝ × ℝ)) 2 ν := by
    rw [← (mem_Gamma_iff.1 hγ).2]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).2 hγm.memLp_snd
  exact TauCeti.hasFiniteMoment_def.2 ⟨0, hmem.congr_eNorm
    measurable_edist_right.aestronglyMeasurable (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩

private theorem eq_negERealIntegral_of_ae_cost_eq_phiG {ν : Measure (ℝ × ℝ)}
    {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))} (hγ : γ ∈ Gamma ν) {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) (hae : ∀ᵐ z ∂γ, (cost z.1 z.2 : EReal) = phiG G z.2) :
    ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G) := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure
  have _ := isProb_snd_of_gamma hγ
  have hmp_snd : MeasurePreserving Prod.snd γ ν := ⟨measurable_snd, (mem_Gamma_iff.1 hγ).2⟩
  have hae_nonpos : ∀ᵐ z ∂γ, cost z.1 z.2 ≤ 0 := hae.mono fun z hz ↦ by
    rw [← EReal.coe_le_coe_iff, hz, EReal.coe_zero]
    exact phiG_nonpos hG z.2
  have hae_enn : (fun z ↦ (-phiG G z.2).toENNReal) =ᵐ[γ] fun z ↦ ENNReal.ofReal (-cost z.1 z.2) :=
    hae.mono fun z hz ↦ by
      dsimp only
      rw [← hz, ← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have hlint : ∫⁻ y, (-phiG G y).toENNReal ∂ν = ENNReal.ofReal (-(∫ z, cost z.1 z.2 ∂γ)) := by
    calc ∫⁻ y, (-phiG G y).toENNReal ∂ν
        = ∫⁻ z, (-phiG G z.2).toENNReal ∂γ :=
          (hmp_snd.lintegral_comp (measurable_phiG G).neg.ereal_toENNReal).symm
      _ = ∫⁻ z, ENNReal.ofReal (-cost z.1 z.2) ∂γ := lintegral_congr_ae hae_enn
      _ = ENNReal.ofReal (∫ z, -cost z.1 z.2 ∂γ) :=
          (ofReal_integral_eq_lintegral_ofReal hγm.integrable_cost.neg
            (hae_nonpos.mono fun _ hz ↦ neg_nonneg.2 hz)).symm
      _ = ENNReal.ofReal (-(∫ z, cost z.1 z.2 ∂γ)) := by rw [integral_neg]
  have hneg_nonneg : 0 ≤ -(∫ z, cost z.1 z.2 ∂γ) :=
    neg_nonneg.2 (integral_nonpos_of_ae hae_nonpos)
  rw [negERealIntegral_def, hlint, EReal.coe_ennreal_ofReal, max_eq_left hneg_nonneg,
    ← EReal.coe_neg, neg_neg]

/-- **Theorem 2 (strong and weak duality, `\label{th:2}`)**: for `ν ∈ 𝒫₂(ℝ²)`, the primal
minimum equals the dual maximum, both are attained, and weak duality holds unconditionally. -/
theorem theorem_2_duality (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    (∃ γ ∈ Gamma ν, ∃ G : Set (ℝ × ℝ),
      IsDualMaximizer ν G ∧ IsOptimalPlan ν γ ∧
        ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G)) ∧
      ∀ γ' ∈ Gamma ν, ∀ G' : Set (ℝ × ℝ), IsMaximalMonotoneSet G' →
        negERealIntegral ν (phiG G') ≤ ((∫ z, cost z.1 z.2 ∂γ' : ℝ) : EReal) := by
  obtain ⟨γ, hopt⟩ := theorem_1_exists ν hν
  have hγ : γ ∈ Gamma ν := ((isOptimalPlan_def ν γ).1 hopt).1
  obtain ⟨G, hG, hle⟩ := ((theorem_1_equiv hγ).out 1 3).1 hopt
  obtain ⟨_, hsupp_eq⟩ := theorem_1_moreover hγ hG hle
  have hae : ∀ᵐ z ∂γ, (cost z.1 z.2 : EReal) = phiG G z.2 :=
    (ae_iff.2 Measure.measure_compl_support).mono fun z hz ↦ (hsupp_eq z hz).1
  have heq : ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G) :=
    eq_negERealIntegral_of_ae_cost_eq_phiG hγ hG hae
  refine ⟨⟨γ, hγ, G, (isDualMaximizer_def ν G).2
    ⟨hG, fun G' hG' ↦ (lemma_7 hγ hG').trans_eq heq⟩, hopt, heq⟩,
    fun γ' hγ' G' hG' ↦ lemma_7 hγ' hG'⟩

/-- **Theorem 2 (optimality characterization, `\label{th:2}`)**: `γ ∈ Γ(ν)` and `G ∈ 𝔐` are
primal and dual solutions iff `c(x, y) = φ_G(y)` for every `(x, y) ∈ supp γ`. -/
theorem theorem_2_char {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    {G : Set (ℝ × ℝ)} (hγ : γ ∈ Gamma ν) (hG : IsMaximalMonotoneSet G) :
    (IsOptimalPlan ν γ ∧ IsDualMaximizer ν G) ↔
      ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2 := by
  constructor
  · rintro ⟨hopt, hdual⟩
    obtain ⟨γ₀, hγ₀, G₀, hdual₀, hopt₀, heq₀⟩ := (theorem_2_duality ν hν).1
    have hprimal_eq : ∫ z, cost z.1 z.2 ∂γ = ∫ z, cost z.1 z.2 ∂γ₀ :=
      le_antisymm (((isOptimalPlan_def ν γ).1 hopt).2 γ₀ hγ₀)
        (((isOptimalPlan_def ν γ₀).1 hopt₀).2 γ hγ)
    have hdual_eq : negERealIntegral ν (phiG G) = negERealIntegral ν (phiG G₀) :=
      le_antisymm (((isDualMaximizer_def ν G₀).1 hdual₀).2 G hG)
        (((isDualMaximizer_def ν G).1 hdual).2 G₀ ((isDualMaximizer_def ν G₀).1 hdual₀).1)
    have heq : ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G) := by
      rw [hprimal_eq, hdual_eq]; exact heq₀
    intro z hz
    exact ((lemma_8 hγ hG heq.le).2.2.2 z hz).1
  · intro heq_supp
    have hex : ∃ G : Set (ℝ × ℝ), IsMaximalMonotoneSet G ∧
        ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) ≤ phiG G z.2 :=
      ⟨G, hG, fun z hz ↦ (heq_supp z hz).le⟩
    have hopt : IsOptimalPlan ν γ := ((theorem_1_equiv hγ).out 1 3).2 hex
    have hae : ∀ᵐ z ∂γ, (cost z.1 z.2 : EReal) = phiG G z.2 :=
      (ae_iff.2 Measure.measure_compl_support).mono heq_supp
    have heq_int : ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G) :=
      eq_negERealIntegral_of_ae_cost_eq_phiG hγ hG hae
    exact ⟨hopt, (isDualMaximizer_def ν G).2
      ⟨hG, fun G' hG' ↦ (lemma_7 hγ hG').trans_eq heq_int⟩⟩

/-- **Theorem 2 (marginal support containment, `\label{th:2}`)**: if `γ` is a primal optimal
plan and `G` is a dual maximizer, then `supp (γ.fst) ⊆ G`. -/
theorem theorem_2_marginal_subset {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    {G : Set (ℝ × ℝ)} (hopt : IsOptimalPlan ν γ) (hdual : IsDualMaximizer ν G) :
    γ.fst.support ⊆ G := by
  have hγ : γ ∈ Gamma ν := ((isOptimalPlan_def ν γ).1 hopt).1
  have hG : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hdual).1
  have _ := isProb_snd_of_gamma hγ
  have hν := hasFiniteMoment_snd_of_gamma hγ
  have hchar := (theorem_2_char hν hγ hG).1 ⟨hopt, hdual⟩
  exact (theorem_1_moreover hγ hG fun z hz ↦ (hchar z hz).le).1

/-- **Theorem 2 (uniqueness on `supp ν`, `\label{th:2}`)**: any two dual maximizers `G, G'`
satisfy `φ_G = φ_{G'}` on `supp ν` and `G ∩ supp ν = G' ∩ supp ν`. -/
theorem theorem_2_unique {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) {G G' : Set (ℝ × ℝ)}
    (hG : IsDualMaximizer ν G) (hG' : IsDualMaximizer ν G') :
    (∀ y ∈ ν.support, phiG G y = phiG G' y) ∧ G ∩ ν.support = G' ∩ ν.support := by
  obtain ⟨γ, hopt⟩ := theorem_1_exists ν hν
  have hγ : γ ∈ Gamma ν := ((isOptimalPlan_def ν γ).1 hopt).1
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  have hG'm : IsMaximalMonotoneSet G' := ((isDualMaximizer_def ν G').1 hG').1
  have hcharG := (theorem_2_char hν hγ hGm).1 ⟨hopt, hG⟩
  have hcharG' := (theorem_2_char hν hγ hG'm).1 ⟨hopt, hG'⟩
  have hPy_props : ∀ w ∈ Prod.snd '' γ.support,
      w ∈ domPhi G ∧ w ∈ domPhi G' ∧ phiG G w = phiG G' w := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hcharG z hz
    have h2 := hcharG' z hz
    refine ⟨mem_domPhi_iff.2 ?_, mem_domPhi_iff.2 ?_, h1.symm.trans h2⟩
    · rw [← h1]; exact EReal.bot_lt_coe _
    · rw [← h2]; exact EReal.bot_lt_coe _
  have hphi_eq : ∀ y ∈ ν.support, phiG G y = phiG G' y := fun y hy ↦ by
    have hex_n : ∀ n : ℕ, ∃ w ∈ Prod.snd '' γ.support,
        w ∈ Metric.ball y (1 / (n + 1 : ℝ)) := fun n ↦ by
      have hpos_r : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hpos_ν : 0 < ν (Metric.ball y (1 / (n + 1 : ℝ))) :=
        (Measure.mem_support_iff_forall y).1 hy _ (Metric.ball_mem_nhds y hpos_r)
      have hpos_γ : 0 < γ (Prod.snd ⁻¹' Metric.ball y (1 / (n + 1 : ℝ))) := by
        rwa [← Measure.map_apply measurable_snd measurableSet_ball, ← Measure.snd,
          (mem_Gamma_iff.1 hγ).2]
      have hex_z : ∃ z ∈ γ.support, z.2 ∈ Metric.ball y (1 / (n + 1 : ℝ)) := by
        by_contra hno; push Not at hno
        have hsub : Prod.snd ⁻¹' Metric.ball y (1 / (n + 1 : ℝ)) ⊆ (γ.support)ᶜ :=
          fun z hz hsupp ↦ hno z hsupp hz
        exact hpos_γ.ne' (measure_mono_null hsub Measure.measure_compl_support)
      obtain ⟨z, hz, hball⟩ := hex_z
      exact ⟨z.2, ⟨z, hz, rfl⟩, hball⟩
    choose yseq hyseq_mem hyseq_ball using hex_n
    have hlim : Tendsto yseq atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      refine lt_of_lt_of_le (Metric.mem_ball.1 (hyseq_ball n)) ?_
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
    have ht1 : Tendsto (fun n ↦ phiG G (yseq n)) atTop (𝓝 (phiG G y)) :=
      tendsto_phiG_of_mem_domPhi hGm (fun n ↦ (hPy_props _ (hyseq_mem n)).1) hlim
    have ht2 : Tendsto (fun n ↦ phiG G (yseq n)) atTop (𝓝 (phiG G' y)) := by
      have heq_seq : (fun n ↦ phiG G (yseq n)) = fun n ↦ phiG G' (yseq n) :=
        funext fun n ↦ (hPy_props _ (hyseq_mem n)).2.2
      rw [heq_seq]
      exact tendsto_phiG_of_mem_domPhi hG'm (fun n ↦ (hPy_props _ (hyseq_mem n)).2.1) hlim
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨hphi_eq, ?_⟩
  ext y; simp only [Set.mem_inter_iff]
  constructor <;> rintro ⟨hyG, hy_supp⟩ <;> refine ⟨?_, hy_supp⟩
  · exact (phiG_eq_zero_iff hG'm).1
      ((hphi_eq y hy_supp).symm.trans ((phiG_eq_zero_iff hGm).2 hyG))
  · exact (phiG_eq_zero_iff hGm).1
      ((hphi_eq y hy_supp).trans ((phiG_eq_zero_iff hG'm).2 hyG))

/-- **Theorem 2 (global uniqueness under full support, `\label{th:2}`)**: when `supp ν = ℝ²`,
both the dual maximizer `G` and `φ_G` are globally unique. -/
theorem theorem_2_unique_univ {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hsupp : ν.support = Set.univ)
    {G G' : Set (ℝ × ℝ)} (hG : IsDualMaximizer ν G) (hG' : IsDualMaximizer ν G') :
    phiG G = phiG G' ∧ G = G' := by
  obtain ⟨hphi, hset⟩ := theorem_2_unique hν hG hG'
  rw [hsupp, Set.inter_univ, Set.inter_univ] at hset
  exact ⟨funext fun y ↦ hphi y (hsupp ▸ Set.mem_univ y), hset⟩

/-- **Theorem 2 (`\label{th:2}`)**: combined primal-dual optimality, attainment, characterization,
marginal support containment, and uniqueness on `supp ν` and `ℝ²`. -/
theorem theorem_2 (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    (∃ γ ∈ Gamma ν, ∃ G : Set (ℝ × ℝ),
      IsDualMaximizer ν G ∧ IsOptimalPlan ν γ ∧
        ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G)) ∧
    (∀ γ' ∈ Gamma ν, ∀ G' : Set (ℝ × ℝ), IsMaximalMonotoneSet G' →
      negERealIntegral ν (phiG G') ≤ ((∫ z, cost z.1 z.2 ∂γ' : ℝ) : EReal)) ∧
    (∀ γ ∈ Gamma ν, ∀ G : Set (ℝ × ℝ), IsMaximalMonotoneSet G →
      ((IsOptimalPlan ν γ ∧ IsDualMaximizer ν G) ↔
        ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2)) ∧
    (∀ γ, ∀ G : Set (ℝ × ℝ), IsOptimalPlan ν γ → IsDualMaximizer ν G → γ.fst.support ⊆ G) ∧
    (∀ G G' : Set (ℝ × ℝ), IsDualMaximizer ν G → IsDualMaximizer ν G' →
      (∀ y ∈ ν.support, phiG G y = phiG G' y) ∧ G ∩ ν.support = G' ∩ ν.support) ∧
    (ν.support = Set.univ → ∀ G G' : Set (ℝ × ℝ),
      IsDualMaximizer ν G → IsDualMaximizer ν G' → phiG G = phiG G' ∧ G = G') :=
  ⟨(theorem_2_duality ν hν).1, (theorem_2_duality ν hν).2,
    fun _ hγ _ hG ↦ theorem_2_char hν hγ hG,
    fun _ _ hopt hdual ↦ theorem_2_marginal_subset hopt hdual,
    fun _ _ hG hG' ↦ theorem_2_unique hν hG hG',
    fun hsupp _ _ hG hG' ↦ theorem_2_unique_univ hν hsupp hG hG'⟩

end Theorem2

end Papers.arxiv_1906_03309
