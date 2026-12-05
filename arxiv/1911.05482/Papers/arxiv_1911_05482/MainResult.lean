module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.CoveringExponent
public import Papers.arxiv_1911_05482.ErmSelector
public import Papers.arxiv_1911_05482.SocialLearningProcess

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main High-Probability Convergence Theorem (`th:main`) and Asymptotic Corollaries (`τ = 0`)

This file proves the main convergence theorem (`th:main`) of Section 3.5 in `arXiv:1911.05482v1`
for the pure social learning stochastic process (`τ = 0`) when `Γ > 0`, `0 < c_min`, and `ℱ` is
nonempty, compact, and convex, together with the sample-complexity remark (`m(t) → ∞` and
Cucker–Smale covering-exponent scaling) and the asymptotic convergence corollary
(`sup_{ε>0} lim_{t→∞} P = 1`).

## Main declarations

* `Papers.arxiv_1911_05482.socialLearningTrajMeasure_consensusDist_le_add_ge`: finite-`t`,
  arbitrary-`η > 0` concentration bound `1 - t N N(ℱ, η / (24 M)) exp(-m η / (288 M^2))`.
* `Papers.arxiv_1911_05482.sampleSizeThreshold`,
  `Papers.arxiv_1911_05482.main_theorem_additive`,
  `Papers.arxiv_1911_05482.main_theorem`,
  `Papers.arxiv_1911_05482.main_theorem_ermSelector`: unconditional additive and exact
  multiplicative high-probability geometric convergence (`th:main`), specialized to `ermSelector`.
* `Papers.arxiv_1911_05482.minimalSampleSize`,
  `Papers.arxiv_1911_05482.tendsto_minimalSampleSize_atTop`,
  `Papers.arxiv_1911_05482.minimalSampleSize_le_of_log_coveringNumber_le`,
  `Papers.arxiv_1911_05482.minimalSampleSize_le_of_hasCoveringExponent`: growth and
  covering-number bounds for the minimal sample schedule `m(t)`.
* `Papers.arxiv_1911_05482.asymptotic_convergence_prob_tendsto_one`,
  `Papers.arxiv_1911_05482.asymptotic_convergence_iSup_lim_eq_one`: asymptotic convergence to
  `ℳ_ℱ` in probability along `m(t)`.

## Source correspondence

Corresponds to Theorem 2, Remark 6 (`m_t` and `m(t)`), and Corollary 4 in Section 3.5 of
`arXiv:1911.05482v1`.

## Formalization notes

* When `d(k^0, ℳ_ℱ) = 0`, the choice `η = α_*^{2t} d(k^0, ℳ_ℱ)^2 / N` vanishes (causing division
  by zero in eq. (3.10)), and in non-atomic, non-unique-ERM settings such as
  `Lip_1([0, 1], [0, 1])` with `k^0 ≡ 0`, `d(k^t, ℳ_ℱ) > 0` holds with probability `1` for every
  finite `m` (documented in `MainTheoremErratum.lean`). Accordingly,
  `Papers.arxiv_1911_05482.main_theorem_additive` holds unconditionally for all `k^0 ∈ ℱ^N` with
  additive tolerance `ε > 0`, while `Papers.arxiv_1911_05482.main_theorem` states the
  multiplicative bound under `0 < consensusDist ρ_E ℱ k0`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Finset

namespace Papers.arxiv_1911_05482

/-! ### 1. Exponential sample-size and covering-number helpers -/

section Helpers

private lemma le_exp_bound_of_natCast_ge {C c δ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ)
    {m : ℕ} (hm : c⁻¹ * Real.log (C / δ) ≤ m) :
    C * Real.exp (-(m : ℝ) * c) ≤ δ := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · simp [hδ.le]
  · have hlog : Real.log (C / δ) ≤ (m : ℝ) * c := by
      have h1 := (inv_mul_le_iff₀ hc).mp hm
      linarith [mul_comm c (m : ℝ)]
    have hexp : C / δ ≤ Real.exp ((m : ℝ) * c) :=
      (Real.log_le_iff_le_exp (div_pos hC_pos hδ)).mp hlog
    have hmul : C ≤ δ * Real.exp ((m : ℝ) * c) := by
      have h1 := (div_le_iff₀ hδ).mp hexp
      linarith [mul_comm (Real.exp ((m : ℝ) * c)) δ]
    calc
      C * Real.exp (-(m : ℝ) * c)
        ≤ (δ * Real.exp ((m : ℝ) * c)) * Real.exp (-(m : ℝ) * c) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
      _ = δ * (Real.exp ((m : ℝ) * c) * Real.exp (-((m : ℝ) * c))) := by
          ring_nf
      _ = δ := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma one_le_coveringNumber_toNat {T : Type*} [PseudoEMetricSpace T] {A : Set T}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) {r : ℝ≥0} (hr : r ≠ 0) :
    (1 : ℝ) ≤ ((Metric.coveringNumber r A).toNat : ℝ) := by
  have hcov_pos : 0 < Metric.coveringNumber r A := Metric.coveringNumber_pos_iff.mpr hA_ne
  have hcov_ne_top : Metric.coveringNumber r A ≠ ⊤ := by
    obtain ⟨N, hN_sub, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_isCompact hr hA_comp
    exact ((hN_cov.coveringNumber_le_encard hN_sub).trans_lt hN_fin.encard_lt_top).ne
  have hcov_one : 1 ≤ (Metric.coveringNumber r A).toNat := by
    rcases ENat.ne_top_iff_exists.mp hcov_ne_top with ⟨n, hn⟩
    rw [← hn, ENat.toNat_natCast]
    exact Nat.pos_of_ne_zero fun hn0 ↦ by rw [← hn, hn0] at hcov_pos; exact lt_irrefl 0 hcov_pos
  exact_mod_cast hcov_one

end Helpers

/-! ### 2. Iterated finite-`t` concentration bound and `th:main` -/

section MainTheorem

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Finite-`t`, arbitrary-`η > 0` concentration bound for the stochastic social learning process
(`τ = 0`): for any `η > 0`, `t : ℕ`, and `k0` with `∀ i, k0 i ∈ ℱ`,
`consensusDist ρ_E ℱ (ω t) ≤ (√5 / (1 - α_*)) * √(N * η) + α_*^t * consensusDist ρ_E ℱ k0`
holds with probability at least `1 - t * N * N(ℱ, η / (24M)) * exp(-m η / (288M^2))`. -/
theorem socialLearningTrajMeasure_consensusDist_le_add_ge
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ)
    {M : ℝ} (hM : 0 < M) (hM_le : ∀ f ∈ ℱ, ∀ g ∈ ℱ, ‖f - g‖ ≤ M)
    (hemp : ∀ S, IsEmpiricalTarget S ℱ (f_S S)) (hf_S_mem : ∀ S, f_S S ∈ ℱ)
    {α_star : ℝ} (hα : α_star ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ k : Fin N → C(ℰ, V), (∀ i, k i ∈ ℱ) →
      consensusDist ρ_E ℱ (profileAction (socialLearningMatrix Γ
        (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min)) k) ≤
          α_star * consensusDist ρ_E ℱ k)
    {η : ℝ} (hη : 0 < η) {k0 : Fin N → C(ℰ, V)} (hk0 : ∀ i, k0 i ∈ ℱ) (t : ℕ) :
    let P := socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0
    let r : ℝ≥0 := ⟨η / (24 * M), by positivity⟩
    let A₀ : ℝ := Real.sqrt 5 / (1 - α_star)
    1 - (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
        Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) ≤
      P.real {ω | consensusDist ρ_E ℱ (ω t) ≤
        A₀ * Real.sqrt ((N : ℝ) * η) + α_star ^ t * consensusDist ρ_E ℱ k0} := by
  intro P r A₀
  set pBound : ℝ :=
    (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2))
  have h1mα_pos : 0 < 1 - α_star := sub_pos.mpr hα.2
  have hA₀_nn : 0 ≤ A₀ := div_nonneg (Real.sqrt_nonneg 5) h1mα_pos.le
  have hℱ_meas : MeasurableSet ℱ := hℱ_comp.isClosed.measurableSet
  have hmem_meas :
      MeasurableSet {ω : ℕ → Fin N → C(ℰ, V) | ∀ n : ℕ, ∀ i : Fin N, ω n i ∈ ℱ} := by
    have heq : {ω : ℕ → Fin N → C(ℰ, V) | ∀ n : ℕ, ∀ i : Fin N, ω n i ∈ ℱ} =
        ⋂ n : ℕ, ⋂ i : Fin N, (fun ω : ℕ → Fin N → C(ℰ, V) ↦ ω n i) ⁻¹' ℱ := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun i ↦
      ((measurable_pi_apply i).comp (measurable_pi_apply n)) hℱ_meas
  have hmem_compl_zero :
      P.real {ω | ∀ n : ℕ, ∀ i : Fin N, ω n i ∈ ℱ}ᶜ = 0 := by
    have hae := socialLearningTrajMeasure_ae_mem_all ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min
      m f_S hf_S hℱ_comp hf_S_mem hk0
    have h0 : P {ω | ∀ n : ℕ, ∀ i : Fin N, ω n i ∈ ℱ}ᶜ = 0 := ae_iff.mp hae
    simp [measureReal_def, h0]
  have h0_compl_zero : P.real {ω : ℕ → Fin N → C(ℰ, V) | ω 0 = k0}ᶜ = 0 := by
    have hae0 :=
      socialLearningTrajMeasure_ae_eval_zero ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0
    have h0 : P {ω : ℕ → Fin N → C(ℰ, V) | ω 0 = k0}ᶜ = 0 := ae_iff.mp hae0
    simp [measureReal_def, h0]
  let Good : ℕ → Set (ℕ → Fin N → C(ℰ, V)) := fun n ↦
    {ω | (∀ l : ℕ, ∀ i : Fin N, ω l i ∈ ℱ) ∧
      consensusDist ρ_E ℱ (ω n) ≤
        A₀ * Real.sqrt ((N : ℝ) * η) + α_star ^ n * consensusDist ρ_E ℱ k0}
  have hGood_meas : ∀ n : ℕ, MeasurableSet (Good n) := fun n ↦
    hmem_meas.inter
      (measurableSet_le ((measurable_consensusDist ρ_E hℱ_ne).comp (measurable_pi_apply n))
        measurable_const)
  have hcompl_le : ∀ n : ℕ, P.real (Good n)ᶜ ≤ (n : ℝ) * pBound := by
    intro n
    induction n with
    | zero =>
      have hsub0 :
          (Good 0)ᶜ ⊆
            {ω | ∀ l : ℕ, ∀ i : Fin N, ω l i ∈ ℱ}ᶜ ∪
              {ω : ℕ → Fin N → C(ℰ, V) | ω 0 = k0}ᶜ := by
        intro ω hω
        by_cases hmem : ∀ l : ℕ, ∀ i : Fin N, ω l i ∈ ℱ
        · right
          intro h0
          apply hω
          refine ⟨hmem, ?_⟩
          rw [h0, pow_zero, one_mul]
          exact le_add_of_nonneg_left (mul_nonneg hA₀_nn (Real.sqrt_nonneg _))
        · exact Or.inl hmem
      have hle0 : P.real (Good 0)ᶜ ≤ 0 := by
        calc
          P.real (Good 0)ᶜ
            ≤ P.real ({ω | ∀ l : ℕ, ∀ i : Fin N, ω l i ∈ ℱ}ᶜ ∪
                {ω : ℕ → Fin N → C(ℰ, V) | ω 0 = k0}ᶜ) := measureReal_mono hsub0
          _ ≤ P.real {ω | ∀ l : ℕ, ∀ i : Fin N, ω l i ∈ ℱ}ᶜ +
                P.real {ω : ℕ → Fin N → C(ℰ, V) | ω 0 = k0}ᶜ := measureReal_union_le _ _
          _ = 0 := by rw [hmem_compl_zero, h0_compl_zero, add_zero]
      simpa using hle0
    | succ s ih =>
      let BadStep : Set (ℕ → Fin N → C(ℰ, V)) :=
        {ω | (∀ i : Fin N, ω s i ∈ ℱ) ∧
          Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) + α_star * consensusDist ρ_E ℱ (ω s) <
            consensusDist ρ_E ℱ (ω (s + 1))}
      have hsub_s : (Good (s + 1))ᶜ ⊆ (Good s)ᶜ ∪ BadStep := by
        intro ω hω
        by_cases hGs : ω ∈ Good s
        · right
          refine ⟨fun i ↦ hGs.1 s i, ?_⟩
          by_contra hnot_lt
          have hstep_le :
              consensusDist ρ_E ℱ (ω (s + 1)) ≤
                Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) + α_star * consensusDist ρ_E ℱ (ω s) :=
            not_lt.mp hnot_lt
          have hcoeff : Real.sqrt 5 + α_star * A₀ = A₀ := by
            dsimp only [A₀]
            field_simp [h1mα_pos.ne']
            ring
          have hbound_s1 :
              consensusDist ρ_E ℱ (ω (s + 1)) ≤
                A₀ * Real.sqrt ((N : ℝ) * η) + α_star ^ (s + 1) * consensusDist ρ_E ℱ k0 := by
            calc
              consensusDist ρ_E ℱ (ω (s + 1))
                ≤ Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) +
                    α_star * consensusDist ρ_E ℱ (ω s) := hstep_le
              _ ≤ Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) +
                    α_star * (A₀ * Real.sqrt ((N : ℝ) * η) +
                      α_star ^ s * consensusDist ρ_E ℱ k0) :=
                  add_le_add_right (mul_le_mul_of_nonneg_left hGs.2 hα.1.le) _
              _ = (Real.sqrt 5 + α_star * A₀) * Real.sqrt ((N : ℝ) * η) +
                    α_star ^ (s + 1) * consensusDist ρ_E ℱ k0 := by
                  rw [pow_succ']
                  ring
              _ = A₀ * Real.sqrt ((N : ℝ) * η) +
                    α_star ^ (s + 1) * consensusDist ρ_E ℱ k0 := by
                  rw [hcoeff]
          exact hω ⟨hGs.1, hbound_s1⟩
        · exact Or.inl hGs
      have hbad_le : P.real BadStep ≤ pBound :=
        socialLearningTrajMeasure_real_badStep_le ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min
          m f_S hf_S hℱ_ne hℱ_comp hℱ_conv hM hM_le hemp α_star hcontr hη k0 s
      calc
        P.real (Good (s + 1))ᶜ
          ≤ P.real ((Good s)ᶜ ∪ BadStep) := measureReal_mono hsub_s
        _ ≤ P.real (Good s)ᶜ + P.real BadStep := measureReal_union_le _ _
        _ ≤ (s : ℝ) * pBound + pBound := add_le_add ih hbad_le
        _ = ((s + 1 : ℕ) : ℝ) * pBound := by
            push_cast
            ring
  have hsub_t :
      Good t ⊆ {ω | consensusDist ρ_E ℱ (ω t) ≤
        A₀ * Real.sqrt ((N : ℝ) * η) + α_star ^ t * consensusDist ρ_E ℱ k0} :=
    fun _ hω ↦ hω.2
  have hsum1 : P.real (Good t) + P.real (Good t)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (hGood_meas t), probReal_univ]
  have hct := hcompl_le t
  have hmono := measureReal_mono (μ := P) hsub_t
  dsimp only [pBound] at hct
  linarith

/-- Minimal sample-size threshold `(288 M^2 / η) * log(N * N(ℱ, max(η / (24M), 0)) / δ)`
(`eq:mBiggerThan` in Section 3.5). -/
noncomputable def sampleSizeThreshold (ℱ : Set C(ℰ, V)) (N : ℕ) (M η δ : ℝ) : ℝ :=
  let r : ℝ≥0 := ⟨max (η / (24 * M)) 0, le_max_right _ _⟩
  (288 * M ^ 2 / η) * Real.log ((N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) / δ)

omit [MeasurableSpace ℰ] [OpensMeasurableSpace ℰ] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma sampleSizeThreshold_def (ℱ : Set C(ℰ, V)) (N : ℕ) (M η δ : ℝ) :
    sampleSizeThreshold ℱ N M η δ =
      let r : ℝ≥0 := ⟨max (η / (24 * M)) 0, le_max_right _ _⟩
      (288 * M ^ 2 / η) * Real.log ((N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) / δ) :=
  rfl

/-- Unconditional additive version of `th:main`: for any `0 < N`, `Γ > 0`, `0 < c_min`, and
nonempty compact convex `ℱ ⊆ C(ℰ, V)`, there exist `α_* ∈ (0, 1)` and `M > 0` such that for
every `k0 ∈ ℱ^N` (including consensus profiles with `consensusDist ρ_E ℱ k0 = 0`), every
`δ ∈ (0, 1)`, `t : ℕ`, `ε > 0`, and any measurable empirical target selector `f_S`, if
`m ≥ sampleSizeThreshold ℱ N M ((ε * (1 - α_*) / √5)^2 / N) (δ / max t 1)`, then
`consensusDist ρ_E ℱ (ω t) ≤ ε + α_*^t * consensusDist ρ_E ℱ k0` holds with
probability `≥ 1 - δ`. -/
theorem main_theorem_additive
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ a b, 0 < Γ a b)
    {c_min : ℝ} (hc_min : 0 < c_min)
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ) :
    ∃ α_star ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0,
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ (t : ℕ) {ε : ℝ}, 0 < ε →
        let η_t := ((ε * (1 - α_star) / Real.sqrt 5) ^ 2) / (N : ℝ)
        ∀ {m : ℕ}, sampleSizeThreshold ℱ N M η_t (δ / max (t : ℝ) 1) ≤ m →
          ∀ {f_S : (Fin m → ℰ × V) → C(ℰ, V)} (hf_S : Measurable f_S),
            (∀ S, IsEmpiricalTarget S ℱ (f_S S)) →
            ∀ {k0 : Fin N → C(ℰ, V)}, (∀ i, k0 i ∈ ℱ) →
              1 - δ ≤
                (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
                  (fun a b ↦ (hΓ a b).le) c_min m f_S hf_S k0).real
                  {ω | consensusDist ρ_E ℱ (ω t) ≤ ε + α_star ^ t * consensusDist ρ_E ℱ k0} := by
  obtain ⟨α_star, hα, hcontr⟩ :=
    social_learning_consensusDist_contraction ρ_E μ_E penalty L hN hΓ hc_min hℱ_conv
  obtain ⟨M, hM, hM_le⟩ := exists_pos_norm_sub_le_of_isCompact hℱ_comp
  refine ⟨α_star, hα, M, hM, ?_⟩
  intro δ hδ _hδ1 t ε hε _η m hm f_S hf_S hemp k0 hk0
  set η_t : ℝ := ((ε * (1 - α_star) / Real.sqrt 5) ^ 2) / (N : ℝ)
  have h1mα_pos : 0 < 1 - α_star := sub_pos.mpr hα.2
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη_pos : 0 < η_t := by
    dsimp only [η_t]
    positivity
  have hbound := socialLearningTrajMeasure_consensusDist_le_add_ge ρ_E μ_E penalty hpen L hL hN Γ
    (fun a b ↦ (hΓ a b).le) c_min m f_S hf_S hℱ_ne hℱ_comp hℱ_conv hM hM_le hemp
    (fun S ↦ (hemp S).1) hα hcontr hη_pos hk0 t
  dsimp only at hbound
  have herr_eq :
      (Real.sqrt 5 / (1 - α_star)) * Real.sqrt ((N : ℝ) * η_t) = ε := by
    have hmul : (N : ℝ) * η_t = (ε * (1 - α_star) / Real.sqrt 5) ^ 2 := by
      dsimp only [η_t]
      field_simp [hN_pos.ne']
    rw [hmul, Real.sqrt_sq (by positivity)]
    field_simp [h1mα_pos.ne', hsqrt5_pos.ne']
  rw [herr_eq] at hbound
  let r : ℝ≥0 := ⟨η_t / (24 * M), by positivity⟩
  have hr_eq : (⟨max (η_t / (24 * M)) 0, le_max_right _ _⟩ : ℝ≥0) = r := by
    ext
    exact max_eq_left (by positivity)
  have hmax_pos : 0 < max (t : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hexp_le :
      (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
          Real.exp (-(m : ℝ) * η_t / (288 * M ^ 2)) ≤ δ := by
    have hC_nn : 0 ≤ max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) := by
      positivity
    have hc_pos : 0 < η_t / (288 * M ^ 2) := by positivity
    have hm_inv :
        (η_t / (288 * M ^ 2))⁻¹ *
          Real.log ((max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) / δ) ≤
          (m : ℝ) := by
      have harg :
          (max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) / δ =
            ((N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) / (δ / max (t : ℝ) 1) := by
        field_simp [hδ.ne', hmax_pos.ne']
      rw [harg, inv_div]
      change sampleSizeThreshold ℱ N M η_t (δ / max (t : ℝ) 1) ≤ m at hm
      simpa only [sampleSizeThreshold_def, hr_eq] using hm
    have h1 := le_exp_bound_of_natCast_ge hC_nn hc_pos hδ hm_inv
    have htle : (t : ℝ) ≤ max (t : ℝ) 1 := le_max_left _ _
    have hmul_le :
        (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
            Real.exp (-(m : ℝ) * η_t / (288 * M ^ 2)) ≤
          (max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) *
            Real.exp (-(m : ℝ) * (η_t / (288 * M ^ 2))) := by
      have h1' :
          (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) ≤
            max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) := by
        gcongr
      calc
        (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
            Real.exp (-(m : ℝ) * η_t / (288 * M ^ 2))
          = ((t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) *
              Real.exp (-(m : ℝ) * (η_t / (288 * M ^ 2))) := by
            ring_nf
        _ ≤ (max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) *
              Real.exp (-(m : ℝ) * (η_t / (288 * M ^ 2))) :=
            mul_le_mul_of_nonneg_right h1' (Real.exp_nonneg _)
    exact hmul_le.trans h1
  linarith

/-- **Main Theorem** (`th:main` in Section 3.5): under `τ = 0`, `Γ > 0`, `0 < c_min`, and
nonempty compact convex `ℱ ⊆ C(ℰ, V)`, there exist `α_* ∈ (0, 1)`, `M > 0`, and `A ≥ 0`
(`A = √5 / (1 - α_*) + 1`) such that for every initial profile `k0 ∈ ℱ^N` with
`0 < consensusDist ρ_E ℱ k0`, every `0 < δ < 1`, `t : ℕ`, and any measurable empirical target
selector `f_S`, if `m ≥ sampleSizeThreshold ℱ N M (α_*^(2t) d(k^0, ℳ_ℱ)^2 / N) (δ / max t 1)`,
then `consensusDist ρ_E ℱ (ω t) ≤ A * α_*^t * consensusDist ρ_E ℱ k0` holds with confidence at
least `1 - δ`. -/
theorem main_theorem
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ a b, 0 < Γ a b)
    {c_min : ℝ} (hc_min : 0 < c_min)
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ) :
    ∃ α_star ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0, ∃ A ≥ 0,
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ (t : ℕ) {k0 : Fin N → C(ℰ, V)},
        (∀ i, k0 i ∈ ℱ) → 0 < consensusDist ρ_E ℱ k0 →
        let η_t := α_star ^ (2 * t) * consensusDist ρ_E ℱ k0 ^ 2 / (N : ℝ)
        ∀ {m : ℕ}, sampleSizeThreshold ℱ N M η_t (δ / max (t : ℝ) 1) ≤ m →
          ∀ {f_S : (Fin m → ℰ × V) → C(ℰ, V)} (hf_S : Measurable f_S),
            (∀ S, IsEmpiricalTarget S ℱ (f_S S)) →
            1 - δ ≤
              (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
                (fun a b ↦ (hΓ a b).le) c_min m f_S hf_S k0).real
                {ω | consensusDist ρ_E ℱ (ω t) ≤ A * α_star ^ t * consensusDist ρ_E ℱ k0} := by
  obtain ⟨α_star, hα, hcontr⟩ :=
    social_learning_consensusDist_contraction ρ_E μ_E penalty L hN hΓ hc_min hℱ_conv
  obtain ⟨M, hM, hM_le⟩ := exists_pos_norm_sub_le_of_isCompact hℱ_comp
  have h1mα_pos : 0 < 1 - α_star := sub_pos.mpr hα.2
  refine ⟨α_star, hα, M, hM, Real.sqrt 5 / (1 - α_star) + 1, by positivity, ?_⟩
  intro δ hδ _hδ1 t k0 hk0 hd0 _η m hm f_S hf_S hemp
  set η_t : ℝ := α_star ^ (2 * t) * consensusDist ρ_E ℱ k0 ^ 2 / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη_pos : 0 < η_t :=
    div_pos (mul_pos (pow_pos hα.1 (2 * t)) (sq_pos_of_pos hd0)) hN_pos
  have hbound := socialLearningTrajMeasure_consensusDist_le_add_ge ρ_E μ_E penalty hpen L hL hN Γ
    (fun a b ↦ (hΓ a b).le) c_min m f_S hf_S hℱ_ne hℱ_comp hℱ_conv hM hM_le hemp
    (fun S ↦ (hemp S).1) hα hcontr hη_pos hk0 t
  dsimp only at hbound
  have hrhs_eq :
      (Real.sqrt 5 / (1 - α_star)) * Real.sqrt ((N : ℝ) * η_t) +
          α_star ^ t * consensusDist ρ_E ℱ k0 =
        (Real.sqrt 5 / (1 - α_star) + 1) * α_star ^ t * consensusDist ρ_E ℱ k0 := by
    have hmul : (N : ℝ) * η_t = (α_star ^ t * consensusDist ρ_E ℱ k0) ^ 2 := by
      dsimp only [η_t]
      field_simp [hN_pos.ne']
      rw [← pow_mul]
      ring
    rw [hmul, Real.sqrt_sq (mul_nonneg (pow_nonneg hα.1.le t) hd0.le)]
    ring
  rw [hrhs_eq] at hbound
  let r : ℝ≥0 := ⟨η_t / (24 * M), by positivity⟩
  have hr_eq : (⟨max (η_t / (24 * M)) 0, le_max_right _ _⟩ : ℝ≥0) = r := by
    ext
    exact max_eq_left (by positivity)
  have hmax_pos : 0 < max (t : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hexp_le :
      (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
          Real.exp (-(m : ℝ) * η_t / (288 * M ^ 2)) ≤ δ := by
    have hC_nn : 0 ≤ max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) := by
      positivity
    have hc_pos : 0 < η_t / (288 * M ^ 2) := by positivity
    have hm_inv :
        (η_t / (288 * M ^ 2))⁻¹ *
          Real.log ((max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) / δ) ≤
          (m : ℝ) := by
      have harg :
          (max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) / δ =
            ((N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) / (δ / max (t : ℝ) 1) := by
        field_simp [hδ.ne', hmax_pos.ne']
      rw [harg, inv_div]
      change sampleSizeThreshold ℱ N M η_t (δ / max (t : ℝ) 1) ≤ m at hm
      simpa only [sampleSizeThreshold_def, hr_eq] using hm
    have h1 := le_exp_bound_of_natCast_ge hC_nn hc_pos hδ hm_inv
    have htle : (t : ℝ) ≤ max (t : ℝ) 1 := le_max_left _ _
    have hmul_le :
        (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
            Real.exp (-(m : ℝ) * η_t / (288 * M ^ 2)) ≤
          (max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) *
            Real.exp (-(m : ℝ) * (η_t / (288 * M ^ 2))) := by
      have h1' :
          (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) ≤
            max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) := by
        gcongr
      calc
        (t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
            Real.exp (-(m : ℝ) * η_t / (288 * M ^ 2))
          = ((t : ℝ) * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) *
              Real.exp (-(m : ℝ) * (η_t / (288 * M ^ 2))) := by
            ring_nf
        _ ≤ (max (t : ℝ) 1 * (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ)) *
              Real.exp (-(m : ℝ) * (η_t / (288 * M ^ 2))) :=
            mul_le_mul_of_nonneg_right h1' (Real.exp_nonneg _)
    exact hmul_le.trans h1
  linarith

/-- Instantiation of `main_theorem` on the constructed Borel-measurable empirical risk minimizer
selector `ermSelector hℱ_ne hℱ_comp m`. -/
theorem main_theorem_ermSelector
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ a b, 0 < Γ a b)
    {c_min : ℝ} (hc_min : 0 < c_min)
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ) :
    ∃ α_star ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0, ∃ A ≥ 0,
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ (t : ℕ) {k0 : Fin N → C(ℰ, V)},
        (∀ i, k0 i ∈ ℱ) → 0 < consensusDist ρ_E ℱ k0 →
        let η_t := α_star ^ (2 * t) * consensusDist ρ_E ℱ k0 ^ 2 / (N : ℝ)
        ∀ {m : ℕ}, sampleSizeThreshold ℱ N M η_t (δ / max (t : ℝ) 1) ≤ m →
          1 - δ ≤
            (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
              (fun a b ↦ (hΓ a b).le) c_min m
              (ermSelector hℱ_ne hℱ_comp m) (measurable_ermSelector hℱ_ne hℱ_comp m) k0).real
              {ω | consensusDist ρ_E ℱ (ω t) ≤ A * α_star ^ t * consensusDist ρ_E ℱ k0} := by
  obtain ⟨α_star, hα, M, hM, A, hA, hmain⟩ :=
    main_theorem ρ_E μ_E penalty hpen L hL hN hΓ hc_min hℱ_ne hℱ_comp hℱ_conv
  exact ⟨α_star, hα, M, hM, A, hA, fun {δ} hδ hδ1 t {k0} hk0 hd0 {m} hm ↦
    hmain hδ hδ1 t hk0 hd0 hm (measurable_ermSelector hℱ_ne hℱ_comp _)
      (ermSelector_isEmpiricalTarget hℱ_ne hℱ_comp _)⟩

end MainTheorem

/-! ### 3. Minimal sample schedule `m(t)`, covering-exponent bound, and asymptotic corollary -/

section Asymptotics

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Minimal sample-size schedule `m(t)` corresponding to confidence `1 - 1 / (t + 1)`
(Section 3.5 Remark):
`m(t) = sampleSizeThreshold ℱ N M (α_*^(2t) d0^2 / N) (1 / (t + 1)^2)`. -/
noncomputable def minimalSampleSize (ℱ : Set C(ℰ, V)) (N : ℕ) (M α_star d0 : ℝ) (t : ℕ) : ℝ :=
  sampleSizeThreshold ℱ N M (α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)) (1 / ((t : ℝ) + 1) ^ 2)

omit [MeasurableSpace ℰ] [OpensMeasurableSpace ℰ] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma minimalSampleSize_def (ℱ : Set C(ℰ, V)) (N : ℕ) (M α_star d0 : ℝ) (t : ℕ) :
    minimalSampleSize ℱ N M α_star d0 t =
      sampleSizeThreshold ℱ N M (α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)) (1 / ((t : ℝ) + 1) ^ 2) :=
  rfl

omit [MeasurableSpace ℰ] [OpensMeasurableSpace ℰ] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- As `t → ∞`, the minimal sample size `minimalSampleSize ℱ N M α_star d0 t` diverges to `+∞`. -/
theorem tendsto_minimalSampleSize_atTop {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_comp : IsCompact ℱ) {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : 0 < M)
    {α_star : ℝ} (hα : α_star ∈ Set.Ioo (0 : ℝ) 1) {d0 : ℝ} (hd0 : 0 < d0) :
    Tendsto (minimalSampleSize ℱ N M α_star d0) atTop atTop := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog_ge : ∀ t : ℕ, Real.log (((t : ℝ) + 1) ^ 2) ≤
      Real.log ((N : ℝ) *
        ((Metric.coveringNumber
            (⟨max ((α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)) / (24 * M)) 0,
              le_max_right _ _⟩ : ℝ≥0) ℱ).toNat : ℝ) /
        (1 / ((t : ℝ) + 1) ^ 2)) := by
    intro t
    have hη_pos : 0 < α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ) :=
      div_pos (mul_pos (pow_pos hα.1 (2 * t)) (sq_pos_of_pos hd0)) hN_pos
    let r : ℝ≥0 :=
      ⟨max ((α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)) / (24 * M)) 0, le_max_right _ _⟩
    have hr_ne : r ≠ 0 := by
      intro h0
      have hval : (r : ℝ) = 0 := congrArg NNReal.toReal h0
      have hpos : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      linarith
    have hcov1 : (1 : ℝ) ≤ ((Metric.coveringNumber r ℱ).toNat : ℝ) :=
      one_le_coveringNumber_toNat hℱ_ne hℱ_comp hr_ne
    have ht1_pos : (0 : ℝ) < ((t : ℝ) + 1) ^ 2 := by positivity
    have harg_ge : ((t : ℝ) + 1) ^ 2 ≤
        (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) / (1 / ((t : ℝ) + 1) ^ 2) := by
      rw [div_eq_mul_inv, one_div, inv_inv]
      calc
        ((t : ℝ) + 1) ^ 2 = 1 * 1 * ((t : ℝ) + 1) ^ 2 := by ring
        _ ≤ (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) * ((t : ℝ) + 1) ^ 2 := by
            gcongr
    exact Real.log_le_log ht1_pos harg_ge
  have hlog_tendsto : Tendsto (fun t : ℕ ↦ Real.log (((t : ℝ) + 1) ^ 2)) atTop atTop := by
    have hsq : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact Real.tendsto_log_atTop.comp hsq
  have hev_log1 : ∀ᶠ t : ℕ in atTop, 1 ≤ Real.log (((t : ℝ) + 1) ^ 2) :=
    hlog_tendsto.eventually (eventually_ge_atTop 1)
  have hpref_tendsto :
      Tendsto (fun t : ℕ ↦ 288 * M ^ 2 / (α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ))) atTop atTop := by
    have heq :
        (fun t : ℕ ↦ 288 * M ^ 2 / (α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ))) =
          fun t : ℕ ↦ (288 * (N : ℝ) * M ^ 2 / d0 ^ 2) * ((α_star ^ 2)⁻¹) ^ t := by
      ext t
      rw [pow_mul, inv_pow]
      field_simp [hN_pos.ne', hd0.ne', (pow_pos hα.1 2).ne']
    rw [heq]
    have hbase : 1 < (α_star ^ 2)⁻¹ :=
      (one_lt_inv₀ (pow_pos hα.1 2)).mpr (pow_lt_one₀ hα.1.le hα.2 (by norm_num))
    exact Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop_atTop_of_one_lt hbase)
  refine tendsto_atTop_mono' atTop ?_ hpref_tendsto
  filter_upwards [hev_log1] with t ht
  rw [minimalSampleSize_def, sampleSizeThreshold_def]
  have hpref_nn : 0 ≤ 288 * M ^ 2 / (α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)) :=
    div_nonneg (by positivity)
      (div_nonneg (mul_nonneg (pow_nonneg hα.1.le (2 * t)) (sq_nonneg d0)) hN_pos.le)
  have h1_le_log : (1 : ℝ) ≤ Real.log ((N : ℝ) *
      ((Metric.coveringNumber
          (⟨max ((α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)) / (24 * M)) 0,
            le_max_right _ _⟩ : ℝ≥0) ℱ).toNat : ℝ) /
      (1 / ((t : ℝ) + 1) ^ 2)) := ht.trans (hlog_ge t)
  simpa using mul_le_mul_of_nonneg_left h1_le_log hpref_nn

omit [MeasurableSpace ℰ] [OpensMeasurableSpace ℰ] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Cucker–Smale logarithmic covering-number upper bound on `minimalSampleSize`
(Section 3.5 Remark): if `log N(ℱ, ε) ≤ C_ℱ * ε⁻¹ ^ a`, then
`m(t) ≤ (288 N M^2 / (α_*^(2t) d0^2)) * (log((t + 1)^2 N) + C_ℱ (24 N M / (α_*^(2t) d0^2))^a)`. -/
theorem minimalSampleSize_le_of_log_coveringNumber_le {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_comp : IsCompact ℱ) {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : 0 < M)
    {α_star : ℝ} (hα : α_star ∈ Set.Ioo (0 : ℝ) 1) {d0 : ℝ} (hd0 : 0 < d0)
    {C_ℱ a : ℝ} (hcov_log : ∀ {ε : ℝ} (hε : 0 < ε),
      Real.log ((Metric.coveringNumber (⟨ε, hε.le⟩ : ℝ≥0) ℱ).toNat : ℝ) ≤ C_ℱ * ε⁻¹ ^ a)
    (t : ℕ) :
    minimalSampleSize ℱ N M α_star d0 t ≤
      (288 * (N : ℝ) * M ^ 2 / (α_star ^ (2 * t) * d0 ^ 2)) *
        (Real.log (((t : ℝ) + 1) ^ 2 * (N : ℝ)) +
          C_ℱ * (24 * (N : ℝ) * M / (α_star ^ (2 * t) * d0 ^ 2)) ^ a) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow_pos : 0 < α_star ^ (2 * t) := pow_pos hα.1 (2 * t)
  set η_t : ℝ := α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)
  have hη_pos : 0 < η_t := by dsimp only [η_t]; positivity
  set ε_t : ℝ := η_t / (24 * M)
  have hε_pos : 0 < ε_t := by dsimp only [ε_t]; positivity
  let r_t : ℝ≥0 := ⟨ε_t, hε_pos.le⟩
  have hr_eq : (⟨max ε_t 0, le_max_right _ _⟩ : ℝ≥0) = r_t := by
    ext; exact max_eq_left hε_pos.le
  have hcov1 : (1 : ℝ) ≤ ((Metric.coveringNumber r_t ℱ).toNat : ℝ) :=
    one_le_coveringNumber_toNat hℱ_ne hℱ_comp (NNReal.coe_ne_zero.mp hε_pos.ne')
  have hcov_pos : (0 : ℝ) < ((Metric.coveringNumber r_t ℱ).toNat : ℝ) :=
    lt_of_lt_of_le zero_lt_one hcov1
  have htN_pos : 0 < ((t : ℝ) + 1) ^ 2 * (N : ℝ) := by positivity
  have harg_eq :
      (N : ℝ) * ((Metric.coveringNumber r_t ℱ).toNat : ℝ) / (1 / ((t : ℝ) + 1) ^ 2) =
        (((t : ℝ) + 1) ^ 2 * (N : ℝ)) * ((Metric.coveringNumber r_t ℱ).toNat : ℝ) := by
    rw [div_eq_mul_inv, one_div, inv_inv]
    ring
  have hlog_split :
      Real.log ((N : ℝ) * ((Metric.coveringNumber r_t ℱ).toNat : ℝ) / (1 / ((t : ℝ) + 1) ^ 2)) ≤
        Real.log (((t : ℝ) + 1) ^ 2 * (N : ℝ)) +
          C_ℱ * (24 * (N : ℝ) * M / (α_star ^ (2 * t) * d0 ^ 2)) ^ a := by
    rw [harg_eq, Real.log_mul htN_pos.ne' hcov_pos.ne']
    have hε_inv : ε_t⁻¹ = 24 * (N : ℝ) * M / (α_star ^ (2 * t) * d0 ^ 2) := by
      dsimp only [ε_t, η_t]
      field_simp [hN_pos.ne', hM.ne', hpow_pos.ne', hd0.ne']
    rw [← hε_inv]
    exact add_le_add_right (hcov_log hε_pos) _
  have hpref_eq : 288 * M ^ 2 / η_t = 288 * (N : ℝ) * M ^ 2 / (α_star ^ (2 * t) * d0 ^ 2) := by
    dsimp only [η_t]
    field_simp [hN_pos.ne', hpow_pos.ne', hd0.ne']
  rw [minimalSampleSize_def, sampleSizeThreshold_def]
  change (288 * M ^ 2 / η_t) *
      Real.log ((N : ℝ) * ((Metric.coveringNumber
        (⟨max ε_t 0, le_max_right _ _⟩ : ℝ≥0) ℱ).toNat : ℝ) / (1 / ((t : ℝ) + 1) ^ 2)) ≤ _
  rw [hr_eq, hpref_eq]
  exact mul_le_mul_of_nonneg_left hlog_split (by positivity)

omit [MeasurableSpace ℰ] [OpensMeasurableSpace ℰ] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Polynomial covering-exponent upper bound on `minimalSampleSize` via Mathlib's
`Metric.HasCoveringExponent ℱ c a`. -/
theorem minimalSampleSize_le_of_hasCoveringExponent {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_comp : IsCompact ℱ) {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : 0 < M)
    {α_star : ℝ} (hα : α_star ∈ Set.Ioo (0 : ℝ) 1) {d0 : ℝ} (hd0 : 0 < d0)
    {c : ℝ≥0∞} {a : ℝ} (hc : c ≠ ⊤) (ha : 0 < a) (hcov_exp : Metric.HasCoveringExponent ℱ c a)
    (t : ℕ) :
    let C_ℱ : ℝ := max c.toReal ((d0 ^ 2 / (24 * (N : ℝ) * M) + 1) ^ a)
    minimalSampleSize ℱ N M α_star d0 t ≤
      (288 * (N : ℝ) * M ^ 2 / (α_star ^ (2 * t) * d0 ^ 2)) *
        (Real.log (((t : ℝ) + 1) ^ 2 * (N : ℝ)) +
          Real.log C_ℱ + a * Real.log (24 * (N : ℝ) * M / (α_star ^ (2 * t) * d0 ^ 2))) := by
  intro C_ℱ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow_pos : 0 < α_star ^ (2 * t) := pow_pos hα.1 (2 * t)
  have hC_ge1 : 1 ≤ C_ℱ := by
    have h1 : (1 : ℝ) ≤ (d0 ^ 2 / (24 * (N : ℝ) * M) + 1) ^ a :=
      Real.one_le_rpow (by linarith [show 0 ≤ d0 ^ 2 / (24 * (N : ℝ) * M) by positivity]) ha.le
    exact h1.trans (le_max_right _ _)
  have hC_pos : 0 < C_ℱ := lt_of_lt_of_le zero_lt_one hC_ge1
  have hlog_bound : ∀ {ε : ℝ} (hε : 0 < ε) (hε_ub : ε ≤ d0 ^ 2 / (24 * (N : ℝ) * M) + 1),
      Real.log ((Metric.coveringNumber (⟨ε, hε.le⟩ : ℝ≥0) ℱ).toNat : ℝ) ≤
        Real.log C_ℱ + a * Real.log ε⁻¹ := by
    intro ε hε hε_ub
    let r : ℝ≥0 := ⟨ε, hε.le⟩
    have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp hε.ne'
    have hcov1 : (1 : ℝ) ≤ ((Metric.coveringNumber r ℱ).toNat : ℝ) :=
      one_le_coveringNumber_toNat hℱ_ne hℱ_comp hr_ne
    have hcov_pos : (0 : ℝ) < ((Metric.coveringNumber r ℱ).toNat : ℝ) :=
      lt_of_lt_of_le zero_lt_one hcov1
    have hnat_le : ((Metric.coveringNumber r ℱ).toNat : ℝ) ≤ C_ℱ * ε⁻¹ ^ a := by
      by_cases hr_le : (r : ℝ≥0∞) ≤ Metric.ediam ℱ
      · have hle_enn : (Metric.coveringNumber r ℱ : ℝ≥0∞) ≤ c * (r : ℝ≥0∞)⁻¹ ^ a :=
          hcov_exp.coveringNumber_le r hr_le
        have hlt_top : Metric.coveringNumber r ℱ < ⊤ :=
          hcov_exp.coveringNumber_lt_top hr_ne hc ha.le
        have hrhs_ne_top : c * (r : ℝ≥0∞)⁻¹ ^ a ≠ ⊤ :=
          ENNReal.mul_ne_top hc
            (ENNReal.rpow_ne_top_of_nonneg ha.le
              (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hr_ne)))
        have htoReal :=
          (ENNReal.toReal_le_toReal (by exact_mod_cast hlt_top.ne) hrhs_ne_top).mpr hle_enn
        have hnat_eq : ((Metric.coveringNumber r ℱ).toNat : ℝ) =
            (Metric.coveringNumber r ℱ : ℝ≥0∞).toReal := by
          rcases ENat.ne_top_iff_exists.mp hlt_top.ne with ⟨n, hn⟩
          simp [← hn]
        have hrpow : ((r : ℝ≥0∞)⁻¹ ^ a).toReal = ε⁻¹ ^ a := by
          rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.coe_toReal]
          rfl
        rw [hnat_eq]
        refine htoReal.trans ?_
        rw [ENNReal.toReal_mul, hrpow]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _)
      · have hle1 : Metric.coveringNumber r ℱ ≤ 1 :=
          Metric.coveringNumber_le_one_of_ediam_le (not_le.mp hr_le).le
        have hnat1 : ((Metric.coveringNumber r ℱ).toNat : ℝ) ≤ 1 := by
          have : (Metric.coveringNumber r ℱ).toNat ≤ 1 := by
            rcases ENat.ne_top_iff_exists.mp (hle1.trans_lt ENat.one_lt_top).ne with ⟨n, hn⟩
            rw [← hn] at hle1 ⊢
            exact_mod_cast hle1
          exact_mod_cast this
        have h1_le : (1 : ℝ) ≤ C_ℱ * ε⁻¹ ^ a := by
          calc
            (1 : ℝ) = ε ^ a * ε⁻¹ ^ a := by
                rw [← Real.mul_rpow hε.le (inv_nonneg.mpr hε.le), mul_inv_cancel₀ hε.ne',
                  Real.one_rpow]
            _ ≤ (d0 ^ 2 / (24 * (N : ℝ) * M) + 1) ^ a * ε⁻¹ ^ a :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hε.le hε_ub ha.le)
                  (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _)
            _ ≤ C_ℱ * ε⁻¹ ^ a :=
                mul_le_mul_of_nonneg_right (le_max_right _ _)
                  (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _)
        exact hnat1.trans h1_le
    calc
      Real.log ((Metric.coveringNumber r ℱ).toNat : ℝ)
        ≤ Real.log (C_ℱ * ε⁻¹ ^ a) := Real.log_le_log hcov_pos hnat_le
      _ = Real.log C_ℱ + a * Real.log ε⁻¹ := by
          rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos (inv_pos.mpr hε) _).ne',
            Real.log_rpow (inv_pos.mpr hε)]
  set η_t : ℝ := α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)
  have hη_pos : 0 < η_t := by dsimp only [η_t]; positivity
  set ε_t : ℝ := η_t / (24 * M)
  have hε_pos : 0 < ε_t := by dsimp only [ε_t]; positivity
  have hε_ub : ε_t ≤ d0 ^ 2 / (24 * (N : ℝ) * M) + 1 := by
    have hpow_le1 : α_star ^ (2 * t) ≤ 1 := pow_le_one₀ hα.1.le hα.2.le
    have hε_eq : ε_t = α_star ^ (2 * t) * (d0 ^ 2 / (24 * (N : ℝ) * M)) := by
      dsimp only [ε_t, η_t]
      ring
    rw [hε_eq]
    calc
      α_star ^ (2 * t) * (d0 ^ 2 / (24 * (N : ℝ) * M))
        ≤ 1 * (d0 ^ 2 / (24 * (N : ℝ) * M)) :=
          mul_le_mul_of_nonneg_right hpow_le1 (by positivity)
      _ ≤ d0 ^ 2 / (24 * (N : ℝ) * M) + 1 := by linarith
  let r_t : ℝ≥0 := ⟨ε_t, hε_pos.le⟩
  have hr_eq : (⟨max ε_t 0, le_max_right _ _⟩ : ℝ≥0) = r_t := by
    ext; exact max_eq_left hε_pos.le
  have hcov1 : (1 : ℝ) ≤ ((Metric.coveringNumber r_t ℱ).toNat : ℝ) :=
    one_le_coveringNumber_toNat hℱ_ne hℱ_comp (NNReal.coe_ne_zero.mp hε_pos.ne')
  have hcov_pos : (0 : ℝ) < ((Metric.coveringNumber r_t ℱ).toNat : ℝ) :=
    lt_of_lt_of_le zero_lt_one hcov1
  have htN_pos : 0 < ((t : ℝ) + 1) ^ 2 * (N : ℝ) := by positivity
  have harg_eq :
      (N : ℝ) * ((Metric.coveringNumber r_t ℱ).toNat : ℝ) / (1 / ((t : ℝ) + 1) ^ 2) =
        (((t : ℝ) + 1) ^ 2 * (N : ℝ)) * ((Metric.coveringNumber r_t ℱ).toNat : ℝ) := by
    rw [div_eq_mul_inv, one_div, inv_inv]
    ring
  have hε_inv : ε_t⁻¹ = 24 * (N : ℝ) * M / (α_star ^ (2 * t) * d0 ^ 2) := by
    dsimp only [ε_t, η_t]
    field_simp [hN_pos.ne', hM.ne', hpow_pos.ne', hd0.ne']
  have hpref_eq : 288 * M ^ 2 / η_t = 288 * (N : ℝ) * M ^ 2 / (α_star ^ (2 * t) * d0 ^ 2) := by
    dsimp only [η_t]
    field_simp [hN_pos.ne', hpow_pos.ne', hd0.ne']
  rw [minimalSampleSize_def, sampleSizeThreshold_def]
  change (288 * M ^ 2 / η_t) *
      Real.log ((N : ℝ) * ((Metric.coveringNumber
        (⟨max ε_t 0, le_max_right _ _⟩ : ℝ≥0) ℱ).toNat : ℝ) / (1 / ((t : ℝ) + 1) ^ 2)) ≤ _
  rw [hr_eq, hpref_eq, harg_eq, Real.log_mul htN_pos.ne' hcov_pos.ne']
  have hsum_le :
      Real.log (((t : ℝ) + 1) ^ 2 * (N : ℝ)) +
          Real.log ((Metric.coveringNumber r_t ℱ).toNat : ℝ) ≤
        Real.log (((t : ℝ) + 1) ^ 2 * (N : ℝ)) +
          Real.log C_ℱ + a * Real.log (24 * (N : ℝ) * M / (α_star ^ (2 * t) * d0 ^ 2)) := by
    have h1 := hlog_bound hε_pos hε_ub
    rw [hε_inv] at h1
    linarith
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- **Asymptotic Convergence Corollary (pointwise in `ε > 0`)**: along any integer sample-size
schedule `mSeq t ≥ minimalSampleSize ℱ N M α_* d0 t`, for every `ε > 0` the probability that
`consensusDist ρ_E ℱ (ω t) ≤ ε` converges to `1` as `t → ∞`. -/
theorem asymptotic_convergence_prob_tendsto_one
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ a b, 0 < Γ a b)
    {c_min : ℝ} (hc_min : 0 < c_min)
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ) :
    ∃ α_star ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0,
      ∀ {k0 : Fin N → C(ℰ, V)}, (∀ i, k0 i ∈ ℱ) → 0 < consensusDist ρ_E ℱ k0 →
        ∀ (mSeq : ℕ → ℕ),
          (∀ t : ℕ, minimalSampleSize ℱ N M α_star (consensusDist ρ_E ℱ k0) t ≤ mSeq t) →
          ∀ (fSeq : ∀ t : ℕ, (Fin (mSeq t) → ℰ × V) → C(ℰ, V))
            (hfSeq : ∀ t : ℕ, Measurable (fSeq t)),
            (∀ t : ℕ, ∀ S, IsEmpiricalTarget S ℱ (fSeq t S)) →
            ∀ {ε : ℝ}, 0 < ε →
              Tendsto (fun t : ℕ ↦
                (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
                  (fun a b ↦ (hΓ a b).le) c_min (mSeq t) (fSeq t) (hfSeq t) k0).real
                  {ω | consensusDist ρ_E ℱ (ω t) ≤ ε}) atTop (𝓝 1) := by
  obtain ⟨α_star, hα, M, hM, A, hA, hmain⟩ :=
    main_theorem ρ_E μ_E penalty hpen L hL hN hΓ hc_min hℱ_ne hℱ_comp hℱ_conv
  refine ⟨α_star, hα, M, hM, fun {k0} hk0 hd0 mSeq hmSeq fSeq hfSeq hempSeq {ε} hε ↦ ?_⟩
  set d0 : ℝ := consensusDist ρ_E ℱ k0
  have hgeom : Tendsto (fun t : ℕ ↦ A * α_star ^ t * d0) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hα.1.le hα.2
    simpa [mul_assoc] using (hpow.const_mul A).mul_const d0
  have hev_lt : ∀ᶠ t : ℕ in atTop, A * α_star ^ t * d0 ≤ ε :=
    (hgeom.eventually (gt_mem_nhds hε)).mono fun _ ht ↦ ht.le
  have hev_prob :
      ∀ᶠ t : ℕ in atTop,
        1 - 1 / ((t : ℝ) + 1) ≤
          (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
            (fun a b ↦ (hΓ a b).le) c_min (mSeq t) (fSeq t) (hfSeq t) k0).real
            {ω | consensusDist ρ_E ℱ (ω t) ≤ ε} := by
    filter_upwards [hev_lt] with t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [measureReal_nonneg]
    · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hδ_pos : (0 : ℝ) < 1 / ((t : ℝ) + 1) := one_div_pos.mpr ht1_pos
      have h1_le : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith
      have hδ_lt1 : 1 / ((t : ℝ) + 1) < 1 := by
        rw [div_lt_one ht1_pos]
        linarith
      have hthresh :
          sampleSizeThreshold ℱ N M (α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ))
              ((1 / ((t : ℝ) + 1)) / max (t : ℝ) 1) ≤
            minimalSampleSize ℱ N M α_star d0 t := by
        rw [minimalSampleSize_def, sampleSizeThreshold_def, sampleSizeThreshold_def]
        dsimp only
        have hpref_nn : 0 ≤ 288 * M ^ 2 / (α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)) :=
          div_nonneg (by positivity)
            (div_nonneg (mul_nonneg (pow_nonneg hα.1.le (2 * t)) (sq_nonneg d0))
              (Nat.cast_nonneg N))
        refine mul_le_mul_of_nonneg_left ?_ hpref_nn
        let r_t : ℝ≥0 :=
          ⟨max ((α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ)) / (24 * M)) 0, le_max_right _ _⟩
        set num : ℝ := (N : ℝ) * ((Metric.coveringNumber r_t ℱ).toNat : ℝ)
        have hnum_pos : 0 < num := by
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hη_pos : 0 < α_star ^ (2 * t) * d0 ^ 2 / (N : ℝ) :=
            div_pos (mul_pos (pow_pos hα.1 (2 * t)) (sq_pos_of_pos hd0)) hN_pos
          have hr_ne : r_t ≠ 0 := by
            intro h0
            have hval : (r_t : ℝ) = 0 := congrArg NNReal.toReal h0
            have hpos : 0 < (r_t : ℝ) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
            linarith
          have hcov1 : (1 : ℝ) ≤ ((Metric.coveringNumber r_t ℱ).toNat : ℝ) :=
            one_le_coveringNumber_toNat hℱ_ne hℱ_comp hr_ne
          dsimp only [num]
          positivity
        have hden_le : 1 / ((t : ℝ) + 1) ^ 2 ≤ (1 / ((t : ℝ) + 1)) / max (t : ℝ) 1 := by
          rw [div_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hmax_le : max (t : ℝ) 1 ≤ (t : ℝ) + 1 :=
            max_le (by linarith) h1_le
          calc
            ((t : ℝ) + 1) * max (t : ℝ) 1 ≤ ((t : ℝ) + 1) * ((t : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hmax_le ht1_pos.le
            _ = ((t : ℝ) + 1) ^ 2 := by ring
        exact Real.log_le_log (div_pos hnum_pos (by positivity))
          (div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden_le)
      have hstep :=
        hmain hδ_pos hδ_lt1 t hk0 hd0 (hthresh.trans (hmSeq t)) (hfSeq t) (hempSeq t)
      have hsub :
          {ω : ℕ → Fin N → C(ℰ, V) | consensusDist ρ_E ℱ (ω t) ≤ A * α_star ^ t * d0} ⊆
            {ω : ℕ → Fin N → C(ℰ, V) | consensusDist ρ_E ℱ (ω t) ≤ ε} :=
        fun _ hω ↦ hω.trans ht
      exact hstep.trans (measureReal_mono hsub)
  have hlim_lo : Tendsto (fun t : ℕ ↦ 1 - 1 / ((t : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hev_prob ?_
  refine Eventually.of_forall fun t ↦ ?_
  let _ : IsProbabilityMeasure
      (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
        (fun a b ↦ (hΓ a b).le) c_min (mSeq t) (fSeq t) (hfSeq t) k0) :=
    instIsProbabilityMeasureSocialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
      (fun a b ↦ (hΓ a b).le) c_min (mSeq t) (fSeq t) (hfSeq t) k0
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- **Asymptotic Convergence Corollary (`sup_{ε > 0} lim_{t → ∞} = 1` form, Section 3.5)**:
`⨆ (ε : ℝ) (_ : 0 < ε), limUnder atTop (fun t ↦ P_t.real {ω | d(ω t, ℳ_ℱ) ≤ ε}) = 1`. -/
theorem asymptotic_convergence_iSup_lim_eq_one
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ a b, 0 < Γ a b)
    {c_min : ℝ} (hc_min : 0 < c_min)
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ) :
    ∃ α_star ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0,
      ∀ {k0 : Fin N → C(ℰ, V)}, (∀ i, k0 i ∈ ℱ) → 0 < consensusDist ρ_E ℱ k0 →
        ∀ (mSeq : ℕ → ℕ),
          (∀ t : ℕ, minimalSampleSize ℱ N M α_star (consensusDist ρ_E ℱ k0) t ≤ mSeq t) →
          ∀ (fSeq : ∀ t : ℕ, (Fin (mSeq t) → ℰ × V) → C(ℰ, V))
            (hfSeq : ∀ t : ℕ, Measurable (fSeq t)),
            (∀ t : ℕ, ∀ S, IsEmpiricalTarget S ℱ (fSeq t S)) →
            (⨆ (ε : ℝ) (_ : 0 < ε),
              limUnder atTop (fun t : ℕ ↦
                (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
                  (fun a b ↦ (hΓ a b).le) c_min (mSeq t) (fSeq t) (hfSeq t) k0).real
                  {ω | consensusDist ρ_E ℱ (ω t) ≤ ε})) = 1 := by
  obtain ⟨α_star, hα, M, hM, hasymp⟩ :=
    asymptotic_convergence_prob_tendsto_one ρ_E μ_E penalty hpen L hL hN hΓ hc_min
      hℱ_ne hℱ_comp hℱ_conv
  refine ⟨α_star, hα, M, hM, fun {k0} hk0 hd0 mSeq hmSeq fSeq hfSeq hempSeq ↦ ?_⟩
  have hlim_one : ∀ ε : ℝ, 0 < ε →
      limUnder atTop (fun t : ℕ ↦
        (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
          (fun a b ↦ (hΓ a b).le) c_min (mSeq t) (fSeq t) (hfSeq t) k0).real
          {ω | consensusDist ρ_E ℱ (ω t) ≤ ε}) = 1 := fun ε hε ↦
    (hasymp hk0 hd0 mSeq hmSeq fSeq hfSeq hempSeq hε).limUnder_eq
  have hbdd : BddAbove (Set.range fun ε : ℝ ↦ ⨆ (_ : 0 < ε),
      limUnder atTop (fun t : ℕ ↦
        (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
          (fun a b ↦ (hΓ a b).le) c_min (mSeq t) (fSeq t) (hfSeq t) k0).real
          {ω | consensusDist ρ_E ℱ (ω t) ≤ ε})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨ε, rfl⟩
    by_cases hε : 0 < ε
    · simp [hε, hlim_one ε hε]
    · simp [hε]
  refine le_antisymm (ciSup_le fun ε ↦ ?_) ?_
  · by_cases hε : 0 < ε
    · simp [hε, hlim_one ε hε]
    · simp [hε]
  · exact (by simp [zero_lt_one, hlim_one 1 zero_lt_one] :
      (1 : ℝ) ≤ ⨆ (_ : (0 : ℝ) < 1),
        limUnder atTop (fun t : ℕ ↦
          (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ
            (fun a b ↦ (hΓ a b).le) c_min (mSeq t) (fSeq t) (hfSeq t) k0).real
            {ω | consensusDist ρ_E ℱ (ω t) ≤ 1})).trans (le_ciSup hbdd 1)

end Asymptotics

end Papers.arxiv_1911_05482
