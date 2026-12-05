module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Cerquetti, "Exact Good-Turing
   characterization of the two-parameter Poisson-Dirichlet superpopulation model",
   arXiv:1901.09665, https://arxiv.org/abs/1901.09665. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_09665.GibbsPartitions
public import Papers.arxiv_1901_09665.SuperpopulationGoodTuring
public import TauCeti.Probability.Distributions.Beta.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Exact Good–Turing Characterization of the Poisson–Dirichlet Model

This module proves Cerquetti's main propositions and remarks on Gibbs-type and two-parameter
Poisson–Dirichlet ($\mathrm{PD}(\alpha, \theta)$) superpopulations under standard Lean axioms:

1. **Species-rearrangement invariance of Kingman's EPPF**: almost-everywhere permutation of the
   species weights $(P_i)_{i \ge 0}$ (such as rearranging ranked atoms $(P_i^\downarrow)$) leaves
   `kingmanEPPF` and Gibbs superpopulation laws invariant.
2. **Gibbs-type moments, exact Good–Turing estimator, and sequential BNP estimator**: when a random
   discrete superpopulation `(μ, P)` induces `gibbsEPPF α V` on sample partitions, its $r$-th
   falling factorial moments $\mathbb{E}[(C_{l,n})_{[r]}]$, expected frequency counts
   $\mathbb{E}[C_{l,n}]$, and expected distinct species $\mathbb{E}[K_n]$ satisfy Cerquetti's
   closed-form Stirling formulas; the exact Good–Turing posterior expectation
   $\mathbb{E}[\tilde{P}_1 \mid N_{1,n} = l]$ equals
   $(l - \alpha) (\sum_m V_{n+1, m+1} S_{n-l, m}^{-1,-\alpha}) /
     (\sum_m V_{n, m+1} S_{n-l, m}^{-1,-\alpha})$ without any auxiliary denominator side-condition;
   and the modern Bayesian nonparametric posterior expectation
   $\mathbb{E}[\tilde{P}_{r+1} \mid \Pi_n = \pi]$ given the full sample partition $\pi$ equals
   $(|\pi_{r+1}| - \alpha) V_{n+1, k} / V_{n, k}$.
3. **Poisson–Dirichlet ($\mathrm{PD}(\alpha, \theta)$) characterization**: when
   `structuralMeasure μ P = betaMeasure (1 - α) (θ + α)` under `IsPDParameter α θ`, both
   $0 < \theta + \alpha$ (forcing $s \ge 2$ when $\alpha < 0$, $\theta = |\alpha| s$) and
   $\mathbb{P}(N_{1,n} = l) > 0$ hold automatically for all $1 \le l \le n$, and the exact
   Good–Turing conditional expectation $\mathbb{E}[\tilde{P}_1 \mid N_{1,n} = |\pi_{r+1}|]$ agrees
   identically with the full-partition Bayesian nonparametric conditional expectation
   $\mathbb{E}[\tilde{P}_{r+1} \mid \Pi_n = \pi] = (|\pi_{r+1}| - \alpha) / (\theta + n)$,
   specializing to the Johnson (1932) and Jeffreys (1948) estimators.

## Main declarations

* `kingmanEPPF_congr_species_perm`,
  `IsRandomDiscreteDist.of_species_perm`
* `IsGibbsSuperpopulation`,
  `IsGibbsSuperpopulation.integral_superpopFreqCount_descFactorial_eq_gibbs`,
  `IsGibbsSuperpopulation.integral_superpopFreqCount_eq_gibbs`,
  `IsGibbsSuperpopulation.integral_superpopDistinctSpecies_eq_gibbs`,
  `IsGibbsSuperpopulation.integral_superpopFirstPickFreq_cond_eq_gibbs`,
  `IsGibbsSuperpopulation.integral_orderedSpeciesFreq_cond_sampleFinpartition`
* `IsPDSuperpopulation`,
  `IsPDSuperpopulation.theta_add_alpha_pos`,
  `IsPDSuperpopulation.firstCount_ne_zero`,
  `IsPDSuperpopulation.integral_superpopFirstPickFreq_cond_eq`,
  `IsPDSuperpopulation.exactGoodTuring_eq_bayesianSequential`,
  `IsPDSuperpopulation.exactGoodTuring_eq_cond_orderedSpeciesFreq`,
  `IsPDSuperpopulation.exactGoodTuring_johnson_case`,
  `IsPDSuperpopulation.exactGoodTuring_jeffreys_case`

## Source correspondence

* Section 1.1 (`main.tex`, lines 164–203):
  - Species-rearrangement invariance of Eq. (9) (line 167):
    `IsRandomDiscreteDist.of_species_perm`, `kingmanEPPF_congr_species_perm`,
    `IsGibbsSuperpopulation.of_species_perm`.
  - $r$-th falling factorial moment of $C_{l,n}$ (Eq. (12), line 184), Eq. (13) (line 191), and
    Eq. (14) (line 202):
    `IsGibbsSuperpopulation.integral_superpopFreqCount_descFactorial_eq_gibbs`,
    `IsGibbsSuperpopulation.integral_superpopFreqCount_eq_gibbs`,
    `IsGibbsSuperpopulation.integral_superpopDistinctSpecies_eq_gibbs`.
* Section 3, Proposition 1 (Eq. (19)) and Remark (Eq. (20)):
  `IsGibbsSuperpopulation.sum_gibbsWeights_genStirlingNegOne_ne_zero_of_firstCount_ne_zero`,
  `IsGibbsSuperpopulation.integral_superpopFirstPickFreq_cond_eq_gibbs`,
  `IsGibbsSuperpopulation.measure_sampleFinpartition_ne_zero_iff`,
  `IsGibbsSuperpopulation.integral_orderedSpeciesFreq_cond_sampleFinpartition`,
  `IsGibbsSuperpopulation.integral_orderedSpeciesFreq_cond_sampleFinpartition_eq_oldSpeciesProb`.
* Section 3, Proposition 2 (Eqs. (22)–(23)) and Remark 2 (lines 310–313):
  `IsPDSuperpopulation.theta_add_alpha_pos`,
  `IsPDSuperpopulation.firstCount_ne_zero`,
  `integral_betaMeasure_pd_ratio`,
  `IsPDSuperpopulation.integral_superpopFirstPickFreq_cond_eq`,
  `IsPDSuperpopulation.integral_orderedSpeciesFreq_cond_sampleFinpartition_pd`,
  `IsPDSuperpopulation.exactGoodTuring_eq_bayesianSequential`,
  `IsPDSuperpopulation.exactGoodTuring_eq_cond_orderedSpeciesFreq`,
  `IsGibbsSuperpopulation.integral_superpopFirstPickFreq_cond_pd_eq_via_gibbs`,
  `IsPDSuperpopulation.exactGoodTuring_johnson_case`,
  `IsPDSuperpopulation.exactGoodTuring_jeffreys_case`.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology Finset

namespace Papers.arxiv_1901_09665

/-! ### 1. Species-rearrangement invariance and first-count non-vanishing -/

/-- Any measurable sequence $Q$ obtained almost everywhere by permuting the species indices of a
random discrete distribution $P$ is itself a random discrete distribution. -/
theorem IsRandomDiscreteDist.of_species_perm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (hQ : Measurable Q)
    (hperm : ∀ᵐ ω ∂μ, ∃ σ : Equiv.Perm ℕ, ∀ i, Q ω i = P ω (σ i)) :
    IsRandomDiscreteDist μ Q := by
  rw [isRandomDiscreteDist_def]
  refine ⟨hP.isProbabilityMeasure, hQ, ?_⟩
  filter_upwards [hP.ae_nonneg, hP.ae_hasSum, hperm] with ω h0 h1 ⟨σ, hσ⟩
  have hQ_eq : Q ω = P ω ∘ σ := funext hσ
  exact ⟨fun i ↦ hσ i ▸ h0 (σ i), hQ_eq ▸ (Equiv.hasSum_iff σ).mpr h1⟩

private lemma kingmanEPPF_eq_zero_of_exists_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → ℕ → ℝ)
    {k : ℕ} {m : Fin k → ℕ} (j₀ : Fin k) (hj₀ : m j₀ = 0) :
    kingmanEPPF μ P m = 0 := by
  rw [kingmanEPPF_def]
  let F : (Fin k ↪ ℕ) → ℝ := fun f ↦ ∫ ω, (∏ j : Fin k, P ω (f j) ^ m j) ∂μ
  change ∑' f : Fin k ↪ ℕ, F f = 0
  by_cases hsum : Summable F
  · suffices hF0 : ∀ f, F f = 0 by simp [hF0]
    intro f₀
    let M : ℕ := (Finset.univ.image f₀).sup id + 1
    have hM_notMem : ∀ r (j : Fin k), f₀ j ≠ M + r := by
      intro r j hEq
      have hle : f₀ j ≤ (Finset.univ.image f₀).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem f₀ (Finset.mem_univ j))
      omega
    let φ : ℕ → (Fin k ↪ ℕ) := fun r ↦
      { toFun := fun j ↦ if j = j₀ then M + r else f₀ j
        inj' := by
          intro a b hab
          by_cases ha : a = j₀ <;> by_cases hb : b = j₀
          · exact ha.trans hb.symm
          · simp only [ha, hb, ↓reduceIte] at hab
            exact absurd hab.symm (hM_notMem r b)
          · simp only [ha, hb, ↓reduceIte] at hab
            exact absurd hab (hM_notMem r a)
          · simp only [ha, hb, ↓reduceIte] at hab
            exact f₀.injective hab }
    have hφ_apply : ∀ r j, φ r j = if j = j₀ then M + r else f₀ j := fun _ _ ↦ rfl
    have hφ_inj : Function.Injective φ := by
      intro r₁ r₂ hr
      have hval : φ r₁ j₀ = φ r₂ j₀ := DFunLike.congr_fun hr j₀
      rw [hφ_apply, hφ_apply, ite_eq_left rfl, ite_eq_left rfl] at hval
      omega
    have hF_const : ∀ r : ℕ, F (φ r) = F f₀ := by
      intro r
      dsimp only [F]
      congr 1 with ω
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj; simp [hj₀]
      · rw [hφ_apply, ite_eq_right hj]
    have hsum_const : Summable (fun _ : ℕ ↦ F f₀) :=
      (hsum.comp_injective hφ_inj).congr hF_const
    have hadd := hsum_const.tsum_eq_zero_add
    linarith
  · exact tsum_eq_zero_of_not_summable hsum

/-- **Species-rearrangement invariance of Kingman's EPPF**: if $Q_\omega$ is almost surely a
permutation of the species weights $P_\omega$ (for instance, any random rearrangement of the ranked
atoms $(P_i^\downarrow)$), then `kingmanEPPF μ Q m = kingmanEPPF μ P m` for every multiplicity
tuple $m$. -/
theorem kingmanEPPF_congr_species_perm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (hQ : Measurable Q)
    (hperm : ∀ᵐ ω ∂μ, ∃ σ : Equiv.Perm ℕ, ∀ i, Q ω i = P ω (σ i))
    {k : ℕ} (m : Fin k → ℕ) :
    kingmanEPPF μ Q m = kingmanEPPF μ P m := by
  by_cases hm : ∀ j, 1 ≤ m j
  · have hQd : IsRandomDiscreteDist μ Q := hP.of_species_perm hQ hperm
    rw [hQd.kingmanEPPF_eq_integral_tsum hm, hP.kingmanEPPF_eq_integral_tsum hm]
    refine integral_congr_ae ?_
    filter_upwards [hperm] with ω ⟨σ, hσ⟩
    let e : (Fin k ↪ ℕ) ≃ (Fin k ↪ ℕ) :=
      { toFun := fun f ↦ f.trans σ.toEmbedding
        invFun := fun g ↦ g.trans σ.symm.toEmbedding
        left_inv := fun f ↦ by ext j; simp
        right_inv := fun g ↦ by ext j; simp }
    have hterm : ∀ f : Fin k ↪ ℕ,
        (∏ j : Fin k, Q ω (f j) ^ m j) = ∏ j : Fin k, P ω (e f j) ^ m j := by
      intro f
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [e, hσ (f j)]
    simp_rw [hterm]
    exact e.tsum_eq fun g ↦ ∏ j : Fin k, P ω (g j) ^ m j
  · push Not at hm
    obtain ⟨j₀, hj₀⟩ := hm
    have hj₀0 : m j₀ = 0 := Nat.lt_one_iff.mp hj₀
    rw [kingmanEPPF_eq_zero_of_exists_eq_zero μ Q j₀ hj₀0,
      kingmanEPPF_eq_zero_of_exists_eq_zero μ P j₀ hj₀0]

/-- Under a random discrete superpopulation, the first-pick conditioning event $\{N_{1,n} = l\}$ has
nonzero probability if and only if the expected frequency count $\mathbb{E}[C_{l,n}]$ is nonzero. -/
theorem IsRandomDiscreteDist.measure_superpopFirstCount_ne_zero_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n l : ℕ} (hn : 0 < n) :
    superpopJointMeasure μ P n {z | superpopFirstCount hn z.2 = l} ≠ 0 ↔
      ∫ z, (superpopFreqCount l z.2 : ℝ) ∂superpopJointMeasure μ P n ≠ 0 := by
  let ν := superpopJointMeasure μ P n
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  have hm_C : Measurable fun z : Ω × (Fin n → ℕ) ↦ (superpopFreqCount l z.2 : ℝ) :=
    (measurable_of_countable (fun x : Fin n → ℕ ↦ (superpopFreqCount l x : ℝ))).comp
      measurable_snd
  have hint_C : Integrable (fun z : Ω × (Fin n → ℕ) ↦ (superpopFreqCount l z.2 : ℝ)) ν := by
    refine Integrable.of_bound hm_C.aestronglyMeasurable n ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast superpopFreqCount_le l z.2
  constructor
  · intro hcond
    let E : Set (Ω × (Fin n → ℕ)) := {z | superpopFirstCount hn z.2 = l}
    have hE_meas : MeasurableSet E := by
      have heq : E = Prod.snd ⁻¹' {x : Fin n → ℕ | superpopFirstCount hn x = l} := rfl
      rw [heq]
      exact measurable_snd MeasurableSet.of_discrete
    have hpos_real : 0 < ν.real E := ENNReal.toReal_pos hcond (measure_ne_top ν E)
    have hle1 : ν.real E ≤ ∫ z in E, (superpopFreqCount l z.2 : ℝ) ∂ν := by
      have hconst : ν.real E = ∫ _ in E, (1 : ℝ) ∂ν := by simp
      rw [hconst]
      refine setIntegral_mono_on integrableOn_const hint_C.integrableOn hE_meas fun z hz ↦ ?_
      have hz' : superpopAbundance z.2 (z.2 ⟨0, hn⟩) = l := by
        simpa [E, superpopFirstCount_def] using hz
      have h1 : 1 ≤ superpopFreqCount l z.2 := by
        rw [superpopFreqCount_def]
        exact Finset.card_pos.mpr ⟨z.2 ⟨0, hn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem z.2 (Finset.mem_univ _), hz'⟩⟩
      exact_mod_cast h1
    have hle2 : ∫ z in E, (superpopFreqCount l z.2 : ℝ) ∂ν ≤
        ∫ z, (superpopFreqCount l z.2 : ℝ) ∂ν :=
      setIntegral_le_integral hint_C (ae_of_all _ fun z ↦ Nat.cast_nonneg _)
    exact (lt_of_lt_of_le hpos_real (hle1.trans hle2)).ne'
  · intro hInt hzero
    apply hInt
    let S : Fin n → Set (Fin n → ℕ) := fun i ↦ {x : Fin n → ℕ | superpopAbundance x (x i) = l}
    have hSi_zero : ∀ i : Fin n, ν (Prod.snd ⁻¹' S i) = 0 := by
      intro i
      let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ i
      let e : (Fin n → ℕ) ≃ (Fin n → ℕ) :=
        { toFun := fun y ↦ y ∘ τ
          invFun := fun y ↦ y ∘ τ
          left_inv := fun y ↦ by ext r; simp [τ]
          right_inv := fun y ↦ by ext r; simp [τ] }
      have habund_eq : ∀ (y : Fin n → ℕ) (k : ℕ),
          superpopAbundance (e y) k = superpopAbundance y k := by
        intro y k
        rw [superpopAbundance_def, superpopAbundance_def]
        refine Finset.card_bij (fun r _ ↦ τ r) ?_ ?_ ?_
        · intro r hr
          simpa [e] using hr
        · intro r₁ _ r₂ _ hEq
          exact τ.injective hEq
        · intro r hr
          refine ⟨τ.symm r, ?_, τ.apply_symm_apply r⟩
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [e] using hr.2
      have hreal_eq : ν.real (Prod.snd ⁻¹' S i) = ν.real (Prod.snd ⁻¹' S ⟨0, hn⟩) := by
        rw [hP.superpopJointMeasure_real_preimage_snd (S i),
          hP.superpopJointMeasure_real_preimage_snd (S ⟨0, hn⟩)]
        congr 1 with ω
        rw [← e.tsum_eq]
        congr 1 with y
        have hmem_iff : e y ∈ S i ↔ y ∈ S ⟨0, hn⟩ := by
          change superpopAbundance (e y) (e y i) = l ↔ superpopAbundance y (y ⟨0, hn⟩) = l
          have hei : e y i = y ⟨0, hn⟩ := by simp [e, τ]
          rw [hei, habund_eq]
        have hprod_eq : (∏ r : Fin n, P ω (e y r)) = ∏ r : Fin n, P ω (y r) :=
          Fintype.prod_equiv τ (fun r ↦ P ω (e y r)) (fun r ↦ P ω (y r)) (fun _ ↦ rfl)
        by_cases hy : y ∈ S ⟨0, hn⟩
        · rw [Set.indicator_of_mem (hmem_iff.mpr hy), Set.indicator_of_mem hy, hprod_eq]
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hy), Set.indicator_of_notMem hy]
      have hS0 : Prod.snd ⁻¹' S ⟨0, hn⟩ =
          {z : Ω × (Fin n → ℕ) | superpopFirstCount hn z.2 = l} := by
        ext z
        simp [S, superpopFirstCount_def]
      have hreal0 : ν.real (Prod.snd ⁻¹' S i) = 0 := by
        rw [hreal_eq, hS0, measureReal_def, hzero, ENNReal.toReal_zero]
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
      exact hreal0.resolve_right (measure_ne_top ν _)
    have hunion_zero : ν (⋃ i : Fin n, Prod.snd ⁻¹' S i) = 0 :=
      measure_iUnion_null hSi_zero
    have hae_zero : (fun z : Ω × (Fin n → ℕ) ↦ (superpopFreqCount l z.2 : ℝ)) =ᵐ[ν] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hunion_zero
      have hpos : 0 < #{j ∈ Finset.univ.image z.2 | superpopAbundance z.2 j = l} := by
        rw [← superpopFreqCount_def]
        by_contra! hle0
        have hC0 : superpopFreqCount l z.2 = 0 := Nat.le_zero.mp hle0
        apply hz
        change (superpopFreqCount l z.2 : ℝ) = 0
        exact mod_cast hC0
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter, Finset.mem_image] at hj
      rcases hj with ⟨⟨i, _, rfl⟩, hab⟩
      have hiS : z ∈ Prod.snd ⁻¹' S i := by
        change superpopAbundance z.2 (z.2 i) = l
        rw [superpopAbundance_def]
        simpa [superpopAbundance_def] using hab
      exact Set.mem_iUnion.mpr ⟨i, hiS⟩
    rw [integral_congr_ae hae_zero, Pi.zero_def, integral_zero]

/-! ### 2. Gibbs-type superpopulations, exact Good–Turing, and sequential BNP estimator -/

/-- A random discrete superpopulation `(μ, P)` is of Gibbs type with parameters `(α, V)` if
`IsRandomDiscreteDist μ P`, `IsGibbsWeights α V`, and for every sample size `n ≥ 1`, the induced
sample partition law coincides with `gibbsEPPF α V`:
`(superpopJointMeasure μ P n).real {z | sampleFinpartition z.2 = π} = gibbsEPPF α V π`. -/
structure IsGibbsSuperpopulation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) (α : ℝ) (V : ℕ → ℕ → ℝ) : Prop where
  isRandomDiscreteDist : IsRandomDiscreteDist μ P
  isGibbsWeights : IsGibbsWeights α V
  measureReal_sampleFinpartition_eq :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (π : Finpartition (Finset.univ : Finset (Fin n))),
      (superpopJointMeasure μ P n).real {z | sampleFinpartition z.2 = π} = gibbsEPPF α V π

theorem isGibbsSuperpopulation_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) (α : ℝ) (V : ℕ → ℕ → ℝ) :
    IsGibbsSuperpopulation μ P α V ↔
      IsRandomDiscreteDist μ P ∧ IsGibbsWeights α V ∧
        ∀ (n : ℕ) (_hn : 1 ≤ n) (π : Finpartition (Finset.univ : Finset (Fin n))),
          (superpopJointMeasure μ P n).real {z | sampleFinpartition z.2 = π} =
            gibbsEPPF α V π :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Almost-everywhere permutation of the species weights preserves `IsGibbsSuperpopulation`. -/
theorem IsGibbsSuperpopulation.of_species_perm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    (hQ : Measurable Q)
    (hperm : ∀ᵐ ω ∂μ, ∃ σ : Equiv.Perm ℕ, ∀ i, Q ω i = P ω (σ i)) :
    IsGibbsSuperpopulation μ Q α V := by
  have hQd := hG.isRandomDiscreteDist.of_species_perm hQ hperm
  refine ⟨hQd, hG.isGibbsWeights, fun n hn π ↦ ?_⟩
  rw [hQd.measureReal_sampleFinpartition_eq_kingmanEPPF π,
    kingmanEPPF_congr_species_perm hG.isRandomDiscreteDist hQ hperm,
    ← hG.isRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF π,
    hG.measureReal_sampleFinpartition_eq n hn π]

private lemma IsGibbsSuperpopulation.integral_snd_eq_sum_gibbsEPPF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ℕ) → ℝ)
    (F : Finpartition (Finset.univ : Finset (Fin n)) → ℝ)
    (hfF : ∀ x : Fin n → ℕ, f x = F (sampleFinpartition x)) :
    ∫ z, f z.2 ∂superpopJointMeasure μ P n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin n)), gibbsEPPF α V π * F π := by
  let _ := hG.isRandomDiscreteDist.isProbabilityMeasure_superpopJointMeasure n
  have hmeas_fib : ∀ π : Finpartition (Finset.univ : Finset (Fin n)),
      MeasurableSet {z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π} := by
    intro π
    have heq : {z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π} =
        Prod.snd ⁻¹' {x : Fin n → ℕ | sampleFinpartition x = π} := rfl
    rw [heq]
    exact measurable_snd MeasurableSet.of_discrete
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Finpartition (Finset.univ : Finset (Fin n))))
      fun π ↦ {z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π} := by
    intro π₁ _ π₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2
    exact hne (h1.symm.trans h2)
  have huniv :
      (⋃ π : Finpartition (Finset.univ : Finset (Fin n)),
        {z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π}) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨sampleFinpartition z.2, rfl⟩
  have hint : Integrable (fun z : Ω × (Fin n → ℕ) ↦ f z.2) (superpopJointMeasure μ P n) := by
    have hm : Measurable fun z : Ω × (Fin n → ℕ) ↦ f z.2 :=
      (measurable_of_countable f).comp measurable_snd
    refine Integrable.of_bound hm.aestronglyMeasurable
      (∑ π : Finpartition (Finset.univ : Finset (Fin n)), ‖F π‖) ?_
    filter_upwards with z
    rw [hfF z.2]
    exact Finset.single_le_sum (fun π _ ↦ norm_nonneg (F π)) (Finset.mem_univ _)
  have hpart_int :
      ∫ z, f z.2 ∂superpopJointMeasure μ P n =
        ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
          ∫ z in {z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π},
            f z.2 ∂superpopJointMeasure μ P n := by
    rw [← setIntegral_univ (μ := superpopJointMeasure μ P n) (f := fun z ↦ f z.2), ← huniv]
    exact integral_iUnion_fintype (fun π ↦ hmeas_fib π)
      (fun π₁ π₂ hne ↦ hdisj (Set.mem_univ π₁) (Set.mem_univ π₂) hne)
      (fun _ ↦ hint.integrableOn)
  rw [hpart_int]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hconst : Set.EqOn (fun z : Ω × (Fin n → ℕ) ↦ f z.2) (fun _ ↦ F π)
      {z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π} := by
    intro z hz
    change f z.2 = F π
    rw [hfF z.2, hz]
  rw [setIntegral_congr_fun (hmeas_fib π) hconst, setIntegral_const, smul_eq_mul,
    hG.measureReal_sampleFinpartition_eq n hn π, mul_comm]

/-- In a Gibbs-type superpopulation, the $r$-th falling factorial moment of the abundance-count
statistic $C_{l,n}$ ($1 \le n$, $1 \le l$, $r l \le n$) equals
$\frac{n!\, [(1 - \alpha)_{l - 1}]^r}{(l!)^r (n - l r)!}
  \sum_{m = 0}^{n - r l} V_{n, m + r} S_{n - r l, m}^{-1, -\alpha}$. -/
theorem IsGibbsSuperpopulation.integral_superpopFreqCount_descFactorial_eq_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n l r : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hrl : r * l ≤ n) :
    ∫ z, ((superpopFreqCount l z.2).descFactorial r : ℝ) ∂superpopJointMeasure μ P n =
      ((n.factorial : ℝ) * (((ascPochhammer ℝ (l - 1)).eval (1 - α)) ^ r) /
          (((l.factorial : ℝ) ^ r) * ((n - l * r).factorial : ℝ))) *
        ∑ m ∈ Finset.range (n - r * l + 1),
          V n (m + r) * genStirlingNegOne α (n - r * l) m := by
  rw [hG.integral_snd_eq_sum_gibbsEPPF hn
    (fun x ↦ ((superpopFreqCount l x).descFactorial r : ℝ))
    (fun π ↦ ((partitionBlockSizeCount l π).descFactorial r : ℝ))
    (fun x ↦ by rw [← card_filter_parts_sampleFinpartition x hl, partitionBlockSizeCount_def])]
  simpa using sum_gibbsEPPF_mul_descFactorial_partitionBlockSizeCount α V
    (Finset.univ : Finset (Fin n)) hl (by simpa using hrl)

/-- In a Gibbs-type superpopulation, the expected number of species of abundance $l$
($1 \le l \le n$) equals
$\mathbb{E}[C_{l,n}] = \binom{n}{l} (1 - \alpha)_{l - 1}
  \sum_{m = 0}^{n - l} V_{n, m + 1} S_{n - l, m}^{-1, -\alpha}$. -/
theorem IsGibbsSuperpopulation.integral_superpopFreqCount_eq_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∫ z, (superpopFreqCount l z.2 : ℝ) ∂superpopJointMeasure μ P n =
      (n.choose l : ℝ) * (ascPochhammer ℝ (l - 1)).eval (1 - α) *
        ∑ m ∈ Finset.range (n - l + 1), V n (m + 1) * genStirlingNegOne α (n - l) m := by
  rw [hG.integral_snd_eq_sum_gibbsEPPF (le_trans hl hln)
    (fun x ↦ (superpopFreqCount l x : ℝ))
    (fun π ↦ (partitionBlockSizeCount l π : ℝ))
    (fun x ↦ by rw [← card_filter_parts_sampleFinpartition x hl, partitionBlockSizeCount_def])]
  simpa using sum_gibbsEPPF_mul_partitionBlockSizeCount α V (Finset.univ : Finset (Fin n)) hl
    (by simpa using hln)

/-- In a Gibbs-type superpopulation with sample size $n \ge 1$, the expected number of distinct
species equals $\sum_{l=1}^n \mathbb{E}_{\alpha, V}[C_{l,n}]$. -/
theorem IsGibbsSuperpopulation.integral_superpopDistinctSpecies_eq_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ z, (superpopDistinctSpecies z.2 : ℝ) ∂superpopJointMeasure μ P n =
      ∑ l ∈ Finset.Icc 1 n,
        (n.choose l : ℝ) * (ascPochhammer ℝ (l - 1)).eval (1 - α) *
          ∑ m ∈ Finset.range (n - l + 1), V n (m + 1) * genStirlingNegOne α (n - l) m := by
  rw [hG.integral_snd_eq_sum_gibbsEPPF hn
    (fun x ↦ (superpopDistinctSpecies x : ℝ))
    (fun π ↦ (π.parts.card : ℝ))
    (fun x ↦ by rw [parts_card_sampleFinpartition])]
  simpa using sum_gibbsEPPF_mul_parts_card α V (Finset.univ : Finset (Fin n))

/-- In a Gibbs-type superpopulation, the conditioning event $\{N_{1,n} = l\}$ ($1 \le l \le n$) has
nonzero measure if and only if the Stirling-weighted Gibbs denominator
$\sum_{m=0}^{n - l} V_{n, m+1} S_{n-l, m}^{-1, -\alpha}$ is nonzero. -/
theorem IsGibbsSuperpopulation.measure_superpopFirstCount_ne_zero_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    superpopJointMeasure μ P n
      {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
      0 ↔
    ∑ m ∈ Finset.range (n - l + 1), V n (m + 1) * genStirlingNegOne α (n - l) m ≠ 0 := by
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)
  rw [hG.isRandomDiscreteDist.measure_superpopFirstCount_ne_zero_iff hn,
    hG.integral_superpopFreqCount_eq_gibbs hl hln]
  have hc : (n.choose l : ℝ) * (ascPochhammer ℝ (l - 1)).eval (1 - α) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hln).ne')
      (ascPochhammer_pos (l - 1) (1 - α) (by linarith [hG.isGibbsWeights.lt_one])).ne'
  exact mul_ne_zero_iff_left hc

/-- Whenever the first-pick conditioning event $\{N_{1,n} = l\}$ ($1 \le l \le n$) has nonzero
probability in a Gibbs-type superpopulation, the Stirling-weighted Gibbs denominator
$\sum_{m=0}^{n - l} V_{n, m+1} S_{n-l, m}^{-1, -\alpha}$ is automatically nonzero. -/
theorem IsGibbsSuperpopulation.sum_gibbsWeights_genStirlingNegOne_ne_zero_of_firstCount_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (hcond : superpopJointMeasure μ P n
      {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
      0) :
    ∑ m ∈ Finset.range (n - l + 1), V n (m + 1) * genStirlingNegOne α (n - l) m ≠ 0 :=
  (hG.measure_superpopFirstCount_ne_zero_iff hl hln).mp hcond

/-- **Exact Good–Turing estimator for a general Gibbs-type superpopulation**: for $1 \le l \le n$
with nonzero conditioning event probability,
$\mathbb{E}_{\alpha, V}[\tilde{P}_1 \mid N_{1,n} = l] =
  (l - \alpha) \frac{\sum_{m=0}^{n - l} V_{n+1, m+1} S_{n-l, m}^{-1, -\alpha}}
                    {\sum_{m=0}^{n - l} V_{n, m+1} S_{n-l, m}^{-1, -\alpha}}$. -/
theorem IsGibbsSuperpopulation.integral_superpopFirstPickFreq_cond_eq_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (hcond : superpopJointMeasure μ P n
      {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
      0) :
    ∫ z, superpopFirstPickFreq P (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      ((l : ℝ) - α) *
        (∑ m ∈ Finset.range (n - l + 1),
          V (n + 1) (m + 1) * genStirlingNegOne α (n - l) m) /
        (∑ m ∈ Finset.range (n - l + 1),
          V n (m + 1) * genStirlingNegOne α (n - l) m) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)
  have hdenom :=
    hG.sum_gibbsWeights_genStirlingNegOne_ne_zero_of_firstCount_ne_zero hl hln hcond
  rw [hG.isRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_freqCount_ratio hn hcond,
    hG.integral_superpopFreqCount_eq_gibbs (by omega : 1 ≤ l + 1) (by omega : l + 1 ≤ n + 1),
    hG.integral_superpopFreqCount_eq_gibbs hl hln]
  simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
  rw [mul_div_assoc']
  exact gibbsGoodTuringCombinatorialRatio hG.isGibbsWeights.lt_one V hl hln hdenom

/-- Sample size positivity implied by the existence of a block index $r < |\pi|$. -/
theorem pos_of_lt_parts_card {n r : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hr : r < π.parts.card) : 0 < n :=
  Nat.zero_lt_of_lt (π.nonempty_of_mem_parts (orderedPartsEquiv π ⟨r, hr⟩).2).choose.2

private def finpartitionMapEmb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) {S : Finset α} (π : Finpartition S) : Finpartition (S.map e) where
  parts := π.parts.map ⟨fun B ↦ B.map e, fun _ _ h ↦ Finset.map_inj.mp h⟩
  supIndep := Set.PairwiseDisjoint.supIndep fun C₁ hC₁ C₂ hC₂ hne ↦ by
    rcases Finset.mem_map.mp hC₁ with ⟨B₁, hB₁, rfl⟩
    rcases Finset.mem_map.mp hC₂ with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (Finset.map e) h)
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp hy₂ with ⟨x₂, hx₂, heq⟩
    obtain rfl := e.injective heq
    exact Finset.disjoint_left.mp (π.disjoint hB₁ hB₂ hBne) hx₁ hx₂
  sup_parts := by
    ext y
    rw [Finset.mem_sup, Finset.mem_map]
    constructor
    · rintro ⟨_, hC, hy⟩
      rcases Finset.mem_map.mp hC with ⟨B, hB, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, π.subset hB hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨B, hB, hxB⟩ := π.exists_mem hx
      exact ⟨B.map e, Finset.mem_map.mpr ⟨B, hB, rfl⟩, Finset.mem_map_of_mem e hxB⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_map]
    rintro ⟨B, hB, hEq⟩
    have hemp : B.map e = ∅ := hEq
    exact π.empty_notMem_parts (Finset.map_eq_empty.mp hemp ▸ hB)

private lemma kingmanEPPF_congr_equiv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (m : Fin k₂ → ℕ) :
    kingmanEPPF μ P (m ∘ e) = kingmanEPPF μ P m := by
  rw [kingmanEPPF_def, kingmanEPPF_def]
  let embEquiv : (Fin k₁ ↪ ℕ) ≃ (Fin k₂ ↪ ℕ) :=
    { toFun := fun f ↦ e.symm.toEmbedding.trans f
      invFun := fun g ↦ e.toEmbedding.trans g
      left_inv := fun f ↦ by ext j; simp
      right_inv := fun g ↦ by ext j; simp }
  rw [← embEquiv.tsum_eq]
  congr 1 with f
  congr 1 with ω
  exact Fintype.prod_equiv e (fun j ↦ P ω (f j) ^ (m ∘ e) j)
    (fun j ↦ P ω (embEquiv f j) ^ m j) (fun j ↦ by simp [embEquiv])

/-- In a Gibbs-type superpopulation with sample size $n \ge 1$, a sample partition $\pi$ has
nonzero probability if and only if the Gibbs weight $V_{n, |\pi|}$ is nonzero. -/
theorem IsGibbsSuperpopulation.measure_sampleFinpartition_ne_zero_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n : ℕ} (hn : 1 ≤ n) (π : Finpartition (Finset.univ : Finset (Fin n))) :
    superpopJointMeasure μ P n {z | sampleFinpartition z.2 = π} ≠ 0 ↔
      V n π.parts.card ≠ 0 := by
  let ν := superpopJointMeasure μ P n
  let _ := hG.isRandomDiscreteDist.isProbabilityMeasure_superpopJointMeasure n
  have hreal_iff : ν {z | sampleFinpartition z.2 = π} ≠ 0 ↔
      ν.real {z | sampleFinpartition z.2 = π} ≠ 0 := by
    rw [measureReal_def, not_iff_not, ENNReal.toReal_eq_zero_iff]
    exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (measure_ne_top ν _)⟩
  rw [hreal_iff, hG.measureReal_sampleFinpartition_eq n hn π, gibbsEPPF_def,
    Finset.card_univ, Fintype.card_fin]
  have hprod_ne : (∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α)) ≠ 0 :=
    (Finset.prod_pos fun B _ ↦
      ascPochhammer_pos (B.card - 1) (1 - α) (by linarith [hG.isGibbsWeights.lt_one])).ne'
  exact mul_ne_zero_iff_right hprod_ne

/-- Unnormalized set-integral formula on a sample partition fiber `{z | sampleFinpartition z.2 = π}`
for the $(r + 1)$-th ordered species frequency $\tilde{P}_{r+1}$ in a Gibbs-type superpopulation. -/
theorem IsGibbsSuperpopulation.setIntegral_orderedSpeciesFreq_sampleFinpartition
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {r : ℕ} (hr : r < π.parts.card) :
    ∫ z in {z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π},
        orderedSpeciesFreq P z.1 z.2 r ∂superpopJointMeasure μ P n =
      V (n + 1) π.parts.card * (((orderedPartsEquiv π ⟨r, hr⟩).1.card : ℝ) - α) *
        ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α) := by
  rw [hG.isRandomDiscreteDist.setIntegral_orderedSpeciesFreq_sampleFinpartition π hr]
  let S_map : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
  let π_map : Finpartition S_map := finpartitionMapEmb Fin.castSuccEmb π
  have ha : Fin.last n ∉ S_map := by
    simp only [S_map, Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
    rintro ⟨i, hi⟩
    exact (Fin.castSucc_lt_last i).ne hi
  let B_r := orderedPartsEquiv π ⟨r, hr⟩
  have hB_r : B_r.1.map Fin.castSuccEmb ∈ π_map.parts :=
    Finset.mem_map.mpr ⟨B_r.1, B_r.2, rfl⟩
  have huniv_eq : insert (Fin.last n) S_map = (Finset.univ : Finset (Fin (n + 1))) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [S_map]
    · intro j
      simp [S_map]
  let π_ins := finpartitionInsertBlock π_map ha hB_r
  let π_ext : Finpartition (Finset.univ : Finset (Fin (n + 1))) := π_ins.copy huniv_eq
  have hparts_ext : π_ext.parts = π_ins.parts := rfl
  have hcard_map : π_map.parts.card = π.parts.card := Finset.card_map _
  have hcard_ext : π_ext.parts.card = π.parts.card := by
    rw [hparts_ext, card_parts_finpartitionInsertBlock, hcard_map]
  let ψ : Fin π.parts.card → ↥π_ext.parts := fun j ↦
    if hj : j = ⟨r, hr⟩ then
      ⟨insert (Fin.last n) ((orderedPartsEquiv π j).1.map Fin.castSuccEmb), by
        rw [hparts_ext, finpartitionInsertBlock_parts, hj]
        exact Finset.mem_insert_self _ _⟩
    else
      ⟨(orderedPartsEquiv π j).1.map Fin.castSuccEmb, by
        rw [hparts_ext, finpartitionInsertBlock_parts]
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
        · intro heq
          have hjB := Finset.map_inj.mp heq
          exact hj ((orderedPartsEquiv π).injective (Subtype.ext hjB))
        · exact Finset.mem_map.mpr ⟨(orderedPartsEquiv π j).1, (orderedPartsEquiv π j).2, rfl⟩⟩
  have hpre : ∀ j : Fin π.parts.card,
      (ψ j).1.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn =
        (orderedPartsEquiv π j).1 := by
    intro j
    ext i
    simp only [ψ]
    split_ifs with hj
    · simp [(Fin.castSucc_lt_last i).ne]
    · simp
  have hψ_inj : Function.Injective ψ := by
    intro j₁ j₂ hEq
    have h1 := hpre j₁
    rw [hEq, hpre j₂] at h1
    exact (orderedPartsEquiv π).injective (Subtype.ext h1.symm)
  have hψ_bij : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hψ_inj, ?_⟩
    rw [Fintype.card_fin, Fintype.card_coe, hcard_ext]
  let e_idx : Fin π.parts.card ≃ Fin π_ext.parts.card :=
    (Equiv.ofBijective ψ hψ_bij).trans (orderedPartsEquiv π_ext).symm
  have hm_eq : (fun j : Fin π.parts.card ↦
      (orderedPartsEquiv π j).1.card + if j = ⟨r, hr⟩ then 1 else 0) =
      (fun j' : Fin π_ext.parts.card ↦ (orderedPartsEquiv π_ext j').1.card) ∘ e_idx := by
    ext j
    simp only [Function.comp_apply, e_idx, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.ofBijective_apply, ψ]
    split_ifs with hj
    · have hnot : Fin.last n ∉ (orderedPartsEquiv π j).1.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        rintro ⟨i, _, hi⟩
        exact (Fin.castSucc_lt_last i).ne hi
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
    · rw [Finset.card_map, add_zero]
  rw [hm_eq, kingmanEPPF_congr_equiv μ P e_idx,
    ← hG.isRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF π_ext,
    hG.measureReal_sampleFinpartition_eq (n + 1) (Nat.succ_pos n) π_ext,
    gibbsEPPF_def, Finset.card_univ, Fintype.card_fin, hcard_ext, hparts_ext]
  have hprod_map :
      (∏ C ∈ π_map.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α)) =
        ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α) := by
    change (∏ C ∈ π.parts.map ⟨fun B ↦ B.map Fin.castSuccEmb, fun _ _ h ↦ Finset.map_inj.mp h⟩,
      (ascPochhammer ℝ (C.card - 1)).eval (1 - α)) = _
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    change (ascPochhammer ℝ ((B.map Fin.castSuccEmb).card - 1)).eval (1 - α) = _
    rw [Finset.card_map]
  have hnot_ins : insert (Fin.last n) (B_r.1.map Fin.castSuccEmb) ∉
      π_map.parts.erase (B_r.1.map Fin.castSuccEmb) := by
    intro hmem
    have hmem' := Finset.mem_of_mem_erase hmem
    have hsub := π_map.subset hmem'
    exact ha (hsub (Finset.mem_insert_self _ _))
  have ha_notB : Fin.last n ∉ B_r.1.map Fin.castSuccEmb :=
    fun h ↦ ha (π_map.subset hB_r h)
  have hBr_pos : 1 ≤ B_r.1.card := (π.nonempty_of_mem_parts B_r.2).card_pos
  have hparts_ins : π_ins.parts =
      insert (insert (Fin.last n) (B_r.1.map Fin.castSuccEmb))
        (π_map.parts.erase (B_r.1.map Fin.castSuccEmb)) :=
    finpartitionInsertBlock_parts π_map ha hB_r
  rw [hparts_ins, Finset.prod_insert hnot_ins, Finset.card_insert_of_notMem ha_notB,
    Finset.card_map, Nat.add_sub_cancel]
  have hcard_Br : B_r.1.card = B_r.1.card - 1 + 1 := (Nat.sub_add_cancel hBr_pos).symm
  conv_lhs => rw [hcard_Br, ascPochhammer_succ_eval]
  have hcast : 1 - α + ((B_r.1.card - 1 : ℕ) : ℝ) = (B_r.1.card : ℝ) - α := by
    rw [Nat.cast_sub hBr_pos, Nat.cast_one]; ring
  have herase_prod :
      (ascPochhammer ℝ (B_r.1.card - 1)).eval (1 - α) *
          (∏ C ∈ π_map.parts.erase (B_r.1.map Fin.castSuccEmb),
            (ascPochhammer ℝ (C.card - 1)).eval (1 - α)) =
        ∏ C ∈ π_map.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α) := by
    have hcard_eq : (B_r.1.map Fin.castSuccEmb).card = B_r.1.card := Finset.card_map _
    rw [← hcard_eq]
    exact Finset.mul_prod_erase π_map.parts
      (fun C ↦ (ascPochhammer ℝ (C.card - 1)).eval (1 - α)) hB_r
  rw [hcast, ← hprod_map, ← herase_prod]
  ring

/-- **Modern Bayesian nonparametric sequential estimator in conditional-expectation form**:
in a Gibbs-type superpopulation `(μ, P)` of parameters `(α, V)`, conditioning on the full sample
partition event `{z | sampleFinpartition z.2 = π}` (when $V_{n, |\pi|} \ne 0$) yields
$\mathbb{E}_{\alpha, V}[\tilde{P}_{r+1} \mid \Pi_n = \pi] =
  (|\pi_{r+1}| - \alpha) \frac{V_{n+1, |\pi|}}{V_{n, |\pi|}}$. -/
theorem IsGibbsSuperpopulation.integral_orderedSpeciesFreq_cond_sampleFinpartition
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {r : ℕ} (hr : r < π.parts.card) (hV_ne : V n π.parts.card ≠ 0) :
    ∫ z, orderedSpeciesFreq P z.1 z.2 r
        ∂((superpopJointMeasure μ P n)[|{z | sampleFinpartition z.2 = π}]) =
      (((orderedPartsEquiv π ⟨r, hr⟩).1.card : ℝ) - α) *
        (V (n + 1) π.parts.card / V n π.parts.card) := by
  have hn : 1 ≤ n := pos_of_lt_parts_card hr
  rw [ProbabilityTheory.cond, integral_smul_measure,
    hG.setIntegral_orderedSpeciesFreq_sampleFinpartition π hr,
    ENNReal.toReal_inv, ← measureReal_def,
    hG.measureReal_sampleFinpartition_eq n hn π,
    gibbsEPPF_def, Finset.card_univ, Fintype.card_fin, smul_eq_mul, inv_mul_eq_div]
  have hprod_ne : (∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α)) ≠ 0 :=
    (Finset.prod_pos fun B _ ↦
      ascPochhammer_pos (B.card - 1) (1 - α) (by linarith [hG.isGibbsWeights.lt_one])).ne'
  field_simp [hV_ne, hprod_ne]

/-- Equivalence between the partition-conditioned posterior expectation of $\tilde{P}_{r+1}$ and
`gibbsOldSpeciesProb`. -/
theorem IsGibbsSuperpopulation.integral_orderedSpeciesFreq_cond_sampleFinpartition_eq_oldSpeciesProb
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {α : ℝ} {V : ℕ → ℕ → ℝ} (hG : IsGibbsSuperpopulation μ P α V)
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {r : ℕ} (hr : r < π.parts.card) (hV_ne : V n π.parts.card ≠ 0) :
    ∫ z, orderedSpeciesFreq P z.1 z.2 r
        ∂((superpopJointMeasure μ P n)[|{z | sampleFinpartition z.2 = π}]) =
      gibbsOldSpeciesProb α V n π.parts.card (orderedPartsEquiv π ⟨r, hr⟩).1.card := by
  rw [hG.integral_orderedSpeciesFreq_cond_sampleFinpartition π hr hV_ne, gibbsOldSpeciesProb_def]
  ring

/-! ### 3. Two-parameter Poisson–Dirichlet superpopulation and Beta structural theorem -/

/-- A random discrete superpopulation `(μ, P)` follows the two-parameter Poisson–Dirichlet model
$\mathrm{PD}(\alpha, \theta)$ if `IsPDParameter α θ`,
`IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ)`, and its structural distribution on $(0, 1)$
is $\mathrm{Beta}(1 - \alpha, \theta + \alpha)$:
`structuralMeasure μ P = betaMeasure (1 - α) (θ + α)`. -/
structure IsPDSuperpopulation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) (α θ : ℝ) : Prop where
  isPDParameter : IsPDParameter α θ
  isGibbsSuperpopulation : IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ)
  structuralMeasure_eq_betaMeasure : structuralMeasure μ P = betaMeasure (1 - α) (θ + α)

theorem isPDSuperpopulation_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) (α θ : ℝ) :
    IsPDSuperpopulation μ P α θ ↔
      IsPDParameter α θ ∧ IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ) ∧
        structuralMeasure μ P = betaMeasure (1 - α) (θ + α) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- When `structuralMeasure μ P = betaMeasure (1 - α) (θ + α)` under `IsPDParameter α θ`, the
second Beta shape parameter `θ + α` is strictly positive whenever either $0 \le \alpha < 1$
and $\theta > -\alpha$, or $\alpha < 0$ and $\theta = |\alpha| s$ with $s \ge 2$ (when $s = 1$,
$\theta + \alpha = 0$ and the structural distribution degenerates to a Dirac mass at $1$). -/
theorem IsPDParameter.beta_params_pos {α θ : ℝ} (h : IsPDParameter α θ)
    (h_ne_one : ∀ s : ℕ, α < 0 → θ = |α| * (s : ℝ) → 2 ≤ s) :
    0 < 1 - α ∧ 0 < θ + α := by
  refine ⟨sub_pos.mpr h.lt_one, ?_⟩
  rcases isPDParameter_iff α θ |>.mp h with ⟨_, _, hθ⟩ | ⟨hα, s, _, rfl⟩
  · linarith
  · have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h_ne_one s hα rfl
    rw [abs_of_neg hα]
    nlinarith

private lemma betaMeasure_zero_right (a : ℝ) : betaMeasure a 0 = 0 := by
  have h : betaPDF a 0 = 0 := by
    ext x
    simp [betaPDF, betaPDFReal, ProbabilityTheory.beta]
  rw [betaMeasure, h, withDensity_zero]

/-- Every `IsPDSuperpopulation` automatically satisfies $0 < \theta + \alpha$: since
`structuralMeasure μ P` is a probability measure, `betaMeasure (1 - α) (θ + α)` cannot be the
zero measure `betaMeasure (1 - α) 0`, ruling out the degenerate $s = 1$ point mass when
$\alpha < 0$. -/
theorem IsPDSuperpopulation.theta_add_alpha_pos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDSuperpopulation μ P α θ) :
    0 < θ + α := by
  let _ := hPD.isGibbsSuperpopulation.isRandomDiscreteDist.isProbabilityMeasure_structuralMeasure
  have hne : betaMeasure (1 - α) (θ + α) ≠ 0 :=
    hPD.structuralMeasure_eq_betaMeasure ▸ IsProbabilityMeasure.ne_zero (structuralMeasure μ P)
  rcases isPDParameter_iff α θ |>.mp hPD.isPDParameter with ⟨_, _, hθ⟩ | ⟨hα, s, hs, rfl⟩
  · linarith
  · rcases eq_or_lt_of_le hs with rfl | hs2
    · exfalso
      have hz : |α| * ((1 : ℕ) : ℝ) + α = 0 := by
        rw [abs_of_neg hα, Nat.cast_one]; ring
      exact hne (hz ▸ betaMeasure_zero_right (1 - α))
    · have hs2' : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      rw [abs_of_neg hα]
      nlinarith

/-- In the negative-discount regime $\alpha < 0$ with $\theta = |\alpha| s$, any
`IsPDSuperpopulation` automatically has simplex dimension $s \ge 2$. -/
theorem IsPDSuperpopulation.two_le_of_neg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ} {s : ℕ}
    (hPD : IsPDSuperpopulation μ P α (|α| * (s : ℝ))) (hα : α < 0) :
    2 ≤ s := by
  have hb := hPD.theta_add_alpha_pos
  rw [abs_of_neg hα] at hb
  have hs_gt : (1 : ℝ) < (s : ℝ) := by nlinarith
  exact_mod_cast hs_gt

/-- Under any `IsPDSuperpopulation`, the Good–Turing conditioning event $\{N_{1,n} = l\}$ has
strictly positive probability (hence nonzero measure) for every $1 \le l \le n$. -/
theorem IsPDSuperpopulation.firstCount_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDSuperpopulation μ P α θ) {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    superpopJointMeasure μ P n
      {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
      0 := by
  rw [hPD.isGibbsSuperpopulation.measure_superpopFirstCount_ne_zero_iff hl hln,
    sum_pdGibbsWeight_mul_genStirlingNegOne]
  exact div_ne_zero
    (ascPochhammer_pos (n - l) (θ + α) hPD.theta_add_alpha_pos).ne'
    (hPD.isPDParameter.eval_ascPochhammer_theta_add_one_pos (n - 1)).ne'

/-- Moment ratio identity for the structural distribution
$\mathrm{Beta}(1 - \alpha, \theta + \alpha)$: for $0 < 1 - \alpha$, $0 < \theta + \alpha$, and
$1 \le l \le n$,
$\frac{\int q^l (1 - q)^{n - l}\,d\mathrm{Beta}(1 - \alpha, \theta + \alpha)}
     {\int q^{l-1} (1 - q)^{n - l}\,d\mathrm{Beta}(1 - \alpha, \theta + \alpha)} =
  \frac{l - \alpha}{\theta + n}$. -/
theorem integral_betaMeasure_pd_ratio {α θ : ℝ} (ha : 0 < 1 - α) (hb : 0 < θ + α)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    (∫ q, q ^ l * (1 - q) ^ (n - l) ∂betaMeasure (1 - α) (θ + α)) /
        (∫ q, q ^ (l - 1) * (1 - q) ^ (n - l) ∂betaMeasure (1 - α) (θ + α)) =
      ((l : ℝ) - α) / (θ + (n : ℝ)) := by
  have hconv : ∀ (k r : ℕ),
      ∫ q, q ^ k * (1 - q) ^ r ∂betaMeasure (1 - α) (θ + α) =
        beta (1 - α + (k : ℝ)) (θ + α + (r : ℝ)) / beta (1 - α) (θ + α) := by
    intro k r
    have heq : (fun q : ℝ ↦ q ^ k * (1 - q) ^ r) =
        fun q : ℝ ↦ q ^ (k : ℝ) * (1 - q) ^ (r : ℝ) := by
      ext q; rw [Real.rpow_natCast, Real.rpow_natCast]
    rw [heq, integral_rpow_mul_one_sub_rpow_betaMeasure ha hb
      (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k))
      (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg r))]
  rw [hconv l (n - l), hconv (l - 1) (n - l)]
  have hbeta0 : beta (1 - α) (θ + α) ≠ 0 := (beta_pos ha hb).ne'
  rw [div_div_div_cancel_right₀ hbeta0]
  rw [beta, beta]
  have hA : 0 < 1 - α + ((l - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
  have hB : 0 < θ + α + ((n - l : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _)
  have hSum : 0 < 1 - α + ((l - 1 : ℕ) : ℝ) + (θ + α + ((n - l : ℕ) : ℝ)) := add_pos hA hB
  have h1 : 1 - α + (l : ℝ) = (1 - α + ((l - 1 : ℕ) : ℝ)) + 1 := by
    rw [Nat.cast_sub hl, Nat.cast_one]; ring
  have hsum_val : 1 - α + ((l - 1 : ℕ) : ℝ) + (θ + α + ((n - l : ℕ) : ℝ)) = θ + (n : ℝ) := by
    rw [Nat.cast_sub hl, Nat.cast_sub hln, Nat.cast_one]; ring
  have hA_val : 1 - α + ((l - 1 : ℕ) : ℝ) = (l : ℝ) - α := by
    rw [Nat.cast_sub hl, Nat.cast_one]; ring
  rw [h1]
  have hsum_comm : 1 - α + ((l - 1 : ℕ) : ℝ) + 1 + (θ + α + ((n - l : ℕ) : ℝ)) =
      (1 - α + ((l - 1 : ℕ) : ℝ) + (θ + α + ((n - l : ℕ) : ℝ))) + 1 := by ring
  rw [hsum_comm, Real.Gamma_add_one hA.ne', Real.Gamma_add_one hSum.ne']
  have hgA : Real.Gamma (1 - α + ((l - 1 : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
  have hgB : Real.Gamma (θ + α + ((n - l : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hB).ne'
  have hgSum : Real.Gamma (1 - α + ((l - 1 : ℕ) : ℝ) + (θ + α + ((n - l : ℕ) : ℝ))) ≠ 0 :=
    (Real.Gamma_pos_of_pos hSum).ne'
  have hSum_ne : 1 - α + ((l - 1 : ℕ) : ℝ) + (θ + α + ((n - l : ℕ) : ℝ)) ≠ 0 := hSum.ne'
  field_simp [hgA, hgB, hgSum, hSum_ne]
  rw [hsum_val]
  have hθn : θ + (n : ℝ) ≠ 0 := by linarith [hsum_val ▸ hSum]
  field_simp [hθn]
  rw [hA_val]

/-- **Exact Good–Turing estimator for the two-parameter Poisson–Dirichlet superpopulation**:
for any `IsPDSuperpopulation μ P α θ` and any multiplicity $1 \le l \le n$,
$\mathbb{E}_{\alpha, \theta}[\tilde{P}_1 \mid N_{1,n} = l] = \frac{l - \alpha}{\theta + n}$. -/
theorem IsPDSuperpopulation.integral_superpopFirstPickFreq_cond_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDSuperpopulation μ P α θ)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∫ z, superpopFirstPickFreq P (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      ((l : ℝ) - α) / (θ + (n : ℝ)) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)
  have hgt := hPD.isGibbsSuperpopulation.isRandomDiscreteDist
  rw [hgt.integral_superpopFirstPickFreq_cond_eq_structural_ratio hn
      (hPD.firstCount_ne_zero hl hln),
    hPD.structuralMeasure_eq_betaMeasure]
  exact integral_betaMeasure_pd_ratio (sub_pos.mpr hPD.isPDParameter.lt_one)
    hPD.theta_add_alpha_pos hl hln

/-- **Sequential Bayesian nonparametric posterior expectation under $\mathrm{PD}(\alpha, \theta)$**:
conditioning on any sample partition $\pi$ of `Fin n` with non-vanishing weight
`pdGibbsWeight α θ n π.parts.card ≠ 0` yields
$\mathbb{E}_{\alpha, \theta}[\tilde{P}_{r+1} \mid \Pi_n = \pi] =
  \frac{|\pi_{r+1}| - \alpha}{\theta + n}$. -/
theorem IsPDSuperpopulation.integral_orderedSpeciesFreq_cond_sampleFinpartition_pd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDSuperpopulation μ P α θ)
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (hV_ne : pdGibbsWeight α θ n π.parts.card ≠ 0)
    {r : ℕ} (hr : r < π.parts.card) :
    ∫ z, orderedSpeciesFreq P z.1 z.2 r
        ∂((superpopJointMeasure μ P n)[|{z | sampleFinpartition z.2 = π}]) =
      (((orderedPartsEquiv π ⟨r, hr⟩).1.card : ℝ) - α) / (θ + (n : ℝ)) := by
  have hn : 1 ≤ n := pos_of_lt_parts_card hr
  have hθ : -1 < θ := by linarith [hPD.isPDParameter.theta_add_one_pos]
  let hG := hPD.isGibbsSuperpopulation
  rw [hG.integral_orderedSpeciesFreq_cond_sampleFinpartition_eq_oldSpeciesProb π hr hV_ne,
    gibbsOldSpeciesProb_pdGibbsWeight hθ hn _ hV_ne]

/-- **Characterization agreement theorem (sequential prediction form)**: for any two-parameter
Poisson–Dirichlet superpopulation `IsPDSuperpopulation μ P α θ`, any block count $k$ with
non-vanishing weight `pdGibbsWeight α θ n k ≠ 0`, and any multiplicity $1 \le l \le n$, the exact
Good–Turing posterior expectation $\mathbb{E}_{\alpha, \theta}[\tilde{P}_1 \mid N_{1,n} = l]$
agrees identically with `gibbsOldSpeciesProb α (pdGibbsWeight α θ) n k l`: both equal
$(l - \alpha) / (\theta + n)$. -/
theorem IsPDSuperpopulation.exactGoodTuring_eq_bayesianSequential
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDSuperpopulation μ P α θ)
    {n k l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (hV_ne : pdGibbsWeight α θ n k ≠ 0) :
    ∫ z, superpopFirstPickFreq P (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      gibbsOldSpeciesProb α (pdGibbsWeight α θ) n k l := by
  have hn : 1 ≤ n := le_trans hl hln
  have hθ : -1 < θ := by linarith [hPD.isPDParameter.theta_add_one_pos]
  rw [hPD.integral_superpopFirstPickFreq_cond_eq hl hln,
    gibbsOldSpeciesProb_pdGibbsWeight hθ hn l hV_ne]

/-- **Characterization agreement theorem (full conditional-expectation form)**: for any
two-parameter Poisson–Dirichlet superpopulation `IsPDSuperpopulation μ P α θ`, any sample partition
$\pi$ of `Fin n` with non-vanishing weight `pdGibbsWeight α θ n π.parts.card ≠ 0`, and any ordered
block index $r < |\pi|$ of multiplicity $l = |\pi_{r+1}|$, the exact Good–Turing conditional
expectation $\mathbb{E}_{\alpha, \theta}[\tilde{P}_1 \mid N_{1,n} = l]$ under partial information
agrees identically with the modern Bayesian nonparametric conditional expectation
$\mathbb{E}_{\alpha, \theta}[\tilde{P}_{r+1} \mid \Pi_n = \pi]$ given the full sample partition. -/
theorem IsPDSuperpopulation.exactGoodTuring_eq_cond_orderedSpeciesFreq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDSuperpopulation μ P α θ)
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (hV_ne : pdGibbsWeight α θ n π.parts.card ≠ 0)
    {r : ℕ} (hr : r < π.parts.card) :
    ∫ z, superpopFirstPickFreq P (pos_of_lt_parts_card hr) z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
          (pos_of_lt_parts_card hr) z.2 = (orderedPartsEquiv π ⟨r, hr⟩).1.card}]) =
      ∫ z, orderedSpeciesFreq P z.1 z.2 r
        ∂((superpopJointMeasure μ P n)[|{z | sampleFinpartition z.2 = π}]) := by
  let l := (orderedPartsEquiv π ⟨r, hr⟩).1.card
  have hl : 1 ≤ l := (π.nonempty_of_mem_parts (orderedPartsEquiv π ⟨r, hr⟩).2).card_pos
  have hln : l ≤ n :=
    (Finset.card_le_univ (orderedPartsEquiv π ⟨r, hr⟩).1).trans_eq (Fintype.card_fin n)
  have hlhs := hPD.integral_superpopFirstPickFreq_cond_eq hl hln
  have hrhs := hPD.integral_orderedSpeciesFreq_cond_sampleFinpartition_pd π hV_ne hr
  exact hlhs.trans hrhs.symm

/-- **Alternative Gibbs-sum verification of the $\mathrm{PD}(\alpha, \theta)$ Good–Turing formula**:
evaluating the general Gibbs Good–Turing formula at `V = pdGibbsWeight α θ` directly yields
$(l - \alpha) / (\theta + n)$ whenever $\{N_{1,n} = l\}$ has nonzero probability (without requiring
`structuralMeasure μ P = betaMeasure (1 - α) (θ + α)`). -/
theorem IsGibbsSuperpopulation.integral_superpopFirstPickFreq_cond_pd_eq_via_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDParameter α θ)
    (hG : IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ))
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (hcond : superpopJointMeasure μ P n
      {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
      0) :
    ∫ z, superpopFirstPickFreq P (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      ((l : ℝ) - α) / (θ + (n : ℝ)) := by
  have hn : 1 ≤ n := le_trans hl hln
  have hθ : -1 < θ := by linarith [hPD.theta_add_one_pos]
  have hdenom :=
    hG.sum_gibbsWeights_genStirlingNegOne_ne_zero_of_firstCount_ne_zero hl hln hcond
  have hpoch_ne : (ascPochhammer ℝ (n - l)).eval (θ + α) ≠ 0 := by
    rw [sum_pdGibbsWeight_mul_genStirlingNegOne, div_ne_zero_iff] at hdenom
    exact hdenom.1
  rw [hG.integral_superpopFirstPickFreq_cond_eq_gibbs hl hln hcond, mul_div_assoc]
  rw [sum_pdGibbsWeight_succ_div_eq hθ hn (n - l) hpoch_ne]
  ring

/-- **Johnson (1932) symmetric Dirichlet estimator**: for $\alpha < 0$ and $\theta = |\alpha| s$ on
the finite-dimensional simplex, the exact Good–Turing estimator reduces to
$(l + |\alpha|) / (n + |\alpha| s)$. -/
theorem IsPDSuperpopulation.exactGoodTuring_johnson_case
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ}
    (hα : α < 0) {s : ℕ}
    (hPD : IsPDSuperpopulation μ P α (|α| * (s : ℝ)))
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∫ z, superpopFirstPickFreq P (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      ((l : ℝ) + |α|) / ((n : ℝ) + |α| * (s : ℝ)) := by
  rw [hPD.integral_superpopFirstPickFreq_cond_eq hl hln, abs_of_neg hα]
  congr 1; ring

/-- **Jeffreys (1948) uniform Dirichlet estimator**: specializing Johnson's model to $\alpha = -1$
and $\theta = s$ yields $(l + 1) / (n + s)$. -/
theorem IsPDSuperpopulation.exactGoodTuring_jeffreys_case
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {s : ℕ}
    (hPD : IsPDSuperpopulation μ P (-1) (s : ℝ))
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∫ z, superpopFirstPickFreq P (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      ((l : ℝ) + 1) / ((n : ℝ) + (s : ℝ)) := by
  rw [hPD.integral_superpopFirstPickFreq_cond_eq hl hln]
  congr 1
  · ring
  · ring

end Papers.arxiv_1901_09665
