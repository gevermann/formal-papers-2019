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

public import Papers.arxiv_1906_00066.Consistency
public import Papers.arxiv_1906_00066.PrimalOptimalityAux

/-!
# Primal Consistency Localization, Assumption 8, and Lemmas 16–17

This module formalizes the dual-ball localization events, Assumption 8 (`ass:rhatL1convProb`),
Lemma 16 (`lem:primalConsistency1`), and Lemma 17 (`lem:primalConsistency2`) from
`arXiv:1906.00066v3` / JMLR 22 (2021) (`20-1143.tex:714-720, 858-883, 2045-2234`) under
`P_r.prod (Measure.infinitePi fun _ ↦ P)` for a pre-trained or sample-split score estimator `rHat`.

## Main declarations

- `Papers.arxiv_1906_00066.RhatL1ConvProb`: Assumption 8 (`ass:rhatL1convProb`).
- `Papers.arxiv_1906_00066.lem_KL_L1_rhatL1ConvProb`: Assumption 7 implies Assumption 8 (via
  `Papers.arxiv_1906_00066.lem_KL_L1` in `ChernoffAndKL.lean`).
- `Papers.arxiv_1906_00066.binaryCrossEntropy_rStar_sub_rStar_eq`,
  `Papers.arxiv_1906_00066.abs_binaryCrossEntropy_rStar_sub_rStar_le_barD`,
  `Papers.arxiv_1906_00066.abs_integral_binaryCrossEntropy_rStar_sub_rStar_le`,
  `Papers.arxiv_1906_00066.lem_primalConsistency1`: Lemma 16 (`lem:primalConsistency1`).
- `Papers.arxiv_1906_00066.abs_integral_binaryCrossEntropy_mspHat_sub_true_le`,
  `Papers.arxiv_1906_00066.abs_integral_binaryCrossEntropy_geoHat_sub_true_le`,
  `Papers.arxiv_1906_00066.lem_primalConsistency2_msp`,
  `Papers.arxiv_1906_00066.lem_primalConsistency2_geo`: Lemma 17 (`lem:primalConsistency2`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### Localization & Convergence-in-Measure Helpers -/
section ConvergenceHelpers

/-- Nonemptiness of `Set.univ` under a probability measure. -/
lemma nonempty_univ_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : (Set.univ : Set Ω).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hu : P Set.univ = 0 := by rw [h, measure_empty]
  simp at hu

/-- Pulling `TendstoInMeasure` back along the first projection of `P_r × P^ℕ`. -/
lemma tendstoInMeasure_comp_fst {Ω Ω_r α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_r] [PseudoMetricSpace α] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) {f : ℕ → Ω_r → α} {g : Ω_r → α}
    (hf : TendstoInMeasure P_r f atTop g) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ f n p.1) atTop (fun p ↦ g p.1) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf ε hε)
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {p : Ω_r × (ℕ → Ω) | ε ≤ dist (f n p.1) (g p.1)} =
      {ω_r : Ω_r | ε ≤ dist (f n ω_r) (g ω_r)} ×ˢ (Set.univ : Set (ℕ → Ω)) := by
    ext p; simp
  rw [hsub, Measure.prod_prod, measure_univ, mul_one]

/-- Eventwise squeeze for convergence in measure to `0` on high-probability events `E n`. -/
lemma tendstoInMeasure_zero_of_ball_event {Ω_m : Type*} [MeasurableSpace Ω_m]
    (μ : Measure Ω_m) {E : ℕ → Set Ω_m}
    (hE : Tendsto (fun n ↦ μ (E n)ᶜ) atTop (𝓝 0)) {F g : ℕ → Ω_m → ℝ}
    (hF_le : ∀ n p, p ∈ E n → |F n p| ≤ g n p)
    (hg : TendstoInMeasure μ g atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ F atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hE.add (hg ε hε)) (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {p : Ω_m | ε ≤ ‖F n p - 0‖} ⊆ (E n)ᶜ ∪ {x : Ω_m | ε ≤ |g n x|} := by
    intro p hp
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_union,
      Set.mem_compl_iff] at hp ⊢
    by_cases hpE : p ∈ E n
    · right
      have hle := hF_le n p hpE
      exact (hp.trans hle).trans (le_abs_self _)
    · left; exact hpE
  have hun : μ ((E n)ᶜ ∪ {x : Ω_m | ε ≤ |g n x|}) ≤
      μ (E n)ᶜ + μ {x : Ω_m | ε ≤ |g n x|} := measure_union_le _ _
  exact (measure_mono hsub).trans hun

/-- Absolute-value squeeze for convergence in measure to `0`. -/
lemma tendstoInMeasure_zero_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : ℕ → α → ℝ} (hle : ∀ n x, |f n x| ≤ g n x)
    (hg : TendstoInMeasure μ g atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ f atTop (fun _ ↦ 0) :=
  tendstoInMeasure_zero_of_ball_event μ (E := fun _ ↦ Set.univ) (by simp)
    (fun n x _ ↦ hle n x) hg

/-- Measurability of `rStar (μ ω) (rVal ω)` for `rVal ω ∈ [0, 1]`. -/
lemma measurable_rStar_comp {Ω : Type*} [MeasurableSpace Ω] {μ rVal : Ω → ℝ}
    (hμ : Measurable μ) (hr : Measurable rVal) (hr_mem : ∀ ω, rVal ω ∈ Icc 0 1) :
    Measurable (fun ω ↦ rStar (μ ω) (rVal ω)) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ rStar p.1 (clamp01 p.2)
  have hg_cont : Continuous g :=
    continuousOn_rStar.comp_continuous
      (continuous_fst.prodMk (continuous_clamp01.comp continuous_snd))
      fun p ↦ ⟨trivial, clamp01_mem_Icc p.2⟩
  have heq : (fun ω ↦ rStar (μ ω) (rVal ω)) = fun ω ↦ g (μ ω, rVal ω) := by
    ext ω; dsimp [g]; rw [clamp01_eq_self (hr_mem ω)]
  rw [heq]
  exact hg_cont.measurable.comp (hμ.prodMk hr)

/-- Measurability of `∑ a, lam a * mspEmpiricalFeatureKnownA pA (A ω) a`. -/
lemma measurable_sum_mul_mspKnownA {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜]
    [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {A : Ω → 𝒜} (hA : Measurable A) (lam : 𝒜 → ℝ) (pA : 𝒜 → ℝ) :
    Measurable (fun ω ↦ ∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a) := by
  have heq : (fun ω ↦ ∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a) =
      fun ω ↦ ∑ a₀ : 𝒜, if A ω = a₀ then
        ∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA a₀ a else 0 := by
    ext ω; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun a₀ _ ↦
    Measurable.ite (hA (measurableSet_singleton a₀)) measurable_const measurable_const

/-- Measurability of `∑ ay, lam ay * geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (rVal (X ω)) ay`
when `pY` and `pAGivenY` are nowhere zero. -/
lemma measurable_sum_mul_geoKnownA {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    (lam : 𝒜 × Fin 2 → ℝ) (pY : Fin 2 → ℝ) (pAGivenY : 𝒜 → Fin 2 → ℝ)
    (hpY : ∀ y, pY y ≠ 0) (hpAGivenY : ∀ a y, pAGivenY a y ≠ 0)
    {rVal : 𝒳 → ℝ} (hrVal : Measurable rVal) :
    Measurable (fun ω ↦ ∑ ay : 𝒜 × Fin 2,
      lam ay * geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (rVal (X ω)) ay) := by
  have heq : (fun ω ↦ ∑ ay : 𝒜 × Fin 2,
        lam ay * geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (rVal (X ω)) ay) =
      fun ω ↦ ∑ y : Fin 2, ((if y = 1 then rVal (X ω) else 1 - rVal (X ω)) / pY y) *
        ((∑ a₀ : 𝒜, if A ω = a₀ then lam (a₀, y) / pAGivenY a₀ y else 0) -
          ∑ a : 𝒜, lam (a, y)) := by
    ext ω
    rw [sum_mul_geoEmpiricalFeatureKnownA pY pAGivenY hpY hpAGivenY lam (A ω) (rVal (X ω))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ Measurable.mul ?_ ?_
  · refine Measurable.div_const ?_ _
    by_cases hy : y = 1
    · simp only [hy, ↓reduceIte]
      exact hrVal.comp hX
    · simp only [hy, ↓reduceIte]
      exact measurable_const.sub (hrVal.comp hX)
  · exact (Finset.measurable_sum Finset.univ fun a₀ _ ↦
      Measurable.ite (hA (measurableSet_singleton a₀)) measurable_const measurable_const).sub
      measurable_const

/-- Uniform $\ell_1$-ball bound for MSP multipliers `∑ a, lam a * f(A, a)`. -/
lemma abs_sum_mul_mspKnownA_le_ball {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {R δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {pA : 𝒜 → ℝ}
    (hpA : ∀ a, pA a ∈ Icc δ 1) {lam : 𝒜 → ℝ} (hlam : lam ∈ l1ClosedBall R) (aTrue : 𝒜) :
    |∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA aTrue a| ≤ R / δ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  have hle : ∑ a : 𝒜, |lam a| * |mspEmpiricalFeatureKnownA pA aTrue a| ≤
      ∑ a : 𝒜, |lam a| * (1 / δ) :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (abs_mspEmpiricalFeatureKnownA_le_inv hδ hδ1 hpA aTrue a)
        (abs_nonneg _)
  exact (hle.trans ((Finset.sum_mul _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right ((mem_l1ClosedBall_iff R lam).mp hlam)
      (one_div_nonneg.mpr hδ.le)))).trans_eq (by ring)

/-- Uniform $\ell_1$-ball bound for GEO multipliers `∑ ay, lam ay * f(A, r, ay)`. -/
lemma abs_sum_mul_geoKnownA_le_ball {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {R δ : ℝ} (hδ : 0 < δ) {pAY : 𝒜 → Fin 2 → ℝ} (hpAY : ∀ a y, pAY a y ∈ Icc δ 1)
    {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R) (aTrue : 𝒜) {rVal : ℝ}
    (hrVal : rVal ∈ Icc 0 1) :
    |∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pAY a y)
        (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y) aTrue rVal ay| ≤ R / δ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  have hle : ∑ ay : 𝒜 × Fin 2, |lam ay| *
        |geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pAY a y)
          (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y) aTrue rVal ay| ≤
      ∑ ay : 𝒜 × Fin 2, |lam ay| * (1 / δ) :=
    Finset.sum_le_sum fun ay _ ↦
      mul_le_mul_of_nonneg_left (abs_geoEmpiricalFeatureKnownA_le_inv hδ hpAY aTrue hrVal ay)
        (abs_nonneg _)
  exact (hle.trans ((Finset.sum_mul _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right ((mem_l1ClosedBall_iff R lam).mp hlam)
      (one_div_nonneg.mpr hδ.le)))).trans_eq (by ring)

/-- High-probability localization of MSP empirical dual minimizers into
`l1ClosedBall (log 2 / ε + 1)`. -/
lemma tendstoInMeasure_mspBall_event {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_r] [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 → ℝ} (hlamStar : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar) :
    Tendsto (fun n ↦ (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      {p : Ω_r × (ℕ → Ω) | lamHat n p ∈ l1ClosedBall (Real.log 2 / ε + 1)}ᶜ) atTop (𝓝 0) := by
  have hA_pos : ∀ a : 𝒜, 0 < P.real {ω | A ω = a} := fun a ↦ hδ.trans_le (hA_ge a)
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have hδ1 : δ ≤ 1 :=
    (hA_ge (A ω₀)).trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  set R₀ : ℝ := Real.log 2 / ε
  set R₁ : ℝ := Real.log 2 / ε + 1
  have hR₀_nn : 0 ≤ R₀ := div_nonneg (Real.log_nonneg one_le_two) hε.le
  have hR₁_nn : 0 ≤ R₁ := by linarith
  have hR : R₀ < R₁ := lt_add_one R₀
  have hStar_mem : lamStar ∈ l1ClosedBall R₀ :=
    isMinOn_mspDualObj_mem_l1ClosedBall P hX hA hA_pos hr_meas hr_mem hε hlamStar
  have hS := tendstoInMeasure_sSup_mspEmpiricalDualObj_sub_mspDualObj P P_r hX hA hattr hA_eq
    hr_meas hr_mem hrHat_meas hrHat_mem ε hR₁_nn hδ hδ1 hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv
  rw [tendstoInMeasure_iff_norm] at hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hS (ε / 2) (half_pos hε)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun p hp ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hp ⊢
  set S : ℝ := sSup ((fun lam : 𝒜 → ℝ ↦
    |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
      mspDualObj P X A r ε lam|) '' l1ClosedBall R₁)
  have hS_nn : 0 ≤ S := Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _
  rw [abs_of_nonneg hS_nn]
  by_contra! hlt
  have hconv : ConvexOn ℝ Set.univ (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε) :=
    convexOn_empiricalDualObj _ (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ hε.le
  have hbdd : BddAbove ((fun lam : 𝒜 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
        mspDualObj P X A r ε lam|) '' l1ClosedBall R₁) := by
    have hcont : Continuous (fun lam : 𝒜 → ℝ ↦
        |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
            (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
          mspDualObj P X A r ε lam|) :=
      ((continuous_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ ε).sub
        (continuous_mspDualObj P hX A hA_pos hr_meas hr_mem ε)).abs
    exact ((l1ClosedBall_isCompact R₁).image hcont).bddAbove
  have hboundary : ∀ lam : 𝒜 → ℝ, ∑ a : 𝒜, |lam a| = R₁ →
      mspDualObj P X A r ε lamStar + ε ≤ mspDualObj P X A r ε lam :=
    fun lam hsphere ↦ mspDualObj_sphere_ge P hX hA hA_pos hr_meas hr_mem hε hlamStar hsphere
  exact hp (isMinOn_unconstrained_mem_l1ClosedBall hconv hbdd hStar_mem hR hboundary hlt
    (hlamHat n p))

/-- High-probability localization of GEO empirical dual minimizers into
`l1ClosedBall (log 2 / ε + 1)`. -/
lemma tendstoInMeasure_geoBall_event {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_r] [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hpHatAY_tendsto : ∀ (a : 𝒜) (y : Fin 2),
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
        (fun n p ↦ pHatAY n p a y) atTop (fun _ ↦ P.real {ω | A ω = a ∧ Y ω = y}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, origScore P X Y (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 × Fin 2 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
        (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hlamStar : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar) :
    Tendsto (fun n ↦ (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      {p : Ω_r × (ℕ → Ω) | lamHat n p ∈ l1ClosedBall (Real.log 2 / ε + 1)}ᶜ) atTop (𝓝 0) := by
  have hAY_pos : ∀ (a : 𝒜) (y : Fin 2), 0 < P.real {ω | A ω = a ∧ Y ω = y} :=
    fun a y ↦ hδ.trans_le (hAY_ge a y)
  set R₀ : ℝ := Real.log 2 / ε
  set R₁ : ℝ := Real.log 2 / ε + 1
  have hR₀_nn : 0 ≤ R₀ := div_nonneg (Real.log_nonneg one_le_two) hε.le
  have hR₁_nn : 0 ≤ R₁ := by linarith
  have hR : R₀ < R₁ := lt_add_one R₀
  have hStar_mem : lamStar ∈ l1ClosedBall R₀ :=
    isMinOn_geoDualObj_mem_l1ClosedBall P hX hY hA hAY_pos
      (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hε hlamStar
  have hS := tendstoInMeasure_sSup_geoEmpiricalDualObj_sub_geoDualObj P P_r hX hY hA hattr hA_eq
    hrHat_meas hrHat_mem ε hR₁_nn hδ hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv
  rw [tendstoInMeasure_iff_norm] at hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hS (ε / 2) (half_pos hε)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun p hp ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hp ⊢
  set S : ℝ := sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
    |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
          (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
          (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
      geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R₁)
  have hS_nn : 0 ≤ S := Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _
  rw [abs_of_nonneg hS_nn]
  by_contra! hlt
  have hconv : ConvexOn ℝ Set.univ (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
        (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε) :=
    convexOn_empiricalDualObj _ (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ hε.le
  have hbdd : BddAbove ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
            (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
            (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
        geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R₁) := by
    have hcont : Continuous (fun lam : 𝒜 × Fin 2 → ℝ ↦
        |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
            (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
              (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
              (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
          geoDualObj P X Y A (origScore P X Y) ε lam|) :=
      ((continuous_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ ε).sub
        (continuous_geoDualObj P hX Y A hAY_pos (origScore_measurable P X Y)
          (origScore_mem_Icc P X Y) ε)).abs
    exact ((l1ClosedBall_isCompact R₁).image hcont).bddAbove
  have hboundary : ∀ lam : 𝒜 × Fin 2 → ℝ, ∑ ay : 𝒜 × Fin 2, |lam ay| = R₁ →
      geoDualObj P X Y A (origScore P X Y) ε lamStar + ε ≤
        geoDualObj P X Y A (origScore P X Y) ε lam :=
    fun lam hsphere ↦ geoDualObj_sphere_ge P hX hY hA hAY_pos
      (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hε hlamStar hsphere
  exact hp (isMinOn_unconstrained_mem_l1ClosedBall hconv hbdd hStar_mem hR hboundary hlt
    (hlamHat n p))

end ConvergenceHelpers

/-! ### Lemma 16 (`lem:primalConsistency1`, `20-1143.tex:872-877, 2052-2101`) -/
section Lemma16_PrimalConsistency1

/-- Pointwise cross-entropy identity in `lem:primalConsistency1` under absolute continuity
($\hat{r} = 0 \implies r = 0$ and $\hat{r} = 1 \implies r = 1$). -/
theorem binaryCrossEntropy_rStar_sub_rStar_eq {r rHat : ℝ} (hr : r ∈ Icc 0 1)
    (hrHat : rHat ∈ Icc 0 1) (h0 : rHat = 0 → r = 0) (h1 : rHat = 1 → r = 1) (μ : ℝ) :
    binaryCrossEntropy r (rStar μ rHat) - binaryCrossEntropy r (rStar μ r) =
      r * Real.log (rStar μ r / rStar μ rHat) +
        (1 - r) * Real.log ((1 - rStar μ r) / (1 - rStar μ rHat)) := by
  have h1s_pos : ∀ {q : ℝ}, q ∈ Ico 0 1 → 0 < 1 - rStar μ q := by
    intro q hq
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · rw [rStar_zero_right]
      split_ifs with hlt
      · have h1m : 1 - (1 + 1 / μ) = -1 / μ := by ring
        rw [h1m]
        exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
      · norm_num
    · exact sub_pos.mpr (rStar_mem_Ioo μ ⟨hq0, hq.2⟩).2
  have hs_pos : ∀ {q : ℝ}, q ∈ Ioc 0 1 → 0 < rStar μ q := by
    intro q hq
    rcases eq_or_lt_of_le hq.2 with rfl | hq1
    · rw [rStar_one_right]
      split_ifs with hgt
      · exact div_pos one_pos (by linarith)
      · norm_num
    · exact (rStar_mem_Ioo μ ⟨hq.1, hq1⟩).1
  rw [binaryCrossEntropy_def, binaryCrossEntropy_def]
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · have hrH1 : rHat < 1 := lt_of_le_of_ne hrHat.2 fun h ↦ by linarith [h1 h]
    have h1a : 0 < 1 - rStar μ 0 := h1s_pos ⟨le_rfl, zero_lt_one⟩
    have h1b : 0 < 1 - rStar μ rHat := h1s_pos ⟨hrHat.1, hrH1⟩
    simp only [neg_zero, zero_mul, sub_zero, zero_sub, one_mul, Real.log_div h1a.ne' h1b.ne']
    ring
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · have hrH0 : 0 < rHat := lt_of_le_of_ne hrHat.1 fun h ↦ by linarith [h0 h.symm]
      have ha : 0 < rStar μ 1 := hs_pos ⟨zero_lt_one, le_rfl⟩
      have hb : 0 < rStar μ rHat := hs_pos ⟨hrH0, hrHat.2⟩
      simp only [sub_self, zero_mul, sub_zero, Real.log_div ha.ne' hb.ne']
      ring
    · have hrH0 : 0 < rHat := lt_of_le_of_ne hrHat.1 fun h ↦ hr0.ne' (h0 h.symm)
      have hrH1 : rHat < 1 := lt_of_le_of_ne hrHat.2 fun h ↦ hr1.ne (h1 h)
      have ha := hs_pos ⟨hr0, hr1.le⟩
      have hb := hs_pos ⟨hrH0, hrH1.le⟩
      have h1a := h1s_pos ⟨hr0.le, hr1⟩
      have h1b := h1s_pos ⟨hrH0.le, hrH1⟩
      rw [Real.log_div ha.ne' hb.ne', Real.log_div h1a.ne' h1b.ne']
      ring

/-- Pointwise bound on `|H_b(r, r*(μ; r̂)) - H_b(r, r*(μ; r))|` by `barD r r̂`. -/
theorem abs_binaryCrossEntropy_rStar_sub_rStar_le_barD {r rHat : ℝ} (hr : r ∈ Icc 0 1)
    (hrHat : rHat ∈ Icc 0 1) (h0 : rHat = 0 → r = 0) (h1 : rHat = 1 → r = 1) (μ : ℝ) :
    |binaryCrossEntropy r (rStar μ rHat) - binaryCrossEntropy r (rStar μ r)| ≤ barD r rHat := by
  rw [binaryCrossEntropy_rStar_sub_rStar_eq hr hrHat h0 h1 μ]
  exact abs_sub_log_rStar_le_barD hr hrHat h0 h1 μ

private lemma measurable_binaryCrossEntropy_comp {Ω : Type*} [MeasurableSpace Ω]
    {p q : Ω → ℝ} (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun ω ↦ binaryCrossEntropy (p ω) (q ω)) := by
  have heq : (fun ω ↦ binaryCrossEntropy (p ω) (q ω)) =
      fun ω ↦ -p ω * Real.log (q ω) - (1 - p ω) * Real.log (1 - q ω) := by
    ext ω; exact binaryCrossEntropy_def (p ω) (q ω)
  rw [heq]
  exact (hp.neg.mul (Real.measurable_log.comp hq)).sub
    ((measurable_const.sub hp).mul (Real.measurable_log.comp (measurable_const.sub hq)))

/-- Integrability of `H_b(r(X), r*(μ; r(X)))` for bounded measurable `μ`. -/
theorem integrable_binaryCrossEntropy_rStar_true {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {μ : Ω → ℝ} (hμ_meas : Measurable μ) (hμ_bdd : ∃ M, ∀ ω, |μ ω| ≤ M) :
    Integrable (fun ω ↦ binaryCrossEntropy (r (X ω)) (rStar (μ ω) (r (X ω)))) P := by
  obtain ⟨M, hM⟩ := hμ_bdd
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM ω₀)
  have hmeas : Measurable (fun ω ↦ binaryCrossEntropy (r (X ω)) (rStar (μ ω) (r (X ω)))) :=
    measurable_binaryCrossEntropy_comp (hr_meas.comp hX)
      (measurable_rStar_comp hμ_meas (hr_meas.comp hX) fun ω ↦ hr_mem (X ω))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log 2 + 2 * M)
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have heq : binaryCrossEntropy (r (X ω)) (rStar (μ ω) (r (X ω))) =
      -dualSurrogate (μ ω) (r (X ω)) - μ ω * rStar (μ ω) (r (X ω)) := by
    rw [dualSurrogate_def]; ring
  rw [heq]
  have h1 := abs_dualSurrogate_le (μ ω) (hr_mem (X ω))
  have h2 : |μ ω * rStar (μ ω) (r (X ω))| ≤ M := by
    rw [abs_mul]
    have hrs := rStar_mem_Icc (μ ω) (hr_mem (X ω))
    have hle1 : |rStar (μ ω) (r (X ω))| ≤ 1 := abs_le.mpr ⟨by linarith [hrs.1], hrs.2⟩
    exact (mul_le_mul (hM ω) hle1 (abs_nonneg _) hM_nn).trans_eq (mul_one M)
  have htri : |-dualSurrogate (μ ω) (r (X ω)) - μ ω * rStar (μ ω) (r (X ω))| ≤
      |-dualSurrogate (μ ω) (r (X ω))| + |μ ω * rStar (μ ω) (r (X ω))| := abs_sub _ _
  have h1_neg : |-dualSurrogate (μ ω) (r (X ω))| ≤ Real.log 2 + |μ ω| := by
    simpa [abs_neg] using h1
  linarith [hM ω]

/-- Integrability of `H_b(r(X), r*(μ; r̂(X)))` under `Integrable (binaryKLDiv (r ∘ X) (r̂ ∘ X)) P`
and bounded measurable `μ`. -/
theorem integrable_binaryCrossEntropy_rStar_est {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {r rHat : 𝒳 → ℝ} (hr_meas : Measurable r) (hrHat_meas : Measurable rHat)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (hrHat_mem : ∀ x, rHat x ∈ Icc 0 1)
    (h_ac : ∀ x, (rHat x = 0 → r x = 0) ∧ (rHat x = 1 → r x = 1))
    (hkl_int : Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω))) P)
    {μ : Ω → ℝ} (hμ_meas : Measurable μ) (hμ_bdd : ∃ M, ∀ ω, |μ ω| ≤ M) :
    Integrable (fun ω ↦ binaryCrossEntropy (r (X ω)) (rStar (μ ω) (rHat (X ω)))) P := by
  have htrue := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem hμ_meas hμ_bdd
  have hdiff_meas : Measurable (fun ω ↦
      binaryCrossEntropy (r (X ω)) (rStar (μ ω) (rHat (X ω))) -
        binaryCrossEntropy (r (X ω)) (rStar (μ ω) (r (X ω)))) :=
    (measurable_binaryCrossEntropy_comp (hr_meas.comp hX)
      (measurable_rStar_comp hμ_meas (hrHat_meas.comp hX) fun ω ↦ hrHat_mem (X ω))).sub
      (measurable_binaryCrossEntropy_comp (hr_meas.comp hX)
        (measurable_rStar_comp hμ_meas (hr_meas.comp hX) fun ω ↦ hr_mem (X ω)))
  have hdiff_int : Integrable (fun ω ↦
      binaryCrossEntropy (r (X ω)) (rStar (μ ω) (rHat (X ω))) -
        binaryCrossEntropy (r (X ω)) (rStar (μ ω) (r (X ω)))) P := by
    refine Integrable.mono' (hkl_int.add (integrable_const (2 : ℝ)))
      hdiff_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_binaryCrossEntropy_rStar_sub_rStar_le_barD (hr_mem (X ω)) (hrHat_mem (X ω))
      (h_ac (X ω)).1 (h_ac (X ω)).2 (μ ω)).trans
      (lem_primalConsistency5 (hr_mem (X ω)) (hrHat_mem (X ω)) (h_ac (X ω)).1 (h_ac (X ω)).2)
  have heq : (fun ω ↦ binaryCrossEntropy (r (X ω)) (rStar (μ ω) (rHat (X ω)))) =
      fun ω ↦ (binaryCrossEntropy (r (X ω)) (rStar (μ ω) (rHat (X ω))) -
        binaryCrossEntropy (r (X ω)) (rStar (μ ω) (r (X ω)))) +
        binaryCrossEntropy (r (X ω)) (rStar (μ ω) (r (X ω))) := by
    ext ω; ring
  rw [heq]
  exact hdiff_int.add htrue

/-- Deterministic expectation bound in **Lemma 16 (`lem:primalConsistency1`)**:
`|\E[H_b(r(X), r*(\mu(X); \hat{r}(X)))] - \E[H_b(r(X), r*(\mu(X); r(X)))]|
  \le \E[\bar{D}(r(X) \Vert \hat{r}(X))]`. -/
theorem abs_integral_binaryCrossEntropy_rStar_sub_rStar_le {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {r rHat : 𝒳 → ℝ} (hr_meas : Measurable r) (hrHat_meas : Measurable rHat)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (hrHat_mem : ∀ x, rHat x ∈ Icc 0 1)
    (h_ac : ∀ x, (rHat x = 0 → r x = 0) ∧ (rHat x = 1 → r x = 1))
    (hkl_int : Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω))) P)
    {μ : Ω → ℝ} (hμ_meas : Measurable μ) (hμ_bdd : ∃ M, ∀ ω, |μ ω| ≤ M) :
    |(∫ ω, binaryCrossEntropy (r (X ω)) (rStar (μ ω) (rHat (X ω))) ∂P) -
        (∫ ω, binaryCrossEntropy (r (X ω)) (rStar (μ ω) (r (X ω))) ∂P)| ≤
      ∫ ω, barD (r (X ω)) (rHat (X ω)) ∂P := by
  have hest := integrable_binaryCrossEntropy_rStar_est P hX hr_meas hrHat_meas hr_mem hrHat_mem
    h_ac hkl_int hμ_meas hμ_bdd
  have htrue := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem hμ_meas hμ_bdd
  have hbar_meas : Measurable (fun ω ↦ barD (r (X ω)) (rHat (X ω))) :=
    measurable_barD.comp ((hr_meas.comp hX).prodMk (hrHat_meas.comp hX))
  have hbar_int : Integrable (fun ω ↦ barD (r (X ω)) (rHat (X ω))) P := by
    refine Integrable.mono' (hkl_int.add (integrable_const (2 : ℝ)))
      hbar_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (barD_nonneg (hr_mem (X ω)) _)]
    exact lem_primalConsistency5 (hr_mem (X ω)) (hrHat_mem (X ω)) (h_ac (X ω)).1 (h_ac (X ω)).2
  rw [← integral_sub hest htrue]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono (hest.sub htrue).abs hbar_int fun ω ↦
    abs_binaryCrossEntropy_rStar_sub_rStar_le_barD (hr_mem (X ω)) (hrHat_mem (X ω))
      (h_ac (X ω)).1 (h_ac (X ω)).2 (μ ω)

/-- **Lemma 16 (`lem:primalConsistency1`, `20-1143.tex:872-877`)**: under Assumption 7
(`ass:rhatKL`), replacing $r(X)$ by $\hat{r}(X)$ as the input score argument to $r^*(\mu(X); \cdot)$
vanishes in probability for any bounded measurable log-odds multipliers $\mu = \mu_{n,p}$. -/
theorem lem_primalConsistency1 {Ω Ω_r 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r)
    {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {rHat : ℕ → Ω_r → 𝒳 → ℝ}
    (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (h_ac : ∀ n ω_r x, (rHat n ω_r x = 0 → r x = 0) ∧ (rHat n ω_r x = 1 → r x = 1))
    (hkl_int : ∀ n ω_r,
      Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω))) P)
    (hkl_tendsto : TendstoInMeasure P_r
      (fun n ω_r ↦ ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P)
      atTop (fun _ ↦ 0))
    (μ : ℕ → Ω_r × (ℕ → Ω) → Ω → ℝ) (hμ_meas : ∀ n p, Measurable (μ n p))
    (hμ_bdd : ∀ n p, ∃ M, ∀ ω, |μ n p ω| ≤ M) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦
        (∫ ω, binaryCrossEntropy (r (X ω)) (rStar (μ n p ω) (rHat n p.1 (X ω))) ∂P) -
          (∫ ω, binaryCrossEntropy (r (X ω)) (rStar (μ n p ω) (r (X ω))) ∂P))
      atTop (fun _ ↦ 0) := by
  have hbar_pr := tendstoInMeasure_integral_barD_of_kl P P_r hX hr_meas hr_mem hrHat_meas
    hrHat_mem h_ac hkl_int hkl_tendsto
  have hbar_prod := tendstoInMeasure_comp_fst P P_r hbar_pr
  exact tendstoInMeasure_zero_of_abs_le (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
    (fun n p ↦ abs_integral_binaryCrossEntropy_rStar_sub_rStar_le P hX hr_meas (hrHat_meas n p.1)
      hr_mem (hrHat_mem n p.1) (h_ac n p.1) (hkl_int n p.1) (hμ_meas n p) (hμ_bdd n p))
    hbar_prod

end Lemma16_PrimalConsistency1

/-! ### Assumption 8 (`ass:rhatL1convProb`) and Lemma 8 (`lem:KL_L1`, `20-1143.tex:714-720`) -/
section Assumption8_KLToL1

/-- **Assumption 8 (`ass:rhatL1convProb`, `20-1143.tex:714-716`)**: $L_1$ convergence in
probability $\mathbb{E}[|\hat{r}(X) - r(X)|] \overset{p}{\to} 0$. -/
def RhatL1ConvProb {Ω Ω_r 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    (P : Measure Ω) (P_r : Measure Ω_r) (X : Ω → 𝒳) (r : 𝒳 → ℝ)
    (rHat : ℕ → Ω_r → 𝒳 → ℝ) : Prop :=
  TendstoInMeasure P_r (fun n ω_r ↦ ∫ ω, |rHat n ω_r (X ω) - r (X ω)| ∂P) atTop (fun _ ↦ 0)

/-- Assumption 7 (`ass:rhatKL`) implies `RhatL1ConvProb` (`Assumption 8`) via Lemma 8
(`lem_KL_L1` in `ChernoffAndKL.lean`). -/
theorem lem_KL_L1_rhatL1ConvProb {Ω Ω_r 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r)
    {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {rHat : ℕ → Ω_r → 𝒳 → ℝ}
    (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (h_ac : ∀ n ω_r x, (rHat n ω_r x = 0 → r x = 0) ∧ (rHat n ω_r x = 1 → r x = 1))
    (hkl_int : ∀ n ω_r,
      Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω))) P)
    (hkl_tendsto : TendstoInMeasure P_r
      (fun n ω_r ↦ ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P)
      atTop (fun _ ↦ 0)) :
    RhatL1ConvProb P P_r X r rHat :=
  lem_KL_L1 P P_r hX hr_meas hr_mem hrHat_meas hrHat_mem h_ac hkl_int hkl_tendsto

end Assumption8_KLToL1

/-! ### Lemma 17 (`lem:primalConsistency2`, `20-1143.tex:878-883, 2191-2234`) -/
section Lemma17_PrimalConsistency2

/-- Deterministic **Lemma 17 (`lem:primalConsistency2`)** expectation bound for MSP when
`lam ∈ l1ClosedBall R`. -/
theorem abs_integral_binaryCrossEntropy_mspHat_sub_true_le {Ω 𝒳 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pA pHatA : 𝒜 → ℝ} (hpA : ∀ a, pA a ∈ Icc δ 1) (hpHatA : ∀ a, pHatA a ∈ Icc δ 1)
    {lam : 𝒜 → ℝ} (hlam : lam ∈ l1ClosedBall R) :
    |(∫ ω, binaryCrossEntropy (r (X ω))
          (rStar (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA (A ω) a) (r (X ω))) ∂P) -
        (∫ ω, binaryCrossEntropy (r (X ω))
          (rStar (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a) (r (X ω))) ∂P)| ≤
      (R ^ 2 / δ ^ 3) * ∑ a : 𝒜, |pHatA a - pA a| := by
  let μ₁ : Ω → ℝ := fun ω ↦ ∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA (A ω) a
  let μ₂ : Ω → ℝ := fun ω ↦ ∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a
  have h1 := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem
    (measurable_sum_mul_mspKnownA hA lam pHatA)
    ⟨R / δ, fun ω ↦ abs_sum_mul_mspKnownA_le_ball hδ hδ1 hpHatA hlam (A ω)⟩
  have h2 := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem
    (measurable_sum_mul_mspKnownA hA lam pA)
    ⟨R / δ, fun ω ↦ abs_sum_mul_mspKnownA_le_ball hδ hδ1 hpA hlam (A ω)⟩
  rw [← integral_sub h1 h2]
  have hpt : ∀ ω, |binaryCrossEntropy (r (X ω)) (rStar (μ₁ ω) (r (X ω))) -
        binaryCrossEntropy (r (X ω)) (rStar (μ₂ ω) (r (X ω)))| ≤
      (R ^ 2 / δ ^ 3) * ∑ a : 𝒜, |pHatA a - pA a| := fun ω ↦ by
    have hce := abs_binaryCrossEntropy_rStar_sub_le (hr_mem (X ω))
      (abs_sum_mul_mspKnownA_le_ball hδ hδ1 hpHatA hlam (A ω))
      (abs_sum_mul_mspKnownA_le_ball hδ hδ1 hpA hlam (A ω))
    have hf := abs_sum_mul_mspEmpiricalFeatureKnownA_sub_le hδ hlam (fun a ↦ (hpHatA a).1)
      (fun a ↦ (hpA a).1) (A ω)
    have hsum := Finset.single_le_sum (fun a _ ↦ abs_nonneg (pHatA a - pA a))
      (Finset.mem_univ (A ω))
    calc |binaryCrossEntropy (r (X ω)) (rStar (μ₁ ω) (r (X ω))) -
            binaryCrossEntropy (r (X ω)) (rStar (μ₂ ω) (r (X ω)))|
        ≤ (R / δ) * |μ₁ ω - μ₂ ω| := hce
      _ ≤ (R / δ) * ((R / δ ^ 2) * |pHatA (A ω) - pA (A ω)|) :=
          mul_le_mul_of_nonneg_left hf (div_nonneg hR hδ.le)
      _ ≤ (R / δ) * ((R / δ ^ 2) * ∑ a : 𝒜, |pHatA a - pA a|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
            (div_nonneg hR (sq_nonneg δ))) (div_nonneg hR hδ.le)
      _ = (R ^ 2 / δ ^ 3) * ∑ a : 𝒜, |pHatA a - pA a| := by ring
  calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω : Ω, (R ^ 2 / δ ^ 3) * ∑ a : 𝒜, |pHatA a - pA a| ∂P :=
        integral_mono (h1.sub h2).abs (integrable_const _) hpt
    _ = (R ^ 2 / δ ^ 3) * ∑ a : 𝒜, |pHatA a - pA a| := by
        rw [integral_const, probReal_univ, one_smul]

private lemma abs_sum_mul_geoEmpiricalFeatureKnownA_sub_rVal_le {𝒜 : Type*} [Fintype 𝒜]
    [DecidableEq 𝒜] {δ : ℝ} (hδ : 0 < δ) {R : ℝ} {lam : 𝒜 × Fin 2 → ℝ}
    (hlam : lam ∈ l1ClosedBall R) {p : 𝒜 × Fin 2 → ℝ} (hp : ∀ ay, δ ≤ p ay)
    (aTrue : 𝒜) (r₁ r₂ : ℝ) :
    |(∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, p (a, y))
          (fun a y ↦ p (a, y) / ∑ a' : 𝒜, p (a', y)) aTrue r₁ ay) -
        (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, p (a, y))
          (fun a y ↦ p (a, y) / ∑ a' : 𝒜, p (a', y)) aTrue r₂ ay)| ≤
      (2 * R / δ) * |r₁ - r₂| := by
  rw [sum_mul_geoEmpiricalFeatureKnownA_eq_inv hδ hp,
    sum_mul_geoEmpiricalFeatureKnownA_eq_inv hδ hp, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y : Fin 2,
      |(if y = 1 then r₁ else 1 - r₁) * (lam (aTrue, y) / p (aTrue, y) -
            (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p (a', y)) -
          (if y = 1 then r₂ else 1 - r₂) * (lam (aTrue, y) / p (aTrue, y) -
            (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p (a', y))| ≤
        |r₁ - r₂| * ((|lam (aTrue, y)| + ∑ a : 𝒜, |lam (a, y)|) / δ) := by
    intro y
    have hw : |(if y = 1 then r₁ else 1 - r₁) - (if y = 1 then r₂ else 1 - r₂)| =
        |r₁ - r₂| := by
      fin_cases y
      · have hne : (⟨0, by decide⟩ : Fin 2) ≠ 1 := by decide
        simp only [hne, ↓reduceIte]
        rw [show 1 - r₁ - (1 - r₂) = -(r₁ - r₂) by ring, abs_neg]
      · simp
    rw [← sub_mul, abs_mul, hw]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hp_pos : 0 < p (aTrue, y) := hδ.trans_le (hp (aTrue, y))
    have hpY_ge : δ ≤ ∑ a' : 𝒜, p (a', y) :=
      (hp (aTrue, y)).trans (Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hp (a', y))).le)
        (Finset.mem_univ aTrue))
    have h1 : |lam (aTrue, y) / p (aTrue, y)| ≤ |lam (aTrue, y)| / δ := by
      rw [abs_div, abs_of_pos hp_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hp (aTrue, y))
    have h2 : |(∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p (a', y)| ≤
        (∑ a : 𝒜, |lam (a, y)|) / δ := by
      rw [abs_div, abs_of_pos (hδ.trans_le hpY_ge)]
      exact (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (hδ.trans_le hpY_ge).le).trans (div_le_div_of_nonneg_left
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hδ hpY_ge)
    calc |lam (aTrue, y) / p (aTrue, y) - (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p (a', y)|
        ≤ |lam (aTrue, y) / p (aTrue, y)| +
            |(∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p (a', y)| := abs_sub _ _
      _ ≤ |lam (aTrue, y)| / δ + (∑ a : 𝒜, |lam (a, y)|) / δ := add_le_add h1 h2
      _ = (|lam (aTrue, y)| + ∑ a : 𝒜, |lam (a, y)|) / δ := by ring
  refine (Finset.sum_le_sum fun y _ ↦ hterm y).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
  have h1 : ∑ y : Fin 2, |lam (aTrue, y)| ≤ R := by
    have hswap : (∑ a : 𝒜, ∑ y : Fin 2, |lam (a, y)|) = ∑ ay : 𝒜 × Fin 2, |lam ay| :=
      (Fintype.sum_prod_type (fun ay : 𝒜 × Fin 2 ↦ |lam ay|)).symm
    exact (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun y _ ↦ abs_nonneg _)
      (Finset.mem_univ aTrue)).trans (hswap ▸ (mem_l1ClosedBall_iff R lam).mp hlam)
  have h2 : ∑ y : Fin 2, ∑ a : 𝒜, |lam (a, y)| ≤ R := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun ay : 𝒜 × Fin 2 ↦ |lam ay|)]
    exact (mem_l1ClosedBall_iff R lam).mp hlam
  calc |r₁ - r₂| * ((∑ y : Fin 2, |lam (aTrue, y)| + ∑ y : Fin 2, ∑ a : 𝒜, |lam (a, y)|) / δ)
      ≤ |r₁ - r₂| * ((R + R) / δ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add h1 h2) hδ.le)
          (abs_nonneg _)
    _ = (2 * R / δ) * |r₁ - r₂| := by ring

/-- Deterministic **Lemma 17 (`lem:primalConsistency2`)** expectation bound for GEO when
`lam ∈ l1ClosedBall R`. -/
theorem abs_integral_binaryCrossEntropy_geoHat_sub_true_le {Ω 𝒳 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {r rHat : 𝒳 → ℝ} (hr_meas : Measurable r) (hrHat_meas : Measurable rHat)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (hrHat_mem : ∀ x, rHat x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {pAY pHatAY : 𝒜 → Fin 2 → ℝ} (hpAY : ∀ a y, pAY a y ∈ Icc δ 1)
    (hpHatAY : ∀ a y, pHatAY a y ∈ Icc δ 1)
    {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R) :
    |(∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY a y)
            (fun a y ↦ pHatAY a y / ∑ a' : 𝒜, pHatAY a' y) (A ω) (rHat (X ω)) ay)
          (r (X ω))) ∂P) -
        (∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pAY a y)
            (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y) (A ω) (r (X ω)) ay)
          (r (X ω))) ∂P)| ≤
      (2 * R ^ 2 / δ ^ 3) * (∑ ay : 𝒜 × Fin 2, |pHatAY ay.1 ay.2 - pAY ay.1 ay.2|) +
        (2 * R ^ 2 / δ ^ 2) * ∫ ω, |rHat (X ω) - r (X ω)| ∂P := by
  let μ₁ : Ω → ℝ := fun ω ↦ ∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
    (fun y ↦ ∑ a : 𝒜, pHatAY a y) (fun a y ↦ pHatAY a y / ∑ a' : 𝒜, pHatAY a' y)
    (A ω) (rHat (X ω)) ay
  let μ₂ : Ω → ℝ := fun ω ↦ ∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
    (fun y ↦ ∑ a : 𝒜, pAY a y) (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y)
    (A ω) (r (X ω)) ay
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have h1 := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem
    (measurable_sum_mul_geoKnownA hX hA lam (fun y ↦ ∑ a : 𝒜, pHatAY a y)
      (fun a y ↦ pHatAY a y / ∑ a' : 𝒜, pHatAY a' y)
      (fun y ↦
        ((hδ.trans_le (hpHatAY (A ω₀) y).1).trans_le
          (Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hpHatAY a' y).1).le)
            (Finset.mem_univ (A ω₀)))).ne')
      (fun a y ↦ div_ne_zero (hδ.trans_le (hpHatAY a y).1).ne'
        (Finset.sum_pos' (fun a' _ ↦ (hδ.trans_le (hpHatAY a' y).1).le)
          ⟨A ω₀, Finset.mem_univ _, hδ.trans_le (hpHatAY (A ω₀) y).1⟩).ne')
      hrHat_meas)
    ⟨R / δ, fun ω ↦ abs_sum_mul_geoKnownA_le_ball hδ hpHatAY hlam (A ω) (hrHat_mem (X ω))⟩
  have h2 := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem
    (measurable_sum_mul_geoKnownA hX hA lam (fun y ↦ ∑ a : 𝒜, pAY a y)
      (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y)
      (fun y ↦
        ((hδ.trans_le (hpAY (A ω₀) y).1).trans_le
          (Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hpAY a' y).1).le)
            (Finset.mem_univ (A ω₀)))).ne')
      (fun a y ↦ div_ne_zero (hδ.trans_le (hpAY a y).1).ne'
        (Finset.sum_pos' (fun a' _ ↦ (hδ.trans_le (hpAY a' y).1).le)
          ⟨A ω₀, Finset.mem_univ _, hδ.trans_le (hpAY (A ω₀) y).1⟩).ne')
      hr_meas)
    ⟨R / δ, fun ω ↦ abs_sum_mul_geoKnownA_le_ball hδ hpAY hlam (A ω) (hr_mem (X ω))⟩
  rw [← integral_sub h1 h2]
  have habs_meas : Measurable (fun ω ↦ |rHat (X ω) - r (X ω)|) :=
    continuous_abs.measurable.comp ((hrHat_meas.comp hX).sub (hr_meas.comp hX))
  have habs_int : Integrable (fun ω ↦ |rHat (X ω) - r (X ω)|) P :=
    Integrable.of_bound habs_meas.aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        exact ⟨by linarith [(hrHat_mem (X ω)).1, (hr_mem (X ω)).2],
          by linarith [(hrHat_mem (X ω)).2, (hr_mem (X ω)).1]⟩)
  let qHat : 𝒜 × Fin 2 → ℝ := fun ay ↦ pHatAY ay.1 ay.2
  let qTrue : 𝒜 × Fin 2 → ℝ := fun ay ↦ pAY ay.1 ay.2
  have hpt : ∀ ω, |binaryCrossEntropy (r (X ω)) (rStar (μ₁ ω) (r (X ω))) -
        binaryCrossEntropy (r (X ω)) (rStar (μ₂ ω) (r (X ω)))| ≤
      (2 * R ^ 2 / δ ^ 3) * (∑ ay : 𝒜 × Fin 2, |pHatAY ay.1 ay.2 - pAY ay.1 ay.2|) +
        (2 * R ^ 2 / δ ^ 2) * |rHat (X ω) - r (X ω)| := fun ω ↦ by
    have hce := abs_binaryCrossEntropy_rStar_sub_le (hr_mem (X ω))
      (abs_sum_mul_geoKnownA_le_ball hδ hpHatAY hlam (A ω) (hrHat_mem (X ω)))
      (abs_sum_mul_geoKnownA_le_ball hδ hpAY hlam (A ω) (hr_mem (X ω)))
    let μMid : ℝ := ∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
      (fun y ↦ ∑ a : 𝒜, qTrue (a, y)) (fun a y ↦ qTrue (a, y) / ∑ a' : 𝒜, qTrue (a', y))
      (A ω) (rHat (X ω)) ay
    have hp1 : |μ₁ ω - μMid| ≤ (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |qHat ay - qTrue ay| := by
      have hf := abs_sum_mul_geoEmpiricalFeatureKnownA_sub_le hδ hlam
        (fun ay ↦ (hpHatAY ay.1 ay.2).1) (fun ay ↦ (hpAY ay.1 ay.2).1)
        (A ω) (hrHat_mem (X ω))
      have hsum_y_le : ∑ y : Fin 2, |qHat (A ω, y) - qTrue (A ω, y)| ≤
          ∑ ay : 𝒜 × Fin 2, |qHat ay - qTrue ay| := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_le_sum fun y _ ↦
          Finset.single_le_sum (f := fun a : 𝒜 ↦ |qHat (a, y) - qTrue (a, y)|)
            (fun a _ ↦ abs_nonneg _) (Finset.mem_univ (A ω))
      refine hf.trans ?_
      calc (R / δ ^ 2) * (∑ y : Fin 2, |qHat (A ω, y) - qTrue (A ω, y)| +
              ∑ ay : 𝒜 × Fin 2, |qHat ay - qTrue ay|)
          ≤ (R / δ ^ 2) * ((∑ ay : 𝒜 × Fin 2, |qHat ay - qTrue ay|) +
              ∑ ay : 𝒜 × Fin 2, |qHat ay - qTrue ay|) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum_y_le le_rfl) (div_nonneg hR (sq_nonneg δ))
        _ = (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |qHat ay - qTrue ay| := by ring
    have hp2 : |μMid - μ₂ ω| ≤ (2 * R / δ) * |rHat (X ω) - r (X ω)| :=
      abs_sum_mul_geoEmpiricalFeatureKnownA_sub_rVal_le hδ hlam (fun ay ↦ (hpAY ay.1 ay.2).1)
        (A ω) (rHat (X ω)) (r (X ω))
    have htri : |μ₁ ω - μ₂ ω| ≤ |μ₁ ω - μMid| + |μMid - μ₂ ω| := abs_sub_le _ _ _
    calc |binaryCrossEntropy (r (X ω)) (rStar (μ₁ ω) (r (X ω))) -
            binaryCrossEntropy (r (X ω)) (rStar (μ₂ ω) (r (X ω)))|
        ≤ (R / δ) * |μ₁ ω - μ₂ ω| := hce
      _ ≤ (R / δ) * ((2 * R / δ ^ 2) * (∑ ay : 𝒜 × Fin 2, |qHat ay - qTrue ay|) +
            (2 * R / δ) * |rHat (X ω) - r (X ω)|) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add hp1 hp2)) (div_nonneg hR hδ.le)
      _ = (2 * R ^ 2 / δ ^ 3) * (∑ ay : 𝒜 × Fin 2, |pHatAY ay.1 ay.2 - pAY ay.1 ay.2|) +
            (2 * R ^ 2 / δ ^ 2) * |rHat (X ω) - r (X ω)| := by
          dsimp only [qHat, qTrue]; ring
  calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((2 * R ^ 2 / δ ^ 3) * (∑ ay : 𝒜 × Fin 2, |pHatAY ay.1 ay.2 - pAY ay.1 ay.2|) +
          (2 * R ^ 2 / δ ^ 2) * |rHat (X ω) - r (X ω)|) ∂P :=
        integral_mono (h1.sub h2).abs ((integrable_const _).add (habs_int.const_mul _)) hpt
    _ = (2 * R ^ 2 / δ ^ 3) * (∑ ay : 𝒜 × Fin 2, |pHatAY ay.1 ay.2 - pAY ay.1 ay.2|) +
          (2 * R ^ 2 / δ ^ 2) * ∫ ω, |rHat (X ω) - r (X ω)| ∂P := by
        rw [integral_add (integrable_const _) (habs_int.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]

/-- **Lemma 17 (`lem:primalConsistency2`)** for MSP on an asymptotically localized `lamHat`:
replacing `f̂` by `f` inside `H_b(r(X), r*(lamHatᵀ ·; r(X)))` vanishes in probability. -/
theorem lem_primalConsistency2_msp {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_r] [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a}))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ}
    (hlamHat_ball : Tendsto (fun n ↦ (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      {p : Ω_r × (ℕ → Ω) | lamHat n p ∈ l1ClosedBall R}ᶜ) atTop (𝓝 0)) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦
        (∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ a : 𝒜, lamHat n p a *
            mspEmpiricalFeatureKnownA (pHatA n p) (A ω) a) (r (X ω))) ∂P) -
          (∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ a : 𝒜, lamHat n p a *
            mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω' | A ω' = a'}) (A ω) a)
            (r (X ω))) ∂P))
      atTop (fun _ ↦ 0) := by
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have hδ1 : δ ≤ 1 :=
    (hA_ge (A ω₀)).trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hpA : ∀ a : 𝒜, P.real {ω | A ω = a} ∈ Icc δ 1 := fun a ↦
    ⟨hA_ge a, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hsum_t : TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ ∑ a : 𝒜, |pHatA n p a - P.real {ω | A ω = a}|) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_sum_abs_sub _ (fun a n p ↦ pHatA n p a)
      (fun a ↦ P.real {ω | A ω = a}) hpHatA_tendsto
  have hg := tendstoInMeasure_zero_const_mul _ (div_nonneg (sq_nonneg R) (pow_nonneg hδ.le 3))
    hsum_t
  exact tendstoInMeasure_zero_of_ball_event _ hlamHat_ball (fun n p hp ↦
    abs_integral_binaryCrossEntropy_mspHat_sub_true_le P hX hA hr_meas hr_mem hR hδ hδ1
      hpA (hpHatA_mem n p) hp) hg

/-- **Lemma 17 (`lem:primalConsistency2`)** for GEO on an asymptotically localized `lamHat`:
under `ass:pAY` and Assumption 8 (`RhatL1ConvProb`), replacing `f̂(A, r̂(X))` by `f(A, r(X))`
vanishes in probability. -/
theorem lem_primalConsistency2_geo {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_r] [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (_ : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hpHatAY_tendsto : ∀ (a : 𝒜) (y : Fin 2),
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
        (fun n p ↦ pHatAY n p a y) atTop (fun _ ↦ P.real {ω | A ω = a ∧ Y ω = y}))
    (hrHat_L1 : RhatL1ConvProb P P_r X (origScore P X Y) rHat)
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 × Fin 2 → ℝ}
    (hlamHat_ball : Tendsto (fun n ↦ (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      {p : Ω_r × (ℕ → Ω) | lamHat n p ∈ l1ClosedBall R}ᶜ) atTop (𝓝 0)) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦
        (∫ ω, binaryCrossEntropy (origScore P X Y (X ω)) (rStar (∑ ay : 𝒜 × Fin 2, lamHat n p ay *
            geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
              (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
              (A ω) (rHat n p.1 (X ω)) ay) (origScore P X Y (X ω))) ∂P) -
          (∫ ω, binaryCrossEntropy (origScore P X Y (X ω)) (rStar (∑ ay : 𝒜 × Fin 2, lamHat n p ay *
            geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, P.real {ω' | A ω' = a ∧ Y ω' = y})
              (fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y} /
                ∑ a' : 𝒜, P.real {ω' | A ω' = a' ∧ Y ω' = y})
              (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω))) ∂P))
      atTop (fun _ ↦ 0) := by
  let μ := P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P)
  let r : 𝒳 → ℝ := origScore P X Y
  let pAY : 𝒜 → Fin 2 → ℝ := fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y}
  have hpAY : ∀ a y, pAY a y ∈ Icc δ 1 := fun a y ↦
    ⟨hAY_ge a y, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hr_meas : Measurable r := origScore_measurable P X Y
  have hr_mem : ∀ x, r x ∈ Icc 0 1 := origScore_mem_Icc P X Y
  have hsum0 : TendstoInMeasure μ
      (fun n p ↦ ∑ a : 𝒜, |pHatAY n p a 0 - pAY a 0|) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_sum_abs_sub μ (fun a n p ↦ pHatAY n p a 0)
      (fun a ↦ pAY a 0) (fun a ↦ hpHatAY_tendsto a 0)
  have hsum1 : TendstoInMeasure μ
      (fun n p ↦ ∑ a : 𝒜, |pHatAY n p a 1 - pAY a 1|) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_sum_abs_sub μ (fun a n p ↦ pHatAY n p a 1)
      (fun a ↦ pAY a 1) (fun a ↦ hpHatAY_tendsto a 1)
  have hsum_t : TendstoInMeasure μ
      (fun n p ↦ ∑ ay : 𝒜 × Fin 2, |pHatAY n p ay.1 ay.2 - pAY ay.1 ay.2|)
      atTop (fun _ ↦ 0) := by
    refine (tendstoInMeasure_zero_add μ hsum0 hsum1).congr
      (fun _ ↦ Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
  have hl1_prod : TendstoInMeasure μ
      (fun n p ↦ ∫ ω, |rHat n p.1 (X ω) - r (X ω)| ∂P) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_comp_fst P P_r hrHat_L1
  have hc1 : TendstoInMeasure μ
      (fun n p ↦ (2 * R ^ 2 / δ ^ 3) * ∑ ay : 𝒜 × Fin 2,
        |pHatAY n p ay.1 ay.2 - pAY ay.1 ay.2|) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_const_mul μ
      (div_nonneg (mul_nonneg zero_le_two (sq_nonneg R)) (pow_nonneg hδ.le 3)) hsum_t
  have hc2 : TendstoInMeasure μ
      (fun n p ↦ (2 * R ^ 2 / δ ^ 2) *
        ∫ ω, |rHat n p.1 (X ω) - r (X ω)| ∂P) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_const_mul μ
      (div_nonneg (mul_nonneg zero_le_two (sq_nonneg R)) (sq_nonneg δ)) hl1_prod
  have hg : TendstoInMeasure μ
      (fun n p ↦
        (2 * R ^ 2 / δ ^ 3) * (∑ ay : 𝒜 × Fin 2, |pHatAY n p ay.1 ay.2 - pAY ay.1 ay.2|) +
        (2 * R ^ 2 / δ ^ 2) * ∫ ω, |rHat n p.1 (X ω) - r (X ω)| ∂P) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_add μ hc1 hc2
  refine tendstoInMeasure_zero_of_ball_event μ hlamHat_ball (fun n p hp ↦ ?_) hg
  exact abs_integral_binaryCrossEntropy_geoHat_sub_true_le P hX hA
    hr_meas (hrHat_meas n p.1) hr_mem (hrHat_mem n p.1) hR hδ hpAY (hpHatAY_mem n p) hp

end Lemma17_PrimalConsistency2

end Papers.arxiv_1906_00066
