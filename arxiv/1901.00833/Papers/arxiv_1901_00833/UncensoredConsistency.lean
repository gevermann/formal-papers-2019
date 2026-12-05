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

public import Papers.arxiv_1901_00833.UncensoredStatistics

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Strong Consistency of Uncensored Sample Energy-Distance and Kernel MMD Statistics

Strong almost-sure consistency along `atTop ×ˢ atTop` for the two-sample uncensored $V$- and
$U$-statistics (`uncensoredEnergyVStat`, `uncensoredEnergyUStat`, `realUncensoredEnergyVStat`,
`realUncensoredEnergyUStat`, `uncensoredMmdVStat`, and `uncensoredMmdUStat`) in Section 4
(Equations (17)--(18)) of Marcos Matabuena, *"Energy distance and kernel mean embedding for two
sample survival test"*, `arXiv:1901.00833v1`, proved in Lean under standard Lean axioms.

## Main declarations

- `tendsto_ae_uncensoredMmdVStat`, `tendsto_ae_uncensoredMmdUStat`: strong consistency along
  `atTop ×ˢ atTop` of `uncensoredMmdVStat K` and `uncensoredMmdUStat K` to `mmdSq K P₀ P₁` for
  continuous kernels `K : E → E → ℝ` dominated by integrable envelopes `ψ₀ x + ψ₁ y` on a
  proper second-countable Banach space `E`.
- `tendsto_ae_uncensoredMmdVStat_of_bounded`, `tendsto_ae_uncensoredMmdUStat_of_bounded`:
  bounded continuous-kernel specialization (`|K x y| ≤ C`).
- `tendsto_ae_uncensoredEnergyVStat`, `tendsto_ae_uncensoredEnergyUStat`,
  `tendsto_ae_realUncensoredEnergyVStat`, `tendsto_ae_realUncensoredEnergyUStat`: strong
  consistency along `atTop ×ˢ atTop` of Euclidean and 1D uncensored $\alpha$-energy $V$- and
  $U$-statistics to `alphaEnergyDist` and `realAlphaEnergyDist` when `0 < α ≤ 2` and the
  $\alpha$-th moments are integrable.
- `tendsto_ae_uncensoredMmdVStat_gaussianKernel`, `tendsto_ae_uncensoredMmdUStat_gaussianKernel`,
  `tendsto_ae_uncensoredMmdVStat_laplacianKernel`, `tendsto_ae_uncensoredMmdUStat_laplacianKernel`,
  `tendsto_ae_uncensoredMmdVStat_rationalQuadraticKernel`,
  `tendsto_ae_uncensoredMmdUStat_rationalQuadraticKernel`,
  `tendsto_ae_uncensoredMmdVStat_realRationalQuadraticKernel`,
  `tendsto_ae_uncensoredMmdUStat_realRationalQuadraticKernel`: strong consistency for the
  Gaussian, Laplacian, and rational quadratic benchmark kernels.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 4,
lines 821--830):
- Strong almost-sure consistency as $n_0, n_1 \to \infty$ (Equations (17)--(18)):
  `tendsto_ae_uncensoredEnergyVStat`, `tendsto_ae_uncensoredEnergyUStat`,
  `tendsto_ae_realUncensoredEnergyVStat`, `tendsto_ae_realUncensoredEnergyUStat`,
  `tendsto_ae_uncensoredMmdVStat`, `tendsto_ae_uncensoredMmdUStat`,
  `tendsto_ae_uncensoredMmdVStat_of_bounded`, `tendsto_ae_uncensoredMmdUStat_of_bounded`,
  and the benchmark kernel specializations.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_1901_00833

private lemma tendsto_ae_fin_empirical_mean {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace E] {P : Measure E} {X : ℕ → Ω → E}
    (hX_law : ∀ i, HasLaw (X i) P μ) (hX_indep : Pairwise fun i i' ↦ IndepFun (X i) (X i') μ)
    {g : E → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, g (X i ω))
      atTop (𝓝 (∫ x, g x ∂P)) := by
  have hY_ident : ∀ i, IdentDistrib (fun ω ↦ g (X i ω)) (fun ω ↦ g (X 0 ω)) μ μ := fun i ↦
    ((hasLaw_map hg_meas.aemeasurable).comp (hX_law i)).identDistrib
      ((hasLaw_map hg_meas.aemeasurable).comp (hX_law 0))
  have hY_indep : Pairwise fun i i' ↦ IndepFun (fun ω ↦ g (X i ω)) (fun ω ↦ g (X i' ω)) μ :=
    fun _ _ hii' ↦ (hX_indep hii').comp hg_meas hg_meas
  have hY_int : Integrable (fun ω ↦ g (X 0 ω)) μ := (hX_law 0).integrable_comp hg_int
  have hlln := ProbabilityTheory.strong_law_ae_real (fun i ω ↦ g (X i ω)) hY_int hY_indep hY_ident
  have hint_eq : (∫ ω, g (X 0 ω) ∂μ) = ∫ x, g x ∂P :=
    (hX_law 0).integral_comp hg_int.aestronglyMeasurable
  rw [hint_eq] at hlln
  refine hlln.mono fun ω hω ↦ hω.congr fun n ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ g (X i ω)) n]; ring

private lemma compact_ball_step_approx {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (h : E → E → ℝ) (hh : Continuous (Function.uncurry h)) (R : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (z : Fin m → E) (S : Fin m → Set E), (∀ a : Fin m, MeasurableSet (S a)) ∧
      ∀ x y : E, |(Metric.closedBall (0 : E) (R : ℝ) ×ˢ Metric.closedBall (0 : E) (R : ℝ)).indicator
        (Function.uncurry h) (x, y) -
        ∑ a : Fin m, ∑ b : Fin m,
          h (z a) (z b) * (S a).indicator (1 : E → ℝ) x * (S b).indicator (1 : E → ℝ) y| ≤ η := by
  classical
  let K : Set E := Metric.closedBall 0 (R : ℝ)
  have hK_cpct : IsCompact K := isCompact_closedBall 0 (R : ℝ)
  have hKK_cpct : IsCompact (K ×ˢ K) := hK_cpct.prod hK_cpct
  have huc : UniformContinuousOn (Function.uncurry h) (K ×ˢ K) :=
    hKK_cpct.uniformContinuousOn_of_continuous hh.continuousOn
  rcases (Metric.uniformContinuousOn_iff.mp huc) η hη with ⟨δ, hδ_pos, hδ⟩
  rcases hK_cpct.finite_cover_balls hδ_pos with ⟨T, hTK, hT_fin, hT_cover⟩
  let Tfin : Finset E := hT_fin.toFinset
  have hTfin_sub : (Tfin : Set E) ⊆ K := fun x hx ↦ hTK (hT_fin.mem_toFinset.mp hx)
  have hTfin_cov : K ⊆ ⋃ c ∈ Tfin, Metric.ball c δ := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hT_cover hx) with ⟨c, hcT, hxc⟩
    exact Set.mem_iUnion₂.mpr ⟨c, hT_fin.mem_toFinset.mpr hcT, hxc⟩
  let e : Fin Tfin.card ≃ Tfin := (Finset.equivFinOfCardEq rfl).symm
  let z : Fin Tfin.card → E := fun a ↦ (e a).1
  let B_ball : Fin Tfin.card → Set E := fun a ↦ Metric.ball (z a) δ
  let S : Fin Tfin.card → Set E := fun a ↦
    K ∩ (B_ball a \ ⋃ (b : Fin Tfin.card) (_ : b < a), B_ball b)
  refine ⟨Tfin.card, z, S, ?_, ?_⟩
  · intro a
    exact measurableSet_closedBall.inter
      (measurableSet_ball.diff (MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ measurableSet_ball))
  · have hS_mem : ∀ {x : E} {a : Fin Tfin.card}, x ∈ S a → x ∈ K ∧ dist x (z a) < δ :=
      fun hx ↦ ⟨hx.1, Metric.mem_ball.mp hx.2.1⟩
    have hS_disj : Pairwise fun a b : Fin Tfin.card ↦ Disjoint (S a) (S b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hxb.2.2 (Set.mem_iUnion₂.mpr ⟨a, hlt, hxa.2.1⟩)
      · exact hab rfl
      · exact hxa.2.2 (Set.mem_iUnion₂.mpr ⟨b, hgt, hxb.2.1⟩)
    have hS_cover : ∀ {x : E}, x ∈ K → ∃! a : Fin Tfin.card, x ∈ S a := by
      intro x hxK
      have hcov : ∃ a : Fin Tfin.card, x ∈ B_ball a := by
        rcases Set.mem_iUnion₂.mp (hTfin_cov hxK) with ⟨c, hcT, hxc⟩
        exact ⟨e.symm ⟨c, hcT⟩, by simpa [B_ball, z] using hxc⟩
      let p : ℕ → Prop := fun k ↦ ∃ hk : k < Tfin.card, x ∈ B_ball ⟨k, hk⟩
      have hp_ex : ∃ k, p k := let ⟨a, ha⟩ := hcov; ⟨a.1, a.2, ha⟩
      let a₀ := Nat.find hp_ex
      have ha₀_spec := Nat.find_spec hp_ex
      let a_star : Fin Tfin.card := ⟨a₀, ha₀_spec.1⟩
      have ha_mem : x ∈ S a_star := by
        refine ⟨hxK, ha₀_spec.2, ?_⟩
        intro hU
        rcases Set.mem_iUnion₂.mp hU with ⟨b, hba, hxb⟩
        exact Nat.find_min hp_ex hba ⟨b.2, hxb⟩
      refine ⟨a_star, ha_mem, fun b hb ↦ ?_⟩
      by_contra hne
      exact (Set.disjoint_left.mp (hS_disj hne)) hb ha_mem
    have hsum_ind : ∀ (x y : E), x ∈ K → y ∈ K →
        ∃ a b : Fin Tfin.card, x ∈ S a ∧ y ∈ S b ∧
          (∑ c : Fin Tfin.card, ∑ d : Fin Tfin.card,
            h (z c) (z d) * (S c).indicator (1 : E → ℝ) x * (S d).indicator (1 : E → ℝ) y) =
            h (z a) (z b) := by
      intro x y hxK hyK
      obtain ⟨a, hxa, hxa_u⟩ := hS_cover hxK
      obtain ⟨b, hyb, hyb_u⟩ := hS_cover hyK
      refine ⟨a, b, hxa, hyb, ?_⟩
      rw [Finset.sum_eq_single a
        (fun c _ hca ↦ Finset.sum_eq_zero fun d _ ↦ by
          have hxc : x ∉ S c := fun hc ↦ hca (hxa_u c hc)
          simp [Set.indicator_of_notMem hxc])
        (fun ha_mem ↦ (ha_mem (Finset.mem_univ a)).elim)]
      rw [Finset.sum_eq_single b
        (fun d _ hdb ↦ by
          have hyd : y ∉ S d := fun hd ↦ hdb (hyb_u d hd)
          simp [Set.indicator_of_notMem hyd])
        (fun hb_mem ↦ (hb_mem (Finset.mem_univ b)).elim)]
      simp [Set.indicator_of_mem hxa, Set.indicator_of_mem hyb]
    intro x y
    by_cases hxy_KK : (x, y) ∈ K ×ˢ K
    · obtain ⟨a, b, hxa, hyb, hsum_eq⟩ := hsum_ind x y hxy_KK.1 hxy_KK.2
      have hzab_KK : (z a, z b) ∈ K ×ˢ K :=
        ⟨hTfin_sub (Finset.mem_coe.mpr (e a).2), hTfin_sub (Finset.mem_coe.mpr (e b).2)⟩
      have hdist_xy : dist (x, y) (z a, z b) < δ :=
        max_lt (hS_mem hxa).2 (hS_mem hyb).2
      rw [Set.indicator_of_mem hxy_KK, hsum_eq]
      exact (hδ (x, y) hxy_KK (z a, z b) hzab_KK hdist_xy).le
    · have hsum0 : (∑ c : Fin Tfin.card, ∑ d : Fin Tfin.card,
          h (z c) (z d) * (S c).indicator (1 : E → ℝ) x * (S d).indicator (1 : E → ℝ) y) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          by_cases hxc : x ∈ S c
          · have hyd : y ∉ S d := fun hyd ↦ hxy_KK ⟨(hS_mem hxc).1, (hS_mem hyd).1⟩
            rw [Set.indicator_of_notMem hyd]; ring
          · rw [Set.indicator_of_notMem hxc]; ring
      rw [Set.indicator_of_notMem hxy_KK, hsum0, sub_zero, abs_zero]
      exact hη.le

private lemma tendsto_ae_double_empirical_cross {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {P₀ P₁ : Measure E}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → E}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ) (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (h : E → E → ℝ) (hh_cont : Continuous (Function.uncurry h))
    (ψ₀ ψ₁ : E → ℝ) (hψ₀_nn : ∀ x, 0 ≤ ψ₀ x) (hψ₁_nn : ∀ y, 0 ≤ ψ₁ y)
    (hψ₀_int : Integrable ψ₀ P₀) (hψ₁_int : Integrable ψ₁ P₁)
    (hh_le : ∀ x y, |h x y| ≤ ψ₀ x + ψ₁ y) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      (1 / ((p.1 : ℝ) * (p.2 : ℝ))) * ∑ i : Fin p.1, ∑ j : Fin p.2, h (X₀ i ω) (X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (∫ x, ∫ y, h x y ∂P₁ ∂P₀)) := by
  have _ : IsProbabilityMeasure μ := (hX₀_law 0).isProbabilityMeasure
  have m₀ : AEMeasurable ψ₀ P₀ := hψ₀_int.aestronglyMeasurable.aemeasurable
  have m₁ : AEMeasurable ψ₁ P₁ := hψ₁_int.aestronglyMeasurable.aemeasurable
  let N₀ := toMeasurable P₀ {x | ψ₀ x ≠ m₀.mk ψ₀ x}
  let N₁ := toMeasurable P₁ {y | ψ₁ y ≠ m₁.mk ψ₁ y}
  have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable P₀ _
  have hN₁_meas : MeasurableSet N₁ := measurableSet_toMeasurable P₁ _
  have hN₀_zero : P₀ N₀ = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp m₀.ae_eq_mk
  have hN₁_zero : P₁ N₁ = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp m₁.ae_eq_mk
  let ψ₀' : E → ℝ := N₀ᶜ.indicator (m₀.mk ψ₀)
  let ψ₁' : E → ℝ := N₁ᶜ.indicator (m₁.mk ψ₁)
  have hψ₀'_meas : Measurable ψ₀' := m₀.measurable_mk.indicator hN₀_meas.compl
  have hψ₁'_meas : Measurable ψ₁' := m₁.measurable_mk.indicator hN₁_meas.compl
  have hψ₀'_eq : ∀ x ∉ N₀, ψ₀' x = ψ₀ x := fun x hx ↦ by
    have hnot : x ∉ {x | ψ₀ x ≠ m₀.mk ψ₀ x} := fun hmem ↦ hx (subset_toMeasurable P₀ _ hmem)
    exact (Set.indicator_of_mem hx (m₀.mk ψ₀)).trans (not_ne_iff.mp hnot).symm
  have hψ₁'_eq : ∀ y ∉ N₁, ψ₁' y = ψ₁ y := fun y hy ↦ by
    have hnot : y ∉ {y | ψ₁ y ≠ m₁.mk ψ₁ y} := fun hmem ↦ hy (subset_toMeasurable P₁ _ hmem)
    exact (Set.indicator_of_mem hy (m₁.mk ψ₁)).trans (not_ne_iff.mp hnot).symm
  have hψ₀'_nn : ∀ x, 0 ≤ ψ₀' x := fun x ↦ by
    by_cases hx : x ∈ N₀
    · rw [show ψ₀' x = 0 from Set.indicator_of_notMem (not_not_intro hx) _]
    · rw [hψ₀'_eq x hx]; exact hψ₀_nn x
  have hψ₁'_nn : ∀ y, 0 ≤ ψ₁' y := fun y ↦ by
    by_cases hy : y ∈ N₁
    · rw [show ψ₁' y = 0 from Set.indicator_of_notMem (not_not_intro hy) _]
    · rw [hψ₁'_eq y hy]; exact hψ₁_nn y
  have hψ₀'_ae : ψ₀' =ᵐ[P₀] ψ₀ := by
    filter_upwards [compl_mem_ae_iff.mpr hN₀_zero] with x hx using hψ₀'_eq x hx
  have hψ₁'_ae : ψ₁' =ᵐ[P₁] ψ₁ := by
    filter_upwards [compl_mem_ae_iff.mpr hN₁_zero] with y hy using hψ₁'_eq y hy
  have hψ₀'_int : Integrable ψ₀' P₀ := hψ₀_int.congr hψ₀'_ae.symm
  have hψ₁'_int : Integrable ψ₁' P₁ := hψ₁_int.congr hψ₁'_ae.symm
  have hh_int : Integrable (Function.uncurry h) (P₀.prod P₁) :=
    ((hψ₀_int.comp_fst P₁).add (hψ₁_int.comp_snd P₀)).mono'
      hh_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ by
        simp only [Function.uncurry, Real.norm_eq_abs, Pi.add_apply]; exact hh_le q.1 q.2)
  have hae_X₀ : ∀ᵐ ω ∂μ, ∀ i, X₀ i ω ∉ N₀ :=
    ae_all_iff.mpr fun i ↦ ae_iff.mpr (by
      simpa only [not_not] using ((hX₀_law i).measure_eq (p := (· ∈ N₀)) hN₀_meas).trans hN₀_zero)
  have hae_X₁ : ∀ᵐ ω ∂μ, ∀ j, X₁ j ω ∉ N₁ :=
    ae_all_iff.mpr fun j ↦ ae_iff.mpr (by
      simpa only [not_not] using ((hX₁_law j).measure_eq (p := (· ∈ N₁)) hN₁_meas).trans hN₁_zero)
  let B : ℕ → Set E := fun R ↦ Metric.closedBall 0 (R : ℝ)
  have hBc_meas : ∀ R : ℕ, MeasurableSet (B R)ᶜ := fun R ↦ measurableSet_closedBall.compl
  let t₀_ψ : ℕ → E → ℝ := fun R ↦ (B R)ᶜ.indicator ψ₀'
  let t₀_1 : ℕ → E → ℝ := fun R ↦ (B R)ᶜ.indicator (1 : E → ℝ)
  let t₁_ψ : ℕ → E → ℝ := fun R ↦ (B R)ᶜ.indicator ψ₁'
  let t₁_1 : ℕ → E → ℝ := fun R ↦ (B R)ᶜ.indicator (1 : E → ℝ)
  have ht₀_ψ_int : ∀ R, Integrable (t₀_ψ R) P₀ := fun R ↦ hψ₀'_int.indicator (hBc_meas R)
  have ht₀_1_int : ∀ R, Integrable (t₀_1 R) P₀ :=
    fun R ↦ (integrable_const (1 : ℝ)).indicator (hBc_meas R)
  have ht₁_ψ_int : ∀ R, Integrable (t₁_ψ R) P₁ := fun R ↦ hψ₁'_int.indicator (hBc_meas R)
  have ht₁_1_int : ∀ R, Integrable (t₁_1 R) P₁ :=
    fun R ↦ (integrable_const (1 : ℝ)).indicator (hBc_meas R)
  have htail_pt : ∀ (R : ℕ) {x y : E}, x ∉ N₀ → y ∉ N₁ →
      |(B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (x, y)| ≤
        t₀_ψ R x + ψ₀' x * t₁_1 R y + t₀_1 R x * ψ₁' y + t₁_ψ R y := by
    intro R x y hxN hyN
    by_cases hxB : x ∈ B R <;> by_cases hyB : y ∈ B R
    · have hnot : (x, y) ∉ (B R ×ˢ B R)ᶜ := not_not_intro ⟨hxB, hyB⟩
      rw [Set.indicator_of_notMem hnot, abs_zero]
      have h1 : 0 ≤ t₀_ψ R x := Set.indicator_nonneg (fun _ _ ↦ hψ₀'_nn _) _
      have h2 : 0 ≤ ψ₀' x * t₁_1 R y := mul_nonneg (hψ₀'_nn _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have h3 : 0 ≤ t₀_1 R x * ψ₁' y := mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hψ₁'_nn _)
      have h4 : 0 ≤ t₁_ψ R y := Set.indicator_nonneg (fun _ _ ↦ hψ₁'_nn _) _
      linarith
    · have hmem : (x, y) ∈ (B R ×ˢ B R)ᶜ := fun hxy ↦ hyB hxy.2
      rw [Set.indicator_of_mem hmem]
      change |h x y| ≤ _
      have h1 : 0 ≤ t₀_ψ R x := Set.indicator_nonneg (fun _ _ ↦ hψ₀'_nn _) _
      have h2 : t₁_1 R y = 1 := Set.indicator_of_mem hyB (1 : E → ℝ)
      have h3 : 0 ≤ t₀_1 R x * ψ₁' y := mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hψ₁'_nn _)
      have h4 : t₁_ψ R y = ψ₁' y := Set.indicator_of_mem hyB ψ₁'
      rw [h2, mul_one, h4]
      linarith [hh_le x y, hψ₀'_eq x hxN, hψ₁'_eq y hyN]
    · have hmem : (x, y) ∈ (B R ×ˢ B R)ᶜ := fun hxy ↦ hxB hxy.1
      rw [Set.indicator_of_mem hmem]
      change |h x y| ≤ _
      have h1 : t₀_ψ R x = ψ₀' x := Set.indicator_of_mem hxB ψ₀'
      have h2 : 0 ≤ ψ₀' x * t₁_1 R y := mul_nonneg (hψ₀'_nn _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have h3 : t₀_1 R x = 1 := Set.indicator_of_mem hxB (1 : E → ℝ)
      have h4 : 0 ≤ t₁_ψ R y := Set.indicator_nonneg (fun _ _ ↦ hψ₁'_nn _) _
      rw [h1, h3, one_mul]
      linarith [hh_le x y, hψ₀'_eq x hxN, hψ₁'_eq y hyN]
    · have hmem : (x, y) ∈ (B R ×ˢ B R)ᶜ := fun hxy ↦ hxB hxy.1
      rw [Set.indicator_of_mem hmem]
      change |h x y| ≤ _
      have h1 : t₀_ψ R x = ψ₀' x := Set.indicator_of_mem hxB ψ₀'
      have h2 : 0 ≤ ψ₀' x * t₁_1 R y := mul_nonneg (hψ₀'_nn _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have h3 : 0 ≤ t₀_1 R x * ψ₁' y := mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hψ₁'_nn _)
      have h4 : t₁_ψ R y = ψ₁' y := Set.indicator_of_mem hyB ψ₁'
      rw [h1, h4]
      linarith [hh_le x y, hψ₀'_eq x hxN, hψ₁'_eq y hyN]
  let Err : ℕ → ℝ := fun R ↦
    (∫ x, t₀_ψ R x ∂P₀) + (∫ x, ψ₀' x ∂P₀) * (∫ y, t₁_1 R y ∂P₁) +
      (∫ x, t₀_1 R x ∂P₀) * (∫ y, ψ₁' y ∂P₁) + (∫ y, t₁_ψ R y ∂P₁)
  have h_dct : ∀ {ν : Measure E} [IsProbabilityMeasure ν] {g : E → ℝ},
      Measurable g → (∀ u, 0 ≤ g u) → Integrable g ν →
      Tendsto (fun R : ℕ ↦ ∫ u, (B R)ᶜ.indicator g u ∂ν) atTop (𝓝 0) := by
    intro ν _ g hg_meas hg_nn hg_int
    have hdct := tendsto_integral_of_dominated_convergence g
      (fun R ↦ (hg_meas.indicator (hBc_meas R)).aestronglyMeasurable) hg_int
      (fun R ↦ ae_of_all _ fun u ↦ by
        by_cases hu : u ∈ (B R)ᶜ
        · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_of_nonneg (hg_nn u)]
        · rw [Set.indicator_of_notMem hu, norm_zero]; exact hg_nn u)
      (ae_of_all _ fun u ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖u‖
        refine eventually_atTop.mpr ⟨R₀, fun R hR ↦ ?_⟩
        have huB : u ∈ B R := by
          simp only [B, Metric.mem_closedBall, dist_zero_right]
          exact hR₀.le.trans (by exact_mod_cast hR)
        exact (Set.indicator_of_notMem (not_not_intro huB) g).symm))
    simp only [integral_const, smul_zero] at hdct
    exact hdct
  have hErr_tendsto : Tendsto Err atTop (𝓝 0) := by
    have h1 := h_dct hψ₀'_meas hψ₀'_nn hψ₀'_int
    have h2 := h_dct (g := (1 : E → ℝ)) measurable_const (fun _ ↦ zero_le_one)
      (integrable_const (1 : ℝ)) (ν := P₁)
    have h3 := h_dct (g := (1 : E → ℝ)) measurable_const (fun _ ↦ zero_le_one)
      (integrable_const (1 : ℝ)) (ν := P₀)
    have h4 := h_dct hψ₁'_meas hψ₁'_nn hψ₁'_int
    have hsum := ((h1.add (h2.const_mul (∫ x, ψ₀' x ∂P₀))).add
      (h3.mul_const (∫ y, ψ₁' y ∂P₁))).add h4
    simpa only [mul_zero, zero_mul, add_zero] using hsum
  have hstep_ae : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) * ∑ i : Fin p.1, ∑ j : Fin p.2, h (X₀ i ω) (X₁ j ω) -
        ∫ x, ∫ y, h x y ∂P₁ ∂P₀| < 6 / ((k : ℝ) + 1) := by
    intro k
    let η : ℝ := 1 / ((k : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    obtain ⟨R, hR⟩ := ((hErr_tendsto.eventually_mem (Metric.ball_mem_nhds 0 hη_pos)).and
      (eventually_atTop.mpr ⟨0, fun _ _ ↦ True.intro⟩)).exists
    have hErr_lt : Err R < η := by
      have hdist : dist (Err R) 0 < η := hR.1
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    obtain ⟨m, z, S, hS_meas, hS_approx⟩ := compact_ball_step_approx h hh_cont R hη_pos
    have hae_ψ₀ := tendsto_ae_fin_empirical_mean hX₀_law hX₀_indep hψ₀'_meas hψ₀'_int
    have hae_ψ₁ := tendsto_ae_fin_empirical_mean hX₁_law hX₁_indep hψ₁'_meas hψ₁'_int
    have hae_t0ψ := tendsto_ae_fin_empirical_mean hX₀_law hX₀_indep
      (hψ₀'_meas.indicator (hBc_meas R)) (ht₀_ψ_int R)
    have hae_t01 := tendsto_ae_fin_empirical_mean (g := t₀_1 R) hX₀_law hX₀_indep
      (measurable_const.indicator (hBc_meas R)) (ht₀_1_int R)
    have hae_t1ψ := tendsto_ae_fin_empirical_mean hX₁_law hX₁_indep
      (hψ₁'_meas.indicator (hBc_meas R)) (ht₁_ψ_int R)
    have hae_t11 := tendsto_ae_fin_empirical_mean (g := t₁_1 R) hX₁_law hX₁_indep
      (measurable_const.indicator (hBc_meas R)) (ht₁_1_int R)
    have hae_S0 : ∀ᵐ ω ∂μ, ∀ a : Fin m,
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (S a).indicator (1 : E → ℝ) (X₀ i ω))
          atTop (𝓝 (∫ x, (S a).indicator (1 : E → ℝ) x ∂P₀)) :=
      ae_all_iff.mpr fun a ↦ tendsto_ae_fin_empirical_mean hX₀_law hX₀_indep
        (measurable_const.indicator (hS_meas a))
        ((integrable_const (1 : ℝ)).indicator (hS_meas a))
    have hae_S1 : ∀ᵐ ω ∂μ, ∀ b : Fin m,
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ j : Fin n, (S b).indicator (1 : E → ℝ) (X₁ j ω))
          atTop (𝓝 (∫ y, (S b).indicator (1 : E → ℝ) y ∂P₁)) :=
      ae_all_iff.mpr fun b ↦ tendsto_ae_fin_empirical_mean hX₁_law hX₁_indep
        (measurable_const.indicator (hS_meas b))
        ((integrable_const (1 : ℝ)).indicator (hS_meas b))
    have hBR_prod : MeasurableSet (B R ×ˢ B R) :=
      measurableSet_closedBall.prod measurableSet_closedBall
    have hBc_prod : MeasurableSet (B R ×ˢ B R)ᶜ := hBR_prod.compl
    have hpop_tail : |∫ q, (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) q ∂(P₀.prod P₁)| ≤
        Err R := by
      let dom : E × E → ℝ := fun q ↦
        t₀_ψ R q.1 + ψ₀' q.1 * t₁_1 R q.2 + t₀_1 R q.1 * ψ₁' q.2 + t₁_ψ R q.2
      have h12 : Integrable (fun q : E × E ↦ t₀_ψ R q.1 + ψ₀' q.1 * t₁_1 R q.2) (P₀.prod P₁) :=
        (((ht₀_ψ_int R).comp_fst P₁).add (hψ₀'_int.mul_prod (ht₁_1_int R))).congr
          (ae_of_all _ fun _ ↦ rfl)
      have h34 : Integrable (fun q : E × E ↦ t₀_1 R q.1 * ψ₁' q.2 + t₁_ψ R q.2) (P₀.prod P₁) :=
        (((ht₀_1_int R).mul_prod hψ₁'_int).add ((ht₁_ψ_int R).comp_snd P₀)).congr
          (ae_of_all _ fun _ ↦ rfl)
      have hdom_int : Integrable dom (P₀.prod P₁) :=
        (h12.add h34).congr (ae_of_all _ fun q ↦ by simp only [dom, Pi.add_apply]; ring)
      have hdom_eq : ∫ q, dom q ∂(P₀.prod P₁) = Err R := by
        have h_add_eq : (fun q ↦ dom q) =
            fun q ↦ (t₀_ψ R q.1 + ψ₀' q.1 * t₁_1 R q.2) +
              (t₀_1 R q.1 * ψ₁' q.2 + t₁_ψ R q.2) :=
          funext fun q ↦ by dsimp only [dom]; ring
        rw [h_add_eq, integral_add h12 h34,
          integral_add ((ht₀_ψ_int R).comp_fst P₁) (hψ₀'_int.mul_prod (ht₁_1_int R)),
          integral_add ((ht₀_1_int R).mul_prod hψ₁'_int) ((ht₁_ψ_int R).comp_snd P₀),
          integral_prod (fun q : E × E ↦ t₀_ψ R q.1) ((ht₀_ψ_int R).comp_fst P₁),
          integral_prod (fun q : E × E ↦ t₁_ψ R q.2) ((ht₁_ψ_int R).comp_snd P₀),
          integral_prod_mul (f := ψ₀') (g := t₁_1 R),
          integral_prod_mul (f := t₀_1 R) (g := ψ₁')]
        simp [Err]; ring
      have hae_N : ∀ᵐ q ∂(P₀.prod P₁), q.1 ∉ N₀ ∧ q.2 ∉ N₁ := by
        have hN₀_prod : (P₀.prod P₁) (N₀ ×ˢ Set.univ) = 0 := by
          rw [Measure.prod_prod, hN₀_zero, zero_mul]
        have hN₁_prod : (P₀.prod P₁) (Set.univ ×ˢ N₁) = 0 := by
          rw [Measure.prod_prod, hN₁_zero, mul_zero]
        have hN₀_ae : ∀ᵐ q ∂(P₀.prod P₁), q.1 ∉ N₀ := by
          rw [ae_iff]
          exact measure_mono_null
            (fun q hq ↦ Set.mem_prod.mpr ⟨not_not.mp (mem_ofPred.mp hq), Set.mem_univ _⟩)
            hN₀_prod
        have hN₁_ae : ∀ᵐ q ∂(P₀.prod P₁), q.2 ∉ N₁ := by
          rw [ae_iff]
          exact measure_mono_null
            (fun q hq ↦ Set.mem_prod.mpr ⟨Set.mem_univ _, not_not.mp (mem_ofPred.mp hq)⟩)
            hN₁_prod
        exact hN₀_ae.and hN₁_ae
      have h_abs_int : Integrable (fun q ↦ |(B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) q|)
          (P₀.prod P₁) :=
        (hh_int.indicator hBc_prod).abs
      calc |∫ q, (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) q ∂(P₀.prod P₁)|
          ≤ ∫ q, |(B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) q| ∂(P₀.prod P₁) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ q, dom q ∂(P₀.prod P₁) :=
            integral_mono_ae h_abs_int hdom_int
              (hae_N.mono fun q hq ↦ htail_pt R hq.1 hq.2)
        _ = Err R := hdom_eq
    let h_step : E → E → ℝ := fun x y ↦ ∑ a : Fin m, ∑ b : Fin m,
      h (z a) (z b) * (S a).indicator (1 : E → ℝ) x * (S b).indicator (1 : E → ℝ) y
    have hone0 : Integrable (1 : E → ℝ) P₀ := integrable_const (1 : ℝ)
    have hone1 : Integrable (1 : E → ℝ) P₁ := integrable_const (1 : ℝ)
    have hstep_int : Integrable (Function.uncurry h_step) (P₀.prod P₁) := by
      refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
      have hint_a : Integrable (fun x ↦ h (z a) (z b) * (S a).indicator (1 : E → ℝ) x) P₀ :=
        (hone0.indicator (hS_meas a)).const_mul _
      have hint_b : Integrable (fun y ↦ (S b).indicator (1 : E → ℝ) y) P₁ :=
        hone1.indicator (hS_meas b)
      exact (hint_a.mul_prod hint_b).congr (ae_of_all _ fun q ↦ by
        simp [mul_assoc])
    have hstep_pop_eq : ∫ q, h_step q.1 q.2 ∂(P₀.prod P₁) =
        ∑ a : Fin m, ∑ b : Fin m,
          h (z a) (z b) * (∫ x, (S a).indicator (1 : E → ℝ) x ∂P₀) *
            (∫ y, (S b).indicator (1 : E → ℝ) y ∂P₁) := by
      have hstep_eq : (fun q : E × E ↦ h_step q.1 q.2) =
          fun q ↦ ∑ a : Fin m, ∑ b : Fin m,
            (h (z a) (z b) * (S a).indicator (1 : E → ℝ) q.1) *
              (S b).indicator (1 : E → ℝ) q.2 :=
        funext fun q ↦ by simp [h_step]
      rw [hstep_eq, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        ((hone0.indicator (hS_meas a)).const_mul _).mul_prod (hone1.indicator (hS_meas b))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦
        ((hone0.indicator (hS_meas a)).const_mul _).mul_prod (hone1.indicator (hS_meas b))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_prod_mul (f := fun x ↦ h (z a) (z b) * (S a).indicator (1 : E → ℝ) x)
        (g := fun y ↦ (S b).indicator (1 : E → ℝ) y), integral_const_mul]
    have hpop_inside_approx : |∫ q, (B R ×ˢ B R).indicator (Function.uncurry h) q ∂(P₀.prod P₁) -
        ∫ q, h_step q.1 q.2 ∂(P₀.prod P₁)| ≤ η := by
      change |∫ q, (B R ×ˢ B R).indicator (Function.uncurry h) q ∂(P₀.prod P₁) -
          ∫ q, Function.uncurry h_step q ∂(P₀.prod P₁)| ≤ η
      rw [← integral_sub (hh_int.indicator hBR_prod) hstep_int]
      calc |∫ q, ((B R ×ˢ B R).indicator (Function.uncurry h) q -
              Function.uncurry h_step q) ∂(P₀.prod P₁)|
          ≤ ∫ q, |(B R ×ˢ B R).indicator (Function.uncurry h) q -
              Function.uncurry h_step q| ∂(P₀.prod P₁) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : E × E, η ∂(P₀.prod P₁) :=
            integral_mono ((hh_int.indicator hBR_prod).sub hstep_int).abs (integrable_const η)
              fun q ↦ hS_approx q.1 q.2
        _ = η := by simp
    have hpop_split : (∫ x, ∫ y, h x y ∂P₁ ∂P₀) =
        (∫ q, (B R ×ˢ B R).indicator (Function.uncurry h) q ∂(P₀.prod P₁)) +
          ∫ q, (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) q ∂(P₀.prod P₁) := by
      change (∫ x, ∫ y, Function.uncurry h (x, y) ∂P₁ ∂P₀) = _
      rw [← integral_prod (Function.uncurry h) hh_int,
        ← integral_add (hh_int.indicator hBR_prod) (hh_int.indicator hBc_prod)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      have hadd := Set.indicator_self_add_compl (B R ×ˢ B R) (Function.uncurry h)
      exact (congrFun hadd q).symm
    filter_upwards [hae_X₀, hae_X₁, hae_ψ₀, hae_ψ₁, hae_t0ψ, hae_t01, hae_t1ψ, hae_t11,
      hae_S0, hae_S1] with ω hω_N₀ hω_N₁ hω_ψ₀ hω_ψ₁ hω_t0ψ hω_t01 hω_t1ψ hω_t11 hω_S0 hω_S1
    have htail_emp_tendsto : Tendsto (fun p : ℕ × ℕ ↦
        ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, t₀_ψ R (X₀ i ω)) +
          ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, ψ₀' (X₀ i ω)) *
            ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, t₁_1 R (X₁ j ω)) +
          ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, t₀_1 R (X₀ i ω)) *
            ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, ψ₁' (X₁ j ω)) +
          ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, t₁_ψ R (X₁ j ω)))
        (atTop ×ˢ atTop) (𝓝 (Err R)) :=
      (((hω_t0ψ.comp tendsto_fst).add ((hω_ψ₀.comp tendsto_fst).mul (hω_t11.comp tendsto_snd))).add
        ((hω_t01.comp tendsto_fst).mul (hω_ψ₁.comp tendsto_snd))).add (hω_t1ψ.comp tendsto_snd)
    have hstep_emp_tendsto : Tendsto (fun p : ℕ × ℕ ↦
        ∑ a : Fin m, ∑ b : Fin m,
          h (z a) (z b) *
            ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, (S a).indicator (1 : E → ℝ) (X₀ i ω)) *
            ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, (S b).indicator (1 : E → ℝ) (X₁ j ω)))
        (atTop ×ˢ atTop) (𝓝 (∫ q, h_step q.1 q.2 ∂(P₀.prod P₁))) := by
      rw [hstep_pop_eq]
      refine tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ ?_
      exact (tendsto_const_nhds.mul ((hω_S0 a).comp tendsto_fst)).mul
        ((hω_S1 b).comp tendsto_snd)
    have hev_pos : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 ∧ 1 ≤ p.2 :=
      (eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ))
    have hev_tail := htail_emp_tendsto.eventually (Metric.ball_mem_nhds (Err R) hη_pos)
    have hev_step := hstep_emp_tendsto.eventually
      (Metric.ball_mem_nhds (∫ q, h_step q.1 q.2 ∂(P₀.prod P₁)) hη_pos)
    filter_upwards [hev_pos, hev_tail, hev_step] with p hp_pos hp_tail hp_step
    rw [Real.dist_eq] at hp_tail hp_step
    have hn0_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp_pos.1)
    have hn1_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp_pos.2)
    have hn0 : (p.1 : ℝ) ≠ 0 := hn0_pos.ne'
    have hn1 : (p.2 : ℝ) ≠ 0 := hn1_pos.ne'
    have hn01_pos : 0 < 1 / ((p.1 : ℝ) * (p.2 : ℝ)) := one_div_pos.mpr (mul_pos hn0_pos hn1_pos)
    have hemp_split : (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2, h (X₀ i ω) (X₁ j ω) =
        (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2,
            (B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω) +
        (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2,
            (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (congrFun (Set.indicator_self_add_compl (B R ×ˢ B R) (Function.uncurry h))
        (X₀ i ω, X₁ j ω)).symm
    have hemp_tail_bound : |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
        ∑ i : Fin p.1, ∑ j : Fin p.2,
          (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)| < 2 * η := by
      have hsum_le : |∑ i : Fin p.1, ∑ j : Fin p.2,
            (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)| ≤
          (p.2 : ℝ) * (∑ i : Fin p.1, t₀_ψ R (X₀ i ω)) +
            (∑ i : Fin p.1, ψ₀' (X₀ i ω)) * (∑ j : Fin p.2, t₁_1 R (X₁ j ω)) +
            (∑ i : Fin p.1, t₀_1 R (X₀ i ω)) * (∑ j : Fin p.2, ψ₁' (X₁ j ω)) +
            (p.1 : ℝ) * (∑ j : Fin p.2, t₁_ψ R (X₁ j ω)) := by
        calc |∑ i : Fin p.1, ∑ j : Fin p.2,
              (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)|
            ≤ ∑ i : Fin p.1, |∑ j : Fin p.2,
                (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin p.1, ∑ j : Fin p.2,
                |(B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)| :=
              Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin p.1, ∑ j : Fin p.2,
                (t₀_ψ R (X₀ i ω) + ψ₀' (X₀ i ω) * t₁_1 R (X₁ j ω) +
                  t₀_1 R (X₀ i ω) * ψ₁' (X₁ j ω) + t₁_ψ R (X₁ j ω)) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                htail_pt R (hω_N₀ i) (hω_N₁ j)
          _ = _ := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      have havg_le : |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
            ∑ i : Fin p.1, ∑ j : Fin p.2,
              (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)| ≤
          ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, t₀_ψ R (X₀ i ω)) +
            ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, ψ₀' (X₀ i ω)) *
               ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, t₁_1 R (X₁ j ω)) +
            ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, t₀_1 R (X₀ i ω)) *
              ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, ψ₁' (X₁ j ω)) +
            ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, t₁_ψ R (X₁ j ω)) := by
        rw [abs_mul, abs_of_pos hn01_pos]
        calc (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
              |∑ i : Fin p.1, ∑ j : Fin p.2,
                (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)|
            ≤ (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
                ((p.2 : ℝ) * (∑ i : Fin p.1, t₀_ψ R (X₀ i ω)) +
                  (∑ i : Fin p.1, ψ₀' (X₀ i ω)) * (∑ j : Fin p.2, t₁_1 R (X₁ j ω)) +
                  (∑ i : Fin p.1, t₀_1 R (X₀ i ω)) * (∑ j : Fin p.2, ψ₁' (X₁ j ω)) +
                  (p.1 : ℝ) * (∑ j : Fin p.2, t₁_ψ R (X₁ j ω))) :=
              mul_le_mul_of_nonneg_left hsum_le hn01_pos.le
          _ = _ := by field_simp [hn0, hn1]
      have hdiff_lt : ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, t₀_ψ R (X₀ i ω)) +
            ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, ψ₀' (X₀ i ω)) *
              ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, t₁_1 R (X₁ j ω)) +
            ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, t₀_1 R (X₀ i ω)) *
              ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, ψ₁' (X₁ j ω)) +
            ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, t₁_ψ R (X₁ j ω)) < Err R + η := by
        linarith [(abs_lt.mp hp_tail).2]
      linarith
    have hemp_step_eq : (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω) =
        ∑ a : Fin m, ∑ b : Fin m,
          h (z a) (z b) *
            ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, (S a).indicator (1 : E → ℝ) (X₀ i ω)) *
            ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, (S b).indicator (1 : E → ℝ) (X₁ j ω)) := by
      let f0 : Fin m → Fin p.1 → ℝ := fun a i ↦ (S a).indicator (1 : E → ℝ) (X₀ i ω)
      let f1 : Fin m → Fin p.2 → ℝ := fun b j ↦ (S b).indicator (1 : E → ℝ) (X₁ j ω)
      have hexp : (∑ i : Fin p.1, ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω)) =
          ∑ a : Fin m, ∑ b : Fin m,
            h (z a) (z b) * (∑ i : Fin p.1, f0 a i) * (∑ j : Fin p.2, f1 b j) := by
        change (∑ i : Fin p.1, ∑ j : Fin p.2, ∑ a : Fin m, ∑ b : Fin m,
          h (z a) (z b) * f0 a i * f1 b j) = _
        conv_lhs => enter [2, i]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_lhs => enter [2, i]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hexp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change _ = h (z a) (z b) * ((1 / (p.1 : ℝ)) * ∑ i : Fin p.1, f0 a i) *
        ((1 / (p.2 : ℝ)) * ∑ j : Fin p.2, f1 b j)
      ring
    have hemp_inside_approx : |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2,
            (B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω) -
        (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω)| ≤ η := by
      rw [← mul_sub, abs_mul, abs_of_pos hn01_pos, ← Finset.sum_sub_distrib]
      have hsub_le : |∑ i : Fin p.1, ((∑ j : Fin p.2,
            (B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)) -
              ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω))| ≤ (p.1 : ℝ) * (p.2 : ℝ) * η := by
        calc |∑ i : Fin p.1, ((∑ j : Fin p.2,
              (B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)) -
                ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω))|
            ≤ ∑ i : Fin p.1, |(∑ j : Fin p.2,
                (B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)) -
                  ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin p.1, |∑ j : Fin p.2,
                ((B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω) -
                  h_step (X₀ i ω) (X₁ j ω))| := by
              simp_rw [Finset.sum_sub_distrib]
          _ ≤ ∑ i : Fin p.1, ∑ j : Fin p.2,
                |(B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω) -
                  h_step (X₀ i ω) (X₁ j ω)| :=
              Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin p.1, ∑ _ : Fin p.2, η :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                hS_approx (X₀ i ω) (X₁ j ω)
          _ = (p.1 : ℝ) * (p.2 : ℝ) * η := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      calc (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
            |∑ i : Fin p.1, ((∑ j : Fin p.2,
              (B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)) -
                ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω))|
          ≤ (1 / ((p.1 : ℝ) * (p.2 : ℝ))) * ((p.1 : ℝ) * (p.2 : ℝ) * η) :=
            mul_le_mul_of_nonneg_left hsub_le hn01_pos.le
        _ = η := by field_simp [hn0, hn1]
    have htri : |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2, h (X₀ i ω) (X₁ j ω) -
        ∫ x, ∫ y, h x y ∂P₁ ∂P₀| ≤
        |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2,
            (B R ×ˢ B R).indicator (Function.uncurry h) (X₀ i ω, X₁ j ω) -
          (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
            ∑ i : Fin p.1, ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω)| +
        |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω) -
          ∫ q, h_step q.1 q.2 ∂(P₀.prod P₁)| +
        |∫ q, h_step q.1 q.2 ∂(P₀.prod P₁) -
          ∫ q, (B R ×ˢ B R).indicator (Function.uncurry h) q ∂(P₀.prod P₁)| +
        |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2,
            (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) (X₀ i ω, X₁ j ω)| +
        |∫ q, (B R ×ˢ B R)ᶜ.indicator (Function.uncurry h) q ∂(P₀.prod P₁)| := by
      rw [hemp_split, hpop_split]
      have hid : ∀ a1 a2 b1 b2 s1 s2 : ℝ,
          (a1 + a2) - (b1 + b2) = (a1 - s1) + (s1 - s2) + (s2 - b1) + a2 + (-b2) :=
        fun _ _ _ _ _ _ ↦ by ring
      rw [hid _ _ _ _
        ((1 / ((p.1 : ℝ) * (p.2 : ℝ))) * ∑ i : Fin p.1, ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω))
        (∫ q, h_step q.1 q.2 ∂(P₀.prod P₁))]
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_neg _).le)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    have hp_step' : |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ i : Fin p.1, ∑ j : Fin p.2, h_step (X₀ i ω) (X₁ j ω) -
        ∫ q, h_step q.1 q.2 ∂(P₀.prod P₁)| < η := by
      rwa [hemp_step_eq]
    rw [abs_sub_comm (∫ q, h_step q.1 q.2 ∂(P₀.prod P₁))] at htri
    have hfin : |(1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
        ∑ i : Fin p.1, ∑ j : Fin p.2, h (X₀ i ω) (X₁ j ω) -
        ∫ x, ∫ y, h x y ∂P₁ ∂P₀| < 6 * η := by linarith
    have h6eq : 6 / ((k : ℝ) + 1) = 6 * η := by simp [η]; ring
    rwa [h6eq]
  filter_upwards [ae_all_iff.mpr hstep_ae] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / ε)
  have hk_lt : 6 / ((k : ℝ) + 1) < ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk_pos]
    have h6 : 6 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    nlinarith [hε]
  exact (hω k).mono fun p hp ↦ by
    rw [Real.dist_eq]
    exact lt_trans hp hk_lt

private lemma tendsto_ae_double_empirical_offDiag_of_cross {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {P : Measure E} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hX_law : ∀ i, HasLaw (X i) P μ)
    (hX_indep : Pairwise fun i i' ↦ IndepFun (X i) (X i') μ)
    (h : E → E → ℝ) (hh_cont : Continuous (Function.uncurry h))
    (ψ : E → ℝ) (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_int : Integrable ψ P)
    (hh_le : ∀ x y, |h x y| ≤ ψ x + ψ y) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, h (X i ω) (X j ω))
      atTop (𝓝 (∫ x, ∫ x', h x x' ∂P ∂P)) := by
  have _ : IsProbabilityMeasure μ := (hX_law 0).isProbabilityMeasure
  have hcross := tendsto_ae_double_empirical_cross hX_law hX_indep hX_law hX_indep
    h hh_cont ψ ψ hψ_nn hψ_nn hψ_int hψ_int hh_le
  let g_diag : E → ℝ := fun x ↦ h x x
  have hg_cont : Continuous g_diag := hh_cont.comp (continuous_id.prodMk continuous_id)
  have hg_int : Integrable g_diag P :=
    (hψ_int.add hψ_int).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      simp only [g_diag, Real.norm_eq_abs, Pi.add_apply]; exact hh_le x x)
  have hdiag_lln := tendsto_ae_fin_empirical_mean hX_law hX_indep hg_cont.measurable hg_int
  filter_upwards [hcross, hdiag_lln] with ω hω_cross hω_diag
  have hdiag_full : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) * (n : ℝ))) * ∑ i : Fin n, h (X i ω) (X i ω))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) : ℕ → ℝ) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hprod := hinv.mul hω_diag
    rw [zero_mul] at hprod
    refine hprod.congr fun n ↦ ?_
    ring
  have hfull : Tendsto (fun n : ℕ ↦
      (1 / ((n : ℝ) * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, h (X i ω) (X j ω))
      atTop (𝓝 (∫ x, ∫ x', h x x' ∂P ∂P)) :=
    (hω_cross.comp (tendsto_id.prodMk tendsto_id)).congr fun _ ↦ rfl
  have hdiff : Tendsto (fun n : ℕ ↦
      (1 / ((n : ℝ) * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, h (X i ω) (X j ω))
      atTop (𝓝 (∫ x, ∫ x', h x x' ∂P ∂P)) := by
    have hsub := hfull.sub hdiag_full
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, h (X i ω) (X j ω)) -
        ∑ i : Fin n, h (X i ω) (X i ω) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, h (X i ω) (X j ω) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ h (X i ω) (X j ω))
        (Finset.mem_univ i)]
      ring
    rw [← hsplit]; ring
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_one_div_atTop_nhds_zero_nat).inv₀ (by norm_num)
    refine h1.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    dsimp only
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp [hn0, hn1]
  have hfin := hratio.mul hdiff
  rw [one_mul] at hfin
  refine hfin.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcoef : ((n : ℝ) / ((n : ℝ) - 1)) * (1 / ((n : ℝ) * (n : ℝ))) =
      1 / ((n : ℝ) * ((n : ℝ) - 1)) := by field_simp [hn0, hn1]
  rw [← mul_assoc, hcoef]

private lemma tendsto_ae_double_empirical_fullSq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {P : Measure E} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hX_law : ∀ i, HasLaw (X i) P μ)
    (hX_indep : Pairwise fun i i' ↦ IndepFun (X i) (X i') μ)
    (h : E → E → ℝ) (hh_cont : Continuous (Function.uncurry h))
    (ψ : E → ℝ) (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_int : Integrable ψ P)
    (hh_le : ∀ x y, |h x y| ≤ ψ x + ψ y) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, h (X i ω) (X j ω))
      atTop (𝓝 (∫ x, ∫ x', h x x' ∂P ∂P)) := by
  refine (tendsto_ae_double_empirical_cross hX_law hX_indep hX_law hX_indep
    h hh_cont ψ ψ hψ_nn hψ_nn hψ_int hψ_int hh_le).mono fun ω hω ↦ ?_
  refine (hω.comp (tendsto_id.prodMk tendsto_id)).congr fun n ↦ ?_
  dsimp; rw [sq]

/-- **Strong consistency of `uncensoredMmdVStat`**: on any proper
second-countable Banach space `E`, if `K : E → E → ℝ` is continuous and bounded on the product
supports by nonnegative integrable envelopes `ψ₀` (for `P₀`) and `ψ₁` (for `P₁`), i.e.
`|K x x'| ≤ ψ₀ x + ψ₀ x'`, `|K y y'| ≤ ψ₁ y + ψ₁ y'`, and `|K x y| ≤ ψ₀ x + ψ₁ y`, then
`uncensoredMmdVStat K (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω)` converges
almost surely along `atTop ×ˢ atTop` to `mmdSq K P₀ P₁`. -/
theorem tendsto_ae_uncensoredMmdVStat {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {P₀ P₁ : Measure E}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → E}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ) (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (K : E → E → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (ψ₀ ψ₁ : E → ℝ) (hψ₀_nn : ∀ x, 0 ≤ ψ₀ x) (hψ₁_nn : ∀ y, 0 ≤ ψ₁ y)
    (hψ₀_int : Integrable ψ₀ P₀) (hψ₁_int : Integrable ψ₁ P₁)
    (hK_00 : ∀ x x', |K x x'| ≤ ψ₀ x + ψ₀ x') (hK_11 : ∀ y y', |K y y'| ≤ ψ₁ y + ψ₁ y')
    (hK_01 : ∀ x y, |K x y| ≤ ψ₀ x + ψ₁ y) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdVStat K (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq K P₀ P₁)) := by
  have h00 := tendsto_ae_double_empirical_fullSq hX₀_law hX₀_indep K hK_cont ψ₀ hψ₀_nn hψ₀_int hK_00
  have h11 := tendsto_ae_double_empirical_fullSq hX₁_law hX₁_indep K hK_cont ψ₁ hψ₁_nn hψ₁_int hK_11
  have h01 := tendsto_ae_double_empirical_cross hX₀_law hX₀_indep hX₁_law hX₁_indep
    K hK_cont ψ₀ ψ₁ hψ₀_nn hψ₁_nn hψ₀_int hψ₁_int hK_01
  filter_upwards [h00, h11, h01] with ω hω00 hω11 hω01
  have hcomb := ((hω00.comp tendsto_fst).add (hω11.comp tendsto_snd)).sub
    (hω01.const_mul 2)
  rw [← mmdSq_def] at hcomb
  refine hcomb.congr fun p ↦ ?_
  dsimp; rw [uncensoredMmdVStat_def]; ring

/-- **Strong consistency of `uncensoredMmdUStat`**: under the same integrable
envelope conditions, `uncensoredMmdUStat K` converges almost surely along `atTop ×ˢ atTop` to
`mmdSq K P₀ P₁`. -/
theorem tendsto_ae_uncensoredMmdUStat {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {P₀ P₁ : Measure E}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → E}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ) (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (K : E → E → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (ψ₀ ψ₁ : E → ℝ) (hψ₀_nn : ∀ x, 0 ≤ ψ₀ x) (hψ₁_nn : ∀ y, 0 ≤ ψ₁ y)
    (hψ₀_int : Integrable ψ₀ P₀) (hψ₁_int : Integrable ψ₁ P₁)
    (hK_00 : ∀ x x', |K x x'| ≤ ψ₀ x + ψ₀ x') (hK_11 : ∀ y y', |K y y'| ≤ ψ₁ y + ψ₁ y')
    (hK_01 : ∀ x y, |K x y| ≤ ψ₀ x + ψ₁ y) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdUStat K (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq K P₀ P₁)) := by
  have h00 := tendsto_ae_double_empirical_offDiag_of_cross hX₀_law hX₀_indep
    K hK_cont ψ₀ hψ₀_nn hψ₀_int hK_00
  have h11 := tendsto_ae_double_empirical_offDiag_of_cross hX₁_law hX₁_indep
    K hK_cont ψ₁ hψ₁_nn hψ₁_int hK_11
  have h01 := tendsto_ae_double_empirical_cross hX₀_law hX₀_indep hX₁_law hX₁_indep
    K hK_cont ψ₀ ψ₁ hψ₀_nn hψ₁_nn hψ₀_int hψ₁_int hK_01
  filter_upwards [h00, h11, h01] with ω hω00 hω11 hω01
  have hcomb := ((hω00.comp tendsto_fst).add (hω11.comp tendsto_snd)).sub
    (hω01.const_mul 2)
  rw [← mmdSq_def] at hcomb
  refine hcomb.congr fun p ↦ ?_
  dsimp; rw [uncensoredMmdUStat_def]; ring

/-- Bounded continuous-kernel specialization of `tendsto_ae_uncensoredMmdVStat`. -/
theorem tendsto_ae_uncensoredMmdVStat_of_bounded {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {P₀ P₁ : Measure E}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → E}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ) (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (K : E → E → ℝ) (hK_cont : Continuous (Function.uncurry K))
    {C : ℝ} (hC : 0 ≤ C) (hK_bd : ∀ x y, |K x y| ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdVStat K (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq K P₀ P₁)) :=
  tendsto_ae_uncensoredMmdVStat hX₀_law hX₀_indep hX₁_law hX₁_indep K hK_cont
    (fun _ ↦ C) (fun _ ↦ C) (fun _ ↦ hC) (fun _ ↦ hC) (integrable_const C) (integrable_const C)
    (fun x x' ↦ (hK_bd x x').trans (by linarith)) (fun y y' ↦ (hK_bd y y').trans (by linarith))
    (fun x y ↦ (hK_bd x y).trans (by linarith))

/-- Bounded continuous-kernel specialization of `tendsto_ae_uncensoredMmdUStat`. -/
theorem tendsto_ae_uncensoredMmdUStat_of_bounded {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {P₀ P₁ : Measure E}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → E}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ) (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ)
    (K : E → E → ℝ) (hK_cont : Continuous (Function.uncurry K))
    {C : ℝ} (hC : 0 ≤ C) (hK_bd : ∀ x y, |K x y| ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdUStat K (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq K P₀ P₁)) :=
  tendsto_ae_uncensoredMmdUStat hX₀_law hX₀_indep hX₁_law hX₁_indep K hK_cont
    (fun _ ↦ C) (fun _ ↦ C) (fun _ ↦ hC) (fun _ ↦ hC) (integrable_const C) (integrable_const C)
    (fun x x' ↦ (hK_bd x x').trans (by linarith)) (fun y y' ↦ (hK_bd y y').trans (by linarith))
    (fun x y ↦ (hK_bd x y).trans (by linarith))

private lemma norm_sub_rpow_continuous_and_bound {d : ℕ} {α : ℝ} (hα : 0 < α) :
    Continuous (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ α) ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        |‖x - y‖ ^ α| ≤ (2 : ℝ) ^ α * ‖x‖ ^ α + (2 : ℝ) ^ α * ‖y‖ ^ α := by
  refine ⟨((continuous_fst.sub continuous_snd).norm).rpow_const fun _ ↦ Or.inr hα.le,
    fun x y ↦ ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
  calc ‖x - y‖ ^ α
      ≤ (‖x‖ + ‖y‖) ^ α := Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x y) hα.le
    _ ≤ (2 * max ‖x‖ ‖y‖) ^ α :=
        Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]) hα.le
    _ = (2 : ℝ) ^ α * (max ‖x‖ ‖y‖) ^ α :=
        Real.mul_rpow (by positivity) (le_max_of_le_left (norm_nonneg x))
    _ ≤ (2 : ℝ) ^ α * (‖x‖ ^ α + ‖y‖ ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖x‖ ‖y‖ with hxy | hyx
        · rw [max_eq_right hxy]
          linarith [Real.rpow_nonneg (norm_nonneg x) α]
        · rw [max_eq_left hyx]
          linarith [Real.rpow_nonneg (norm_nonneg y) α]
    _ = _ := by ring

/-- **Strong consistency of `uncensoredEnergyVStat`**: for `0 < α` and i.i.d.
samples with finite $\alpha$-th moments, `uncensoredEnergyVStat α` converges almost surely along
`atTop ×ˢ atTop` to `alphaEnergyDist α P₀ P₁`. -/
theorem tendsto_ae_uncensoredEnergyVStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {α : ℝ} (hα : 0 < α) {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP₀ : Integrable (fun x ↦ ‖x‖ ^ α) P₀) (hP₁ : Integrable (fun y ↦ ‖y‖ ^ α) P₁)
    {X₀ X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredEnergyVStat α (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (alphaEnergyDist α P₀ P₁)) := by
  let ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦ ‖x - y‖ ^ α
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (2 : ℝ) ^ α * ‖x‖ ^ α
  obtain ⟨hρ_cont, hρ_le⟩ := norm_sub_rpow_continuous_and_bound (d := d) hα
  have hψ_nn : ∀ x, 0 ≤ ψ x :=
    fun x ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) α)
  have h00 := tendsto_ae_double_empirical_fullSq hX₀_law hX₀_indep ρ hρ_cont ψ hψ_nn
    (hP₀.const_mul ((2 : ℝ) ^ α)) hρ_le
  have h11 := tendsto_ae_double_empirical_fullSq hX₁_law hX₁_indep ρ hρ_cont ψ hψ_nn
    (hP₁.const_mul ((2 : ℝ) ^ α)) hρ_le
  have h01 := tendsto_ae_double_empirical_cross hX₀_law hX₀_indep hX₁_law hX₁_indep
    ρ hρ_cont ψ ψ hψ_nn hψ_nn (hP₀.const_mul ((2 : ℝ) ^ α)) (hP₁.const_mul ((2 : ℝ) ^ α)) hρ_le
  filter_upwards [h00, h11, h01] with ω hω00 hω11 hω01
  have hcomb := ((hω01.const_mul 2).sub (hω00.comp tendsto_fst)).sub
    (hω11.comp tendsto_snd)
  rw [← alphaEnergyDist_def] at hcomb
  refine hcomb.congr fun p ↦ ?_
  dsimp; rw [uncensoredEnergyVStat_def]; ring

/-- **Strong consistency of `uncensoredEnergyUStat`**: for `0 < α` and i.i.d.
samples with finite $\alpha$-th moments, `uncensoredEnergyUStat α` converges almost surely along
`atTop ×ˢ atTop` to `alphaEnergyDist α P₀ P₁`. -/
theorem tendsto_ae_uncensoredEnergyUStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {α : ℝ} (hα : 0 < α) {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP₀ : Integrable (fun x ↦ ‖x‖ ^ α) P₀) (hP₁ : Integrable (fun y ↦ ‖y‖ ^ α) P₁)
    {X₀ X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredEnergyUStat α (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (alphaEnergyDist α P₀ P₁)) := by
  let ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦ ‖x - y‖ ^ α
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (2 : ℝ) ^ α * ‖x‖ ^ α
  obtain ⟨hρ_cont, hρ_le⟩ := norm_sub_rpow_continuous_and_bound (d := d) hα
  have hψ_nn : ∀ x, 0 ≤ ψ x :=
    fun x ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) α)
  have h00 := tendsto_ae_double_empirical_offDiag_of_cross hX₀_law hX₀_indep ρ hρ_cont ψ hψ_nn
    (hP₀.const_mul ((2 : ℝ) ^ α)) hρ_le
  have h11 := tendsto_ae_double_empirical_offDiag_of_cross hX₁_law hX₁_indep ρ hρ_cont ψ hψ_nn
    (hP₁.const_mul ((2 : ℝ) ^ α)) hρ_le
  have h01 := tendsto_ae_double_empirical_cross hX₀_law hX₀_indep hX₁_law hX₁_indep
    ρ hρ_cont ψ ψ hψ_nn hψ_nn (hP₀.const_mul ((2 : ℝ) ^ α)) (hP₁.const_mul ((2 : ℝ) ^ α)) hρ_le
  filter_upwards [h00, h11, h01] with ω hω00 hω11 hω01
  have hcomb := ((hω01.const_mul 2).sub (hω00.comp tendsto_fst)).sub
    (hω11.comp tendsto_snd)
  rw [← alphaEnergyDist_def] at hcomb
  refine hcomb.congr fun p ↦ ?_
  dsimp; rw [uncensoredEnergyUStat_def]; ring

/-- **Strong consistency of 1D `realUncensoredEnergyVStat`**: for `0 < α` and i.i.d. real samples
with finite $\alpha$-th moments, `realUncensoredEnergyVStat α` converges almost surely along
`atTop ×ˢ atTop` to `realAlphaEnergyDist α P₀ P₁`. -/
theorem tendsto_ae_realUncensoredEnergyVStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP₀ : Integrable (fun x ↦ |x| ^ α) P₀) (hP₁ : Integrable (fun y ↦ |y| ^ α) P₁)
    {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      realUncensoredEnergyVStat α (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (realAlphaEnergyDist α P₀ P₁)) := by
  let e := euclideanFinOneEquiv.symm
  have he_meas : Measurable e := e.continuous.measurable
  have _ : IsProbabilityMeasure (P₀.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P₁.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have hQ₀ : Integrable (fun z ↦ ‖z‖ ^ α) (P₀.map e) :=
    e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP₀.congr (ae_of_all _ fun _ ↦ by dsimp; rw [e.norm_map, Real.norm_eq_abs]))
  have hQ₁ : Integrable (fun z ↦ ‖z‖ ^ α) (P₁.map e) :=
    e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP₁.congr (ae_of_all _ fun _ ↦ by dsimp; rw [e.norm_map, Real.norm_eq_abs]))
  have hcon := tendsto_ae_uncensoredEnergyVStat hα hQ₀ hQ₁
    (fun i ↦ (hasLaw_map he_meas.aemeasurable).comp (hX₀_law i))
    (fun _ _ hii' ↦ (hX₀_indep hii').comp he_meas he_meas)
    (fun j ↦ (hasLaw_map he_meas.aemeasurable).comp (hX₁_law j))
    (fun _ _ hjj' ↦ (hX₁_indep hjj').comp he_meas he_meas)
  rw [← realAlphaEnergyDist_eq_alphaEnergyDist_fin_one] at hcon
  refine hcon.mono fun ω hω ↦ hω.congr fun p ↦ ?_
  exact uncensoredEnergyVStat_comp_euclideanFinOneEquiv_symm α _ _

/-- **Strong consistency of 1D `realUncensoredEnergyUStat`**: for `0 < α` and i.i.d. real samples
with finite $\alpha$-th moments, `realUncensoredEnergyUStat α` converges almost surely along
`atTop ×ˢ atTop` to `realAlphaEnergyDist α P₀ P₁`. -/
theorem tendsto_ae_realUncensoredEnergyUStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP₀ : Integrable (fun x ↦ |x| ^ α) P₀) (hP₁ : Integrable (fun y ↦ |y| ^ α) P₁)
    {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      realUncensoredEnergyUStat α (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (realAlphaEnergyDist α P₀ P₁)) := by
  let e := euclideanFinOneEquiv.symm
  have he_meas : Measurable e := e.continuous.measurable
  have _ : IsProbabilityMeasure (P₀.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P₁.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have hQ₀ : Integrable (fun z ↦ ‖z‖ ^ α) (P₀.map e) :=
    e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP₀.congr (ae_of_all _ fun _ ↦ by dsimp; rw [e.norm_map, Real.norm_eq_abs]))
  have hQ₁ : Integrable (fun z ↦ ‖z‖ ^ α) (P₁.map e) :=
    e.isometry.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hP₁.congr (ae_of_all _ fun _ ↦ by dsimp; rw [e.norm_map, Real.norm_eq_abs]))
  have hcon := tendsto_ae_uncensoredEnergyUStat hα hQ₀ hQ₁
    (fun i ↦ (hasLaw_map he_meas.aemeasurable).comp (hX₀_law i))
    (fun _ _ hii' ↦ (hX₀_indep hii').comp he_meas he_meas)
    (fun j ↦ (hasLaw_map he_meas.aemeasurable).comp (hX₁_law j))
    (fun _ _ hjj' ↦ (hX₁_indep hjj').comp he_meas he_meas)
  rw [← realAlphaEnergyDist_eq_alphaEnergyDist_fin_one] at hcon
  refine hcon.mono fun ω hω ↦ hω.congr fun p ↦ ?_
  exact uncensoredEnergyUStat_comp_euclideanFinOneEquiv_symm α _ _

/-- Strong consistency of `uncensoredMmdVStat` for `gaussianKernel σ` (`0 ≤ σ`). -/
theorem tendsto_ae_uncensoredMmdVStat_gaussianKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {X₀ X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdVStat (gaussianKernel σ)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (gaussianKernel σ) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdVStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (gaussianKernel σ) (continuous_gaussianKernel σ) zero_le_one
    fun x y ↦ by
      rw [abs_of_nonneg (gaussianKernel_nonneg σ x y)]
      exact gaussianKernel_le_one hσ x y

/-- Strong consistency of `uncensoredMmdUStat` for `gaussianKernel σ` (`0 ≤ σ`). -/
theorem tendsto_ae_uncensoredMmdUStat_gaussianKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {X₀ X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdUStat (gaussianKernel σ)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (gaussianKernel σ) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdUStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (gaussianKernel σ) (continuous_gaussianKernel σ) zero_le_one
    fun x y ↦ by
      rw [abs_of_nonneg (gaussianKernel_nonneg σ x y)]
      exact gaussianKernel_le_one hσ x y

/-- Strong consistency of `uncensoredMmdVStat` for `laplacianKernel γ` (`0 ≤ γ`). -/
theorem tendsto_ae_uncensoredMmdVStat_laplacianKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ : ℝ} (hγ : 0 ≤ γ) {P₀ P₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdVStat (laplacianKernel γ)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (laplacianKernel γ) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdVStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (laplacianKernel γ) (continuous_laplacianKernel γ) zero_le_one
    fun x y ↦ by
      rw [abs_of_nonneg (laplacianKernel_nonneg γ x y)]
      exact laplacianKernel_le_one hγ x y

/-- Strong consistency of `uncensoredMmdUStat` for `laplacianKernel γ` (`0 ≤ γ`). -/
theorem tendsto_ae_uncensoredMmdUStat_laplacianKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ : ℝ} (hγ : 0 ≤ γ) {P₀ P₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdUStat (laplacianKernel γ)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (laplacianKernel γ) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdUStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (laplacianKernel γ) (continuous_laplacianKernel γ) zero_le_one
    fun x y ↦ by
      rw [abs_of_nonneg (laplacianKernel_nonneg γ x y)]
      exact laplacianKernel_le_one hγ x y

/-- Strong consistency of `uncensoredMmdVStat` for `rationalQuadraticKernel c β`
(`0 < c`, `0 ≤ β`). -/
theorem tendsto_ae_uncensoredMmdVStat_rationalQuadraticKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdVStat (rationalQuadraticKernel c β)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (rationalQuadraticKernel c β) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdVStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (rationalQuadraticKernel c β) (continuous_rationalQuadraticKernel hc β)
    (Real.rpow_nonneg hc.le (-β))
    fun x y ↦ by
      rw [abs_of_nonneg (rationalQuadraticKernel_pos hc β x y).le]
      exact rationalQuadraticKernel_le hc hβ x y

/-- Strong consistency of `uncensoredMmdUStat` for `rationalQuadraticKernel c β`
(`0 < c`, `0 ≤ β`). -/
theorem tendsto_ae_uncensoredMmdUStat_rationalQuadraticKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdUStat (rationalQuadraticKernel c β)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (rationalQuadraticKernel c β) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdUStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (rationalQuadraticKernel c β) (continuous_rationalQuadraticKernel hc β)
    (Real.rpow_nonneg hc.le (-β))
    fun x y ↦ by
      rw [abs_of_nonneg (rationalQuadraticKernel_pos hc β x y).le]
      exact rationalQuadraticKernel_le hc hβ x y

/-- Strong consistency of `uncensoredMmdVStat` for 1D `realRationalQuadraticKernel c β`
(`0 < c`, `0 ≤ β`). -/
theorem tendsto_ae_uncensoredMmdVStat_realRationalQuadraticKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdVStat (realRationalQuadraticKernel c β)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (realRationalQuadraticKernel c β) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdVStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (realRationalQuadraticKernel c β) (continuous_realRationalQuadraticKernel hc β)
    (Real.rpow_nonneg hc.le (-β))
    fun x y ↦ by
      rw [abs_of_nonneg (realRationalQuadraticKernel_pos hc β x y).le]
      exact realRationalQuadraticKernel_le hc hβ x y

/-- Strong consistency of `uncensoredMmdUStat` for 1D `realRationalQuadraticKernel c β`
(`0 < c`, `0 ≤ β`). -/
theorem tendsto_ae_uncensoredMmdUStat_realRationalQuadraticKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀_law : ∀ i, HasLaw (X₀ i) P₀ μ) (hX₀_indep : Pairwise fun i i' ↦ IndepFun (X₀ i) (X₀ i') μ)
    (hX₁_law : ∀ j, HasLaw (X₁ j) P₁ μ)
    (hX₁_indep : Pairwise fun j j' ↦ IndepFun (X₁ j) (X₁ j') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
      uncensoredMmdUStat (realRationalQuadraticKernel c β)
        (fun i : Fin p.1 ↦ X₀ i ω) (fun j : Fin p.2 ↦ X₁ j ω))
      (atTop ×ˢ atTop) (𝓝 (mmdSq (realRationalQuadraticKernel c β) P₀ P₁)) :=
  tendsto_ae_uncensoredMmdUStat_of_bounded hX₀_law hX₀_indep hX₁_law hX₁_indep
    (realRationalQuadraticKernel c β) (continuous_realRationalQuadraticKernel hc β)
    (Real.rpow_nonneg hc.le (-β))
    fun x y ↦ by
      rw [abs_of_nonneg (realRationalQuadraticKernel_pos hc β x y).le]
      exact realRationalQuadraticKernel_le hc hβ x y

end Papers.arxiv_1901_00833
