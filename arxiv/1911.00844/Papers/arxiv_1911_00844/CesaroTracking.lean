module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Kungurtsev, "Distributed
   Stochastic Nonsmooth Nonconvex Optimization", arXiv:1911.00844v1,
   https://arxiv.org/abs/1911.00844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_00844.Inclusion

/-!
# Cesàro Active-Set Averaging Bridge for `arXiv:1911.00844v1`

Formalization of the active-set Cesàro-averaging step in the proof of Theorem 2
(`main.tex`, `ll. 486–505`):

- `isKushnerClarkNoise_of_cesaro_zero`: derives Kushner–Clark negligibility of bounded
  uniformly Cesàro-zero perturbations directly from `ODE.exists_perturbed_decomp_of_cesaro`.
- `isKushnerClarkNoise_indicator_bad_of_cesaro`: specializes `isKushnerClarkNoise_of_cesaro_zero`
  to bounded perturbations supported on an index set `bad : Set ℕ` of uniform Cesàro density `0`.
- `meanIterate_inclusion_of_cesaro_activeSet`: implements the active-set comparison argument
  (`ll. 486–504`) between `g_comp i (j_act k i) (x k i)` and active selections at
  `Matrix.agentMean (x k)`, combining Lipschitz consensus error (`l. 488`) with
  `isKushnerClarkNoise_indicator_bad_of_cesaro` and `tracksInclusionICT_of_perturbed`.

## Main declarations

- `Papers.arxiv_1911_00844.isKushnerClarkNoise_of_cesaro_zero`
- `Papers.arxiv_1911_00844.isKushnerClarkNoise_indicator_bad_of_cesaro`
- `Papers.arxiv_1911_00844.meanIterate_inclusion_of_cesaro_activeSet`

## Source correspondence

- `main.tex`, `ll. 486–505` (Theorem 2).

## Formalization Notes

- As counterexampled in `Papers/arxiv_1911_00844/Errata.lean` (see `README.md`,
  `## Formalization Notes`), nonzero martingale noise does not force `x^k_{(i)} ∉ Z` or vanishing
  active-set mismatch density (`ll. 497–504`). The unconditional tracking theorems in
  `Papers/arxiv_1911_00844/Inclusion.lean` bypass this step, while
  `meanIterate_inclusion_of_cesaro_activeSet` captures the paper's explicit Cesàro proof under the
  explicit Cesàro active-set density and slowly varying step-size hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_1911_00844

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace Matrix Pointwise

section CesaroActiveSetBridge

private lemma finset_sum_mem_sum_set {ι E : Type*} [AddCommMonoid E]
    (s : Finset ι) {S : ι → Set E} {v : ι → E} (hv : ∀ i ∈ s, v i ∈ S i) :
    (∑ i ∈ s, v i) ∈ ∑ i ∈ s, S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact Set.add_mem_add (hv a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))

/-- **Uniform Cesàro-zero residuals are Kushner–Clark negligible**: derived via
`ODE.exists_perturbed_decomp_of_cesaro` with singleton field `fun _ ↦ {0}` and constant-in-space
drift `fun k _ ↦ r k`. -/
theorem isKushnerClarkNoise_of_cesaro_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℕ → ℝ} {r : ℕ → E} (hη_pos : ∀ k, 0 < η k) (hη_zero : Tendsto η atTop (𝓝 0))
    (hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      ProbabilityTheory.stepClock η j ≤ ProbabilityTheory.stepClock η k + Δ →
        |η j - η k| ≤ ε * η k)
    (hr_bdd : ∃ M : ℝ, ∀ k, ‖r k‖ ≤ M)
    (hr_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀,
      ‖(j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), r l‖ < ε) :
    ProbabilityTheory.IsKushnerClarkNoise η r := by
  let H : E → Set E := fun _ ↦ {0}
  have hH : ∀ x : E, (H x).Nonempty := fun _ ↦ ⟨0, Set.mem_singleton 0⟩
  let z : ℕ → E := Nat.rec 0 fun k acc ↦ acc + η k • (-r k)
  let g : ℕ → E → E := fun k _ ↦ r k
  let ζ : ℕ → E := fun _ ↦ 0
  have hstep : ∀ k, z (k + 1) = z k + η k • (-g k (z k) + ζ k) := fun k ↦ by
    change z k + η k • (-r k) = _; simp [g, ζ]
  have hzK : ∀ k, z k ∈ (Set.univ : Set E) := fun _ ↦ trivial
  obtain ⟨M, hM⟩ := hr_bdd
  have hg_bdd : ∃ M_g : ℝ, ∀ k, ∀ x ∈ (Set.univ : Set E), ‖g k x‖ ≤ M_g :=
    ⟨M, fun k _ _ ↦ hM k⟩
  have hg_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ x ∈ (Set.univ : Set E),
      ∀ y ∈ (Set.univ : Set E), dist x y < δ → dist (g k x) (g k y) < ε :=
    fun ε hε ↦ ⟨1, one_pos, fun k _ _ _ _ _ ↦ by simpa [g] using hε⟩
  have hg_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ (Set.univ : Set E),
      Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (H x) < ε := by
    intro ε hε
    obtain ⟨J₀, K₀, hJK⟩ := hr_cesaro ε hε
    refine ⟨J₀, K₀, fun k hk j hj x _ ↦ ?_⟩
    simpa [H, g, Metric.infDist_singleton, dist_zero_right] using hJK k hk j hj
  have hζ : ProbabilityTheory.IsKushnerClarkNoise η ζ :=
    ODE.isKushnerClarkNoise_of_tendsto_zero (fun k ↦ (hη_pos k).le) tendsto_const_nhds
  obtain ⟨d, ζ', δ, hstep', hd_pert, hδ_zero, hζ'⟩ :=
    ODE.exists_perturbed_decomp_of_cesaro hH hη_pos hη_zero hη_var hstep hzK hg_bdd hg_equi
      hg_cesaro hζ
  have hd_norm : ∀ k, ‖d k‖ ≤ δ k := fun k ↦ by
    obtain ⟨_, _, w, hw, hdw⟩ := hd_pert k
    rw [Set.mem_singleton_iff.mp hw, dist_zero_right] at hdw
    exact hdw
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _) hd_norm hδ_zero
  have hr_eq : r = fun k ↦ d k - ζ' k := by
    ext k
    have h1 := hstep k
    have h2 := hstep' k
    simp only [g, ζ, add_zero] at h1
    have hsmul : η k • (-r k) = η k • (-d k + ζ' k) := by
      have := h1.symm.trans h2
      exact add_left_cancel this
    have hneg : -r k = -d k + ζ' k := (smul_right_inj (hη_pos k).ne').mp hsmul
    calc r k = -(-r k) := (neg_neg _).symm
      _ = -(-d k + ζ' k) := by rw [hneg]
      _ = d k - ζ' k := by abel
  rw [hr_eq]
  exact ODE.isKushnerClarkNoise_sub
    (ODE.isKushnerClarkNoise_of_tendsto_zero (fun k ↦ (hη_pos k).le) hd_zero) hζ'

/-- Bounded residuals supported on a Cesàro-density-zero index set `bad : Set ℕ` are
Kushner–Clark negligible. -/
theorem isKushnerClarkNoise_indicator_bad_of_cesaro {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η : ℕ → ℝ} {r : ℕ → E} {bad : Set ℕ} (hη_pos : ∀ k, 0 < η k)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      ProbabilityTheory.stepClock η j ≤ ProbabilityTheory.stepClock η k + Δ →
        |η j - η k| ≤ ε * η k)
    (hr_bdd : ∃ M : ℝ, ∀ k, ‖r k‖ ≤ M) (hr_supp : ∀ k ∉ bad, r k = 0)
    (hbad_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀,
      (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), bad.indicator (fun _ ↦ (1 : ℝ)) l < ε) :
    ProbabilityTheory.IsKushnerClarkNoise η r := by
  obtain ⟨M₀, hM₀⟩ := hr_bdd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine isKushnerClarkNoise_of_cesaro_zero hη_pos hη_zero hη_var ⟨M, fun k ↦ (hM₀ k).trans
    (le_max_left _ _)⟩ fun ε hε ↦ ?_
  obtain ⟨J₀, K₀, hJK⟩ := hbad_cesaro (ε / M) (div_pos hε hM_pos)
  refine ⟨max J₀ 1, K₀, fun k hk j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hr_ind : ∀ l, ‖r l‖ ≤ M * bad.indicator (fun _ ↦ (1 : ℝ)) l := fun l ↦ by
    by_cases hl : l ∈ bad
    · rw [Set.indicator_of_mem hl, mul_one]
      exact (hM₀ l).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hl, mul_zero, hr_supp l hl, norm_zero]
  have hfreq := hJK k hk j (le_trans (le_max_left _ _) hj)
  calc ‖(j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), r l‖
      = (j : ℝ)⁻¹ * ‖∑ l ∈ Finset.Ico k (k + j), r l‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hj_pos.le)]
    _ ≤ (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), ‖r l‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hj_pos.le)
    _ ≤ (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), M * bad.indicator (fun _ ↦ (1 : ℝ)) l :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hr_ind l)
          (inv_nonneg.mpr hj_pos.le)
    _ = M * ((j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), bad.indicator (fun _ ↦ (1 : ℝ)) l) := by
        rw [← Finset.mul_sum]; ring
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hfreq hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Active-set Cesàro-averaging bridge matching the proof structure of Theorem 2
(`main.tex`, `ll. 486–505`): decomposing `g_est k i = g_comp i (j_act k i) (x k i)` via active
selections at `Matrix.agentMean (x k)`, Lipschitz consensus error, and Cesàro-negligible
active-set mismatch yields `TracksInclusionICT`. -/
theorem meanIterate_inclusion_of_cesaro_activeSet {n m : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγ_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      ProbabilityTheory.stepClock γ j ≤ ProbabilityTheory.stepClock γ k + Δ →
        |γ j - γ k| ≤ ε * γ k)
    {ι : Type*} (s : Fin n → Finset ι) (hs : ∀ i, (s i).Nonempty)
    {f_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {g_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L_lip : ℝ}
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ θ, HasGradientAt (f_comp i j) (g_comp i j θ) θ)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ θ₁ θ₂, ‖g_comp i j θ₁ - g_comp i j θ₂‖ ≤ L_lip * ‖θ₁ - θ₂‖)
    {x g_est δM y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k))
    (hy : ∀ k, y k = g_est k + δM k)
    (j_act : ℕ → Fin n → ι)
    (hj_act : ∀ k i, j_act k i ∈ activeSet (s i) (hs i) (f_comp i) (x k i))
    (hg_est : ∀ k i, g_est k i = g_comp i (j_act k i) (x k i))
    (hx_bdd : Bornology.IsBounded (Set.range fun k ↦ Matrix.agentMean (x k)))
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0))
    (hcesaro_act : ∀ i : Fin n, ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀,
      (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j),
        ({l | activeSet (s i) (hs i) (f_comp i) (Matrix.agentMean (x l)) ≠
          activeSet (s i) (hs i) (f_comp i) (x l i)} : Set ℕ).indicator
            (fun _ ↦ (1 : ℝ)) l < ε)
    (hδM_kc : ProbabilityTheory.IsKushnerClarkNoise γ (fun k ↦ Matrix.agentMean (δM k))) :
    TracksInclusionICT (NonsmoothOptimization.clarkeGradSet
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i))) γ x := by
  classical
  let F := globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i)
  let H := NonsmoothOptimization.clarkeGradSet F
  let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Matrix.agentMean (x k)
  let η : ℕ → ℝ := fun k ↦ (n : ℝ)⁻¹ * γ k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_inv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hη_pos : ∀ k, 0 < η k := fun k ↦ mul_pos hc_inv (hγ_pos k)
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    simpa only [mul_zero] using hγ_zero.const_mul (n : ℝ)⁻¹
  have hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      ProbabilityTheory.stepClock η j ≤ ProbabilityTheory.stepClock η k + Δ →
        |η j - η k| ≤ ε * η k := by
    intro ε hε
    obtain ⟨Δ, hΔ_pos, K₀, hK₀⟩ := hγ_var ε hε
    refine ⟨(n : ℝ)⁻¹ * Δ, mul_pos hc_inv hΔ_pos, K₀, fun k hk j hkj hclk ↦ ?_⟩
    have hclk_γ : ProbabilityTheory.stepClock γ j ≤ ProbabilityTheory.stepClock γ k + Δ := by
      have hmul := mul_le_mul_of_nonneg_left hclk hn_pos.le
      rw [mul_add, ← ProbabilityTheory.stepClock_const_mul,
        ← ProbabilityTheory.stepClock_const_mul] at hmul
      have hfn : (fun l ↦ (n : ℝ) * η l) = γ := by
        ext l
        dsimp only [η]
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      have hΔ : (n : ℝ) * ((n : ℝ)⁻¹ * Δ) = Δ := by
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      rwa [hfn, hΔ] at hmul
    have hvar := hK₀ k hk j hkj hclk_γ
    have heq : |η j - η k| = (n : ℝ)⁻¹ * |γ j - γ k| := by
      dsimp only [η]; rw [← mul_sub, abs_mul, abs_of_pos hc_inv]
    rw [heq]
    calc (n : ℝ)⁻¹ * |γ j - γ k| ≤ (n : ℝ)⁻¹ * (ε * γ k) :=
          mul_le_mul_of_nonneg_left hvar hc_inv.le
      _ = ε * η k := by dsimp only [η]; ring
  let j_mean : ℕ → Fin n → ι := fun k i ↦
    if j_act k i ∈ activeSet (s i) (hs i) (f_comp i) (z k) then j_act k i
    else Classical.choose (activeSet_nonempty (s i) (hs i) (f_comp i) (z k))
  have hj_mean : ∀ k i, j_mean k i ∈ activeSet (s i) (hs i) (f_comp i) (z k) := fun k i ↦ by
    dsimp only [j_mean]
    split_ifs with h
    · exact h
    · exact Classical.choose_spec (activeSet_nonempty (s i) (hs i) (f_comp i) (z k))
  let d : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ ∑ i : Fin n, g_comp i (j_mean k i) (z k)
  let r_cons : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ ∑ i : Fin n, (g_comp i (j_act k i) (z k) - g_comp i (j_act k i) (x k i))
  let r_act : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ ∑ i : Fin n, (g_comp i (j_mean k i) (z k) - g_comp i (j_act k i) (z k))
  let ζ : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ r_cons k + r_act k - ∑ i : Fin n, δM k i
  have hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k) := fun k ↦ by
    dsimp only [z, η]
    rw [agentMean_algo_succ_eq_sum_clarke hW hW1 hx hy k]
    congr 2
    have hsum_eq : ∑ i : Fin n, g_est k i = d k - (r_cons k + r_act k) := by
      dsimp only [d, r_cons, r_act]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hg_est k i]
      abel
    rw [hsum_eq]
    dsimp only [ζ]
    abel
  have hH_mar : ODE.IsMarchaudMap H :=
    isMarchaudMap_clarkeGradSet_globalObjective_finset_sup' s hs hgrad hlip
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mp hx_bdd
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hzK : ∀ k, z k ∈ K := fun k ↦ hR (Set.mem_range_self k)
  have hd_mem : ∀ k, d k ∈ ODE.setValuedEnlargement H 0 (z k) := fun k ↦ by
    refine ODE.subset_setValuedEnlargement le_rfl (z k) ?_
    dsimp only [H, F, d]
    rw [clarkeGradSet_globalObjective_finset_sup' s hs hgrad hlip (z k)]
    refine finset_sum_mem_sum_set Finset.univ fun i _ ↦ ?_
    exact subset_convexHull ℝ _ ⟨j_mean k i, hj_mean k i, rfl⟩
  have hr_cons_zero : Tendsto r_cons atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum_tend : Tendsto (fun k ↦ ∑ i : Fin n, L_lip * ‖z k - x k i‖) atTop (𝓝 0) := by
      have hterm : ∀ i : Fin n, Tendsto (fun k ↦ L_lip * ‖z k - x k i‖) atTop (𝓝 0) := fun i ↦ by
        simpa only [mul_zero] using (hcons i).const_mul L_lip
      have haux : ∀ t : Finset (Fin n),
          Tendsto (fun k ↦ ∑ i ∈ t, L_lip * ‖z k - x k i‖) atTop (𝓝 0) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert a u hau ih =>
          have heq : (fun k ↦ ∑ i ∈ insert a u, L_lip * ‖z k - x k i‖) =
              fun k ↦ L_lip * ‖z k - x k a‖ + ∑ i ∈ u, L_lip * ‖z k - x k i‖ :=
            funext fun k ↦ Finset.sum_insert hau
          rw [heq, ← zero_add (0 : ℝ)]
          exact (hterm a).add ih
      exact haux Finset.univ
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hsum_tend
    calc ‖r_cons k‖
        ≤ ∑ i : Fin n, ‖g_comp i (j_act k i) (z k) - g_comp i (j_act k i) (x k i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin n, L_lip * ‖z k - x k i‖ := Finset.sum_le_sum fun i _ ↦
          hlip i (j_act k i) (activeSet_subset _ _ _ _ (hj_act k i)) (z k) (x k i)
  have hr_cons_kc : ProbabilityTheory.IsKushnerClarkNoise η r_cons :=
    ODE.isKushnerClarkNoise_of_tendsto_zero (fun k ↦ (hη_pos k).le) hr_cons_zero
  have hr_act_kc : ProbabilityTheory.IsKushnerClarkNoise η r_act := by
    let bad : Set ℕ := ⋃ i : Fin n, {l | activeSet (s i) (hs i) (f_comp i) (z l) ≠
      activeSet (s i) (hs i) (f_comp i) (x l i)}
    have hsupp : ∀ k ∉ bad, r_act k = 0 := fun k hk ↦ by
      dsimp only [r_act]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hact_eq : activeSet (s i) (hs i) (f_comp i) (z k) =
          activeSet (s i) (hs i) (f_comp i) (x k i) := by
        by_contra hne
        exact hk (Set.mem_iUnion.mpr ⟨i, hne⟩)
      have hj_in : j_act k i ∈ activeSet (s i) (hs i) (f_comp i) (z k) := by
        rw [hact_eq]; exact hj_act k i
      have hjm : j_mean k i = j_act k i :=
        ite_eq_left_of_eq_true _ _ (eq_true hj_in)
      rw [hjm, sub_self]
    have hR0 : 0 ≤ R := by
      have hz0 := hzK 0
      rw [Metric.mem_closedBall, dist_zero_right] at hz0
      exact (norm_nonneg _).trans hz0
    let M_branch : Fin n → ℝ := fun i ↦
      (s i).sup' (hs i) (fun j ↦ ‖g_comp i j 0‖) + |L_lip| * R
    let M_g : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ M_branch
    have hg_bdd : ∀ k (i : Fin n), ∀ j ∈ s i, ‖g_comp i j (z k)‖ ≤ M_g := fun k i j hj ↦ by
      have hlip0 := hlip i j hj (z k) 0
      rw [sub_zero] at hlip0
      have hz_norm : ‖z k‖ ≤ R := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hzK k
      have hnorm : ‖g_comp i j (z k)‖ ≤ ‖g_comp i j 0‖ + |L_lip| * R := by
        calc ‖g_comp i j (z k)‖ ≤ ‖g_comp i j 0‖ + ‖g_comp i j (z k) - g_comp i j 0‖ :=
              norm_le_insert' _ _
          _ ≤ ‖g_comp i j 0‖ + L_lip * ‖z k‖ := by gcongr
          _ ≤ ‖g_comp i j 0‖ + |L_lip| * ‖z k‖ := by gcongr; exact le_abs_self L_lip
          _ ≤ ‖g_comp i j 0‖ + |L_lip| * R := by gcongr
      have h1 := Finset.le_sup' (fun j' ↦ ‖g_comp i j' 0‖) hj
      have h2 := Finset.le_sup' M_branch (Finset.mem_univ i)
      dsimp only [M_branch] at h2
      linarith
    have hr_act_bdd : ∃ M : ℝ, ∀ k, ‖r_act k‖ ≤ M := by
      refine ⟨(n : ℝ) * (2 * M_g), fun k ↦ ?_⟩
      calc ‖r_act k‖ ≤ ∑ i : Fin n, ‖g_comp i (j_mean k i) (z k) - g_comp i (j_act k i) (z k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, (2 * M_g) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := hg_bdd k i (j_mean k i) (activeSet_subset _ _ _ _ (hj_mean k i))
            have h2 := hg_bdd k i (j_act k i) (activeSet_subset _ _ _ _ (hj_act k i))
            calc ‖g_comp i (j_mean k i) (z k) - g_comp i (j_act k i) (z k)‖
                ≤ ‖g_comp i (j_mean k i) (z k)‖ + ‖g_comp i (j_act k i) (z k)‖ :=
                  norm_sub_le _ _
              _ ≤ 2 * M_g := by linarith
        _ = (n : ℝ) * (2 * M_g) := by simp [nsmul_eq_mul]
    have hbad_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀,
        (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), bad.indicator (fun _ ↦ (1 : ℝ)) l < ε := by
      intro ε hε
      let bad_i : Fin n → Set ℕ := fun i ↦
        {l | activeSet (s i) (hs i) (f_comp i) (z l) ≠
          activeSet (s i) (hs i) (f_comp i) (x l i)}
      have h_each : ∀ i : Fin n, ∃ J_i K_i : ℕ, ∀ k ≥ K_i, ∀ j ≥ J_i,
          (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j),
            (bad_i i).indicator (fun _ ↦ (1 : ℝ)) l < ε / n :=
        fun i ↦ hcesaro_act i (ε / n) (div_pos hε hn_pos)
      choose J_i K_i hJK_i using h_each
      let J₀ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ J_i
      let K₀ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ K_i
      refine ⟨J₀, K₀, fun k hk j hj ↦ ?_⟩
      have hind_le : ∀ l, bad.indicator (fun _ ↦ (1 : ℝ)) l ≤
          ∑ i : Fin n, (bad_i i).indicator (fun _ ↦ (1 : ℝ)) l := fun l ↦ by
        by_cases hl : l ∈ bad
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hl
          rw [Set.indicator_of_mem hl]
          have h1 : (1 : ℝ) = (bad_i i₀).indicator (fun _ ↦ (1 : ℝ)) l :=
            (Set.indicator_of_mem hi₀ (fun _ ↦ (1 : ℝ))).symm
          exact le_trans h1.le (Finset.single_le_sum
            (f := fun i ↦ (bad_i i).indicator (fun _ ↦ (1 : ℝ)) l)
            (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) l) (Finset.mem_univ i₀))
        · rw [Set.indicator_of_notMem hl]
          exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) l
      calc (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), bad.indicator (fun _ ↦ (1 : ℝ)) l
          ≤ (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j),
              ∑ i : Fin n, (bad_i i).indicator (fun _ ↦ (1 : ℝ)) l :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hind_le l)
              (inv_nonneg.mpr (Nat.cast_nonneg j))
        _ = ∑ i : Fin n, (j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j),
              (bad_i i).indicator (fun _ ↦ (1 : ℝ)) l := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ < ∑ _i : Fin n, (ε / n) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
            exact hJK_i i k ((Finset.le_sup' K_i (Finset.mem_univ i)).trans hk)
              j ((Finset.le_sup' J_i (Finset.mem_univ i)).trans hj)
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ hn_pos.ne']
    exact isKushnerClarkNoise_indicator_bad_of_cesaro hη_pos hη_zero hη_var hr_act_bdd hsupp
      hbad_cesaro
  have hδM_sum_kc : ProbabilityTheory.IsKushnerClarkNoise η (fun k ↦ ∑ i : Fin n, δM k i) := by
    have heq : (fun k ↦ ∑ i : Fin n, δM k i) =
        fun k ↦ ((n : ℝ)⁻¹)⁻¹ • Matrix.agentMean (δM k) := by
      ext k
      rw [inv_inv, agentMean_fin_apply, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    rw [heq]
    exact (isKushnerClarkNoise_const_mul_inv_smul_iff hc_inv).mpr hδM_kc
  have hζ_kc : ProbabilityTheory.IsKushnerClarkNoise η ζ :=
    ODE.isKushnerClarkNoise_sub (ODE.isKushnerClarkNoise_add hr_cons_kc hr_act_kc) hδM_sum_kc
  exact tracksInclusionICT_of_perturbed hn hH_mar hγ_pos hγ_div hγ_zero hstep hK hzK hd_mem
    tendsto_const_nhds hζ_kc hcons

end CesaroActiveSetBridge

end Papers.arxiv_1911_00844
