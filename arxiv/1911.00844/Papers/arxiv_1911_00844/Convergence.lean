module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Kungurtsev, "Distributed
   Stochastic Nonsmooth Nonconvex Optimization", arXiv:1911.00844v1,
   https://arxiv.org/abs/1911.00844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.InclusionInvariance.LyapunovConvergence
public import Papers.arxiv_1911_00844.CesaroTracking
public import Papers.arxiv_1911_00844.Inclusion

/-!
# Properties of Limit Points and Stationary-Point Convergence (`arXiv:1911.00844v1`)

Formalization of Section 4.4 (`main.tex`, `ll. 509–533`) on
critical-point convergence of both the mean iterate `Matrix.agentMean (x k)` and every individual
agent iterate `x k i`:

1. **Clarke critical set & convergence predicate**:
   - `criticalSet`, `isClosed_criticalSet_of_hasClosedGraph`: Clarke critical points
     `{θ | 0 ∈ NonsmoothOptimization.clarkeGradSet F θ}` and their closedness under closed-graph
     Clarke maps.
   - `ConvergesToCriticalSet`: joint convergence of
     `Metric.infDist (agentMean (x k)) (criticalSet F)` and `Metric.infDist (x k i) (criticalSet F)`
     to `0`, convergence of objective values `F (agentMean (x k))` and `F (x k i)` to a shared
     limit `c`, equality of cluster points across agents and mean, and containment of all cluster
     points in `criticalSet F`.
2. **Repaired Davis–Drusvyatskiy Theorem 3 (`ll. 516–530`)**:
   - `davisDrusvyatskiy_theorem3_ict`, `davisDrusvyatskiy_theorem3_discrete`: Benaïm–Hofbauer–Sorin
     / Davis–Drusvyatskiy invariance and discrete convergence theorems under the repaired Sard
     condition `interior (F '' (criticalSet F ∩ L)) = ∅` (rather than the false density of
     stationary points disproved in `Papers/arxiv_1911_00844/Errata.lean`), combined with the
     unconditional global Lyapunov property proved from weak convexity without invoking Whitney
     stratification as an external axiom.
3. **End-to-end distributed convergence theorems (`ll. 527–533`)**:
   - `convergesToCriticalSet_of_tracksInclusionICT`, `meanIterate_convergence_of_weaklyConvex`,
     `ae_meanIterate_convergence_of_weaklyConvex`, `ae_meanIterate_convergence_of_finset_sup'`,
     `ae_meanIterate_convergence_of_finset_sup'_of_eigenvalues`, and
     `meanIterate_convergence_of_cesaro_activeSet`.

## Main declarations

- `Papers.arxiv_1911_00844.criticalSet`
- `Papers.arxiv_1911_00844.ConvergesToCriticalSet`
- `Papers.arxiv_1911_00844.davisDrusvyatskiy_theorem3_ict`
- `Papers.arxiv_1911_00844.davisDrusvyatskiy_theorem3_discrete`
- `Papers.arxiv_1911_00844.convergesToCriticalSet_of_tracksInclusionICT`
- `Papers.arxiv_1911_00844.meanIterate_convergence_of_weaklyConvex`
- `Papers.arxiv_1911_00844.ae_meanIterate_convergence_of_weaklyConvex`
- `Papers.arxiv_1911_00844.ae_meanIterate_convergence_of_finset_sup'`
- `Papers.arxiv_1911_00844.ae_meanIterate_convergence_of_finset_sup'_of_eigenvalues`
- `Papers.arxiv_1911_00844.meanIterate_convergence_of_cesaro_activeSet`

## Source correspondence

- `main.tex`, `ll. 509–533` (Section 4.4, Properties of Limit Points; Theorem 3).

## Formalization Notes

- `Papers/arxiv_1911_00844/Errata.lean`
  (`not_dense_criticalSet_quadratic_and_empty_interior_criticalValues`) shows that Theorem 3's
  literal hypothesis requiring `criticalSet F` to be dense fails even for `F(θ) = (3 / 2) θ²`. This
  module uses the repaired Davis–Drusvyatskiy Sard condition requiring the critical values to have
  empty interior, and the end-to-end distributed convergence theorems take `hSard` explicitly
  beyond Assumptions 1–5; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1911_00844

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace Matrix Pointwise

/-! ### 1. Clarke Critical Set and Convergence Predicate -/

section CriticalSetAndHelpers

/-- Set of Clarke stationary (critical) points of `F`, i.e. points `θ` with
`0 ∈ NonsmoothOptimization.clarkeGradSet F θ`. -/
def criticalSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ) : Set E :=
  {θ : E | (0 : E) ∈ NonsmoothOptimization.clarkeGradSet F θ}

/-- Definitional expansion of `criticalSet`. -/
lemma criticalSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ) :
    criticalSet F = {θ : E | (0 : E) ∈ NonsmoothOptimization.clarkeGradSet F θ} := rfl

/-- Membership characterization for `criticalSet`. -/
@[simp, grind =]
lemma mem_criticalSet_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {θ : E} :
    θ ∈ criticalSet F ↔ (0 : E) ∈ NonsmoothOptimization.clarkeGradSet F θ := Iff.rfl

/-- `criticalSet F` is closed whenever `NonsmoothOptimization.clarkeGradSet F` has closed graph. -/
theorem isClosed_criticalSet_of_hasClosedGraph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ}
    (hclosed : ODE.HasClosedGraphSetValued (NonsmoothOptimization.clarkeGradSet F)) :
    IsClosed (criticalSet F) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u θ hu_mem hu_lim
  rw [mem_criticalSet_iff]
  exact hclosed.mem_of_tendsto hu_lim tendsto_const_nhds hu_mem

/-- Closedness of `criticalSet (globalObjective f)` for continuous weakly convex agent
objectives. -/
theorem isClosed_criticalSet_globalObjective {n m : ℕ} {ρ : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i)) :
    IsClosed (criticalSet (globalObjective f)) :=
  isClosed_criticalSet_of_hasClosedGraph
    (isMarchaudMap_clarkeGradSet_globalObjective hf hcont).hasClosedGraph

/-- Closedness of `criticalSet` for a global finite-max $C^{1,1}$ objective. -/
theorem isClosed_criticalSet_globalObjective_finset_sup' {n m : ℕ} {ι : Type*}
    (s : Fin n → Finset ι) (hs : ∀ i, (s i).Nonempty)
    {f : Fin n → ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L : ℝ}
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ x y, ‖g i j x - g i j y‖ ≤ L * ‖x - y‖) :
    IsClosed (criticalSet (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i))) :=
  isClosed_criticalSet_of_hasClosedGraph
    (isMarchaudMap_clarkeGradSet_globalObjective_finset_sup' s hs hgrad hlip).hasClosedGraph

/-- Joint mean-iterate and individual-agent critical-set convergence predicate: there exists a
limit value `c : ℝ` such that both `agentMean (x k)` and every `x k i` converge in distance to
`criticalSet F` and in objective value `F` to `c`, their cluster points agree, and every cluster
point lies in `criticalSet F`. -/
def ConvergesToCriticalSet {n m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) : Prop :=
  let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Matrix.agentMean (x k)
  ∃ c : ℝ,
    Tendsto (fun k ↦ Metric.infDist (z k) (criticalSet F)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ F (z k)) atTop (𝓝 c) ∧
    (∀ θ, MapClusterPt θ atTop z → θ ∈ criticalSet F) ∧
    ∀ i : Fin n,
      Tendsto (fun k ↦ Metric.infDist (x k i) (criticalSet F)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ F (x k i)) atTop (𝓝 c) ∧
      (∀ θ, MapClusterPt θ atTop (fun k ↦ x k i) ↔ MapClusterPt θ atTop z) ∧
      ∀ θ, MapClusterPt θ atTop (fun k ↦ x k i) → θ ∈ criticalSet F

/-- Definitional expansion of `ConvergesToCriticalSet`. -/
lemma convergesToCriticalSet_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    ConvergesToCriticalSet F x ↔
      let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Matrix.agentMean (x k)
      ∃ c : ℝ,
        Tendsto (fun k ↦ Metric.infDist (z k) (criticalSet F)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ F (z k)) atTop (𝓝 c) ∧
        (∀ θ, MapClusterPt θ atTop z → θ ∈ criticalSet F) ∧
        ∀ i : Fin n,
          Tendsto (fun k ↦ Metric.infDist (x k i) (criticalSet F)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ F (x k i)) atTop (𝓝 c) ∧
          (∀ θ, MapClusterPt θ atTop (fun k ↦ x k i) ↔ MapClusterPt θ atTop z) ∧
          ∀ θ, MapClusterPt θ atTop (fun k ↦ x k i) → θ ∈ criticalSet F :=
  Iff.rfl

/-- Characterization of `ConvergesToCriticalSet`. -/
@[simp, grind =]
lemma convergesToCriticalSet_iff {n m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    ConvergesToCriticalSet F x ↔
      let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Matrix.agentMean (x k)
      ∃ c : ℝ,
        Tendsto (fun k ↦ Metric.infDist (z k) (criticalSet F)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ F (z k)) atTop (𝓝 c) ∧
        (∀ θ, MapClusterPt θ atTop z → θ ∈ criticalSet F) ∧
        ∀ i : Fin n,
          Tendsto (fun k ↦ Metric.infDist (x k i) (criticalSet F)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ F (x k i)) atTop (𝓝 c) ∧
          (∀ θ, MapClusterPt θ atTop (fun k ↦ x k i) ↔ MapClusterPt θ atTop z) ∧
          ∀ θ, MapClusterPt θ atTop (fun k ↦ x k i) → θ ∈ criticalSet F :=
  Iff.rfl

private lemma mem_of_mapClusterPt_of_tendsto_infDist {E : Type*} [PseudoMetricSpace E]
    {L : Set E} (hL_ne : L.Nonempty) (hL_closed : IsClosed L) {u : ℕ → E}
    (hu : Tendsto (fun k ↦ Metric.infDist (u k) L) atTop (𝓝 0)) {θ : E}
    (hθ : MapClusterPt θ atTop u) : θ ∈ L := by
  have hcl : ClusterPt θ (Filter.map u atTop) := hθ
  have : (𝓝 θ ⊓ Filter.map u atTop).NeBot := hcl.neBot
  have h1 : Tendsto (fun y ↦ Metric.infDist y L) (𝓝 θ ⊓ Filter.map u atTop)
      (𝓝 (Metric.infDist θ L)) :=
    (Metric.continuous_infDist_pt L).continuousAt.tendsto.mono_left inf_le_left
  have h2 : Tendsto (fun y ↦ Metric.infDist y L) (𝓝 θ ⊓ Filter.map u atTop) (𝓝 0) :=
    (Filter.tendsto_map' (f := fun y ↦ Metric.infDist y L) hu).mono_left inf_le_right
  have h0 : Metric.infDist θ L = 0 := tendsto_nhds_unique h1 h2
  exact (hL_closed.mem_iff_infDist_zero hL_ne).mpr h0

private lemma mapClusterPt_iff_of_tendsto_norm_sub_zero {E : Type*} [NormedAddCommGroup E]
    {u v : ℕ → E} (hdiff : Tendsto (fun k ↦ ‖u k - v k‖) atTop (𝓝 0)) (θ : E) :
    MapClusterPt θ atTop v ↔ MapClusterPt θ atTop u := by
  have mapClusterPt_iff_freq : ∀ (w : ℕ → E),
      MapClusterPt θ atTop w ↔ ∀ ε > (0 : ℝ), ∃ᶠ k in atTop, w k ∈ Metric.ball θ ε := fun w ↦ by
    rw [MapClusterPt, clusterPt_iff_frequently]
    constructor
    · intro h ε hε
      exact h (Metric.ball θ ε) (Metric.ball_mem_nhds θ hε)
    · intro h s hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      exact (h ε hε).mono fun k hk ↦ hball hk
  rw [mapClusterPt_iff_freq v, mapClusterPt_iff_freq u]
  have hfwd : ∀ (w₁ w₂ : ℕ → E), Tendsto (fun k ↦ ‖w₁ k - w₂ k‖) atTop (𝓝 0) →
      (∀ ε > (0 : ℝ), ∃ᶠ k in atTop, w₁ k ∈ Metric.ball θ ε) →
      ∀ ε > (0 : ℝ), ∃ᶠ k in atTop, w₂ k ∈ Metric.ball θ ε := by
    intro w₁ w₂ h12 hw₁ ε hε
    have hev : ∀ᶠ k in atTop, ‖w₁ k - w₂ k‖ < ε / 2 :=
      (h12.eventually (Metric.ball_mem_nhds 0 (half_pos hε))).mono fun k hk ↦ by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk
    refine ((hw₁ (ε / 2) (half_pos hε)).and_eventually hev).mono fun k ⟨hk1, hk2⟩ ↦ ?_
    rw [Metric.mem_ball] at hk1 ⊢
    calc dist (w₂ k) θ ≤ dist (w₂ k) (w₁ k) + dist (w₁ k) θ := dist_triangle _ _ _
      _ = ‖w₁ k - w₂ k‖ + dist (w₁ k) θ := by rw [dist_comm (w₂ k) (w₁ k), dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add hk2 hk1
      _ = ε := add_halves ε
  refine ⟨hfwd v u ?_, hfwd u v hdiff⟩
  exact hdiff.congr fun k ↦ norm_sub_rev (u k) (v k)

private lemma tendsto_value_of_tendsto_infDist_const {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} (hF_cont : Continuous F) {L K : Set E} (hL_ne : L.Nonempty) (hLK : L ⊆ K)
    (hK : IsCompact K) {c : ℝ} (hFc : ∀ θ ∈ L, F θ = c) {u : ℕ → E}
    (huK : ∀ k, u k ∈ K) (hdist : Tendsto (fun k ↦ Metric.infDist (u k) L) atTop (𝓝 0)) :
    Tendsto (fun k ↦ F (u k)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hF_unif : UniformContinuousOn F K :=
    hK.uniformContinuousOn_of_continuous hF_cont.continuousOn
  obtain ⟨ρ, hρ, hρ_unif⟩ := Metric.uniformContinuousOn_iff.mp hF_unif ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist ρ hρ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
  obtain ⟨y, hyL, hy_dist⟩ := (Metric.infDist_lt_iff hL_ne).mp hlt
  have hres := hρ_unif (u k) (huK k) y (hLK hyL) hy_dist
  rwa [hFc y hyL] at hres

end CriticalSetAndHelpers

/-! ### 2. Repaired Davis–Drusvyatskiy Theorem 3 and Critical-Set Convergence -/

section RepairedTheorem3

/-- **Repaired Davis–Drusvyatskiy invariance principle (`main.tex`, `ll. 516–525`, ICT form)**:
for a Marchaud map `H`, an internally chain transitive set `L` of `\dot{θ} ∈ -H(θ)`, and a
global Lyapunov function `Ψ` relative to `A`, the Sard condition `interior (Ψ '' (A ∩ L)) = ∅`
implies that `Ψ` is constant on `L` and `L ⊆ A`. -/
theorem davisDrusvyatskiy_theorem3_ict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E → Set E} (hH : ODE.IsMarchaudMap H) {A L : Set E} {Ψ : E → ℝ}
    (hL : ODE.IsDiffInclusionICT H L) (hΨ : ODE.IsDiffInclusionLyapunov H A Ψ)
    (hSard : interior (Ψ '' (A ∩ L)) = ∅) :
    (∃ c : ℝ, ∀ θ ∈ L, Ψ θ = c) ∧ L ⊆ A :=
  hL.const_and_subset_of_lyapunov hH (Set.subset_univ L)
    (hΨ.isDiffInclusionLyapunovOn Set.univ) hSard

/-- **Repaired Davis–Drusvyatskiy convergence theorem (discrete-iterate form)**: under perturbed
Marchaud inclusion dynamics `z (k + 1) = z k + η k • (-d k + ζ k)` remaining in compact `K`,
with Lyapunov function `Ψ` relative to `A` and Sard condition `interior (Ψ '' (A ∩ K)) = ∅`,
we obtain `Metric.infDist (z k) A → 0`, every cluster point of `z` lies in `A`, and `Ψ (z k) → c`.
-/
theorem davisDrusvyatskiy_theorem3_discrete {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E → Set E} (hH : ODE.IsMarchaudMap H) {A K : Set E} {Ψ : E → ℝ}
    (hK : IsCompact K) (hΨ : ODE.IsDiffInclusionLyapunov H A Ψ)
    (hSard : interior (Ψ '' (A ∩ K)) = ∅)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hd_pert : ∀ k, d k ∈ ODE.setValuedEnlargement H (δ k) (z k))
    (hδ_zero : Tendsto δ atTop (𝓝 0)) (hζ : ProbabilityTheory.IsKushnerClarkNoise η ζ) :
    Tendsto (fun k ↦ Metric.infDist (z k) A) atTop (𝓝 0) ∧
      (∀ θ, MapClusterPt θ atTop z → θ ∈ A) ∧
      ∃ c : ℝ, Tendsto (Ψ ∘ z) atTop (𝓝 c) := by
  let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)
  obtain ⟨hL_ne, hLK, hL_comp⟩ := ODE.aptOmegaLimit_nonempty_and_subset_of_perturbed
    hH hK hη_pos hη_div hη_zero hstep hzK hd_pert hδ_zero hζ
  have hICT : ODE.IsDiffInclusionICT H L :=
    ODE.aptOmegaLimit_isDiffInclusionICT_of_perturbed
      hH hK hη_pos hη_div hη_zero hstep hzK hd_pert hδ_zero hζ
  have hSard_L : interior (Ψ '' (A ∩ L)) = ∅ := by
    rw [← Set.subset_empty_iff, ← hSard]
    exact interior_mono (Set.image_mono (Set.inter_subset_inter_right A hLK))
  obtain ⟨_, hLA⟩ := davisDrusvyatskiy_theorem3_ict hH hICT hΨ hSard_L
  obtain ⟨hdist, c, hval⟩ := ODE.tendsto_infDist_and_value_of_perturbed_lyapunov
    hH hK (Set.subset_univ K) (hΨ.isDiffInclusionLyapunovOn Set.univ) hSard
    hη_pos hη_div hη_zero hstep hzK hd_pert hδ_zero hζ
  have hcluster : ∀ θ, MapClusterPt θ atTop z → θ ∈ A := fun θ hθ ↦ by
    obtain ⟨hdisc_L, _⟩ := ODE.tendsto_infDist_aptOmegaLimit_of_perturbed
      hH hK hη_pos hη_div hη_zero hstep hzK hd_pert hδ_zero hζ
    exact hLA (mem_of_mapClusterPt_of_tendsto_infDist hL_ne hL_comp.isClosed hdisc_L hθ)
  exact ⟨hdist, hcluster, c, hval⟩

/-- General bridge from `TracksInclusionICT`, Lyapunov descent, bounded mean iterates, consensus,
and empty-interior critical values on the limit set `L` to `ConvergesToCriticalSet`. -/
theorem convergesToCriticalSet_of_tracksInclusionICT {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF_cont : Continuous F)
    (hH_mar : ODE.IsMarchaudMap (NonsmoothOptimization.clarkeGradSet F))
    (hLyap : ODE.IsDiffInclusionLyapunov (NonsmoothOptimization.clarkeGradSet F)
      (criticalSet F) F)
    {γ : ℕ → ℝ} {x : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (htrack : TracksInclusionICT (NonsmoothOptimization.clarkeGradSet F) γ x)
    (hx_bdd : Bornology.IsBounded (Set.range fun k ↦ Matrix.agentMean (x k)))
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0))
    (hSard : interior (F '' (criticalSet F ∩
      ProbabilityTheory.aptOmegaLimit
        (ProbabilityTheory.interpolatedPath γ fun k ↦ Matrix.agentMean (x k)))) = ∅) :
    ConvergesToCriticalSet F x := by
  let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Matrix.agentMean (x k)
  let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z)
  obtain ⟨hL_ne, hL_comp, _, hL_ict, hdist_z, hdist_x, _, _⟩ := htrack
  obtain ⟨⟨c, hc⟩, hL_sub⟩ := davisDrusvyatskiy_theorem3_ict hH_mar hL_ict hLyap hSard
  have hdist_z_crit : Tendsto (fun k ↦ Metric.infDist (z k) (criticalSet F)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ Metric.infDist_le_infDist_of_subset hL_sub hL_ne) hdist_z
  have hcluster_z : ∀ θ, MapClusterPt θ atTop z → θ ∈ criticalSet F := fun θ hθ ↦
    hL_sub (mem_of_mapClusterPt_of_tendsto_infDist hL_ne hL_comp.isClosed hdist_z hθ)
  obtain ⟨R_mean, hR_mean⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mp hx_bdd
  obtain ⟨R_L, hR_L⟩ := hL_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let R_z : ℝ := max (max 0 R_mean) R_L
  let K_z : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 R_z
  have hK_z : IsCompact K_z := isCompact_closedBall 0 R_z
  have hzK : ∀ k, z k ∈ K_z := fun k ↦
    Metric.closedBall_subset_closedBall ((le_max_right 0 R_mean).trans (le_max_left _ _))
      (hR_mean (Set.mem_range_self k))
  have hLK_z : L ⊆ K_z := fun y hy ↦
    Metric.closedBall_subset_closedBall (le_max_right _ _) (hR_L hy)
  have hval_z : Tendsto (fun k ↦ F (z k)) atTop (𝓝 c) :=
    tendsto_value_of_tendsto_infDist_const hF_cont hL_ne hLK_z hK_z hc hzK hdist_z
  refine ⟨c, hdist_z_crit, hval_z, hcluster_z, fun i ↦ ?_⟩
  have hdist_i_crit : Tendsto (fun k ↦ Metric.infDist (x k i) (criticalSet F)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ Metric.infDist_le_infDist_of_subset hL_sub hL_ne) (hdist_x i)
  have hcluster_iff : ∀ θ, MapClusterPt θ atTop (fun k ↦ x k i) ↔ MapClusterPt θ atTop z :=
    mapClusterPt_iff_of_tendsto_norm_sub_zero (hcons i)
  have hcluster_i : ∀ θ, MapClusterPt θ atTop (fun k ↦ x k i) → θ ∈ criticalSet F := fun θ hθ ↦
    hcluster_z θ ((hcluster_iff θ).mp hθ)
  have hx_i_bdd : ∃ R_i : ℝ, ∀ k, ‖x k i‖ ≤ R_i := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcons i) 1 zero_lt_one
    have hpre : ∀ k < N, ‖x k i‖ ≤
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ ‖x j i‖) :=
      fun k hk ↦ Finset.le_sup' (fun j ↦ ‖x j i‖) (Finset.mem_range.mpr (by omega))
    refine ⟨max (max 0 R_mean + 1)
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ ‖x j i‖)), fun k ↦ ?_⟩
    by_cases hk : k < N
    · exact (hpre k hk).trans (le_max_right _ _)
    · have hdist := hN k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      have hz_norm : ‖z k‖ ≤ max 0 R_mean := by
        have hmem := hR_mean (Set.mem_range_self k)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_right _ _)
      calc ‖x k i‖ = ‖z k - (z k - x k i)‖ := by congr 1; abel
        _ ≤ ‖z k‖ + ‖z k - x k i‖ := norm_sub_le _ _
        _ ≤ max 0 R_mean + 1 := add_le_add hz_norm hdist.le
        _ ≤ _ := le_max_left _ _
  obtain ⟨R_i, hR_i⟩ := hx_i_bdd
  let R_full : ℝ := max R_z R_i
  let K_i : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 R_full
  have hK_i : IsCompact K_i := isCompact_closedBall 0 R_full
  have hxiK : ∀ k, x k i ∈ K_i := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR_i k).trans (le_max_right _ _)
  have hLK_i : L ⊆ K_i := fun y hy ↦
    Metric.closedBall_subset_closedBall (le_max_left _ _) (hLK_z hy)
  have hval_i : Tendsto (fun k ↦ F (x k i)) atTop (𝓝 c) :=
    tendsto_value_of_tendsto_infDist_const hF_cont hL_ne hLK_i hK_i hc hxiK (hdist_x i)
  exact ⟨hdist_i_crit, hval_i, hcluster_iff, hcluster_i⟩

/-- Corollary of `convergesToCriticalSet_of_tracksInclusionICT` when the global critical values
have empty interior (`interior (F '' criticalSet F) = ∅`). -/
theorem convergesToCriticalSet_of_tracksInclusionICT_sard {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF_cont : Continuous F)
    (hH_mar : ODE.IsMarchaudMap (NonsmoothOptimization.clarkeGradSet F))
    (hLyap : ODE.IsDiffInclusionLyapunov (NonsmoothOptimization.clarkeGradSet F)
      (criticalSet F) F)
    {γ : ℕ → ℝ} {x : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (htrack : TracksInclusionICT (NonsmoothOptimization.clarkeGradSet F) γ x)
    (hx_bdd : Bornology.IsBounded (Set.range fun k ↦ Matrix.agentMean (x k)))
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0))
    (hSard : interior (F '' criticalSet F) = ∅) :
    ConvergesToCriticalSet F x := by
  have hSard_L : interior (F '' (criticalSet F ∩
      ProbabilityTheory.aptOmegaLimit
        (ProbabilityTheory.interpolatedPath γ fun k ↦ Matrix.agentMean (x k)))) = ∅ := by
    rw [← Set.subset_empty_iff, ← hSard]
    exact interior_mono (Set.image_mono Set.inter_subset_left)
  exact convergesToCriticalSet_of_tracksInclusionICT hF_cont hH_mar hLyap htrack hx_bdd hcons
    hSard_L

end RepairedTheorem3

/-! ### 3. End-to-End Distributed Convergence Theorems -/

section DistributedConvergence

/-- Deterministic mean and individual-agent convergence for continuous weakly convex agent
objectives `f i` under asymptotic consensus, Kushner–Clark mean noise, and empty-interior critical
values. -/
theorem meanIterate_convergence_of_weaklyConvex {n m : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    {ρ : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i))
    (hSard : interior (globalObjective f '' criticalSet (globalObjective f)) = ∅)
    {x g_est δM y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k))
    (hy : ∀ k, y k = g_est k + δM k)
    (hg_mem : ∀ k i, g_est k i ∈ NonsmoothOptimization.clarkeGradSet (f i) (x k i))
    (hx_bdd : Bornology.IsBounded (Set.range fun k ↦ Matrix.agentMean (x k)))
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0))
    (hδM_kc : ProbabilityTheory.IsKushnerClarkNoise γ (fun k ↦ Matrix.agentMean (δM k))) :
    ConvergesToCriticalSet (globalObjective f) x :=
  convergesToCriticalSet_of_tracksInclusionICT_sard
    (continuous_globalObjective hcont)
    (isMarchaudMap_clarkeGradSet_globalObjective hf hcont)
    (isDiffInclusionLyapunov_clarkeGradSet_globalObjective hf hcont)
    (meanIterate_inclusion_of_weaklyConvex hn hW hW1 hγ_pos hγ_div hγ_zero hf hcont hx hy hg_mem
      hx_bdd hcons hδM_kc)
    hx_bdd hcons hSard

/-- Almost-sure mean and individual-agent convergence for continuous weakly convex agent
objectives `f i` under Assumptions 1, 2, 4, 5 and empty-interior critical values. -/
theorem ae_meanIterate_convergence_of_weaklyConvex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n m : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R_mat : Matrix (Fin n) κ ℝ}
    (hR_mat : Matrix.IsDisagreementBasis R_mat) {β : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R_mat hW ≤ β) {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {ρ : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i))
    (hSard : interior (globalObjective f '' criticalSet (globalObjective f)) = ∅)
    {x g_est δM y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ k ω, y k ω = g_est k ω + δM k ω)
    (hg_mem : ∀ k ω i, g_est k ω i ∈ NonsmoothOptimization.clarkeGradSet (f i) (x k ω i))
    (hδM_md : ∀ i : Fin n, MeasureTheory.IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ)
    (hδM_L2 : ∀ i : Fin n, ∀ k : ℕ, MeasureTheory.MemLp (fun ω ↦ δM k ω i) 2 μ)
    {R_noise : ℝ} (hR_noise : 0 ≤ R_noise)
    (hδM_bdd : ∀ i : Fin n, ∀ k : ℕ, ∫ ω, ‖δM k ω i‖ ^ 2 ∂μ ≤ R_noise)
    (hy_bdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B)
    (hx_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k ω i)) :
    ∀ᵐ ω ∂μ, ConvergesToCriticalSet (globalObjective f) (fun k ↦ x k ω) := by
  have hcons_ae := ae_tendsto_consensus_of_algo hW hW1 hR_mat hβ hspec hγ_rm hx hy_bdd
  have hmean_bdd := ae_isBounded_range_agentMean_of_forall hx_bdd
  have hkc_ae := ae_isKushnerClarkNoise_agentMean hγ_rm hδM_md hδM_L2 hR_noise hδM_bdd
  filter_upwards [hcons_ae, hmean_bdd, hkc_ae] with ω hω_cons hω_bdd hω_kc
  exact meanIterate_convergence_of_weaklyConvex hn hW hW1 hγ_pos hγ_rm.not_summable
    hγ_rm.tendsto_zero hf hcont hSard (fun k ↦ hx k ω) (fun k ↦ hy k ω)
    (fun k i ↦ hg_mem k ω i) hω_bdd hω_cons hω_kc

/-- Almost-sure mean and individual-agent convergence for finite-max $C^{1,1}$ agent objectives
`f i θ = max_{j ∈ s i} f_comp i j θ` under Assumptions 1, 2, 4, 5 and empty-interior critical
values. -/
theorem ae_meanIterate_convergence_of_finset_sup' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n m : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R_mat : Matrix (Fin n) κ ℝ}
    (hR_mat : Matrix.IsDisagreementBasis R_mat) {β : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R_mat hW ≤ β) {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {ι : Type*} (s : Fin n → Finset ι) (hs : ∀ i, (s i).Nonempty)
    {f_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {g_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L_lip : ℝ}
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ θ, HasGradientAt (f_comp i j) (g_comp i j θ) θ)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ θ₁ θ₂, ‖g_comp i j θ₁ - g_comp i j θ₂‖ ≤ L_lip * ‖θ₁ - θ₂‖)
    (hSard : interior ((globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i)) ''
      criticalSet (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i))) = ∅)
    {x g_est δM y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ k ω, y k ω = g_est k ω + δM k ω)
    (hg_mem : ∀ k ω i, g_est k ω i ∈
      NonsmoothOptimization.clarkeGradSet (localMaxObjective (s i) (hs i) (f_comp i)) (x k ω i))
    (hδM_md : ∀ i : Fin n, MeasureTheory.IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ)
    (hδM_L2 : ∀ i : Fin n, ∀ k : ℕ, MeasureTheory.MemLp (fun ω ↦ δM k ω i) 2 μ)
    {R_noise : ℝ} (hR_noise : 0 ≤ R_noise)
    (hδM_bdd : ∀ i : Fin n, ∀ k : ℕ, ∫ ω, ‖δM k ω i‖ ^ 2 ∂μ ≤ R_noise)
    (hy_bdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B)
    (hx_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k ω i)) :
    ∀ᵐ ω ∂μ, ConvergesToCriticalSet
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i)) (fun k ↦ x k ω) :=
  ae_meanIterate_convergence_of_weaklyConvex hn hW hW1 hR_mat hβ hspec hγ_pos hγ_rm
    (fun i ↦ isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i))
    (fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i) (hgrad i))
    hSard hx hy hg_mem hδM_md hδM_L2 hR_noise hδM_bdd hy_bdd hx_bdd

/-- Basis-free almost-sure mean and individual-agent convergence for nonnegative symmetric
row-sum-one `W` (`1 < n`) with `max |λ₁(W)| |λ_{n-1}(W)| < 1`. -/
theorem ae_meanIterate_convergence_of_finset_sup'_of_eigenvalues {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n m : ℕ} (hn : 1 < n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hW_nn : ∀ i j, 0 ≤ W i j) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (hβ : max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
      |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| < 1)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {ι : Type*} (s : Fin n → Finset ι) (hs : ∀ i, (s i).Nonempty)
    {f_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {g_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L_lip : ℝ}
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ θ, HasGradientAt (f_comp i j) (g_comp i j θ) θ)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ θ₁ θ₂, ‖g_comp i j θ₁ - g_comp i j θ₂‖ ≤ L_lip * ‖θ₁ - θ₂‖)
    (hSard : interior ((globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i)) ''
      criticalSet (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i))) = ∅)
    {x g_est δM y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ k ω, y k ω = g_est k ω + δM k ω)
    (hg_mem : ∀ k ω i, g_est k ω i ∈
      NonsmoothOptimization.clarkeGradSet (localMaxObjective (s i) (hs i) (f_comp i)) (x k ω i))
    (hδM_md : ∀ i : Fin n, MeasureTheory.IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ)
    (hδM_L2 : ∀ i : Fin n, ∀ k : ℕ, MeasureTheory.MemLp (fun ω ↦ δM k ω i) 2 μ)
    {R_noise : ℝ} (hR_noise : 0 ≤ R_noise)
    (hδM_bdd : ∀ i : Fin n, ∀ k : ℕ, ∫ ω, ‖δM k ω i‖ ^ 2 ∂μ ≤ R_noise)
    (hy_bdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B)
    (hx_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k ω i)) :
    ∀ᵐ ω ∂μ, ConvergesToCriticalSet
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i)) (fun k ↦ x k ω) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R_mat, hR_mat⟩ := Matrix.exists_isDisagreementBasis_fin n
  have hspec : Matrix.disagreementSpectralRadius W R_mat hW =
      max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
        |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| :=
    disagreementSpectralRadius_eq_paper_beta hn hW hW_nn hW1 hR_mat
  exact ae_meanIterate_convergence_of_finset_sup' (by omega) hW hW1 hR_mat hβ hspec.le
    hγ_pos hγ_rm s hs hgrad hlip hSard hx hy hg_mem hδM_md hδM_L2 hR_noise hδM_bdd hy_bdd hx_bdd

/-- Convergence to Clarke critical points along the Cesàro active-set tracking bridge
(`CesaroTracking.meanIterate_inclusion_of_cesaro_activeSet`). -/
theorem meanIterate_convergence_of_cesaro_activeSet {n m : ℕ} (hn : 0 < n)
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
    (hSard : interior ((globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i)) ''
      criticalSet (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i))) = ∅)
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
    ConvergesToCriticalSet
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i)) x :=
  convergesToCriticalSet_of_tracksInclusionICT_sard
    (continuous_globalObjective_finset_sup' s hs hgrad)
    (isMarchaudMap_clarkeGradSet_globalObjective_finset_sup' s hs hgrad hlip)
    (isDiffInclusionLyapunov_clarkeGradSet_globalObjective_finset_sup' s hs hgrad hlip)
    (meanIterate_inclusion_of_cesaro_activeSet hn hW hW1 hγ_pos hγ_div hγ_zero hγ_var s hs hgrad
      hlip hx hy j_act hj_act hg_est hx_bdd hcons hcesaro_act hδM_kc)
    hx_bdd hcons hSard

end DistributedConvergence

end Papers.arxiv_1911_00844
