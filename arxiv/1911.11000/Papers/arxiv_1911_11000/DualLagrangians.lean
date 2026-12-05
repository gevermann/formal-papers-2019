module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Rodríguez-Gálvez, Ragnar Thobaben,
   Mikael Skoglund, "The Convex Information Bottleneck Lagrangian", arXiv:1911.11000 (v2),
   https://arxiv.org/abs/1911.11000, DOI: https://doi.org/10.3390/e22010098. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_11000.Defs
public import Papers.arxiv_1911_11000.Deterministic
public import Papers.arxiv_1911_11000.ConvexLagrangian
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Convex.Continuous

/-!
# IB Curve Duality, Alternative Lagrangians, and Concrete Convex IB Families

Formalization of Appendix G (`app:alternatives_to_convex_ib_lagrangians`), Section 5
(`sec:experiments`), and Appendix I (`app:guidelines_on_choosing_proper_h`) of
`arXiv:1911.11000v2`:

1. **IB dual functional and repaired IB curve duality (Appendix G, Definition 9 & Theorem 3)**:
   monotonicity and DPI bounds for `ibDualFunctional`, and the bijection between
   $(r, F_{\mathrm{IB},\max}(r))$ and $(F_{\mathrm{IB},\min}(i), i)$ on $[0, r_{\max}]$.
2. **Alternative IB Lagrangians and Proposition 4 (Appendix G, L675–714)**:
   `IsConcaveIBMultiplier`, `IsConcaveIBLagrangianMinimizer`,
   `IsDualConcaveIBLagrangianMaximizer`, and `IsDualConvexIBLagrangianMinimizer`, reciprocal
   equivalences, IB-curve exploration and rate/multiplier uniqueness for `concaveIBLagrangian`, and
   Proposition 4 (`relation_conv_conc_eq_iff`, `convex_concave_ibLagrangian_same_curve_point`) via
   `Function.invFunOn`.
3. **Concrete Convex IB Lagrangian families (Section 5 & Appendix I)**:
   `IsConvexIBMultiplier` admissibility, derivatives, multiplier ranges, and deterministic
   maximizer characterizations for `powerIBLagrangian` and `expIBLagrangian`, plus compression
   error and $\eta \to \infty$ convergence for `shiftedExpIBLagrangian` maximizers.
4. **$\mu$-Strong convexity guidelines (Appendix I, Definition 10)**:
   twice-continuously-differentiable criterion `IsTwiceDiffMuStronglyConvex`, bridge to
   `StrongConvexOn`, modulus bounds for all three families, and `diagonalBoolMeasure` witnesses.

## Main declarations and source correspondence (`main.tex`)

* Appendix G (`def:ib_dual_f`, Theorem 3): `ibDualFunctional_nonneg`, `ibDualFunctional_zero`,
  `monotoneOn_ibDualFunctional_of_nonempty`, `self_le_ibDualFunctional`,
  `ibCurve_duality_of_strictMonoOn_of_attained`.
* Appendix G (L675–714, Families 1–3 & Proposition 4 `prop:relation_conv_conc`):
  `IsConcaveIBMultiplier`, `IsConcaveIBLagrangianMinimizer`,
  `IsDualConcaveIBLagrangianMaximizer`, `IsDualConvexIBLagrangianMinimizer`,
  `isConcaveIBLagrangianMinimizer_of_achieves`, `eq_rate_of_isConcaveIBLagrangianMinimizer`,
  `eq_concaveIBMultiplier_of_isConcaveIBLagrangianMinimizer`, `relation_conv_conc_eq_iff`,
  `convex_concave_ibLagrangian_same_curve_point`.
* Section 5 (L382–411) & Appendix I (`app:guidelines_on_choosing_proper_h`):
  `powerIBLagrangian`, `powerIB_deterministic_multiplier_range`,
  `powerIBLagrangian_deterministic_maximizer_iff`, `expIBLagrangian`,
  `expIB_deterministic_multiplier_range`, `expIBLagrangian_deterministic_maximizer_iff`,
  `shiftedExpIBLagrangian`, `shiftedExpIBLagrangian_maximizer_compression_error`,
  `tendsto_shiftedExpIBLagrangian_deterministic_maximizer`, `IsTwiceDiffMuStronglyConvex`,
  `strongConvexOn_of_isTwiceDiffMuStronglyConvex`.

## Formalization notes

* Theorem 3 (`main.tex` L661–673) quantifies over $r \in [0, \infty)$ instead of $[0, r_{\max}]$,
  failing on $r > r_{\max}$ where $F_{\mathrm{IB},\min}(I(X; Y)) = r_{\max} < r$. Here we prove
  the repaired duality theorem on $[0, r_{\max}]$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology

namespace Papers.arxiv_1911_11000

/-! ### Appendix G: IB Dual Functional and Repaired IB Curve Duality -/

section IBDualAndDuality

universe u v
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

private def ibDualSet (ρ : Measure (α × β)) (i : ℝ) : Set ℝ :=
  {r : ℝ | ∃ T : MarkovEncoder.{u, v} α,
    IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T ∧ ibCompression ρ T = r}

private lemma ibDualSet_bddBelow (ρ : Measure (α × β)) (i : ℝ) : BddBelow (ibDualSet ρ i) :=
  ⟨0, by rintro r ⟨T, _, _, rfl⟩; exact ibCompression_nonneg ρ T⟩

/-- The IB dual functional $F_{\mathrm{IB},\min}(i)$ is always non-negative. -/
theorem ibDualFunctional_nonneg (ρ : Measure (α × β)) (i : ℝ) : 0 ≤ ibDualFunctional ρ i := by
  rw [ibDualFunctional_def]
  exact Real.sInf_nonneg fun r ⟨T, _, _, heq⟩ ↦ heq ▸ ibCompression_nonneg ρ T

/-- At zero required relevance $i = 0$, $F_{\mathrm{IB},\min}(0) = 0$. -/
@[simp]
theorem ibDualFunctional_zero (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    ibDualFunctional ρ 0 = 0 :=
  le_antisymm (by
    rw [ibDualFunctional_def]
    exact csInf_le (ibDualSet_bddBelow ρ 0)
      ⟨constEncoder (ULift Unit) ⟨()⟩, isFeasibleEncoder_constEncoder ρ _ _,
        ibRelevance_nonneg ρ _, ibCompression_constEncoder ρ _ _⟩)
    (ibDualFunctional_nonneg ρ 0)

/-- Monotonicity of `ibDualFunctional` when `i₂` is achievable by a feasible encoder. -/
theorem ibDualFunctional_le_of_le {ρ : Measure (α × β)} {i₁ i₂ : ℝ} (hi : i₁ ≤ i₂)
    (hne : ∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧ i₂ ≤ ibRelevance ρ T) :
    ibDualFunctional ρ i₁ ≤ ibDualFunctional ρ i₂ := by
  obtain ⟨T₀, hT₀, hr₀⟩ := hne
  rw [ibDualFunctional_def, ibDualFunctional_def]
  exact csInf_le_csInf (ibDualSet_bddBelow ρ i₁) ⟨ibCompression ρ T₀, T₀, hT₀, hr₀, rfl⟩
    fun _ ⟨T, hT, hr, heq⟩ ↦ ⟨T, hT, hi.trans hr, heq⟩

/-- `ibDualFunctional` is monotone on any set `S` of achievable target relevance values. -/
theorem monotoneOn_ibDualFunctional_of_nonempty (ρ : Measure (α × β)) {S : Set ℝ}
    (hne : ∀ i ∈ S, ∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T) :
    MonotoneOn (ibDualFunctional ρ) S :=
  fun _ _ _ hi₂ hij ↦ ibDualFunctional_le_of_le hij (hne _ hi₂)

/-- **DPI lower bound on the IB dual functional**: $i \le F_{\mathrm{IB},\min}(i)$. -/
theorem self_le_ibDualFunctional {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β] {i : ℝ}
    (hne : ∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T) :
    i ≤ ibDualFunctional ρ i := by
  obtain ⟨T₀, hT₀, hr₀⟩ := hne
  rw [ibDualFunctional_def]
  exact le_csInf ⟨ibCompression ρ T₀, T₀, hT₀, hr₀, rfl⟩
    fun _ ⟨T, hT, hr, heq⟩ ↦ heq ▸ hr.trans (ibRelevance_le_ibCompression hT)

/-- **Attainment upper bound**: if $F_{\mathrm{IB},\max}(r)$ is attained and
$i \le F_{\mathrm{IB},\max}(r)$, then $F_{\mathrm{IB},\min}(i) \le r$. -/
theorem ibDualFunctional_le_of_attained {ρ : Measure (α × β)} {r i : ℝ}
    (hatt : ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T = r ∧ ibRelevance ρ T = ibFunctional ρ r)
    (hi : i ≤ ibFunctional ρ r) :
    ibDualFunctional ρ i ≤ r := by
  obtain ⟨T, hT, hc, hr⟩ := hatt
  rw [ibDualFunctional_def]
  exact csInf_le (ibDualSet_bddBelow ρ i) ⟨T, hT, hr ▸ hi, hc⟩

/-- **Theorem 3 (`app:alternatives_to_convex_ib_lagrangians`, repaired IB curve duality)**:
on $[0, r_{\max}]$ where $F_{\mathrm{IB},\max}$ is continuous, strictly increasing, and attained
with $F_{\mathrm{IB},\max}(0) = 0$ and $F_{\mathrm{IB},\max}(r_{\max}) = I(X; Y)$, the primal and
dual IB curve points correspond bijectively. -/
theorem ibCurve_duality_of_strictMonoOn_of_attained (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β]
    {r_max : ℝ} (hr_max : 0 ≤ r_max)
    (hcont : ContinuousOn (ibFunctional ρ) (Icc 0 r_max))
    (hstrict : StrictMonoOn (ibFunctional ρ) (Icc 0 r_max))
    (hzero : ibFunctional ρ 0 = 0) (hmax : ibFunctional ρ r_max = ibTargetInfo ρ)
    (hatt : ∀ r ∈ Icc 0 r_max, ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T = r ∧ ibRelevance ρ T = ibFunctional ρ r) :
    (∀ r ∈ Icc 0 r_max, ibFunctional ρ r ∈ Icc 0 (ibTargetInfo ρ) ∧
        (r, ibFunctional ρ r) = (ibDualFunctional ρ (ibFunctional ρ r), ibFunctional ρ r)) ∧
    (∀ i ∈ Icc 0 (ibTargetInfo ρ), ∃ r ∈ Icc 0 r_max,
      (ibDualFunctional ρ i, i) = (r, ibFunctional ρ r)) := by
  have hpart1 : ∀ r ∈ Icc 0 r_max, ibFunctional ρ r ∈ Icc 0 (ibTargetInfo ρ) ∧
      (r, ibFunctional ρ r) = (ibDualFunctional ρ (ibFunctional ρ r), ibFunctional ρ r) := by
    intro r hr
    refine ⟨⟨hzero ▸ hstrict.monotoneOn ⟨le_rfl, hr_max⟩ hr hr.1,
      hmax ▸ hstrict.monotoneOn hr ⟨hr_max, le_rfl⟩ hr.2⟩, Prod.ext ?_ rfl⟩
    refine le_antisymm ?_ (ibDualFunctional_le_of_attained (hatt r hr) le_rfl)
    obtain ⟨T₀, hT₀, hc₀, hr₀⟩ := hatt r hr
    rw [ibDualFunctional_def]
    refine le_csInf ⟨r, T₀, hT₀, hr₀.ge, hc₀⟩ fun r' ⟨T', hT', hr', hcr'⟩ ↦ ?_
    subst hcr'
    by_contra! hlt
    have hfl := hstrict ⟨ibCompression_nonneg ρ T', hlt.le.trans hr.2⟩ hr hlt
    have hrel_le : ibRelevance ρ T' ≤ ibFunctional ρ (ibCompression ρ T') := by
      rw [ibFunctional_def]
      exact le_csSup ⟨ibCompression ρ T', fun _ ⟨T'', hT'', hc'', hrel''⟩ ↦
        hrel'' ▸ (ibRelevance_le_ibCompression hT'').trans hc''⟩ ⟨T', hT', le_rfl, rfl⟩
    linarith
  refine ⟨hpart1, fun i hi ↦ ?_⟩
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc hr_max hcont (by rwa [hzero, hmax])
  exact ⟨r, hr_mem, ((hpart1 r hr_mem).2.trans (by rw [hfr])).symm⟩

/-- Half-open interval specialization (`i ∈ [0, I(X; Y))`, matching `eq:ib_optim_min`). -/
theorem ibCurve_duality_Ico (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β]
    {r_max : ℝ} (hr_max : 0 ≤ r_max)
    (hcont : ContinuousOn (ibFunctional ρ) (Icc 0 r_max))
    (hstrict : StrictMonoOn (ibFunctional ρ) (Icc 0 r_max))
    (hzero : ibFunctional ρ 0 = 0) (hmax : ibFunctional ρ r_max = ibTargetInfo ρ)
    (hatt : ∀ r ∈ Icc 0 r_max, ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T = r ∧ ibRelevance ρ T = ibFunctional ρ r)
    {i : ℝ} (hi : i ∈ Ico 0 (ibTargetInfo ρ)) :
    ∃ r ∈ Icc 0 r_max, (ibDualFunctional ρ i, i) = (r, ibFunctional ρ r) :=
  (ibCurve_duality_of_strictMonoOn_of_attained ρ hr_max hcont hstrict hzero hmax hatt).2
    i ⟨hi.1, hi.2.le⟩

end IBDualAndDuality

/-! ### Appendix G: Alternative Lagrangian Equivalences -/

section AlternativeLagrangians

universe u v
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- Scaling relation between `dualIBLagrangian` and `ibLagrangian` (`L675`). -/
theorem dualIBLagrangian_eq_neg_mul_ibLagrangian (ρ : Measure (α × β))
    (T : MarkovEncoder.{u, v} α) {beta betaDual : ℝ} (hinv : betaDual * beta = 1) :
    dualIBLagrangian ρ T betaDual = -(betaDual * ibLagrangian ρ T beta) := by
  rw [dualIBLagrangian_def, ibLagrangian_def]
  linear_combination (ibCompression ρ T) * hinv.symm

theorem ibLagrangian_eq_neg_mul_dualIBLagrangian (ρ : Measure (α × β))
    (T : MarkovEncoder.{u, v} α) {beta betaDual : ℝ} (hinv : betaDual * beta = 1) :
    ibLagrangian ρ T beta = -(beta * dualIBLagrangian ρ T betaDual) := by
  rw [dualIBLagrangian_eq_neg_mul_ibLagrangian ρ T hinv]
  linear_combination (ibLagrangian ρ T beta) * hinv.symm

theorem dualIBLagrangian_le_iff_ibLagrangian_ge (ρ : Measure (α × β))
    (T₁ T₂ : MarkovEncoder.{u, v} α) {beta betaDual : ℝ}
    (hbeta : 0 < beta) (hinv : betaDual * beta = 1) :
    dualIBLagrangian ρ T₁ betaDual ≤ dualIBLagrangian ρ T₂ betaDual ↔
      ibLagrangian ρ T₂ beta ≤ ibLagrangian ρ T₁ beta := by
  have hbd : 0 < betaDual := pos_of_mul_pos_left (hinv.symm ▸ zero_lt_one) hbeta.le
  rw [dualIBLagrangian_eq_neg_mul_ibLagrangian ρ T₁ hinv,
    dualIBLagrangian_eq_neg_mul_ibLagrangian ρ T₂ hinv, neg_le_neg_iff]
  exact mul_le_mul_iff_of_pos_left hbd

/-- Scaling relation between `concaveIBLagrangian` and `dualConcaveIBLagrangian` (`L681–682`). -/
theorem concaveIBLagrangian_eq_neg_mul_dualConcaveIBLagrangian (ρ : Measure (α × β))
    (v : ℝ → ℝ) (T : MarkovEncoder.{u, v} α) {betaV betaVDual : ℝ}
    (hinv : betaVDual * betaV = 1) :
    concaveIBLagrangian ρ v T betaV = -(betaV * dualConcaveIBLagrangian ρ v T betaVDual) := by
  rw [concaveIBLagrangian_def, dualConcaveIBLagrangian_def]
  linear_combination (ibCompression ρ T) * hinv.symm

theorem dualConcaveIBLagrangian_eq_neg_mul_concaveIBLagrangian (ρ : Measure (α × β))
    (v : ℝ → ℝ) (T : MarkovEncoder.{u, v} α) {betaV betaVDual : ℝ}
    (hinv : betaVDual * betaV = 1) :
    dualConcaveIBLagrangian ρ v T betaVDual = -(betaVDual * concaveIBLagrangian ρ v T betaV) := by
  rw [concaveIBLagrangian_eq_neg_mul_dualConcaveIBLagrangian ρ v T hinv]
  linear_combination (dualConcaveIBLagrangian ρ v T betaVDual) * hinv.symm

theorem concaveIBLagrangian_le_iff_dualConcaveIBLagrangian_ge (ρ : Measure (α × β))
    (v : ℝ → ℝ) (T₁ T₂ : MarkovEncoder.{u, v} α) {betaV betaVDual : ℝ}
    (hbetaV : 0 < betaV) (hinv : betaVDual * betaV = 1) :
    concaveIBLagrangian ρ v T₁ betaV ≤ concaveIBLagrangian ρ v T₂ betaV ↔
      dualConcaveIBLagrangian ρ v T₂ betaVDual ≤ dualConcaveIBLagrangian ρ v T₁ betaVDual := by
  rw [concaveIBLagrangian_eq_neg_mul_dualConcaveIBLagrangian ρ v T₁ hinv,
    concaveIBLagrangian_eq_neg_mul_dualConcaveIBLagrangian ρ v T₂ hinv, neg_le_neg_iff]
  exact mul_le_mul_iff_of_pos_left hbetaV

/-- Scaling relation between `dualConvexIBLagrangian` and `convexIBLagrangian` (`L683`). -/
theorem dualConvexIBLagrangian_eq_neg_mul_convexIBLagrangian (ρ : Measure (α × β))
    (u : ℝ → ℝ) (T : MarkovEncoder.{u, v} α) {betaU betaUDual : ℝ}
    (hinv : betaUDual * betaU = 1) :
    dualConvexIBLagrangian ρ u T betaUDual =
      -(betaUDual * convexIBLagrangian ρ u T betaU) := by
  rw [dualConvexIBLagrangian_def, convexIBLagrangian_def]
  linear_combination (u (ibCompression ρ T)) * hinv.symm

theorem convexIBLagrangian_eq_neg_mul_dualConvexIBLagrangian (ρ : Measure (α × β))
    (u : ℝ → ℝ) (T : MarkovEncoder.{u, v} α) {betaU betaUDual : ℝ}
    (hinv : betaUDual * betaU = 1) :
    convexIBLagrangian ρ u T betaU = -(betaU * dualConvexIBLagrangian ρ u T betaUDual) := by
  rw [dualConvexIBLagrangian_eq_neg_mul_convexIBLagrangian ρ u T hinv]
  linear_combination (convexIBLagrangian ρ u T betaU) * hinv.symm

theorem dualConvexIBLagrangian_le_iff_convexIBLagrangian_ge (ρ : Measure (α × β))
    (u : ℝ → ℝ) (T₁ T₂ : MarkovEncoder.{u, v} α) {betaU betaUDual : ℝ}
    (hbetaU : 0 < betaU) (hinv : betaUDual * betaU = 1) :
    dualConvexIBLagrangian ρ u T₁ betaUDual ≤ dualConvexIBLagrangian ρ u T₂ betaUDual ↔
      convexIBLagrangian ρ u T₂ betaU ≤ convexIBLagrangian ρ u T₁ betaU := by
  have hbud : 0 < betaUDual := pos_of_mul_pos_left (hinv.symm ▸ zero_lt_one) hbetaU.le
  rw [dualConvexIBLagrangian_eq_neg_mul_convexIBLagrangian ρ u T₁ hinv,
    dualConvexIBLagrangian_eq_neg_mul_convexIBLagrangian ρ u T₂ hinv, neg_le_neg_iff]
  exact mul_le_mul_iff_of_pos_left hbud

/-- Admissible concave IB multiplier generator (`main.tex` L686): strictly increasing and strictly
concave on $[0, \infty)$. -/
def IsConcaveIBMultiplier (v : ℝ → ℝ) : Prop :=
  StrictMonoOn v (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) v

lemma isConcaveIBMultiplier_def (v : ℝ → ℝ) :
    IsConcaveIBMultiplier v = (StrictMonoOn v (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) v) := rfl

@[simp, grind =] lemma isConcaveIBMultiplier_iff (v : ℝ → ℝ) :
    IsConcaveIBMultiplier v ↔ StrictMonoOn v (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) v := Iff.rfl

theorem IsConcaveIBMultiplier.strictMonoOn {v : ℝ → ℝ} (hv : IsConcaveIBMultiplier v) :
    StrictMonoOn v (Ici 0) := hv.1
theorem IsConcaveIBMultiplier.monotoneOn {v : ℝ → ℝ} (hv : IsConcaveIBMultiplier v) :
    MonotoneOn v (Ici 0) := hv.1.monotoneOn
theorem IsConcaveIBMultiplier.strictConcaveOn {v : ℝ → ℝ} (hv : IsConcaveIBMultiplier v) :
    StrictConcaveOn ℝ (Ici 0) v := hv.2
theorem IsConcaveIBMultiplier.concaveOn {v : ℝ → ℝ} (hv : IsConcaveIBMultiplier v) :
    ConcaveOn ℝ (Ici 0) v := hv.2.concaveOn

/-- A feasible encoder $T \in \Delta$ minimizes `concaveIBLagrangian ρ v · betaV` (`L681`). -/
def IsConcaveIBLagrangianMinimizer (ρ : Measure (α × β)) (v : ℝ → ℝ) (betaV : ℝ)
    (T : MarkovEncoder.{u, v} α) : Prop :=
  IsFeasibleEncoder ρ T ∧ ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
    concaveIBLagrangian ρ v T betaV ≤ concaveIBLagrangian ρ v T' betaV

lemma isConcaveIBLagrangianMinimizer_def (ρ : Measure (α × β)) (v : ℝ → ℝ) (betaV : ℝ)
    (T : MarkovEncoder.{u, v} α) : IsConcaveIBLagrangianMinimizer ρ v betaV T =
      (IsFeasibleEncoder ρ T ∧ ∀ T', IsFeasibleEncoder ρ T' →
        concaveIBLagrangian ρ v T betaV ≤ concaveIBLagrangian ρ v T' betaV) := rfl

@[simp, grind =]
lemma isConcaveIBLagrangianMinimizer_iff (ρ : Measure (α × β)) (v : ℝ → ℝ) (betaV : ℝ)
    (T : MarkovEncoder.{u, v} α) : IsConcaveIBLagrangianMinimizer ρ v betaV T ↔
      IsFeasibleEncoder ρ T ∧ ∀ T', IsFeasibleEncoder ρ T' →
        concaveIBLagrangian ρ v T betaV ≤ concaveIBLagrangian ρ v T' betaV := Iff.rfl

/-- A feasible encoder $T \in \Delta$ maximizes `dualConcaveIBLagrangian` (`L682`). -/
def IsDualConcaveIBLagrangianMaximizer (ρ : Measure (α × β)) (v : ℝ → ℝ) (betaVDual : ℝ)
    (T : MarkovEncoder.{u, v} α) : Prop :=
  IsFeasibleEncoder ρ T ∧ ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
    dualConcaveIBLagrangian ρ v T' betaVDual ≤ dualConcaveIBLagrangian ρ v T betaVDual

lemma isDualConcaveIBLagrangianMaximizer_def (ρ : Measure (α × β)) (v : ℝ → ℝ) (betaVDual : ℝ)
    (T : MarkovEncoder.{u, v} α) : IsDualConcaveIBLagrangianMaximizer ρ v betaVDual T =
      (IsFeasibleEncoder ρ T ∧ ∀ T', IsFeasibleEncoder ρ T' →
        dualConcaveIBLagrangian ρ v T' betaVDual ≤ dualConcaveIBLagrangian ρ v T betaVDual) := rfl

@[simp, grind =]
lemma isDualConcaveIBLagrangianMaximizer_iff (ρ : Measure (α × β)) (v : ℝ → ℝ) (betaVDual : ℝ)
    (T : MarkovEncoder.{u, v} α) : IsDualConcaveIBLagrangianMaximizer ρ v betaVDual T ↔
      IsFeasibleEncoder ρ T ∧ ∀ T', IsFeasibleEncoder ρ T' →
        dualConcaveIBLagrangian ρ v T' betaVDual ≤
          dualConcaveIBLagrangian ρ v T betaVDual := Iff.rfl

/-- Reciprocal equivalence between `IsConcaveIBLagrangianMinimizer` and
`IsDualConcaveIBLagrangianMaximizer` (`L681–682`). -/
theorem isConcaveIBLagrangianMinimizer_iff_isDualConcaveIBLagrangianMaximizer
    (ρ : Measure (α × β)) (v : ℝ → ℝ) {betaV betaVDual : ℝ}
    (hbetaV : 0 < betaV) (hinv : betaVDual * betaV = 1) (T : MarkovEncoder.{u, v} α) :
    IsConcaveIBLagrangianMinimizer ρ v betaV T ↔
      IsDualConcaveIBLagrangianMaximizer ρ v betaVDual T := by
  rw [isConcaveIBLagrangianMinimizer_iff, isDualConcaveIBLagrangianMaximizer_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun T' ↦ imp_congr_right fun _ ↦
    concaveIBLagrangian_le_iff_dualConcaveIBLagrangian_ge ρ v T T' hbetaV hinv

/-- A feasible encoder $T \in \Delta$ minimizes `dualConvexIBLagrangian` (`L683`). -/
def IsDualConvexIBLagrangianMinimizer (ρ : Measure (α × β)) (u : ℝ → ℝ) (betaUDual : ℝ)
    (T : MarkovEncoder.{u, v} α) : Prop :=
  IsFeasibleEncoder ρ T ∧ ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
    dualConvexIBLagrangian ρ u T betaUDual ≤ dualConvexIBLagrangian ρ u T' betaUDual

lemma isDualConvexIBLagrangianMinimizer_def (ρ : Measure (α × β)) (u : ℝ → ℝ) (betaUDual : ℝ)
    (T : MarkovEncoder.{u, v} α) : IsDualConvexIBLagrangianMinimizer ρ u betaUDual T =
      (IsFeasibleEncoder ρ T ∧ ∀ T', IsFeasibleEncoder ρ T' →
        dualConvexIBLagrangian ρ u T betaUDual ≤ dualConvexIBLagrangian ρ u T' betaUDual) := rfl

@[simp, grind =]
lemma isDualConvexIBLagrangianMinimizer_iff (ρ : Measure (α × β)) (u : ℝ → ℝ) (betaUDual : ℝ)
    (T : MarkovEncoder.{u, v} α) : IsDualConvexIBLagrangianMinimizer ρ u betaUDual T ↔
      IsFeasibleEncoder ρ T ∧ ∀ T', IsFeasibleEncoder ρ T' →
        dualConvexIBLagrangian ρ u T betaUDual ≤ dualConvexIBLagrangian ρ u T' betaUDual := Iff.rfl

/-- Reciprocal equivalence between `IsDualConvexIBLagrangianMinimizer` and
`IsConvexIBLagrangianMaximizer` (`L683`). -/
theorem isDualConvexIBLagrangianMinimizer_iff_isConvexIBLagrangianMaximizer
    (ρ : Measure (α × β)) (u : ℝ → ℝ) {betaU betaUDual : ℝ}
    (hbetaU : 0 < betaU) (hinv : betaUDual * betaU = 1) (T : MarkovEncoder.{u, v} α) :
    IsDualConvexIBLagrangianMinimizer ρ u betaUDual T ↔
      IsConvexIBLagrangianMaximizer ρ u betaU T := by
  rw [isDualConvexIBLagrangianMinimizer_iff, isConvexIBLagrangianMaximizer_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun T' ↦ imp_congr_right fun _ ↦
    dualConvexIBLagrangian_le_iff_convexIBLagrangian_ge ρ u T T' hbetaU hinv

end AlternativeLagrangians

/-! ### Appendix G: Concave IB Exploration and Proposition 4 (`prop:relation_conv_conc`) -/

section ConcaveIBAndProp4

/-- If $v$ satisfies `IsConcaveIBMultiplier v` with derivative $v'$ on convex
$s \subseteq [0, \infty)$, then $v'$ is strictly decreasing (`StrictAntiOn`) on $s$. -/
theorem strictAntiOn_deriv_of_isConcaveIBMultiplier {v v' : ℝ → ℝ} (hv : IsConcaveIBMultiplier v)
    {s : Set ℝ} (hs : Convex ℝ s) (hsub : s ⊆ Ici 0) (hdv : ∀ i ∈ s, HasDerivAt v (v' i) i) :
    StrictAntiOn v' s := fun x hx y hy hxy ↦ by
  have hsc : StrictConvexOn ℝ s (fun i ↦ -v i) := hv.strictConcaveOn.neg.subset hsub hs
  have hlt := (hsc.lt_slope_of_hasDerivAt hx hy hxy (hdv x hx).neg).trans
    (hsc.slope_lt_of_hasDerivAt hx hy hxy (hdv y hy).neg)
  exact neg_lt_neg_iff.mp hlt

theorem strictAntiOn_Ioi_deriv_of_isConcaveIBMultiplier {v v' : ℝ → ℝ}
    (hv : IsConcaveIBMultiplier v) (hdv : ∀ i > 0, HasDerivAt v (v' i) i) :
    StrictAntiOn v' (Ioi 0) :=
  strictAntiOn_deriv_of_isConcaveIBMultiplier hv (convex_Ioi 0) Ioi_subset_Ici_self
    (fun i hi ↦ hdv i hi)

/-- If $v$ satisfies `IsConcaveIBMultiplier v` and has derivative $v'(i)$ at $i \ge 0$, then
$v'(i) > 0$. -/
theorem deriv_pos_of_isConcaveIBMultiplier {v : ℝ → ℝ} (hv : IsConcaveIBMultiplier v)
    {i v'i : ℝ} (hi : 0 ≤ i) (hdv : HasDerivAt v v'i i) :
    0 < v'i := by
  have hi1 : 0 ≤ i + 1 := by linarith
  have hlt : v i < v (i + 1) := hv.strictMonoOn hi hi1 (lt_add_one i)
  have hsl := hv.concaveOn.slope_le_of_hasDerivAt hi hi1 (lt_add_one i) hdv
  rw [slope_def_field, add_sub_cancel_left, div_one] at hsl
  linarith

private lemma concaveOn_tangent_le' {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g)
    {r g'r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hdg : HasDerivAt g g'r r) :
    g x ≤ g r + g'r * (x - r) := by
  rcases lt_trichotomy x r with hxr | rfl | hrx
  · have hsl := hg.le_slope_of_hasDerivAt hx hr hxr hdg
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxr)] at hsl; linarith
  · simp
  · have hsl := hg.slope_le_of_hasDerivAt hr hx hrx hdg
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hrx)] at hsl; linarith

private lemma strictConcaveOn_tangent_lt {v : ℝ → ℝ} (hv : StrictConcaveOn ℝ (Ici 0) v)
    {y₀ v'₀ y : ℝ} (hy₀ : 0 ≤ y₀) (hy : 0 ≤ y) (hne : y ≠ y₀) (hdv : HasDerivAt v v'₀ y₀) :
    v y < v y₀ + v'₀ * (y - y₀) := by
  rcases lt_or_gt_of_ne hne with hy_lt | hy_gt
  · have hsl := hv.neg.slope_lt_of_hasDerivAt hy hy₀ hy_lt hdv.neg
    rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, div_lt_iff₀ (sub_pos.mpr hy_lt)] at hsl
    linarith
  · have hsl := hv.neg.lt_slope_of_hasDerivAt hy₀ hy hy_gt hdv.neg
    rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, lt_div_iff₀ (sub_pos.mpr hy_gt)] at hsl
    linarith

universe u v

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [StandardBorelSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

omit [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β] in
private lemma nonempty_left_of_prob (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    Nonempty α := by
  by_contra! hemp
  have huniv : (univ : Set (α × β)) = ∅ := eq_empty_of_forall_notMem fun p _ ↦ hemp.false p.1
  have h1 : ρ univ = 1 := measure_univ
  rw [huniv, measure_empty] at h1; exact zero_ne_one h1

private lemma le_ibFunctional_of_feas {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {T : MarkovEncoder.{u, v} α} {r : ℝ}
    (hT : IsFeasibleEncoder ρ T) (hcr : ibCompression ρ T ≤ r) :
    ibRelevance ρ T ≤ ibFunctional ρ r := by
  rw [ibFunctional_def]
  exact le_csSup
    ⟨ibTargetInfo ρ, by rintro _ ⟨T', _, _, rfl⟩; exact ibRelevance_le_ibTargetInfo hρ T'⟩
    ⟨T, hT, hcr, rfl⟩

/-- **Lagrange sufficiency for `concaveIBLagrangian`**: if $v$ is strictly increasing on
$[0, \infty)$, $\beta_v > 0$, and $T$ minimizes `concaveIBLagrangian ρ v · betaV`, then $T$ lies on
the IB curve ($I(T; Y) = F_{\mathrm{IB},\max}(I(X; T))$ and `ibInfoPoint ρ T ∈ ibCurve ρ`). -/
theorem ibRelevance_eq_ibFunctional_of_isConcaveIBLagrangianMinimizer {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {v : ℝ → ℝ} (hv : StrictMonoOn v (Ici 0))
    {betaV : ℝ} (hβ : 0 < betaV) {T : MarkovEncoder.{u, v} α}
    (hMin : IsConcaveIBLagrangianMinimizer ρ v betaV T) :
    ibRelevance ρ T = ibFunctional ρ (ibCompression ρ T) ∧ ibInfoPoint ρ T ∈ ibCurve ρ := by
  have heq : ibRelevance ρ T = ibFunctional ρ (ibCompression ρ T) := by
    refine le_antisymm (le_ibFunctional_of_feas hρ hMin.1 le_rfl) ?_
    rw [ibFunctional_def]
    refine csSup_le ⟨0, constEncoder (ULift Unit) ⟨()⟩, isFeasibleEncoder_constEncoder ρ _ _,
      by simpa using ibCompression_nonneg ρ T, ibRelevance_constEncoder ρ _ _⟩ ?_
    rintro y ⟨T', hT', hcomp', rfl⟩
    have hlag := hMin.2 T' hT'
    rw [concaveIBLagrangian_def, concaveIBLagrangian_def] at hlag
    have hv_le : v (ibRelevance ρ T') ≤ v (ibRelevance ρ T) :=
      le_of_mul_le_mul_left (by linarith : betaV * v (ibRelevance ρ T') ≤ betaV * v _) hβ
    by_contra! hgt
    exact not_lt_of_ge hv_le (hv (ibRelevance_nonneg ρ T) (ibRelevance_nonneg ρ T') hgt)
  exact ⟨heq, ibCompression_nonneg ρ T, heq⟩

/-- **Weak duality of `concaveIBLagrangian` on `ibFunctional`**: if $v$ is monotone and concave on
$[0, \infty)$, $\beta_v \ge 0$, and $T$ minimizes `concaveIBLagrangian ρ v · betaV`, then for every
$x \ge 0$, $I(X; T) - \beta_v v(I(T; Y)) \le x - \beta_v v(F_{\mathrm{IB},\max}(x))$. -/
theorem concaveIBLagrangian_le_on_ibFunctional_of_minimizer {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {v : ℝ → ℝ}
    (hv_mono : MonotoneOn v (Ici 0)) (hv_conc : ConcaveOn ℝ (Ici 0) v)
    {betaV x : ℝ} (hβ : 0 ≤ betaV) (hx : 0 ≤ x) {T : MarkovEncoder.{u, v} α}
    (hMin : IsConcaveIBLagrangianMinimizer ρ v betaV T) :
    concaveIBLagrangian ρ v T betaV ≤ x - betaV * v (ibFunctional ρ x) := by
  rcases eq_or_lt_of_le (ibFunctional_nonneg ρ hρ hx) with hfx0 | hfx_pos
  · rw [← hfx0]
    have h0 := hMin.2 (constEncoder (ULift Unit) ⟨()⟩) (isFeasibleEncoder_constEncoder ρ _ _)
    simp only [concaveIBLagrangian_def, ibCompression_constEncoder, ibRelevance_constEncoder]
      at h0 ⊢
    linarith
  · have hv_cont : ContinuousOn v (Ioi 0) := by
      have hc : ContinuousOn (-v) (interior (Ici (0 : ℝ))) := hv_conc.neg.continuousOn_interior
      rw [interior_Ici] at hc; simpa using hc.neg
    have hcontAt := (hv_cont (ibFunctional ρ x) hfx_pos).continuousAt (Ioi_mem_nhds hfx_pos)
    have htend : Tendsto (fun y' ↦ x - betaV * v y') (𝓝[<] (ibFunctional ρ x))
        (𝓝 (x - betaV * v (ibFunctional ρ x))) :=
      tendsto_const_nhds.sub ((hcontAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul betaV)
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hfx_pos] with y' hy'
    have hne : {y : ℝ | ∃ Tx : MarkovEncoder.{u, v} α,
        IsFeasibleEncoder ρ Tx ∧ ibCompression ρ Tx ≤ x ∧ ibRelevance ρ Tx = y}.Nonempty :=
      ⟨0, constEncoder (ULift Unit) ⟨()⟩, isFeasibleEncoder_constEncoder ρ _ _,
        by simpa using hx, ibRelevance_constEncoder ρ _ _⟩
    obtain ⟨_, ⟨Tx, hTx, hcx, rfl⟩, hy'y⟩ := exists_lt_of_lt_csSup hne hy'.2
    have hlag := hMin.2 Tx hTx
    simp only [concaveIBLagrangian_def] at hlag ⊢
    have hmul := mul_le_mul_of_nonneg_left
      (hv_mono hy'.1.le (hy'.1.le.trans hy'y.le) hy'y.le) hβ
    linarith

/-- **Global optimality of curve-achieving encoders for `concaveIBLagrangian` (`L681`, `L706`)**:
at $\beta_v = (f'(r)\, v'(f(r)))^{-1}$, every feasible encoder achieving $(r, f(r))$ globally
minimizes `concaveIBLagrangian ρ v · (f' r * v' (f r))⁻¹`. -/
theorem isConcaveIBLagrangianMinimizer_of_achieves {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {f f' v v' : ℝ → ℝ} (hf_dom : ∀ x ≥ 0, ibFunctional ρ x ≤ f x)
    (hf_conc : ConcaveOn ℝ (Ici 0) f) (hv_conc : ConcaveOn ℝ (Ici 0) v) {r : ℝ} (hr : 0 ≤ r)
    (hdf : HasDerivAt f (f' r) r) (hdv : HasDerivAt v (v' (f r)) (f r))
    (hf'_pos : 0 < f' r) (hv'_pos : 0 < v' (f r)) {T : MarkovEncoder.{u, v} α}
    (hT : IsFeasibleEncoder ρ T) (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    IsConcaveIBLagrangianMinimizer ρ v (f' r * v' (f r))⁻¹ T := by
  have hfr : 0 ≤ f r := hrel ▸ ibRelevance_nonneg ρ T
  have hprod_pos : 0 < f' r * v' (f r) := mul_pos hf'_pos hv'_pos
  refine ⟨hT, fun T' hT' ↦ ?_⟩
  let x := ibCompression ρ T'; let y := ibRelevance ρ T'
  have hy_le : y ≤ f x :=
    (le_ibFunctional_of_feas hρ hT' le_rfl).trans (hf_dom x (ibCompression_nonneg ρ T'))
  have hft := concaveOn_tangent_le' hf_conc hr (ibCompression_nonneg ρ T') hdf
  have hvt := concaveOn_tangent_le' hv_conc hfr (ibRelevance_nonneg ρ T') hdv
  have hv_step : v y ≤ v (f r) + (f' r * v' (f r)) * (x - r) := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : y - f r ≤ f' r * (x - r)) hv'_pos.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hv_step (inv_pos.mpr hprod_pos).le
  rw [mul_add, inv_mul_cancel_left₀ hprod_pos.ne'] at hmul
  rw [concaveIBLagrangian_def, concaveIBLagrangian_def, hcomp, hrel]
  change r - (f' r * v' (f r))⁻¹ * v (f r) ≤ x - (f' r * v' (f r))⁻¹ * v y; linarith

/-- **IB-curve exploration for `dualConcaveIBLagrangian` (`L682`)** and
`dualConvexIBLagrangian` (`L683`) via reciprocal multipliers. -/
theorem isDualConcaveIBLagrangianMaximizer_of_achieves {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {f f' v v' : ℝ → ℝ}
    (hf_dom : ∀ x ≥ 0, ibFunctional ρ x ≤ f x) (hf_conc : ConcaveOn ℝ (Ici 0) f)
    (hv_conc : ConcaveOn ℝ (Ici 0) v) {r : ℝ} (hr : 0 ≤ r)
    (hdf : HasDerivAt f (f' r) r) (hdv : HasDerivAt v (v' (f r)) (f r))
    (hf'_pos : 0 < f' r) (hv'_pos : 0 < v' (f r)) {T : MarkovEncoder.{u, v} α}
    (hT : IsFeasibleEncoder ρ T) (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    IsDualConcaveIBLagrangianMaximizer ρ v (f' r * v' (f r)) T :=
  have hp : 0 < f' r * v' (f r) := mul_pos hf'_pos hv'_pos
  (isConcaveIBLagrangianMinimizer_iff_isDualConcaveIBLagrangianMaximizer ρ v
    (inv_pos.mpr hp) (mul_inv_cancel₀ hp.ne') T).mp
      (isConcaveIBLagrangianMinimizer_of_achieves hρ hf_dom hf_conc hv_conc hr hdf hdv
        hf'_pos hv'_pos hT hcomp hrel)

theorem isDualConvexIBLagrangianMinimizer_of_achieves {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {f f' u u' : ℝ → ℝ}
    (hf_dom : ∀ x ≥ 0, ibFunctional ρ x ≤ f x) (hf_conc : ConcaveOn ℝ (Ici 0) f)
    (hu_conv : ConvexOn ℝ (Ici 0) u) {r : ℝ} (hr : 0 ≤ r)
    (hdf : HasDerivAt f (f' r) r) (hdu : HasDerivAt u (u' r) r)
    (hf'_pos : 0 < f' r) (hu'_pos : 0 < u' r) {T : MarkovEncoder.{u, v} α}
    (hT : IsFeasibleEncoder ρ T) (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    IsDualConvexIBLagrangianMinimizer ρ u (u' r / f' r) T := by
  have hinv : u' r / f' r * convexIBMultiplierMap f' u' r = 1 := by
    have hf' := hf'_pos.ne'; have hu' := hu'_pos.ne'
    rw [convexIBMultiplierMap_apply]; field_simp
  exact (isDualConvexIBLagrangianMinimizer_iff_isConvexIBLagrangianMaximizer ρ u
    (convexIBMultiplierMap_pos hf'_pos hu'_pos) hinv T).mpr
      (isConvexIBLagrangianMaximizer_of_achieves hρ hf_dom hf_conc hu_conv hr hdf hdu
        hf'_pos.le hu'_pos hT hcomp hrel)

/-- **Strict uniqueness of the IB curve point for `concaveIBLagrangian`**: every minimizer $T^*$
of `concaveIBLagrangian ρ v · (f' r * v' (f r))⁻¹` achieves $(r, f(r))$. -/
theorem eq_rate_of_isConcaveIBLagrangianMinimizer {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {f f' v v' : ℝ → ℝ} (hf_dom : ∀ x ≥ 0, ibFunctional ρ x ≤ f x)
    (hf_conc : ConcaveOn ℝ (Ici 0) f) (hv_sconc : StrictConcaveOn ℝ (Ici 0) v)
    {r : ℝ} (hr : 0 ≤ r) (hdf : HasDerivAt f (f' r) r) (hdv : HasDerivAt v (v' (f r)) (f r))
    (hf'_pos : 0 < f' r) (hv'_pos : 0 < v' (f r)) {T Tstar : MarkovEncoder.{u, v} α}
    (hT : IsFeasibleEncoder ρ T) (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r)
    (hMin : IsConcaveIBLagrangianMinimizer ρ v (f' r * v' (f r))⁻¹ Tstar) :
    ibCompression ρ Tstar = r ∧ ibRelevance ρ Tstar = f r := by
  have hfr : 0 ≤ f r := hrel ▸ ibRelevance_nonneg ρ T
  have hprod_pos : 0 < f' r * v' (f r) := mul_pos hf'_pos hv'_pos
  let x := ibCompression ρ Tstar; let y := ibRelevance ρ Tstar
  have hy_le : y ≤ f x :=
    (le_ibFunctional_of_feas hρ hMin.1 le_rfl).trans (hf_dom x (ibCompression_nonneg ρ Tstar))
  have hft := concaveOn_tangent_le' hf_conc hr (ibCompression_nonneg ρ Tstar) hdf
  have hle := hMin.2 T hT
  rw [concaveIBLagrangian_def, concaveIBLagrangian_def, hcomp, hrel] at hle
  change x - (f' r * v' (f r))⁻¹ * v y ≤ r - (f' r * v' (f r))⁻¹ * v (f r) at hle
  have hy_eq : y = f r := by
    by_contra hne
    have hvt := strictConcaveOn_tangent_lt hv_sconc hfr (ibRelevance_nonneg ρ Tstar) hne hdv
    have hv_step : v y < v (f r) + (f' r * v' (f r)) * (x - r) := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : y - f r ≤ f' r * (x - r)) hv'_pos.le
      linarith
    have hmul := mul_lt_mul_of_pos_left hv_step (inv_pos.mpr hprod_pos)
    rw [mul_add, inv_mul_cancel_left₀ hprod_pos.ne'] at hmul; linarith
  refine ⟨le_antisymm (by rw [hy_eq] at hle; linarith) ?_, hy_eq⟩
  rw [hy_eq] at hy_le
  have hxr : 0 ≤ x - r := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ f' r * (x - r)) hf'_pos
  linarith

/-- **First-order uniqueness of $\beta_v$**: any $\beta_v \ge 0$ minimizing
`concaveIBLagrangian ρ v · betaV` at a curve-achieving encoder $T$ equals $(f'(r)\, v'(f(r)))⁻¹$. -/
theorem eq_concaveIBMultiplier_of_isConcaveIBLagrangianMinimizer {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {f f' v v' : ℝ → ℝ}
    (hf_eq : EqOn f (ibFunctional ρ) (Ici 0)) (hv : IsConcaveIBMultiplier v)
    {r betaV : ℝ} (hr : 0 < r) (hβ : 0 ≤ betaV)
    (hdf : HasDerivAt f (f' r) r) (hdv : HasDerivAt v (v' (f r)) (f r))
    {T : MarkovEncoder.{u, v} α} (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r)
    (hMin : IsConcaveIBLagrangianMinimizer ρ v betaV T) :
    betaV = (f' r * v' (f r))⁻¹ := by
  have hloc : IsLocalMin (fun x ↦ x - betaV * v (f x)) r := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hwd := concaveIBLagrangian_le_on_ibFunctional_of_minimizer hρ hv.monotoneOn hv.concaveOn
      hβ hx.le hMin
    rwa [concaveIBLagrangian_def, hcomp, hrel, ← hf_eq hx.le] at hwd
  have hzero := hloc.hasDerivAt_eq_zero ((hasDerivAt_id r).sub ((hdv.comp r hdf).const_mul betaV))
  exact eq_inv_of_mul_eq_one_left (by linarith : betaV * (f' r * v' (f r)) = 1)

/-- **Existence and uniqueness of $\beta_v \ge 0$** at an interior curve point $(r, f(r))$ with
$f'(r) > 0$. -/
theorem existsUnique_nonneg_concaveIBMultiplier_of_achieves {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {f f' v v' : ℝ → ℝ}
    (hf_eq : EqOn f (ibFunctional ρ) (Ici 0)) (hv : IsConcaveIBMultiplier v) {r : ℝ} (hr : 0 < r)
    (hdf : HasDerivAt f (f' r) r) (hdv : HasDerivAt v (v' (f r)) (f r)) (hf'_pos : 0 < f' r)
    {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T)
    (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    ∃! betaV : ℝ, 0 ≤ betaV ∧ IsConcaveIBLagrangianMinimizer ρ v betaV T := by
  have : Nonempty α := nonempty_left_of_prob ρ
  have hv'_pos := deriv_pos_of_isConcaveIBMultiplier hv (hrel ▸ ibRelevance_nonneg ρ T) hdv
  refine ⟨(f' r * v' (f r))⁻¹, ⟨(inv_pos.mpr (mul_pos hf'_pos hv'_pos)).le,
    isConcaveIBLagrangianMinimizer_of_achieves hρ (fun x hx ↦ (hf_eq hx).symm.le)
      ((concaveOn_ibFunctional ρ hρ).congr hf_eq.symm) hv.concaveOn hr.le hdf hdv
      hf'_pos hv'_pos hT hcomp hrel⟩, fun _ ⟨hβ, hMin⟩ ↦
    eq_concaveIBMultiplier_of_isConcaveIBLagrangianMinimizer hρ hf_eq hv hr hβ hdf hdv
      hcomp hrel hMin⟩

private lemma strictMonoOn_and_convex_image_of_pos_deriv {f f' : ℝ → ℝ} {rMax : ℝ}
    (hdf : ∀ x ∈ Ioo 0 rMax, HasDerivAt f (f' x) x) (hf'_pos : ∀ x ∈ Ioo 0 rMax, 0 < f' x) :
    StrictMonoOn f (Ioo 0 rMax) ∧ Convex ℝ (f '' Ioo 0 rMax) := by
  have hcont : ContinuousOn f (Ioo 0 rMax) := fun x hx ↦ (hdf x hx).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn f (Ioo 0 rMax) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 rMax) hcont
      (by rw [interior_Ioo]; intro x hx; rw [(hdf x hx).deriv]; exact hf'_pos x hx)
  have aux : ∀ {x₁ x₂ a b : ℝ}, x₁ ∈ Ioo 0 rMax → x₂ ∈ Ioo 0 rMax → 0 ≤ a → 0 ≤ b →
      a + b = 1 → x₁ ≤ x₂ → a * f x₁ + b * f x₂ ∈ f '' Ioo 0 rMax := by
    intro x₁ x₂ a b hx₁ hx₂ ha hb hab hle
    have hsub : Icc x₁ x₂ ⊆ Ioo 0 rMax := Icc_subset_Ioo hx₁.1 hx₂.2
    have hfx : f x₁ ≤ f x₂ := hstrict.monotoneOn hx₁ hx₂ hle
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hle (hcont.mono hsub)
      ⟨by calc f x₁ = (a + b) * f x₁ := by rw [hab, one_mul]
          _ ≤ a * f x₁ + b * f x₂ := by nlinarith,
       by calc a * f x₁ + b * f x₂ ≤ (a + b) * f x₂ := by nlinarith
          _ = f x₂ := by rw [hab, one_mul]⟩
    exact ⟨z, hsub hz, hfz⟩
  refine ⟨hstrict, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
  simp only [smul_eq_mul]
  rcases le_total x₁ x₂ with hle | hle
  · exact aux hx₁ hx₂ ha hb hab hle
  · rw [add_comm]; exact aux hx₂ hx₁ hb ha (add_comm a b ▸ hab) hle

/-- **Proposition 4 (`prop:relation_conv_conc`, equivalence of `eq:beta_v_with_beta_u` and
`eq:beta_u_with_beta_v`)**: Equations (38) and (39) are mutually equivalent via `Function.invFunOn`
on $(0, r_{\max})$ and $f '' (0, r_{\max})$. -/
theorem relation_conv_conc_eq_iff {f f' u u' v v' : ℝ → ℝ} {rMax r betaU betaV : ℝ}
    (hf_nonneg : ∀ x ∈ Ioo 0 rMax, 0 ≤ f x)
    (hu : IsConvexIBMultiplier u) (hv : IsConcaveIBMultiplier v)
    (hdf : ∀ x ∈ Ioo 0 rMax, HasDerivAt f (f' x) x) (hf'_pos : ∀ x ∈ Ioo 0 rMax, 0 < f' x)
    (hdu : ∀ x ∈ Ioo 0 rMax, HasDerivAt u (u' x) x)
    (hdv : ∀ y ∈ f '' Ioo 0 rMax, HasDerivAt v (v' y) y)
    (hr : r ∈ Ioo 0 rMax) (hbetaU : betaU ≠ 0) :
    (f' r / betaU ∈ u' '' Ioo 0 rMax ∧
      betaV⁻¹ = f' r * v' (f (Function.invFunOn u' (Ioo 0 rMax) (f' r / betaU)))) ↔
    (betaV⁻¹ / f' r ∈ v' '' (f '' Ioo 0 rMax) ∧
      betaU⁻¹ = (f' r)⁻¹ *
        u' (Function.invFunOn f (Ioo 0 rMax)
          (Function.invFunOn v' (f '' Ioo 0 rMax) (betaV⁻¹ / f' r)))) := by
  obtain ⟨hf_strict, hf_img_conv⟩ := strictMonoOn_and_convex_image_of_pos_deriv hdf hf'_pos
  have hf_img_sub : f '' Ioo 0 rMax ⊆ Ici 0 := by rintro _ ⟨x, hx, rfl⟩; exact hf_nonneg x hx
  have hu'_inv : InvOn (Function.invFunOn u' (Ioo 0 rMax)) u' (Ioo 0 rMax) (u' '' Ioo 0 rMax) :=
    (strictMonoOn_deriv_of_isConvexIBMultiplier hu (convex_Ioo 0 rMax)
      (fun _ hx ↦ hx.1.le) hdu).injOn.bijOn_image.invOn_invFunOn
  have hv'_inv : InvOn (Function.invFunOn v' (f '' Ioo 0 rMax)) v'
      (f '' Ioo 0 rMax) (v' '' (f '' Ioo 0 rMax)) :=
    (strictAntiOn_deriv_of_isConcaveIBMultiplier hv hf_img_conv
      hf_img_sub hdv).injOn.bijOn_image.invOn_invFunOn
  have hf_inv : InvOn (Function.invFunOn f (Ioo 0 rMax)) f (Ioo 0 rMax) (f '' Ioo 0 rMax) :=
    hf_strict.injOn.bijOn_image.invOn_invFunOn
  have hf'r_ne : f' r ≠ 0 := (hf'_pos r hr).ne'
  constructor
  · rintro ⟨⟨x, hx, hux⟩, h1⟩
    have hx_eq : Function.invFunOn u' (Ioo 0 rMax) (f' r / betaU) = x := hux ▸ hu'_inv.1 hx
    have hfx_mem : f x ∈ f '' Ioo 0 rMax := mem_image_of_mem f hx
    have hdiv : betaV⁻¹ / f' r = v' (f x) := by rw [h1, hx_eq, mul_div_cancel_left₀ _ hf'r_ne]
    refine ⟨hdiv ▸ mem_image_of_mem v' hfx_mem, ?_⟩
    rw [hdiv, hv'_inv.1 hfx_mem, hf_inv.1 hx, hux]; field_simp
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, hvx⟩, h2⟩
    have hfx_mem : f x ∈ f '' Ioo 0 rMax := mem_image_of_mem f hx
    have hy_eq : Function.invFunOn v' (f '' Ioo 0 rMax) (betaV⁻¹ / f' r) = f x :=
      hvx ▸ hv'_inv.1 hfx_mem
    have hdiv : f' r / betaU = u' x := by
      have hmul : f' r * betaU⁻¹ = u' x := by
        rw [h2, hy_eq, hf_inv.1 hx, mul_inv_cancel_left₀ hf'r_ne]
      rw [div_eq_mul_inv, hmul]
    refine ⟨hdiv ▸ mem_image_of_mem u' hx, ?_⟩
    rw [hdiv, hu'_inv.1 hx, hvx]; field_simp

/-- **Proposition 4 (`prop:relation_conv_conc`, `main.tex` L690–714)**: for a feasible encoder $T$
achieving $(r, f(r))$ at $r \in (0, r_{\max})$ and $\beta_u, \beta_v > 0$, $T$ simultaneously
maximizes `convexIBLagrangian ρ u · betaU` and minimizes `concaveIBLagrangian ρ v · betaV` iff
$T$ maximizes `convexIBLagrangian ρ u · betaU` and Eq. (`eq:beta_v_with_beta_u`) holds, iff $T$
minimizes `concaveIBLagrangian ρ v · betaV` and Eq. (`eq:beta_u_with_beta_v`) holds; and whenever
both hold, every optimizer of either Lagrangian achieves $(r, f(r))$. -/
theorem convex_concave_ibLagrangian_same_curve_point {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {f f' u u' v v' : ℝ → ℝ} {rMax r betaU betaV : ℝ}
    (hf_eq : EqOn f (ibFunctional ρ) (Ici 0))
    (hu : IsConvexIBMultiplier u) (hv : IsConcaveIBMultiplier v)
    (hdf : ∀ x ∈ Ioo 0 rMax, HasDerivAt f (f' x) x) (hf'_pos : ∀ x ∈ Ioo 0 rMax, 0 < f' x)
    (hdu : ∀ x ∈ Ioo 0 rMax, HasDerivAt u (u' x) x)
    (hdv : ∀ y ∈ f '' Ioo 0 rMax, HasDerivAt v (v' y) y)
    (hr : r ∈ Ioo 0 rMax) (hbetaU : 0 < betaU) (hbetaV : 0 < betaV)
    {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T)
    (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    ((IsConvexIBLagrangianMaximizer ρ u betaU T ∧
        IsConcaveIBLagrangianMinimizer ρ v betaV T) ↔
      (IsConvexIBLagrangianMaximizer ρ u betaU T ∧
        betaV⁻¹ = f' r * v' (f (Function.invFunOn u' (Ioo 0 rMax) (f' r / betaU))))) ∧
    ((IsConvexIBLagrangianMaximizer ρ u betaU T ∧
        IsConcaveIBLagrangianMinimizer ρ v betaV T) ↔
      (IsConcaveIBLagrangianMinimizer ρ v betaV T ∧
        betaU⁻¹ = (f' r)⁻¹ *
          u' (Function.invFunOn f (Ioo 0 rMax)
            (Function.invFunOn v' (f '' Ioo 0 rMax) (betaV⁻¹ / f' r))))) ∧
    (IsConvexIBLagrangianMaximizer ρ u betaU T →
      IsConcaveIBLagrangianMinimizer ρ v betaV T →
      ∀ {T₁ T₂ : MarkovEncoder.{u, v} α},
        IsConvexIBLagrangianMaximizer ρ u betaU T₁ →
        IsConcaveIBLagrangianMinimizer ρ v betaV T₂ →
        ibInfoPoint ρ T₁ = (r, f r) ∧ ibInfoPoint ρ T₂ = (r, f r)) := by
  have : Nonempty α := nonempty_left_of_prob ρ
  have hf_conc : ConcaveOn ℝ (Ici 0) f := (concaveOn_ibFunctional ρ hρ).congr hf_eq.symm
  have hf_dom : ∀ x ≥ 0, ibFunctional ρ x ≤ f x := fun x hx ↦ (hf_eq hx).symm.le
  have hf_nonneg : ∀ x ∈ Ioo 0 rMax, 0 ≤ f x :=
    fun x hx ↦ (hf_eq hx.1.le).trans_ge (ibFunctional_nonneg ρ hρ hx.1.le)
  have hfr_mem : f r ∈ f '' Ioo 0 rMax := mem_image_of_mem f hr
  have hf'r_pos : 0 < f' r := hf'_pos r hr
  have hu'r_pos : 0 < u' r := deriv_pos_of_isConvexIBMultiplier hu hr.1 (hdu r hr)
  have hv'r_pos : 0 < v' (f r) :=
    deriv_pos_of_isConcaveIBMultiplier hv (hf_nonneg r hr) (hdv (f r) hfr_mem)
  have hu'_inv : InvOn (Function.invFunOn u' (Ioo 0 rMax)) u' (Ioo 0 rMax) (u' '' Ioo 0 rMax) :=
    (strictMonoOn_deriv_of_isConvexIBMultiplier hu (convex_Ioo 0 rMax)
      (fun _ hx ↦ hx.1.le) hdu).injOn.bijOn_image.invOn_invFunOn
  have heq_iff := relation_conv_conc_eq_iff (betaV := betaV) hf_nonneg hu hv hdf hf'_pos
    hdu hdv hr hbetaU.ne'
  have hconv_iff : IsConvexIBLagrangianMaximizer ρ u betaU T ↔ betaU = f' r / u' r :=
    ⟨fun hM ↦ by
      simpa [convexIBMultiplierMap_apply] using
        (eq_convexIBMultiplierMap_of_isConvexIBLagrangianMaximizer hf_eq hu hr.1 hbetaU.le
          (hdf r hr) (hdu r hr) hcomp hrel hM),
     fun hβ ↦ hβ ▸ isConvexIBLagrangianMaximizer_of_achieves hρ hf_dom hf_conc
      hu.convexOn hr.1.le (hdf r hr) (hdu r hr) hf'r_pos.le hu'r_pos hT hcomp hrel⟩
  have hconc_iff : IsConcaveIBLagrangianMinimizer ρ v betaV T ↔ betaV = (f' r * v' (f r))⁻¹ :=
    ⟨eq_concaveIBMultiplier_of_isConcaveIBLagrangianMinimizer hρ hf_eq hv hr.1 hbetaV.le
      (hdf r hr) (hdv (f r) hfr_mem) hcomp hrel,
     fun hβ ↦ hβ ▸ isConcaveIBLagrangianMinimizer_of_achieves hρ hf_dom hf_conc hv.concaveOn
      hr.1.le (hdf r hr) (hdv (f r) hfr_mem) hf'r_pos hv'r_pos hT hcomp hrel⟩
  have h1 : (IsConvexIBLagrangianMaximizer ρ u betaU T ∧
        IsConcaveIBLagrangianMinimizer ρ v betaV T) ↔
      (IsConvexIBLagrangianMaximizer ρ u betaU T ∧
        betaV⁻¹ = f' r * v' (f (Function.invFunOn u' (Ioo 0 rMax) (f' r / betaU)))) := by
    refine and_congr_right fun hM ↦ ?_
    have hdiv : f' r / betaU = u' r := by rw [hconv_iff.mp hM, div_div_cancel₀ hf'r_pos.ne']
    rw [hconc_iff, hdiv, hu'_inv.1 hr, ← inv_inj, inv_inv]
  refine ⟨h1, ?_, ?_⟩
  · refine ⟨fun ⟨hM, hN⟩ ↦ ⟨hN, ?_⟩, fun ⟨hN, heq2⟩ ↦ ⟨?_, hN⟩⟩
    · have hdiv : f' r / betaU = u' r := by rw [hconv_iff.mp hM, div_div_cancel₀ hf'r_pos.ne']
      exact (heq_iff.mp ⟨hdiv ▸ mem_image_of_mem u' hr, (h1.mp ⟨hM, hN⟩).2⟩).2
    · have hβV : betaV = (f' r * v' (f r))⁻¹ := hconc_iff.mp hN
      have hdivV : betaV⁻¹ / f' r = v' (f r) := by
        rw [hβV, inv_inv, mul_div_cancel_left₀ _ hf'r_pos.ne']
      obtain ⟨⟨x, hx, hux⟩, heq1⟩ := heq_iff.mpr ⟨hdivV ▸ mem_image_of_mem v' hfr_mem, heq2⟩
      have hx_eq : Function.invFunOn u' (Ioo 0 rMax) (f' r / betaU) = x := hux ▸ hu'_inv.1 hx
      rw [hx_eq, hβV, inv_inv] at heq1
      obtain ⟨hf_strict, hf_img_conv⟩ := strictMonoOn_and_convex_image_of_pos_deriv hdf hf'_pos
      have hv'_inj := (strictAntiOn_deriv_of_isConcaveIBMultiplier hv hf_img_conv
        (by rintro _ ⟨z, hz, rfl⟩; exact hf_nonneg z hz) hdv).injOn
      have hrx : r = x := hf_strict.injOn hr hx
        (hv'_inj hfr_mem (mem_image_of_mem f hx) (mul_left_cancel₀ hf'r_pos.ne' heq1))
      rw [← hrx] at hux
      exact hconv_iff.mpr (by rw [hux, div_div_cancel₀ hf'r_pos.ne'])
  · intro hM hN T₁ T₂ hM₁ hN₂
    rw [show betaU = convexIBMultiplierMap f' u' r from hconv_iff.mp hM] at hM₁
    rw [hconc_iff.mp hN] at hN₂
    obtain ⟨hc₁, hr₁⟩ := eq_rate_of_isConvexIBLagrangianMaximizer hρ hf_dom hf_conc
      hu.strictConvexOn hr.1.le (hdf r hr) (hdu r hr) hf'r_pos hu'r_pos hT hcomp hrel hM₁
    obtain ⟨hc₂, hr₂⟩ := eq_rate_of_isConcaveIBLagrangianMinimizer hρ hf_dom hf_conc
      hv.strictConcaveOn hr.1.le (hdf r hr) (hdv (f r) hfr_mem) hf'r_pos hv'r_pos hT hcomp hrel hN₂
    exact ⟨Prod.ext hc₁ hr₁, Prod.ext hc₂ hr₂⟩

end ConcaveIBAndProp4

/-! ### Section 5 & Appendix I: Concrete Convex IB Lagrangian Families -/

section ConcreteFamilies

universe u v
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-! #### 1. Power IB Lagrangian (`L382`, `L853`, `L877`) -/

/-- Generator $u_{\mathrm{pow}}(r) = r^{1 + \alpha}$ ($\alpha > 0$) (`L382`). -/
def powerIBGen (alpha r : ℝ) : ℝ := r ^ (1 + alpha)
lemma powerIBGen_def (alpha r : ℝ) : powerIBGen alpha r = r ^ (1 + alpha) := rfl

/-- The **power IB Lagrangian** $I(T; Y) - \beta_{\mathrm{pow}} I(X; T)^{1 + \alpha}$ (`L382`). -/
def powerIBLagrangian (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (betaPow alpha : ℝ) : ℝ :=
  convexIBLagrangian ρ (powerIBGen alpha) T betaPow
lemma powerIBLagrangian_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (betaPow alpha : ℝ) :
    powerIBLagrangian ρ T betaPow alpha = convexIBLagrangian ρ (powerIBGen alpha) T betaPow := rfl

theorem hasDerivAt_powerIBGen (alpha : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (powerIBGen alpha) ((1 + alpha) * r ^ alpha) r := by
  change HasDerivAt (fun x : ℝ ↦ x ^ (1 + alpha)) ((1 + alpha) * r ^ alpha) r
  have hd := Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := 1 + alpha)
  rwa [add_sub_cancel_left] at hd

theorem deriv_powerIBGen (alpha : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (powerIBGen alpha) r = (1 + alpha) * r ^ alpha := (hasDerivAt_powerIBGen alpha hr).deriv

/-- Second derivative of `powerIBGen alpha` at `r > 0` (`L877`). -/
theorem hasDerivAt_deriv_powerIBGen (alpha : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (powerIBGen alpha)) ((1 + alpha) * alpha * r ^ (alpha - 1)) r := by
  have hraw : HasDerivAt (fun x : ℝ ↦ (1 + alpha) * x ^ alpha)
      ((1 + alpha) * (alpha * r ^ (alpha - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := alpha)).const_mul (1 + alpha)
  have hev : deriv (powerIBGen alpha) =ᶠ[𝓝 r] fun x : ℝ ↦ (1 + alpha) * x ^ alpha := by
    filter_upwards [Ioi_mem_nhds hr] with x hx; exact deriv_powerIBGen alpha hx
  have hcongr := hraw.congr_of_eventuallyEq hev; rwa [← mul_assoc] at hcongr

theorem deriv2_powerIBGen (alpha : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (powerIBGen alpha)) r = (1 + alpha) * alpha * r ^ (alpha - 1) :=
  (hasDerivAt_deriv_powerIBGen alpha hr).deriv

theorem strictMonoOn_powerIBGen {alpha : ℝ} (halpha : 0 < alpha) :
    StrictMonoOn (powerIBGen alpha) (Ici 0) :=
  fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow hx hxy (by linarith)

theorem strictConvexOn_powerIBGen {alpha : ℝ} (halpha : 0 < alpha) :
    StrictConvexOn ℝ (Ici 0) (powerIBGen alpha) := by
  have hcont : ContinuousOn (powerIBGen alpha) (Ici 0) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ 1 + alpha)).continuousOn
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hcont ?_
  rw [interior_Ici]; intro x hx y hy hxy
  rw [deriv_powerIBGen alpha hx, deriv_powerIBGen alpha hy]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxy halpha) (by linarith)

/-- For $\alpha > 0$, `powerIBGen alpha` is an admissible convex IB multiplier generator. -/
theorem isConvexIBMultiplier_powerIBGen {alpha : ℝ} (halpha : 0 < alpha) :
    IsConvexIBMultiplier (powerIBGen alpha) :=
  ⟨strictMonoOn_powerIBGen halpha, strictConvexOn_powerIBGen halpha⟩

/-- **Deterministic slope-1 bijection for the power IB Lagrangian (`L853`)**. -/
theorem powerIB_deterministic_bijection {alpha r betaPow : ℝ}
    (halpha : 0 < alpha) (hr : 0 < r) (hbeta : 0 < betaPow) :
    betaPow = ((1 + alpha) * r ^ alpha)⁻¹ ↔ r = ((1 + alpha) * betaPow) ^ (-(1 / alpha)) := by
  have h1a : 0 < 1 + alpha := by linarith
  have halpha_ne : alpha ≠ 0 := halpha.ne'
  constructor
  · intro hb
    have hprod : (1 + alpha) * betaPow = r ^ (-alpha) := by
      rw [hb, mul_inv, mul_inv_cancel_left₀ h1a.ne', Real.rpow_neg hr.le]
    rw [hprod, ← Real.rpow_mul hr.le, show -alpha * -(1 / alpha) = 1 by field_simp, Real.rpow_one]
  · intro hr_eq
    have hbase : 0 < (1 + alpha) * betaPow := mul_pos h1a hbeta
    have hpow : r ^ alpha = ((1 + alpha) * betaPow)⁻¹ := by
      rw [hr_eq, ← Real.rpow_mul hbase.le, show -(1 / alpha) * alpha = -1 by field_simp,
        Real.rpow_neg_one]
    rw [hpow]; field_simp

/-- **Deterministic multiplier range for the power IB Lagrangian (`L405`)**: for $\alpha > 0$ and
$I_{\max} > 0$, $r \mapsto ((1 + \alpha) r^\alpha)^{-1}$ maps $(0, I_{\max})$ onto
$(((1 + \alpha) I_{\max}^\alpha)^{-1}, \infty)$. -/
theorem powerIB_deterministic_multiplier_range {alpha iMax : ℝ}
    (halpha : 0 < alpha) (hiMax : 0 < iMax) :
    (fun r ↦ ((1 + alpha) * r ^ alpha)⁻¹) '' Ioo 0 iMax =
      Ioi (((1 + alpha) * iMax ^ alpha)⁻¹) := by
  have h1a : 0 < 1 + alpha := by linarith
  ext betaPow; simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨r, ⟨hr0, hri⟩, rfl⟩
    exact inv_strictAnti₀ (mul_pos h1a (Real.rpow_pos_of_pos hr0 alpha))
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr0.le hri halpha) h1a)
  · intro hb
    have hi_pos : 0 < (1 + alpha) * iMax ^ alpha := mul_pos h1a (Real.rpow_pos_of_pos hiMax alpha)
    have hb_pos : 0 < betaPow := (inv_pos.mpr hi_pos).trans hb
    let r := ((1 + alpha) * betaPow) ^ (-(1 / alpha))
    have hr0 : 0 < r := Real.rpow_pos_of_pos (mul_pos h1a hb_pos) _
    have hbeq : ((1 + alpha) * r ^ alpha)⁻¹ = betaPow :=
      ((powerIB_deterministic_bijection halpha hr0 hb_pos).mpr rfl).symm
    refine ⟨r, ⟨hr0, ?_⟩, hbeq⟩
    by_contra! hle
    have hge : (1 + alpha) * iMax ^ alpha ≤ (1 + alpha) * r ^ alpha :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hiMax.le hle halpha.le) h1a.le
    exact not_lt_of_ge (hbeq ▸ inv_anti₀ hi_pos hge) hb

private lemma convexIB_deterministic_maximizer_iff
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {f : α → β}
    (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {u u' : ℝ → ℝ} (hu : IsConvexIBMultiplier u) {r betaU : ℝ}
    (hr : r ∈ Ioo 0 (ibTargetInfo ρ)) (hdu : HasDerivAt u (u' r) r) (hbeta : 0 < betaU) :
    (∃ T : MarkovEncoder.{u, v} α, IsConvexIBLagrangianMaximizer ρ u betaU T ∧
        ibCompression ρ T = r ∧ ibRelevance ρ T = r) ↔ betaU = (u' r)⁻¹ := by
  have hdf := hasDerivAt_ibFunctional_one_of_isDeterministicPair hdet hρ hr
  have hfr := ibFunctional_eq_self_of_isDeterministicPair hdet hρ ⟨hr.1.le, hr.2.le⟩
  constructor
  · rintro ⟨T, hMax, hcomp, hrel⟩
    have hβ := eq_convexIBMultiplierMap_of_isConvexIBLagrangianMaximizer
      (f' := fun _ ↦ 1) (eqOn_refl _ _) hu hr.1 hbeta.le hdf hdu hcomp (hrel.trans hfr.symm) hMax
    simpa [convexIBMultiplierMap_apply] using hβ
  · rintro rfl
    obtain ⟨T, hT, hcomp, hrel⟩ :=
      exists_feasibleEncoder_compression_eq_relevance hdet hρ ⟨hr.1.le, hr.2.le⟩
    have hu'_pos := deriv_pos_of_isConvexIBMultiplier hu hr.1 hdu
    have hMax := isConvexIBLagrangianMaximizer_of_achieves (f' := fun _ ↦ 1) hρ
      (fun _ _ ↦ le_rfl) (concaveOn_ibFunctional ρ hρ) hu.convexOn hr.1.le hdf hdu
      zero_le_one hu'_pos hT hcomp (hrel.trans hfr.symm)
    exact ⟨T, by simpa [convexIBMultiplierMap_apply] using hMax, hcomp, hrel⟩

/-- **Deterministic maximizer characterization for `powerIBLagrangian` (`L382`, `L853`)**. -/
theorem powerIBLagrangian_deterministic_maximizer_iff
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {f : α → β}
    (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤) {alpha r betaPow : ℝ}
    (halpha : 0 < alpha) (hr : r ∈ Ioo 0 (ibTargetInfo ρ)) (hbeta : 0 < betaPow) :
    ((∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧
        (∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
          powerIBLagrangian ρ T' betaPow alpha ≤ powerIBLagrangian ρ T betaPow alpha) ∧
        ibCompression ρ T = r ∧ ibRelevance ρ T = r) ↔
      betaPow = ((1 + alpha) * r ^ alpha)⁻¹) ∧
    (betaPow = ((1 + alpha) * r ^ alpha)⁻¹ ↔ r = ((1 + alpha) * betaPow) ^ (-(1 / alpha))) := by
  refine ⟨?_, powerIB_deterministic_bijection halpha hr.1 hbeta⟩
  simpa only [powerIBLagrangian_def, isConvexIBLagrangianMaximizer_iff, and_assoc] using
    convexIB_deterministic_maximizer_iff hdet hρ (isConvexIBMultiplier_powerIBGen halpha)
      hr (u' := fun x ↦ (1 + alpha) * x ^ alpha) (hasDerivAt_powerIBGen alpha hr.1) hbeta

/-! #### 2. Exponential IB Lagrangian (`L383`, `L405`, `L854`, `L877`) -/

/-- Generator $u_{\mathrm{exp}}(r) = \exp(\eta r)$ ($\eta > 0$) of `expIBLagrangian` (`L383`). -/
def expIBGen (eta r : ℝ) : ℝ := Real.exp (eta * r)
lemma expIBGen_def (eta r : ℝ) : expIBGen eta r = Real.exp (eta * r) := rfl

/-- The **exponential IB Lagrangian** $I(T; Y) - \beta_{\mathrm{exp}} \exp(\eta I(X; T))$
(`L383`). -/
def expIBLagrangian (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (betaExp eta : ℝ) : ℝ :=
  convexIBLagrangian ρ (expIBGen eta) T betaExp
lemma expIBLagrangian_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (betaExp eta : ℝ) :
    expIBLagrangian ρ T betaExp eta = convexIBLagrangian ρ (expIBGen eta) T betaExp := rfl

theorem hasDerivAt_expIBGen (eta r : ℝ) :
    HasDerivAt (expIBGen eta) (eta * Real.exp (eta * r)) r := by
  change HasDerivAt (fun x : ℝ ↦ Real.exp (eta * x)) (eta * Real.exp (eta * r)) r
  have hd : HasDerivAt (fun x : ℝ ↦ eta * x) eta r := by
    simpa using (hasDerivAt_id' r).const_mul eta
  simpa [mul_comm] using hd.exp

theorem deriv_expIBGen (eta r : ℝ) : deriv (expIBGen eta) r = eta * Real.exp (eta * r) :=
  (hasDerivAt_expIBGen eta r).deriv

theorem hasDerivAt_deriv_expIBGen (eta r : ℝ) :
    HasDerivAt (deriv (expIBGen eta)) (eta ^ 2 * Real.exp (eta * r)) r := by
  rw [show deriv (expIBGen eta) = fun x : ℝ ↦ eta * expIBGen eta x from funext (deriv_expIBGen eta)]
  convert (hasDerivAt_expIBGen eta r).const_mul eta using 1; ring

theorem deriv2_expIBGen (eta r : ℝ) :
    deriv (deriv (expIBGen eta)) r = eta ^ 2 * Real.exp (eta * r) :=
  (hasDerivAt_deriv_expIBGen eta r).deriv

theorem strictMono_expIBGen {eta : ℝ} (heta : 0 < eta) : StrictMono (expIBGen eta) :=
  fun _ _ hxy ↦ Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy heta)

private lemma strictConvexOn_univ_of_hasDerivAt_strictMono {f g : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt f (g x) x) (hmono : StrictMono g) :
    StrictConvexOn ℝ univ f :=
  (show StrictMonoOn (deriv f) (interior (univ : Set ℝ)) from fun x _ y _ hxy ↦ by
    rw [(hg x).deriv, (hg y).deriv]; exact hmono hxy).strictConvexOn_of_deriv convex_univ
    (fun x _ ↦ (hg x).continuousAt.continuousWithinAt)

theorem strictConvexOn_expIBGen {eta : ℝ} (heta : 0 < eta) :
    StrictConvexOn ℝ univ (expIBGen eta) :=
  strictConvexOn_univ_of_hasDerivAt_strictMono (hasDerivAt_expIBGen eta)
    ((strictMono_expIBGen heta).const_mul heta)

/-- For $\eta > 0$, `expIBGen eta` is an admissible convex IB multiplier generator. -/
theorem isConvexIBMultiplier_expIBGen {eta : ℝ} (heta : 0 < eta) :
    IsConvexIBMultiplier (expIBGen eta) :=
  ⟨(strictMono_expIBGen heta).strictMonoOn _,
    (strictConvexOn_expIBGen heta).subset (subset_univ _) (convex_Ici 0)⟩

/-- **Deterministic slope-1 bijection for the exponential IB Lagrangian (`L854`)**. -/
theorem expIB_deterministic_bijection {eta r betaExp : ℝ} (heta : 0 < eta) (hbeta : 0 < betaExp) :
    betaExp = (eta * Real.exp (eta * r))⁻¹ ↔ r = -Real.log (eta * betaExp) / eta := by
  have heta_ne : eta ≠ 0 := heta.ne'
  constructor
  · intro hb
    have hprod : eta * betaExp = Real.exp (-(eta * r)) := by
      rw [hb, mul_inv, mul_inv_cancel_left₀ heta_ne, Real.exp_neg]
    rw [hprod, Real.log_exp]; field_simp
  · intro hr_eq
    have harg : eta * r = -Real.log (eta * betaExp) := by rw [hr_eq]; field_simp
    rw [harg, Real.exp_neg, Real.exp_log (mul_pos heta hbeta)]; field_simp

/-- **Deterministic multiplier range for the exponential IB Lagrangian (`L405`)**. -/
theorem expIB_deterministic_multiplier_range {eta iMax : ℝ} (heta : 0 < eta) :
    (∀ r ∈ Icc 0 iMax,
      (eta * Real.exp (eta * r))⁻¹ ∈ Icc (eta * Real.exp (eta * iMax))⁻¹ eta⁻¹) ∧
    (∀ betaExp ∈ Icc (eta * Real.exp (eta * iMax))⁻¹ eta⁻¹,
      ∃ r ∈ Icc 0 iMax, (eta * Real.exp (eta * r))⁻¹ = betaExp) := by
  have heta_ne : eta ≠ 0 := heta.ne'
  refine ⟨fun r hr ↦ ⟨inv_anti₀ (mul_pos heta (Real.exp_pos _))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hr.2 heta.le)) heta.le),
    inv_anti₀ heta (by have := Real.one_le_exp (mul_nonneg heta.le hr.1); nlinarith)⟩,
    fun betaExp hb ↦ ?_⟩
  have hb_pos : 0 < betaExp := lt_of_lt_of_le (inv_pos.mpr (mul_pos heta (Real.exp_pos _))) hb.1
  have hprod_pos : 0 < eta * betaExp := mul_pos heta hb_pos
  refine ⟨-Real.log (eta * betaExp) / eta, ⟨?_, ?_⟩,
    ((expIB_deterministic_bijection heta hb_pos).mpr rfl).symm⟩
  · have hprod_le : eta * betaExp ≤ 1 :=
      (mul_le_mul_of_nonneg_left hb.2 heta.le).trans_eq (mul_inv_cancel₀ heta_ne)
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hprod_pos.le hprod_le)) heta.le
  · have hprod_ge : Real.exp (-(eta * iMax)) ≤ eta * betaExp := by
      calc Real.exp (-(eta * iMax)) = eta * (eta * Real.exp (eta * iMax))⁻¹ := by
            rw [Real.exp_neg, mul_inv, mul_inv_cancel_left₀ heta_ne]
        _ ≤ eta * betaExp := mul_le_mul_of_nonneg_left hb.1 heta.le
    have hlog_ge : -(eta * iMax) ≤ Real.log (eta * betaExp) := by
      rw [← Real.log_exp (-(eta * iMax))]; exact Real.log_le_log (Real.exp_pos _) hprod_ge
    rw [div_le_iff₀ heta]; linarith

/-- **Deterministic maximizer characterization for `expIBLagrangian` (`L383`, `L854`)**. -/
theorem expIBLagrangian_deterministic_maximizer_iff
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {f : α → β}
    (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤) {eta r betaExp : ℝ}
    (heta : 0 < eta) (hr : r ∈ Ioo 0 (ibTargetInfo ρ)) (hbeta : 0 < betaExp) :
    ((∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧
        (∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
          expIBLagrangian ρ T' betaExp eta ≤ expIBLagrangian ρ T betaExp eta) ∧
        ibCompression ρ T = r ∧ ibRelevance ρ T = r) ↔
      betaExp = (eta * Real.exp (eta * r))⁻¹) ∧
    (betaExp = (eta * Real.exp (eta * r))⁻¹ ↔ r = -Real.log (eta * betaExp) / eta) := by
  refine ⟨?_, expIB_deterministic_bijection heta hbeta⟩
  simpa only [expIBLagrangian_def, isConvexIBLagrangianMaximizer_iff, and_assoc] using
    convexIB_deterministic_maximizer_iff hdet hρ (isConvexIBMultiplier_expIBGen heta)
      hr (u' := fun x ↦ eta * Real.exp (eta * x)) (hasDerivAt_expIBGen eta r) hbeta

/-! #### 3. Shifted Exponential IB Lagrangian (`L409`, `L883`) -/

/-- Generator $u_{\mathrm{sh\text{-}exp}}(r) = \exp(\eta (r - r^*))$ (`L409`). -/
def shiftedExpIBGen (eta rStar r : ℝ) : ℝ := Real.exp (eta * (r - rStar))
lemma shiftedExpIBGen_def (eta rStar r : ℝ) :
    shiftedExpIBGen eta rStar r = Real.exp (eta * (r - rStar)) := rfl

/-- The **shifted exponential IB Lagrangian** (`L409`, `L883`). -/
def shiftedExpIBLagrangian (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α)
    (betaShExp eta rStar : ℝ) : ℝ :=
  convexIBLagrangian ρ (shiftedExpIBGen eta rStar) T betaShExp
lemma shiftedExpIBLagrangian_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α)
    (betaShExp eta rStar : ℝ) : shiftedExpIBLagrangian ρ T betaShExp eta rStar =
      convexIBLagrangian ρ (shiftedExpIBGen eta rStar) T betaShExp := rfl

theorem hasDerivAt_shiftedExpIBGen (eta rStar r : ℝ) :
    HasDerivAt (shiftedExpIBGen eta rStar) (eta * Real.exp (eta * (r - rStar))) r := by
  change HasDerivAt (fun x : ℝ ↦ Real.exp (eta * (x - rStar)))
    (eta * Real.exp (eta * (r - rStar))) r
  have hd : HasDerivAt (fun x : ℝ ↦ eta * (x - rStar)) eta r := by
    simpa using ((hasDerivAt_id' r).sub_const rStar).const_mul eta
  simpa [mul_comm] using hd.exp

theorem deriv_shiftedExpIBGen (eta rStar r : ℝ) :
    deriv (shiftedExpIBGen eta rStar) r = eta * Real.exp (eta * (r - rStar)) :=
  (hasDerivAt_shiftedExpIBGen eta rStar r).deriv

theorem hasDerivAt_deriv_shiftedExpIBGen (eta rStar r : ℝ) :
    HasDerivAt (deriv (shiftedExpIBGen eta rStar)) (eta ^ 2 * Real.exp (eta * (r - rStar))) r := by
  rw [show deriv (shiftedExpIBGen eta rStar) = fun x : ℝ ↦ eta * shiftedExpIBGen eta rStar x from
    funext (deriv_shiftedExpIBGen eta rStar)]
  convert (hasDerivAt_shiftedExpIBGen eta rStar r).const_mul eta using 1; ring

theorem deriv2_shiftedExpIBGen (eta rStar r : ℝ) :
    deriv (deriv (shiftedExpIBGen eta rStar)) r = eta ^ 2 * Real.exp (eta * (r - rStar)) :=
  (hasDerivAt_deriv_shiftedExpIBGen eta rStar r).deriv

theorem strictMono_shiftedExpIBGen {eta : ℝ} (heta : 0 < eta) (rStar : ℝ) :
    StrictMono (shiftedExpIBGen eta rStar) :=
  fun _ _ hxy ↦ Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy rStar) heta)

theorem strictConvexOn_shiftedExpIBGen {eta : ℝ} (heta : 0 < eta) (rStar : ℝ) :
    StrictConvexOn ℝ univ (shiftedExpIBGen eta rStar) :=
  strictConvexOn_univ_of_hasDerivAt_strictMono (hasDerivAt_shiftedExpIBGen eta rStar)
    ((strictMono_shiftedExpIBGen heta rStar).const_mul heta)

/-- For $\eta > 0$, `shiftedExpIBGen eta rStar` is an admissible convex IB multiplier generator. -/
theorem isConvexIBMultiplier_shiftedExpIBGen {eta : ℝ} (heta : 0 < eta) (rStar : ℝ) :
    IsConvexIBMultiplier (shiftedExpIBGen eta rStar) :=
  ⟨(strictMono_shiftedExpIBGen heta rStar).strictMonoOn _,
    (strictConvexOn_shiftedExpIBGen heta rStar).subset (subset_univ _) (convex_Ici 0)⟩

/-- **Stationary compression identity for the shifted exponential IB Lagrangian (`L883`)**. -/
theorem shiftedExpIB_stationary_compression {eta rStar r f' betaShExp : ℝ}
    (heta : 0 < eta) (hf' : 0 < f') (hbeta : 0 < betaShExp) :
    betaShExp = f' / (eta * Real.exp (eta * (r - rStar))) ↔
      r = rStar - Real.log (eta * betaShExp / f') / eta := by
  have heta_ne : eta ≠ 0 := heta.ne'; have hf'_ne : f' ≠ 0 := hf'.ne'
  constructor
  · intro hb
    have hratio : eta * betaShExp / f' = Real.exp (-(eta * (r - rStar))) := by
      rw [hb, Real.exp_neg]; field_simp
    rw [hratio, Real.log_exp]; field_simp; ring
  · intro hr_eq
    have harg : eta * (r - rStar) = -Real.log (eta * betaShExp / f') := by
      rw [hr_eq]; field_simp; ring
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (mul_pos heta hbeta) hf')]; field_simp

/-- **Value-convergence distance identity (`L883`)**. -/
theorem shiftedExpIB_compression_abs_sub {eta rStar r f' betaShExp : ℝ}
    (heta : 0 < eta) (hf' : 0 < f') (hbeta : 0 < betaShExp)
    (hb : betaShExp = f' / (eta * Real.exp (eta * (r - rStar)))) :
    |r - rStar| = |Real.log (eta * betaShExp / f')| / eta := by
  rw [(shiftedExpIB_stationary_compression heta hf' hbeta).mp hb, sub_sub_cancel_left,
    abs_neg, abs_div, abs_of_pos heta]

/-- **Asymptotic value convergence as $\eta \to \infty$ (`L883`)**. -/
theorem tendsto_shiftedExpIB_compression_error_atTop {f' betaShExp : ℝ}
    (hf' : 0 < f') (hbeta : 0 < betaShExp) :
    Tendsto (fun eta : ℝ ↦ |Real.log (eta * betaShExp / f')| / eta) atTop (𝓝 0) := by
  have hlog : Tendsto (fun eta : ℝ ↦ |Real.log eta| / eta) atTop (𝓝 0) := by
    refine (show Tendsto (fun eta : ℝ ↦ ‖Real.log eta / eta‖) atTop (𝓝 0) by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.norm).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with eta heta
    rw [Real.norm_eq_abs, abs_div, abs_of_pos heta]
  have hsum : Tendsto (fun eta : ℝ ↦ |Real.log eta| / eta + |Real.log (betaShExp / f')| / eta)
      atTop (𝓝 0) := by simpa using hlog.add (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with eta heta
    exact div_nonneg (abs_nonneg _) heta.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with eta heta
    rw [mul_div_assoc, Real.log_mul heta.ne' (div_pos hbeta hf').ne', ← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) heta.le

/-- **Compression-error identity for any `shiftedExpIBLagrangian` maximizer (`L409`, `L883`)**. -/
theorem shiftedExpIBLagrangian_maximizer_compression_error
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {eta rStar betaShExp f'r : ℝ} (heta : 0 < eta) (hbeta : 0 < betaShExp)
    {T : MarkovEncoder.{u, v} α} (hFeas : IsFeasibleEncoder ρ T)
    (hMax : ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
      shiftedExpIBLagrangian ρ T' betaShExp eta rStar ≤
        shiftedExpIBLagrangian ρ T betaShExp eta rStar)
    (hr : 0 < ibCompression ρ T)
    (hdf : HasDerivAt (ibFunctional ρ) f'r (ibCompression ρ T)) (hf' : 0 < f'r) :
    ibCompression ρ T = rStar - Real.log (eta * betaShExp / f'r) / eta ∧
      |ibCompression ρ T - rStar| = |Real.log (eta * betaShExp / f'r)| / eta := by
  have hu := isConvexIBMultiplier_shiftedExpIBGen heta rStar
  have hMax' : IsConvexIBLagrangianMaximizer ρ (shiftedExpIBGen eta rStar) betaShExp T :=
    ⟨hFeas, hMax⟩
  have hrel := ibRelevance_eq_ibFunctional_of_isConvexIBLagrangianMaximizer hρ
    hu.monotoneOn hbeta.le hMax' rfl
  have hβ := eq_convexIBMultiplierMap_of_isConvexIBLagrangianMaximizer
    (f' := fun _ ↦ f'r) (u' := fun x ↦ eta * Real.exp (eta * (x - rStar)))
    (eqOn_refl _ _) hu hr hbeta.le hdf
    (hasDerivAt_shiftedExpIBGen eta rStar (ibCompression ρ T)) rfl hrel hMax'
  simp only [convexIBMultiplierMap_apply] at hβ
  exact ⟨(shiftedExpIB_stationary_compression heta hf' hbeta).mp hβ,
    shiftedExpIB_compression_abs_sub heta hf' hbeta hβ⟩

/-- **Asymptotic convergence of `shiftedExpIBLagrangian` maximizers to $r^*$ (`L411`, `L883`)**. -/
theorem tendsto_shiftedExpIBLagrangian_deterministic_maximizer
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {f : α → β}
    (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {rStar betaShExp : ℝ} (hrStar : rStar ∈ Ioo 0 (ibTargetInfo ρ)) (hbeta : 0 < betaShExp) :
    (∀ᶠ eta : ℝ in atTop, ∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧
        ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
          shiftedExpIBLagrangian ρ T' betaShExp eta rStar ≤
            shiftedExpIBLagrangian ρ T betaShExp eta rStar) ∧
    (∀ T : ℝ → MarkovEncoder.{u, v} α,
      (∀ᶠ eta : ℝ in atTop, IsFeasibleEncoder ρ (T eta) ∧
        ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
          shiftedExpIBLagrangian ρ T' betaShExp eta rStar ≤
            shiftedExpIBLagrangian ρ (T eta) betaShExp eta rStar) →
      Tendsto (fun eta ↦ ibCompression ρ (T eta)) atTop (𝓝 rStar)) := by
  let rEta : ℝ → ℝ := fun eta ↦ rStar - Real.log (eta * betaShExp) / eta
  have hr_tendsto : Tendsto rEta atTop (𝓝 rStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_shiftedExpIB_compression_error_atTop zero_lt_one hbeta).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with eta heta
    simp only [rEta, div_one, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg,
      abs_div, abs_of_pos heta]
  have hev_mem : ∀ᶠ eta : ℝ in atTop, 0 < eta ∧ rEta eta ∈ Ioo 0 (ibTargetInfo ρ) :=
    (eventually_gt_atTop 0).and (hr_tendsto.eventually (Ioo_mem_nhds hrStar.1 hrStar.2))
  have hex : ∀ eta : ℝ, 0 < eta → rEta eta ∈ Ioo 0 (ibTargetInfo ρ) →
      (∃ T : MarkovEncoder.{u, v} α,
        IsConvexIBLagrangianMaximizer ρ (shiftedExpIBGen eta rStar) betaShExp T ∧
          ibCompression ρ T = rEta eta ∧ ibRelevance ρ T = rEta eta) := by
    intro eta heta hmem
    have hβ : betaShExp = (eta * Real.exp (eta * (rEta eta - rStar)))⁻¹ := by
      have h1 := (shiftedExpIB_stationary_compression (rStar := rStar) (r := rEta eta)
        heta zero_lt_one hbeta).mpr (by simp [rEta])
      rwa [one_div] at h1
    exact (convexIB_deterministic_maximizer_iff hdet hρ
      (isConvexIBMultiplier_shiftedExpIBGen heta rStar) hmem
      (u' := fun x ↦ eta * Real.exp (eta * (x - rStar)))
      (hasDerivAt_shiftedExpIBGen eta rStar (rEta eta)) hbeta).mpr hβ
  refine ⟨hev_mem.mono fun eta ⟨heta, hmem⟩ ↦ ?_, fun T hTev ↦ ?_⟩
  · obtain ⟨T, ⟨hFeas, hMax⟩, _, _⟩ := hex eta heta hmem
    exact ⟨T, hFeas, hMax⟩
  · refine hr_tendsto.congr' ?_
    filter_upwards [hev_mem, hTev] with eta ⟨heta, hmem⟩ ⟨hFeas, hMax⟩
    obtain ⟨T₀, hMax₀, hc₀, hr₀⟩ := hex eta heta hmem
    have hfr := ibFunctional_eq_self_of_isDeterministicPair hdet hρ ⟨hmem.1.le, hmem.2.le⟩
    have hβ : betaShExp = 1 / (eta * Real.exp (eta * (rEta eta - rStar))) :=
      (shiftedExpIB_stationary_compression (rStar := rStar) (r := rEta eta)
        heta zero_lt_one hbeta).mpr (by simp [rEta])
    have hMax' : IsConvexIBLagrangianMaximizer ρ (shiftedExpIBGen eta rStar)
        (convexIBMultiplierMap (fun _ ↦ 1)
          (fun x ↦ eta * Real.exp (eta * (x - rStar))) (rEta eta)) (T eta) := by
      rw [convexIBMultiplierMap_apply, ← hβ]
      exact ⟨hFeas, hMax⟩
    exact (eq_rate_of_isConvexIBLagrangianMaximizer (f' := fun _ ↦ 1)
      (u' := fun x ↦ eta * Real.exp (eta * (x - rStar))) hρ (fun _ _ ↦ le_rfl)
      (concaveOn_ibFunctional ρ hρ)
      (isConvexIBMultiplier_shiftedExpIBGen heta rStar).strictConvexOn hmem.1.le
      (hasDerivAt_ibFunctional_one_of_isDeterministicPair hdet hρ hmem)
      (hasDerivAt_shiftedExpIBGen eta rStar (rEta eta)) zero_lt_one
      (mul_pos heta (Real.exp_pos _)) hMax₀.1 hc₀ (hr₀.trans hfr.symm) hMax').1.symm

end ConcreteFamilies

/-! ### Appendix I: Definition 10 ($\mu$-Strong Convexity) and Second-Derivative Bounds -/

section StrongConvexityGuidelines

/-- **Definition 10 (`app:guidelines_on_choosing_proper_h`, L870)**: twice continuously
differentiable $\mu$-strong convexity ($\mu \ge 0$) on $S \subseteq \mathbb{R}$. -/
def IsTwiceDiffMuStronglyConvex (f : ℝ → ℝ) (S : Set ℝ) (mu : ℝ) : Prop :=
  0 ≤ mu ∧ (∀ r ∈ S, DifferentiableAt ℝ f r) ∧ (∀ r ∈ S, DifferentiableAt ℝ (deriv f) r) ∧
    ContinuousOn (deriv (deriv f)) S ∧ ∀ r ∈ S, mu ≤ deriv (deriv f) r

lemma isTwiceDiffMuStronglyConvex_def (f : ℝ → ℝ) (S : Set ℝ) (mu : ℝ) :
    IsTwiceDiffMuStronglyConvex f S mu =
      (0 ≤ mu ∧ (∀ r ∈ S, DifferentiableAt ℝ f r) ∧ (∀ r ∈ S, DifferentiableAt ℝ (deriv f) r) ∧
        ContinuousOn (deriv (deriv f)) S ∧ ∀ r ∈ S, mu ≤ deriv (deriv f) r) := rfl

@[simp, grind =]
lemma isTwiceDiffMuStronglyConvex_iff (f : ℝ → ℝ) (S : Set ℝ) (mu : ℝ) :
    IsTwiceDiffMuStronglyConvex f S mu ↔
      0 ≤ mu ∧ (∀ r ∈ S, DifferentiableAt ℝ f r) ∧ (∀ r ∈ S, DifferentiableAt ℝ (deriv f) r) ∧
        ContinuousOn (deriv (deriv f)) S ∧ ∀ r ∈ S, mu ≤ deriv (deriv f) r := Iff.rfl

/-- Bridge from Definition 10 (`IsTwiceDiffMuStronglyConvex`) to Mathlib's `StrongConvexOn`. -/
theorem strongConvexOn_of_isTwiceDiffMuStronglyConvex {f : ℝ → ℝ} {S : Set ℝ} {mu : ℝ}
    (hS : Convex ℝ S) (hsc : IsTwiceDiffMuStronglyConvex f S mu) :
    StrongConvexOn S mu f := by
  rw [strongConvexOn_iff_convex]
  have hnorm_sq : (fun x : ℝ ↦ f x - mu / 2 * ‖x‖ ^ 2) = fun x : ℝ ↦ f x - mu / 2 * x ^ 2 :=
    funext fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]
  let g : ℝ → ℝ := fun x ↦ f x - mu / 2 * x ^ 2
  have hg_hasDeriv : ∀ x ∈ S, HasDerivAt g (deriv f x - mu * x) x := fun x hx ↦ by
    have hquad : HasDerivAt (fun y : ℝ ↦ mu / 2 * y ^ 2) (mu * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (mu / 2) using 1; ring
    exact (hsc.2.1 x hx).hasDerivAt.sub hquad
  have hshift_hasDeriv : ∀ x ∈ S,
      HasDerivAt (fun y : ℝ ↦ deriv f y - mu * y) (deriv (deriv f) x - mu) x := fun x hx ↦
    (hsc.2.2.1 x hx).hasDerivAt.sub (by simpa using (hasDerivAt_id x).const_mul mu)
  have hshift_mono : MonotoneOn (fun y : ℝ ↦ deriv f y - mu * y) S :=
    monotoneOn_of_deriv_nonneg hS
      (fun x hx ↦ (hshift_hasDeriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hshift_hasDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hshift_hasDeriv x (interior_subset hx)).deriv]
        exact sub_nonneg.mpr (hsc.2.2.2.2 x (interior_subset hx)))
  have hderiv_mono : MonotoneOn (deriv g) (interior S) := fun x hx y hy hxy ↦ by
    rw [(hg_hasDeriv x (interior_subset hx)).deriv, (hg_hasDeriv y (interior_subset hy)).deriv]
    exact hshift_mono (interior_subset hx) (interior_subset hy) hxy
  exact hderiv_mono.convexOn_of_deriv hS
    (fun x hx ↦ (hg_hasDeriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hg_hasDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)

private lemma continuousOn_deriv2_powerIBGen (alpha : ℝ) :
    ContinuousOn (deriv (deriv (powerIBGen alpha))) (Ioi 0) := by
  have hc : ContinuousOn (fun r : ℝ ↦ (1 + alpha) * alpha * r ^ (alpha - 1)) (Ioi 0) :=
    fun r hr ↦ (((Real.hasDerivAt_rpow_const (p := alpha - 1) (Or.inl (mem_Ioi.mp hr).ne')
      |>.const_mul ((1 + alpha) * alpha)).continuousAt)).continuousWithinAt
  exact hc.congr fun r hr ↦ deriv2_powerIBGen alpha hr

/-- **Appendix I (`L877`)**: for $\alpha > 0$, `powerIBGen alpha` is $0$-strongly convex on
$(0, \infty)$. -/
theorem isTwiceDiffMuStronglyConvex_powerIBGen_zero {alpha : ℝ} (halpha : 0 < alpha) :
    IsTwiceDiffMuStronglyConvex (powerIBGen alpha) (Ioi 0) 0 := by
  refine ⟨le_rfl, fun _ hr ↦ (hasDerivAt_powerIBGen alpha hr).differentiableAt,
    fun _ hr ↦ (hasDerivAt_deriv_powerIBGen alpha hr).differentiableAt,
    continuousOn_deriv2_powerIBGen alpha, fun r hr ↦ ?_⟩
  rw [deriv2_powerIBGen alpha hr]
  have h1a : 0 ≤ 1 + alpha := by linarith
  have hrpow : 0 ≤ r ^ (alpha - 1) := Real.rpow_nonneg (mem_Ioi.mp hr).le _
  positivity

theorem strongConvexOn_powerIBGen_Ioi {alpha : ℝ} (halpha : 0 < alpha) :
    StrongConvexOn (Ioi 0) 0 (powerIBGen alpha) :=
  strongConvexOn_of_isTwiceDiffMuStronglyConvex (convex_Ioi 0)
    (isTwiceDiffMuStronglyConvex_powerIBGen_zero halpha)

/-- **Appendix I (`L877`)**: for $\alpha \ge 1$ and $r_0 > 0$, `powerIBGen alpha` is
$\mu$-strongly convex on $[r_0, \infty)$ with $\mu = (1 + \alpha)\alpha r_0^{\alpha - 1} > 0$. -/
theorem isTwiceDiffMuStronglyConvex_powerIBGen_of_one_le {alpha r₀ : ℝ}
    (halpha : 1 ≤ alpha) (hr₀ : 0 < r₀) :
    IsTwiceDiffMuStronglyConvex (powerIBGen alpha) (Ici r₀)
      ((1 + alpha) * alpha * r₀ ^ (alpha - 1)) := by
  have hcoeff : 0 ≤ (1 + alpha) * alpha := mul_nonneg (by linarith) (by linarith)
  have hsub : Ici r₀ ⊆ Ioi 0 := fun _ hr ↦ lt_of_lt_of_le hr₀ hr
  refine ⟨mul_nonneg hcoeff (Real.rpow_nonneg hr₀.le _),
    fun _ hr ↦ (hasDerivAt_powerIBGen alpha (hsub hr)).differentiableAt,
    fun _ hr ↦ (hasDerivAt_deriv_powerIBGen alpha (hsub hr)).differentiableAt,
    (continuousOn_deriv2_powerIBGen alpha).mono hsub, fun r hr ↦ ?_⟩
  rw [deriv2_powerIBGen alpha (hsub hr)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀.le hr (sub_nonneg.mpr halpha)) hcoeff

theorem strongConvexOn_powerIBGen_Ici {alpha r₀ : ℝ} (halpha : 1 ≤ alpha) (hr₀ : 0 < r₀) :
    StrongConvexOn (Ici r₀) ((1 + alpha) * alpha * r₀ ^ (alpha - 1)) (powerIBGen alpha) :=
  strongConvexOn_of_isTwiceDiffMuStronglyConvex (convex_Ici r₀)
    (isTwiceDiffMuStronglyConvex_powerIBGen_of_one_le halpha hr₀)

/-- **Appendix I (`L877`)**: for $0 < \alpha < 1$, $u''(r) = (1 + \alpha)\alpha r^{\alpha - 1}$
becomes arbitrarily small as $r$ grows. -/
theorem deriv2_powerIBGen_lt_of_lt_one {alpha eps : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (heps : 0 < eps) :
    ∃ r > 0, deriv (deriv (powerIBGen alpha)) r < eps := by
  have hcoeff : 0 < (1 + alpha) * alpha := mul_pos (by linarith) halpha0
  have hexp_neg : alpha - 1 < 0 := sub_lt_zero.mpr halpha1
  let B : ℝ := (eps / ((1 + alpha) * alpha)) ^ (1 / (alpha - 1))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (div_pos heps hcoeff) _
  refine ⟨B + 1, by linarith, ?_⟩
  rw [deriv2_powerIBGen alpha (by linarith : 0 < B + 1)]
  have hrpow_lt : (B + 1) ^ (alpha - 1) < B ^ (alpha - 1) :=
    Real.rpow_lt_rpow_of_neg hB_pos (by linarith) hexp_neg
  have hB_pow : B ^ (alpha - 1) = eps / ((1 + alpha) * alpha) := by
    rw [← Real.rpow_mul (div_pos heps hcoeff).le, one_div_mul_cancel hexp_neg.ne, Real.rpow_one]
  calc (1 + alpha) * alpha * (B + 1) ^ (alpha - 1)
      < (1 + alpha) * alpha * B ^ (alpha - 1) := mul_lt_mul_of_pos_left hrpow_lt hcoeff
    _ = eps := by rw [hB_pow, mul_div_cancel₀ _ hcoeff.ne']

/-- **Appendix I (`L877`)**: for $\eta > 0$, `expIBGen eta` is $\eta^2$-strongly convex on
$[0, \infty)$. -/
theorem isTwiceDiffMuStronglyConvex_expIBGen {eta : ℝ} (heta : 0 < eta) :
    IsTwiceDiffMuStronglyConvex (expIBGen eta) (Ici 0) (eta ^ 2) := by
  have hc : Continuous (deriv (deriv (expIBGen eta))) := by
    rw [funext (deriv2_expIBGen eta)]; fun_prop
  refine ⟨sq_nonneg eta, fun r _ ↦ (hasDerivAt_expIBGen eta r).differentiableAt,
    fun r _ ↦ (hasDerivAt_deriv_expIBGen eta r).differentiableAt, hc.continuousOn, fun r hr ↦ ?_⟩
  rw [deriv2_expIBGen eta r]
  have hexp : 1 ≤ Real.exp (eta * r) := Real.one_le_exp (mul_nonneg heta.le hr)
  nlinarith [sq_nonneg eta]

theorem strongConvexOn_expIBGen {eta : ℝ} (heta : 0 < eta) :
    StrongConvexOn (Ici 0) (eta ^ 2) (expIBGen eta) :=
  strongConvexOn_of_isTwiceDiffMuStronglyConvex (convex_Ici 0)
    (isTwiceDiffMuStronglyConvex_expIBGen heta)

/-- For $\eta > 0$, `shiftedExpIBGen eta rStar` is $\eta^2$-strongly convex on $[r^*, \infty)$
and $\eta^2 \exp(-\eta r^*)$-strongly convex on $[0, \infty)$. -/
theorem isTwiceDiffMuStronglyConvex_shiftedExpIBGen {eta : ℝ} (heta : 0 < eta) (rStar : ℝ) :
    IsTwiceDiffMuStronglyConvex (shiftedExpIBGen eta rStar) (Ici rStar) (eta ^ 2) := by
  have hc : Continuous (deriv (deriv (shiftedExpIBGen eta rStar))) := by
    rw [funext (deriv2_shiftedExpIBGen eta rStar)]; fun_prop
  refine ⟨sq_nonneg eta, fun r _ ↦ (hasDerivAt_shiftedExpIBGen eta rStar r).differentiableAt,
    fun r _ ↦ (hasDerivAt_deriv_shiftedExpIBGen eta rStar r).differentiableAt,
    hc.continuousOn, fun r hr ↦ ?_⟩
  rw [deriv2_shiftedExpIBGen eta rStar r]
  have hexp := Real.one_le_exp (mul_nonneg heta.le (sub_nonneg.mpr hr)); nlinarith [sq_nonneg eta]

theorem isTwiceDiffMuStronglyConvex_shiftedExpIBGen_Ici_zero {eta : ℝ}
    (heta : 0 < eta) (rStar : ℝ) : IsTwiceDiffMuStronglyConvex (shiftedExpIBGen eta rStar) (Ici 0)
      (eta ^ 2 * Real.exp (-(eta * rStar))) := by
  have hc : Continuous (deriv (deriv (shiftedExpIBGen eta rStar))) := by
    rw [funext (deriv2_shiftedExpIBGen eta rStar)]; fun_prop
  refine ⟨mul_nonneg (sq_nonneg eta) (Real.exp_nonneg _),
    fun r _ ↦ (hasDerivAt_shiftedExpIBGen eta rStar r).differentiableAt,
    fun r _ ↦ (hasDerivAt_deriv_shiftedExpIBGen eta rStar r).differentiableAt,
    hc.continuousOn, fun r hr ↦ ?_⟩
  rw [deriv2_shiftedExpIBGen eta rStar r]; have hr0 : 0 ≤ r := hr
  have hlin : -(eta * rStar) ≤ eta * (r - rStar) := by linarith [mul_nonneg heta.le hr0]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin) (sq_nonneg eta)

theorem strongConvexOn_shiftedExpIBGen {eta : ℝ} (heta : 0 < eta) (rStar : ℝ) :
    StrongConvexOn (Ici rStar) (eta ^ 2) (shiftedExpIBGen eta rStar) :=
  strongConvexOn_of_isTwiceDiffMuStronglyConvex (convex_Ici rStar)
    (isTwiceDiffMuStronglyConvex_shiftedExpIBGen heta rStar)

end StrongConvexityGuidelines

/-! ### Non-Vacuity Witness for Concave IB Multipliers and Proposition 4 on `diagonalBoolMeasure` -/

section ConcaveIBWitness

/-- Concrete admissible concave IB generator $v(i) = -\exp(-i)$ on $[0, \infty)$. -/
def negExpConcaveIBGen (i : ℝ) : ℝ := -Real.exp (-i)

theorem hasDerivAt_negExpConcaveIBGen (i : ℝ) :
    HasDerivAt negExpConcaveIBGen (Real.exp (-i)) i := by
  rw [show negExpConcaveIBGen = fun x : ℝ ↦ (-1) * expIBGen (-1) x from
    funext fun x ↦ by simp [negExpConcaveIBGen, expIBGen]]
  convert (hasDerivAt_expIBGen (-1) i).const_mul (-1) using 1; simp

theorem isConcaveIBMultiplier_negExpConcaveIBGen : IsConcaveIBMultiplier negExpConcaveIBGen := by
  have hmono : StrictMono negExpConcaveIBGen := fun _ _ hxy ↦
    neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hxy))
  have hsconv : StrictConvexOn ℝ univ (expIBGen (-1)) :=
    strictConvexOn_univ_of_hasDerivAt_strictMono (hasDerivAt_expIBGen (-1)) fun x y hxy ↦ by
      have hlt : Real.exp (-1 * y) < Real.exp (-1 * x) := Real.exp_lt_exp.mpr (by linarith)
      linarith
  exact ⟨hmono.strictMonoOn _, ((hsconv.subset (subset_univ _) (convex_Ici 0)).neg).congr
    fun x _ ↦ by simp [negExpConcaveIBGen, expIBGen]⟩

/-- **Intended-domain non-vacuity witness**: on `diagonalBoolMeasure` ($I(X; Y) = \log 2 > 0$), at
$r = (\log 2) / 2$, `expIBGen 1` and `negExpConcaveIBGen` jointly instantiate Proposition 4 and
`powerIBLagrangian` / `expIBLagrangian` optimality. -/
theorem diagonalBool_dual_and_families_witness :
    let ρ := diagonalBoolMeasure
    let r := Real.log 2 / 2
    ∃ T : MarkovEncoder.{0, 0} Bool,
      IsConvexIBLagrangianMaximizer ρ (expIBGen 1) (Real.exp r)⁻¹ T ∧
      IsConcaveIBLagrangianMinimizer ρ negExpConcaveIBGen (Real.exp r) T ∧
      (∀ T' : MarkovEncoder.{0, 0} Bool, IsFeasibleEncoder ρ T' →
        powerIBLagrangian ρ T' ((2 * r)⁻¹) 1 ≤ powerIBLagrangian ρ T ((2 * r)⁻¹) 1) ∧
      ibInfoPoint ρ T = (r, r) := by
  obtain ⟨_, hpos, hti, _, _⟩ := binaryChannelPairLaw_nondegenerate
  have hfin : mutualInfo diagonalBoolMeasure ≠ ⊤ := by
    rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top
  let r := Real.log 2 / 2
  have hr : r ∈ Ioo 0 (ibTargetInfo diagonalBoolMeasure) := by
    rw [hti]; exact ⟨half_pos (hti ▸ hpos), half_lt_self (hti ▸ hpos)⟩
  obtain ⟨T, hT, hc, hrel⟩ := exists_feasibleEncoder_compression_eq_relevance
    isDeterministicPair_diagonalBoolMeasure hfin ⟨hr.1.le, hr.2.le⟩
  have hfr := ibFunctional_eq_self_of_isDeterministicPair
    isDeterministicPair_diagonalBoolMeasure hfin ⟨hr.1.le, hr.2.le⟩
  have hdf := hasDerivAt_ibFunctional_one_of_isDeterministicPair
    isDeterministicPair_diagonalBoolMeasure hfin hr
  have hMaxExp :
      IsConvexIBLagrangianMaximizer diagonalBoolMeasure (expIBGen 1) (Real.exp r)⁻¹ T := by
    simpa [convexIBMultiplierMap_apply] using isConvexIBLagrangianMaximizer_of_achieves
      (f' := fun _ ↦ 1) (u' := fun x ↦ 1 * Real.exp (1 * x)) hfin (fun _ _ ↦ le_rfl)
      (concaveOn_ibFunctional _ hfin) (isConvexIBMultiplier_expIBGen zero_lt_one).convexOn
      hr.1.le hdf (hasDerivAt_expIBGen 1 r) zero_le_one (by positivity) hT hc (hrel.trans hfr.symm)
  have hMinConc :
      IsConcaveIBLagrangianMinimizer diagonalBoolMeasure negExpConcaveIBGen (Real.exp r) T := by
    simpa [hfr, Real.exp_neg] using isConcaveIBLagrangianMinimizer_of_achieves (f' := fun _ ↦ 1)
      (v' := fun y ↦ Real.exp (-y)) hfin (fun _ _ ↦ le_rfl) (concaveOn_ibFunctional _ hfin)
      isConcaveIBMultiplier_negExpConcaveIBGen.concaveOn hr.1.le hdf
      (hfr.symm ▸ hasDerivAt_negExpConcaveIBGen r) zero_lt_one (Real.exp_pos _) hT hc
      (hrel.trans hfr.symm)
  have hMaxPow : ∀ T' : MarkovEncoder.{0, 0} Bool, IsFeasibleEncoder diagonalBoolMeasure T' →
      powerIBLagrangian diagonalBoolMeasure T' ((2 * r)⁻¹) 1 ≤
        powerIBLagrangian diagonalBoolMeasure T ((2 * r)⁻¹) 1 := by
    have h := isConvexIBLagrangianMaximizer_of_achieves (f' := fun _ ↦ 1)
      (u' := fun x ↦ (1 + 1) * x ^ (1 : ℝ)) hfin (fun _ _ ↦ le_rfl)
      (concaveOn_ibFunctional _ hfin) (isConvexIBMultiplier_powerIBGen zero_lt_one).convexOn
      hr.1.le hdf (hasDerivAt_powerIBGen 1 hr.1) zero_le_one
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr.1 1)) hT hc (hrel.trans hfr.symm)
    have h2 : convexIBMultiplierMap (fun _ ↦ 1) (fun x ↦ (1 + 1) * x ^ (1 : ℝ)) r = (2 * r)⁻¹ := by
      simp [convexIBMultiplierMap_apply, one_add_one_eq_two]
    rw [h2] at h; exact h.2
  exact ⟨T, hMaxExp, hMinConc, hMaxPow, Prod.ext hc hrel⟩

end ConcaveIBWitness

end Papers.arxiv_1911_11000

end
