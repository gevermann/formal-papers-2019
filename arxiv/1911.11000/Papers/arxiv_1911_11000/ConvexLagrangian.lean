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
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The Convex Information Bottleneck Lagrangian and Multiplier Bijections

Formalization of Section 4 (`sec:convex_ib_lagrangian`) and Appendices C–F
(`proof:ib_convex_lagrangians`, `proof:bijective_mapping`, `proof:domain_beta_f_known`, and
`proof:bound_domain_beta`) of `arXiv:1911.11000v2`:

1. **Convex IB multipliers, Lagrangian sufficiency, and unique curve exploration** (Section 4.1,
   Theorem 2, Appendix C): `IsConvexIBMultiplier`, `IsConvexIBLagrangianMaximizer`, weak duality and
   Lagrange sufficiency recovering `ibFunctional` and `ibCurve`, concavity under `mixEncoder`,
   strict antitonicity of $\beta_u(r) = f'(r) / u'(r)$ directly on `ibFunctional`, and unrestricted
   uniqueness of both the achieved rate and the real multiplier $\beta_u \in \mathbb{R}$.
2. **Identity penalty remark and multiplier connection** (Section 4.1, Remark & Corollary 1):
   reduction at $u = \mathrm{id}$ to `ibLagrangian`, failure of strict convexity for $\mathrm{id}$,
   and equivalence with `ibLagrangian` maximizers via $\beta_u = \beta / u'(r)$.
3. **Bijective rate–multiplier mapping and concavity remark** (Section 4.2, Proposition 3, Remark,
   Appendix D): direct bijection on `ibCurve ρ` and `ibFunctional ρ`, inverse formula via
   $(u')^{-1}$, unconditional deterministic specialization on `IsDeterministicPair ρ f`, and the
   concavity-versus-convexity contrast for $\beta = f'_{\mathrm{IB}}(r)$.
4. **Canonical `ibRMax`, `ibCriticalBeta0`, and multiplier domain bounds** (Section 4.2,
   Corollaries 2–3, Appendices E–F): $\sup_{T \in \Delta} \mathcal{L}_{\mathrm{IB}, u}(T; 0) =
   I(X; Y)$, canonical saturation rate `ibRMax ρ` with plateau derivative $0$ for $r > r_{\max}$,
   IVT range $\beta_u((0, r_{\max})) = (\beta_{u,\min}, \beta_{u,\max})$ and closure
   $[\beta_{u,\min}, \beta_{u,\max}]$, canonical critical ratio `ibCriticalBeta0 ρ` with DPI bounds
   $1 \le \beta_0(\rho)$ and $0 \le f'_{\mathrm{IB}}(r) \le \beta_0(\rho)^{-1}$, and nested bounds
   $[\beta_{u,\min}, \beta_{u,\max}] \subseteq [0, \beta_{u,\mathrm{top}}] \subseteq
   [0, \beta_{u,\mathrm{top}}^+]$.

## Main declarations

* `Papers.arxiv_1911_11000.IsConvexIBMultiplier`,
  `Papers.arxiv_1911_11000.IsConvexIBLagrangianMaximizer`,
  `Papers.arxiv_1911_11000.convexIBMultiplierMap`, `Papers.arxiv_1911_11000.ibRMax`,
  `Papers.arxiv_1911_11000.ibCriticalBeta0`, `Papers.arxiv_1911_11000.convexIBMultiplierTop`,
  `Papers.arxiv_1911_11000.convexIBMultiplierTopPlus`.
* `Papers.arxiv_1911_11000.ibRelevance_eq_ibFunctional_of_isConvexIBLagrangianMaximizer`,
  `Papers.arxiv_1911_11000.strictAntiOn_ibFunctional_convexIBMultiplier`,
  `Papers.arxiv_1911_11000.existsUnique_multiplier_of_achieves`,
  `Papers.arxiv_1911_11000.ibLagrangian_maximizer_iff_isConvexIBLagrangianMaximizer`.
* `Papers.arxiv_1911_11000.bijOn_ibCurve_convexIBMultiplier`,
  `Papers.arxiv_1911_11000.deterministic_ibCurve_convexIBMultiplier_bijection`,
  `Papers.arxiv_1911_11000.hasDerivAt_ibFunctional_zero_of_gt_ibRMax`,
  `Papers.arxiv_1911_11000.ibFunctional_convexIBMultiplier_range_eq_Ioo`,
  `Papers.arxiv_1911_11000.closure_ibFunctional_convexIBMultiplier_range_eq_Icc`,
  `Papers.arxiv_1911_11000.one_le_ibCriticalBeta0`,
  `Papers.arxiv_1911_11000.ibFunctional_deriv_le_inv_ibCriticalBeta0`,
  `Papers.arxiv_1911_11000.ibFunctional_convexIBMultiplier_domain_bounds`.

## Source correspondence and formalization notes

* Section 4.1 & Appendix C (`th:ib_convex_lagrangians`): `LagrangianSufficiency`,
  `MultiplierExploration`, `IdentityAndMultiplierConnection`.
* Section 4.2 & Appendices D–F (`prop:bijective_mapping_beta_ixt`, `cor:domain_conv_ib_lagrange`,
  `cor:bound_domain`): `BijectiveMapping`, `MultiplierDomainAndBounds`.
* Formalization note (`main.tex` line 315): writes "strictly convex" where "strictly concave" is
  intended for $f_{\mathrm{IB}}$; see `ibCurve_concavity_vs_convexity_remark` and
  `ErrataCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Set Filter InformationTheory

namespace Papers.arxiv_1911_11000

/-! ### Convex IB Multipliers, Maximizers, and Lagrangian Sufficiency -/

section ConvexIBDefs

/-- A penalty function $u : \mathbb{R} \to \mathbb{R}$ is an admissible convex IB multiplier
generator if it is strictly increasing and strictly convex on $[0, \infty)$. -/
def IsConvexIBMultiplier (u : ℝ → ℝ) : Prop :=
  StrictMonoOn u (Ici 0) ∧ StrictConvexOn ℝ (Ici 0) u

lemma isConvexIBMultiplier_def (u : ℝ → ℝ) :
    IsConvexIBMultiplier u = (StrictMonoOn u (Ici 0) ∧ StrictConvexOn ℝ (Ici 0) u) := rfl

@[simp, grind =]
lemma isConvexIBMultiplier_iff (u : ℝ → ℝ) :
    IsConvexIBMultiplier u ↔ StrictMonoOn u (Ici 0) ∧ StrictConvexOn ℝ (Ici 0) u := Iff.rfl

theorem IsConvexIBMultiplier.strictMonoOn {u : ℝ → ℝ} (hu : IsConvexIBMultiplier u) :
    StrictMonoOn u (Ici 0) := hu.1

theorem IsConvexIBMultiplier.monotoneOn {u : ℝ → ℝ} (hu : IsConvexIBMultiplier u) :
    MonotoneOn u (Ici 0) := hu.1.monotoneOn

theorem IsConvexIBMultiplier.strictConvexOn {u : ℝ → ℝ} (hu : IsConvexIBMultiplier u) :
    StrictConvexOn ℝ (Ici 0) u := hu.2

theorem IsConvexIBMultiplier.convexOn {u : ℝ → ℝ} (hu : IsConvexIBMultiplier u) :
    ConvexOn ℝ (Ici 0) u := hu.2.convexOn

universe u v

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- A feasible Markov encoder $T \in \Delta$ globally maximizes $\mathcal{L}_{\mathrm{IB}, u}(\cdot;
\beta_u)$ over all feasible encoders $T' \in \Delta$. -/
def IsConvexIBLagrangianMaximizer (ρ : Measure (α × β)) (u : ℝ → ℝ) (betaU : ℝ)
    (T : MarkovEncoder.{u, v} α) : Prop :=
  IsFeasibleEncoder ρ T ∧
    ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
      convexIBLagrangian ρ u T' betaU ≤ convexIBLagrangian ρ u T betaU

lemma isConvexIBLagrangianMaximizer_def (ρ : Measure (α × β)) (u : ℝ → ℝ) (betaU : ℝ)
    (T : MarkovEncoder.{u, v} α) :
    IsConvexIBLagrangianMaximizer ρ u betaU T =
      (IsFeasibleEncoder ρ T ∧ ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
        convexIBLagrangian ρ u T' betaU ≤ convexIBLagrangian ρ u T betaU) := rfl

@[simp, grind =]
lemma isConvexIBLagrangianMaximizer_iff (ρ : Measure (α × β)) (u : ℝ → ℝ) (betaU : ℝ)
    (T : MarkovEncoder.{u, v} α) :
    IsConvexIBLagrangianMaximizer ρ u betaU T ↔
      IsFeasibleEncoder ρ T ∧ ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
        convexIBLagrangian ρ u T' betaU ≤ convexIBLagrangian ρ u T betaU := Iff.rfl

end ConvexIBDefs

section LagrangianSufficiency

universe u v

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [StandardBorelSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

omit [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β] in
private lemma nonempty_left_of_isProbabilityMeasure (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] : Nonempty α := by
  by_contra! hemp
  have huniv : (univ : Set (α × β)) = ∅ := eq_empty_of_forall_notMem fun p _ ↦ hemp.false p.1
  have h1 : ρ univ = 1 := measure_univ
  rw [huniv, measure_empty] at h1
  exact zero_ne_one h1

private lemma ibFeasibleRelevanceSet_nonempty (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {r : ℝ} (hr : 0 ≤ r) :
    {y : ℝ | ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T ≤ r ∧ ibRelevance ρ T = y}.Nonempty :=
  ⟨0, constEncoder (ULift Unit) ⟨()⟩, isFeasibleEncoder_constEncoder ρ _ _,
    by simpa using hr, ibRelevance_constEncoder ρ _ _⟩

private lemma ibFeasibleRelevanceSet_bddAbove (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) (r : ℝ) :
    BddAbove {y : ℝ | ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T ≤ r ∧ ibRelevance ρ T = y} :=
  ⟨ibTargetInfo ρ, by rintro y ⟨T, _, _, rfl⟩; exact ibRelevance_le_ibTargetInfo hρ T⟩

private lemma le_ibFunctional_of_feasible {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {T : MarkovEncoder.{u, v} α} {r : ℝ}
    (hT : IsFeasibleEncoder ρ T) (hcr : ibCompression ρ T ≤ r) :
    ibRelevance ρ T ≤ ibFunctional ρ r :=
  ibFunctional_def ρ r ▸ le_csSup (ibFeasibleRelevanceSet_bddAbove ρ hρ r) ⟨T, hT, hcr, rfl⟩

/-- **Weak duality for the convex IB Lagrangian**: for monotone $u$ on $[0, \infty)$, $\beta_u \ge
0$, and a maximizer $T$, $F_{\mathrm{IB},\max}(r) \le I(T; Y) + \beta_u (u(r) - u(I(X; T)))$. -/
theorem ibFunctional_le_of_isConvexIBLagrangianMaximizer {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {u : ℝ → ℝ} (hu : MonotoneOn u (Ici 0)) {betaU r : ℝ}
    (hβ : 0 ≤ betaU) (hr : 0 ≤ r) {T : MarkovEncoder.{u, v} α}
    (hMax : IsConvexIBLagrangianMaximizer ρ u betaU T) :
    ibFunctional ρ r ≤ ibRelevance ρ T + betaU * (u r - u (ibCompression ρ T)) := by
  rw [ibFunctional_def]
  refine csSup_le (ibFeasibleRelevanceSet_nonempty ρ hr) ?_
  rintro y ⟨T', hT', hcomp, rfl⟩
  have hslack := mul_nonneg hβ (sub_nonneg.mpr (hu (ibCompression_nonneg ρ T') hr hcomp))
  have hlag := hMax.2 T' hT'
  rw [convexIBLagrangian_def, convexIBLagrangian_def] at hlag
  linarith

/-- **Lagrange sufficiency with complementary slackness**: if $I(X; T) \le r$ and
$\beta_u (u(r) - u(I(X; T))) = 0$, a maximizer $T$ achieves $I(T; Y) = F_{\mathrm{IB},\max}(r)$. -/
theorem ibRelevance_eq_ibFunctional_of_isConvexIBLagrangianMaximizer_of_complSlack
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {u : ℝ → ℝ}
    (hu : MonotoneOn u (Ici 0)) {betaU r : ℝ} (hβ : 0 ≤ betaU) {T : MarkovEncoder.{u, v} α}
    (hMax : IsConvexIBLagrangianMaximizer ρ u betaU T) (hcr : ibCompression ρ T ≤ r)
    (hslack : betaU * (u r - u (ibCompression ρ T)) = 0) :
    ibRelevance ρ T = ibFunctional ρ r := by
  refine le_antisymm (le_ibFunctional_of_feasible hρ hMax.1 hcr) ?_
  have hle := ibFunctional_le_of_isConvexIBLagrangianMaximizer hu hβ
    ((ibCompression_nonneg ρ T).trans hcr) hMax
  linarith

/-- **Lagrange sufficiency**: a maximizer $T$ at rate $I(X; T) = r$ solves
$I(T; Y) = F_{\mathrm{IB},\max}(r)$. -/
theorem ibRelevance_eq_ibFunctional_of_isConvexIBLagrangianMaximizer {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {u : ℝ → ℝ} (hu : MonotoneOn u (Ici 0))
    {betaU r : ℝ} (hβ : 0 ≤ betaU) {T : MarkovEncoder.{u, v} α}
    (hMax : IsConvexIBLagrangianMaximizer ρ u betaU T) (hcr : ibCompression ρ T = r) :
    ibRelevance ρ T = ibFunctional ρ r :=
  ibRelevance_eq_ibFunctional_of_isConvexIBLagrangianMaximizer_of_complSlack hρ hu hβ hMax hcr.le
    (by simp [hcr])

/-- Every maximizer $T$ of the convex IB Lagrangian ($\beta_u \ge 0$) lies on `ibCurve ρ`. -/
theorem ibInfoPoint_mem_ibCurve_of_isConvexIBLagrangianMaximizer {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {u : ℝ → ℝ} (hu : MonotoneOn u (Ici 0))
    {betaU : ℝ} (hβ : 0 ≤ betaU) {T : MarkovEncoder.{u, v} α}
    (hMax : IsConvexIBLagrangianMaximizer ρ u betaU T) :
    ibInfoPoint ρ T ∈ ibCurve ρ :=
  ⟨ibCompression_nonneg ρ T,
    ibRelevance_eq_ibFunctional_of_isConvexIBLagrangianMaximizer hρ hu hβ hMax rfl⟩

/-- **Time-sharing concavity of the convex IB Lagrangian** under `mixEncoder`. -/
theorem convexIBLagrangian_mixEncoder_ge (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {u : ℝ → ℝ} (hu : ConvexOn ℝ (Ici 0) u) {betaU : ℝ} (hβ : 0 ≤ betaU)
    {a b : ℝ≥0} (hab : a + b = 1) {T₁ T₂ : MarkovEncoder.{u, v} α}
    (h₁ : IsFeasibleEncoder ρ T₁) (h₂ : IsFeasibleEncoder ρ T₂) :
    (a : ℝ) * convexIBLagrangian ρ u T₁ betaU + (b : ℝ) * convexIBLagrangian ρ u T₂ betaU ≤
      convexIBLagrangian ρ u (mixEncoder hab T₁ T₂) betaU := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  obtain ⟨_, hcomp⟩ := ibCompression_mixEncoder ρ hab h₁ h₂
  have hrel := ibRelevance_mixEncoder ρ hab hρ T₁ T₂
  have hu_le := hu.2 (ibCompression_nonneg ρ T₁) (ibCompression_nonneg ρ T₂)
    a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
  simp only [smul_eq_mul] at hu_le
  have hpen := mul_le_mul_of_nonneg_left hu_le hβ
  have hring : betaU * ((a : ℝ) * u (ibCompression ρ T₁) + (b : ℝ) * u (ibCompression ρ T₂)) =
      (a : ℝ) * (betaU * u (ibCompression ρ T₁)) + (b : ℝ) * (betaU * u (ibCompression ρ T₂)) := by
    ring
  rw [convexIBLagrangian_def, convexIBLagrangian_def, convexIBLagrangian_def, hcomp, hrel]
  linarith

end LagrangianSufficiency

/-! ### Derivative Monotonicity, Multiplier Map, and Unique Curve Exploration -/

section MultiplierExploration

/-- If $u$ satisfies `IsConvexIBMultiplier u` and has derivative $u'$ on a convex subset
$s \subseteq [0, \infty)$, then $u'$ is strictly increasing on $s$. -/
theorem strictMonoOn_deriv_of_isConvexIBMultiplier {u u' : ℝ → ℝ} (hu : IsConvexIBMultiplier u)
    {s : Set ℝ} (hs : Convex ℝ s) (hsub : s ⊆ Ici 0) (hdu : ∀ r ∈ s, HasDerivAt u (u' r) r) :
    StrictMonoOn u' s := fun x hx y hy hxy ↦
  let hsc := hu.strictConvexOn.subset hsub hs
  (hsc.lt_slope_of_hasDerivAt hx hy hxy (hdu x hx)).trans
    (hsc.slope_lt_of_hasDerivAt hx hy hxy (hdu y hy))

theorem strictMonoOn_Ioi_deriv_of_isConvexIBMultiplier {u u' : ℝ → ℝ}
    (hu : IsConvexIBMultiplier u) (hdu : ∀ r > 0, HasDerivAt u (u' r) r) :
    StrictMonoOn u' (Ioi 0) :=
  strictMonoOn_deriv_of_isConvexIBMultiplier hu (convex_Ioi 0) Ioi_subset_Ici_self
    (fun r hr ↦ hdu r hr)

/-- If `IsConvexIBMultiplier u` has derivative $u'(r)$ at $r > 0$, then $u'(r) > 0$. -/
theorem deriv_pos_of_isConvexIBMultiplier {u : ℝ → ℝ} (hu : IsConvexIBMultiplier u)
    {r u'r : ℝ} (hr : 0 < r) (hdu : HasDerivAt u u'r r) :
    0 < u'r := by
  have hlt : u (r / 2) < u r := hu.strictMonoOn (half_pos hr).le hr.le (half_lt_self hr)
  have hslope_pos : 0 < slope u (r / 2) r := by
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr (half_lt_self hr))
  exact hslope_pos.trans_le
    (hu.convexOn.slope_le_of_hasDerivAt (half_pos hr).le hr.le (half_lt_self hr) hdu)

/-- If $f$ is concave on $[0, \infty)$ with derivative $f'$ on convex $s \subseteq [0, \infty)$,
then $f'$ is antitone on $s$. -/
theorem antitoneOn_deriv_of_concaveOn {f f' : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {s : Set ℝ} (hs : Convex ℝ s) (hsub : s ⊆ Ici 0) (hdf : ∀ r ∈ s, HasDerivAt f (f' r) r) :
    AntitoneOn f' s :=
  ((hf.subset hsub hs).antitoneOn_deriv fun r hr ↦ (hdf r hr).differentiableAt).congr
    fun r hr ↦ (hdf r hr).deriv

/-- The convex IB Lagrange multiplier function $\beta_u(r) = f'(r) / u'(r)$. -/
def convexIBMultiplierMap (f' u' : ℝ → ℝ) (r : ℝ) : ℝ :=
  f' r / u' r

lemma convexIBMultiplierMap_def (f' u' : ℝ → ℝ) (r : ℝ) :
    convexIBMultiplierMap f' u' r = f' r / u' r := rfl

@[simp, grind =]
lemma convexIBMultiplierMap_apply (f' u' : ℝ → ℝ) (r : ℝ) :
    convexIBMultiplierMap f' u' r = f' r / u' r := rfl

theorem convexIBMultiplierMap_pos {f' u' : ℝ → ℝ} {r : ℝ} (hf' : 0 < f' r) (hu' : 0 < u' r) :
    0 < convexIBMultiplierMap f' u' r :=
  div_pos hf' hu'

/-- **Strict decreasing property of $\beta_u(r) = f'(r) / u'(r)$** on $s$. -/
theorem strictAntiOn_convexIBMultiplierMap {f' u' : ℝ → ℝ} {s : Set ℝ}
    (hf'_anti : AntitoneOn f' s) (hf'_pos : ∀ r ∈ s, 0 < f' r)
    (hu'_mono : StrictMonoOn u' s) (hu'_pos : ∀ r ∈ s, 0 < u' r) :
    StrictAntiOn (convexIBMultiplierMap f' u') s := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [convexIBMultiplierMap_apply]
  exact (div_le_div_of_nonneg_right (hf'_anti hr₁ hr₂ hlt.le) (hu'_pos r₂ hr₂).le).trans_lt
    (div_lt_div_of_pos_left (hf'_pos r₁ hr₁) (hu'_pos r₁ hr₁) (hu'_mono hr₁ hr₂ hlt))

theorem injOn_convexIBMultiplierMap {f' u' : ℝ → ℝ} {s : Set ℝ}
    (hf'_anti : AntitoneOn f' s) (hf'_pos : ∀ r ∈ s, 0 < f' r)
    (hu'_mono : StrictMonoOn u' s) (hu'_pos : ∀ r ∈ s, 0 < u' r) :
    InjOn (convexIBMultiplierMap f' u') s :=
  (strictAntiOn_convexIBMultiplierMap hf'_anti hf'_pos hu'_mono hu'_pos).injOn

private lemma concaveOn_tangent_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {r f'r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hdf : HasDerivAt f f'r r) :
    f x ≤ f r + f'r * (x - r) := by
  rcases lt_trichotomy x r with hxr | rfl | hrx
  · have hsl := hf.le_slope_of_hasDerivAt hx hr hxr hdf
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxr)] at hsl; linarith
  · simp
  · have hsl := hf.slope_le_of_hasDerivAt hr hx hrx hdf
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hrx)] at hsl; linarith

private lemma convexOn_tangent_ge {u : ℝ → ℝ} (hu : ConvexOn ℝ (Ici 0) u)
    {r u'r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hdu : HasDerivAt u u'r r) :
    u r + u'r * (x - r) ≤ u x := by
  have hneg := concaveOn_tangent_le hu.neg hr hx hdu.neg
  simp only [Pi.neg_apply] at hneg; linarith

private lemma strictConvexOn_tangent_gt {u : ℝ → ℝ} (hu : StrictConvexOn ℝ (Ici 0) u)
    {r u'r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hne : x ≠ r) (hdu : HasDerivAt u u'r r) :
    u r + u'r * (x - r) < u x := by
  rcases lt_or_gt_of_ne hne with hxr | hrx
  · have hsl := hu.slope_lt_of_hasDerivAt hx hr hxr hdu
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hxr)] at hsl; linarith
  · have hsl := hu.lt_slope_of_hasDerivAt hr hx hrx hdu
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hrx)] at hsl; linarith

universe u v

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [StandardBorelSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- **Strict antitonicity of $\beta_u$ directly on `ibFunctional`**: for $\rho$ with
$I(X; Y) < \infty$ and `IsConvexIBMultiplier u`, on any $s \subseteq (0, \infty)$ where
`ibFunctional ρ` has positive derivative $f'(r) > 0$ and $u$ has derivative $u'(r)$,
`convexIBMultiplierMap f' u'` is strictly decreasing on $s$. -/
theorem strictAntiOn_ibFunctional_convexIBMultiplier {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {f' u u' : ℝ → ℝ}
    (hu : IsConvexIBMultiplier u) {s : Set ℝ} (hs : s ⊆ Ioi 0)
    (hdf : ∀ r ∈ s, HasDerivAt (ibFunctional ρ) (f' r) r) (hf'_pos : ∀ r ∈ s, 0 < f' r)
    (hdu : ∀ r ∈ s, HasDerivAt u (u' r) r) :
    StrictAntiOn (convexIBMultiplierMap f' u') s := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  have hf_conc : ConcaveOn ℝ (Ici 0) (ibFunctional ρ) := concaveOn_ibFunctional ρ hρ
  have hf'_anti : AntitoneOn f' s := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hf_conc.le_slope_of_hasDerivAt (hs hr₁).le (hs hr₂).le hlt (hdf r₂ hr₂)).trans
        (hf_conc.slope_le_of_hasDerivAt (hs hr₁).le (hs hr₂).le hlt (hdf r₁ hr₁))
  have hu'_mono : StrictMonoOn u' s := fun r₁ hr₁ r₂ hr₂ hlt ↦
    (hu.strictConvexOn.lt_slope_of_hasDerivAt (hs hr₁).le (hs hr₂).le hlt (hdu r₁ hr₁)).trans
      (hu.strictConvexOn.slope_lt_of_hasDerivAt (hs hr₁).le (hs hr₂).le hlt (hdu r₂ hr₂))
  exact strictAntiOn_convexIBMultiplierMap hf'_anti hf'_pos hu'_mono
    fun r hr ↦ deriv_pos_of_isConvexIBMultiplier hu (hs hr) (hdu r hr)

/-- **Global optimality of curve-achieving encoders at $\beta_u = f'(r) / u'(r)$**. -/
theorem isConvexIBLagrangianMaximizer_of_achieves {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {f f' u u' : ℝ → ℝ} (hf_dom : ∀ x ≥ 0, ibFunctional ρ x ≤ f x)
    (hf_conc : ConcaveOn ℝ (Ici 0) f) (hu_conv : ConvexOn ℝ (Ici 0) u) {r : ℝ} (hr : 0 ≤ r)
    (hdf : HasDerivAt f (f' r) r) (hdu : HasDerivAt u (u' r) r)
    (hf'_nonneg : 0 ≤ f' r) (hu'_pos : 0 < u' r) {T : MarkovEncoder.{u, v} α}
    (hT : IsFeasibleEncoder ρ T) (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    IsConvexIBLagrangianMaximizer ρ u (convexIBMultiplierMap f' u' r) T := by
  refine ⟨hT, fun T' hT' ↦ ?_⟩
  let x := ibCompression ρ T'
  have hx : 0 ≤ x := ibCompression_nonneg ρ T'
  have hy := (le_ibFunctional_of_feasible hρ hT' le_rfl).trans (hf_dom x hx)
  have hft := concaveOn_tangent_le hf_conc hr hx hdf
  have hmul := mul_le_mul_of_nonneg_left (convexOn_tangent_ge hu_conv hr hx hdu)
    (div_nonneg hf'_nonneg hu'_pos.le)
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hu'_pos.ne'] at hmul
  rw [convexIBLagrangian_def, convexIBLagrangian_def, convexIBMultiplierMap_apply, hcomp, hrel]
  change ibRelevance ρ T' - f' r / u' r * u x ≤ f r - f' r / u' r * u r
  linarith

/-- **Strict uniqueness of the achieved IB curve point** when $u$ is strictly convex and
$f'(r) > 0$. -/
theorem eq_rate_of_isConvexIBLagrangianMaximizer {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {f f' u u' : ℝ → ℝ} (hf_dom : ∀ x ≥ 0, ibFunctional ρ x ≤ f x)
    (hf_conc : ConcaveOn ℝ (Ici 0) f) (hu_sconv : StrictConvexOn ℝ (Ici 0) u) {r : ℝ} (hr : 0 ≤ r)
    (hdf : HasDerivAt f (f' r) r) (hdu : HasDerivAt u (u' r) r)
    (hf'_pos : 0 < f' r) (hu'_pos : 0 < u' r) {T Tstar : MarkovEncoder.{u, v} α}
    (hT : IsFeasibleEncoder ρ T) (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r)
    (hMax : IsConvexIBLagrangianMaximizer ρ u (convexIBMultiplierMap f' u' r) Tstar) :
    ibCompression ρ Tstar = r ∧ ibRelevance ρ Tstar = f r := by
  let x := ibCompression ρ Tstar
  have hx : 0 ≤ x := ibCompression_nonneg ρ Tstar
  have hy := (le_ibFunctional_of_feasible hρ hMax.1 le_rfl).trans (hf_dom x hx)
  have hge := hMax.2 T hT
  rw [convexIBLagrangian_def, convexIBLagrangian_def, convexIBMultiplierMap_apply,
    hcomp, hrel] at hge
  have hx_eq : x = r := by
    by_contra hne
    have hft := concaveOn_tangent_le hf_conc hr hx hdf
    have hmul := mul_lt_mul_of_pos_left (strictConvexOn_tangent_gt hu_sconv hr hx hne hdu)
      (div_pos hf'_pos hu'_pos)
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hu'_pos.ne'] at hmul
    change f r - f' r / u' r * u r ≤ ibRelevance ρ Tstar - f' r / u' r * u x at hge
    linarith
  refine ⟨hx_eq, le_antisymm (hx_eq ▸ hy) ?_⟩
  change f r - f' r / u' r * u r ≤ ibRelevance ρ Tstar - f' r / u' r * u x at hge
  rw [hx_eq] at hge; linarith

/-- **First-order uniqueness of $\beta_u \ge 0$**: any nonnegative multiplier making $T$ optimal at
$(r, f(r))$ ($r > 0$) equals $f'(r) / u'(r)$. -/
theorem eq_convexIBMultiplierMap_of_isConvexIBLagrangianMaximizer {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {f f' u u' : ℝ → ℝ} (hf_eq : EqOn f (ibFunctional ρ) (Ici 0))
    (hu : IsConvexIBMultiplier u) {r betaU : ℝ} (hr : 0 < r) (hβ : 0 ≤ betaU)
    (hdf : HasDerivAt f (f' r) r) (hdu : HasDerivAt u (u' r) r) {T : MarkovEncoder.{u, v} α}
    (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r)
    (hMax : IsConvexIBLagrangianMaximizer ρ u betaU T) :
    betaU = convexIBMultiplierMap f' u' r := by
  have hu'_pos : 0 < u' r := deriv_pos_of_isConvexIBMultiplier hu hr hdu
  have hloc : IsLocalMin (fun x ↦ betaU * u x - f x) r := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hwd := ibFunctional_le_of_isConvexIBLagrangianMaximizer hu.monotoneOn hβ hx.le hMax
    rw [← hf_eq hx.le, hcomp, hrel] at hwd
    change betaU * u r - f r ≤ betaU * u x - f x; linarith
  have hzero := hloc.hasDerivAt_eq_zero ((hdu.const_mul betaU).sub hdf)
  rw [convexIBMultiplierMap_apply, eq_div_iff hu'_pos.ne']; linarith

/-- At any interior IB curve point $r > 0$ with positive slope $f'(r) > 0$, no $\beta_u < 0$ can
maximize $\mathcal{L}_{\mathrm{IB}, u}(\cdot; \beta_u)$ at $T$, forcing $\beta_u \ge 0$. -/
theorem nonneg_of_isConvexIBLagrangianMaximizer {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {f f' u : ℝ → ℝ} (hf_eq : EqOn f (ibFunctional ρ) (Ici 0))
    (hu : StrictMonoOn u (Ici 0)) {r betaU : ℝ} (hr : 0 < r)
    (hdf : HasDerivAt f (f' r) r) (hf'_pos : 0 < f' r) {T : MarkovEncoder.{u, v} α}
    (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r)
    (hMax : IsConvexIBLagrangianMaximizer ρ u betaU T) :
    0 ≤ betaU := by
  by_contra! hβ_neg
  have hlim : Tendsto (slope f r) (𝓝[>] r) (𝓝 (f' r)) := by
    simpa [hasDerivWithinAt_iff_tendsto_slope] using hdf.hasDerivWithinAt (s := Ioi r)
  obtain ⟨x, ⟨hrx, _⟩, hsl_pos⟩ :=
    (Eventually.and (Ioo_mem_nhdsGT (lt_add_one r)) (hlim.eventually (Ioi_mem_nhds hf'_pos))).exists
  have hx0 : 0 ≤ x := (hr.trans hrx).le
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hrx), sub_pos,
    hf_eq hr.le, hf_eq hx0] at hsl_pos
  nth_rw 2 [ibFunctional_def] at hsl_pos
  obtain ⟨_, ⟨T', hT', _, rfl⟩, hy_gt⟩ :=
    exists_lt_of_lt_csSup (ibFeasibleRelevanceSet_nonempty ρ hx0) hsl_pos
  have hr_lt_comp' : r < ibCompression ρ T' := by
    by_contra! hle; exact hy_gt.not_ge (le_ibFunctional_of_feasible hρ hT' hle)
  have hmul := mul_lt_mul_of_neg_left (hu hr.le (ibCompression_nonneg ρ T') hr_lt_comp') hβ_neg
  have hlag := hMax.2 T' hT'
  rw [convexIBLagrangian_def, convexIBLagrangian_def, hcomp, hrel.trans (hf_eq hr.le)] at hlag
  linarith

/-- **Exact multiplier characterization**: for any $\beta_u \in \mathbb{R}$, $T$ maximizes
$\mathcal{L}_{\mathrm{IB}, u}(\cdot; \beta_u)$ at $(r, f(r))$ ($r > 0, f'(r) > 0$) iff
$\beta_u = f'(r) / u'(r)$. -/
theorem isConvexIBLagrangianMaximizer_iff_eq_multiplier {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {f f' u u' : ℝ → ℝ}
    (hf_eq : EqOn f (ibFunctional ρ) (Ici 0)) (hu : IsConvexIBMultiplier u) {r betaU : ℝ}
    (hr : 0 < r) (hdf : HasDerivAt f (f' r) r) (hdu : HasDerivAt u (u' r) r)
    (hf'_pos : 0 < f' r) {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T)
    (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    IsConvexIBLagrangianMaximizer ρ u betaU T ↔ betaU = convexIBMultiplierMap f' u' r := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  refine ⟨fun hMax ↦ eq_convexIBMultiplierMap_of_isConvexIBLagrangianMaximizer hf_eq hu hr
    (nonneg_of_isConvexIBLagrangianMaximizer hρ hf_eq hu.strictMonoOn hr hdf hf'_pos
      hcomp hrel hMax) hdf hdu hcomp hrel hMax, ?_⟩
  rintro rfl
  exact isConvexIBLagrangianMaximizer_of_achieves hρ (fun x hx ↦ (hf_eq hx).symm.le)
    ((concaveOn_ibFunctional ρ hρ).congr hf_eq.symm) hu.convexOn hr.le hdf hdu hf'_pos.le
    (deriv_pos_of_isConvexIBMultiplier hu hr hdu) hT hcomp hrel

/-- **Unrestricted existence and uniqueness of $\beta_u \in \mathbb{R}$** (`Theorem 2`):
for $(r, f(r))$ ($r > 0, f'(r) > 0$) achieved by feasible $T$, there is a unique real multiplier
$\beta_u \in \mathbb{R}$ maximizing $\mathcal{L}_{\mathrm{IB}, u}(\cdot; \beta_u)$ at $T$. -/
theorem existsUnique_multiplier_of_achieves {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {f f' u u' : ℝ → ℝ} (hf_eq : EqOn f (ibFunctional ρ) (Ici 0))
    (hu : IsConvexIBMultiplier u) {r : ℝ} (hr : 0 < r)
    (hdf : HasDerivAt f (f' r) r) (hdu : HasDerivAt u (u' r) r) (hf'_pos : 0 < f' r)
    {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T)
    (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    ∃! betaU : ℝ, IsConvexIBLagrangianMaximizer ρ u betaU T := by
  have hiff := fun betaU ↦ isConvexIBLagrangianMaximizer_iff_eq_multiplier hρ hf_eq hu hr hdf hdu
    hf'_pos hT hcomp hrel (betaU := betaU)
  exact ⟨convexIBMultiplierMap f' u' r, (hiff _).mpr rfl, fun betaU hMax ↦ (hiff betaU).mp hMax⟩

/-- Specialization of `existsUnique_multiplier_of_achieves` recording $\beta_u \ge 0$ explicitly. -/
theorem existsUnique_nonneg_multiplier_of_achieves {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {f f' u u' : ℝ → ℝ} (hf_eq : EqOn f (ibFunctional ρ) (Ici 0))
    (hu : IsConvexIBMultiplier u) {r : ℝ} (hr : 0 < r)
    (hdf : HasDerivAt f (f' r) r) (hdu : HasDerivAt u (u' r) r) (hf'_pos : 0 < f' r)
    {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T)
    (hcomp : ibCompression ρ T = r) (hrel : ibRelevance ρ T = f r) :
    ∃! betaU : ℝ, 0 ≤ betaU ∧ IsConvexIBLagrangianMaximizer ρ u betaU T := by
  have hu'_pos : 0 < u' r := deriv_pos_of_isConvexIBMultiplier hu hr hdu
  obtain ⟨betaU₀, hMax₀, huniq⟩ :=
    existsUnique_multiplier_of_achieves hρ hf_eq hu hr hdf hdu hf'_pos hT hcomp hrel
  have h₀_eq : betaU₀ = convexIBMultiplierMap f' u' r := (huniq _
    ((isConvexIBLagrangianMaximizer_iff_eq_multiplier hρ hf_eq hu hr hdf hdu hf'_pos hT hcomp
      hrel).mpr rfl)).symm
  refine ⟨betaU₀, ⟨h₀_eq ▸ (convexIBMultiplierMap_pos hf'_pos hu'_pos).le, hMax₀⟩, ?_⟩
  rintro betaU ⟨_, hMax⟩
  exact huniq betaU hMax

end MultiplierExploration

/-! ### Identity Penalty Remark and IB-to-Convex-IB Multiplier Connection -/

section IdentityAndMultiplierConnection

universe u v

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

@[simp, grind =]
theorem convexIBLagrangian_id (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (beta : ℝ) :
    convexIBLagrangian ρ id T beta = ibLagrangian ρ T beta := by
  simp [convexIBLagrangian_def, ibLagrangian_def]

theorem isConvexIBLagrangianMaximizer_id_iff (ρ : Measure (α × β)) (beta : ℝ)
    (T : MarkovEncoder.{u, v} α) :
    IsConvexIBLagrangianMaximizer ρ id beta T ↔
      IsFeasibleEncoder ρ T ∧ ∀ T' : MarkovEncoder.{u, v} α,
        IsFeasibleEncoder ρ T' → ibLagrangian ρ T' beta ≤ ibLagrangian ρ T beta := by
  simp [isConvexIBLagrangianMaximizer_iff]

theorem not_strictConvexOn_Ici_id : ¬ StrictConvexOn ℝ (Ici (0 : ℝ)) id := by
  intro hsc
  have hmid := hsc.2 (by simp : (0 : ℝ) ∈ Ici 0) (by norm_num : (2 : ℝ) ∈ Ici 0)
    (by norm_num) (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by ring)
  norm_num at hmid

theorem not_isConvexIBMultiplier_id : ¬ IsConvexIBMultiplier id :=
  fun h ↦ not_strictConvexOn_Ici_id h.strictConvexOn

/-- **Identity penalty remark**: $u = \mathrm{id}$ recovers `ibLagrangian` with `id` monotone and
convex on $[0, \infty)$, yet not strictly convex on $[0, \infty)$. -/
theorem id_convexIBLagrangian_remark (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α)
    (beta : ℝ) :
    convexIBLagrangian ρ id T beta = ibLagrangian ρ T beta ∧
      MonotoneOn (id : ℝ → ℝ) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (id : ℝ → ℝ) ∧
      ¬ StrictConvexOn ℝ (Ici 0) (id : ℝ → ℝ) :=
  ⟨convexIBLagrangian_id ρ T beta, monotoneOn_id, convexOn_id (convex_Ici 0),
    not_strictConvexOn_Ici_id⟩

/-- **IB-to-convex-IB multiplier connection (forward)**: maximizing `ibLagrangian ρ · beta` implies
maximizing `convexIBLagrangian ρ u · (beta / u' r)`. -/
theorem isConvexIBLagrangianMaximizer_of_ibLagrangian_maximizer {ρ : Measure (α × β)}
    {u u' : ℝ → ℝ} (hu : ConvexOn ℝ (Ici 0) u) {r beta betaU : ℝ}
    (hdu : HasDerivAt u (u' r) r) (hu'_pos : 0 < u' r) (hβ : 0 ≤ beta)
    (hβU : betaU = beta / u' r) {T : MarkovEncoder.{u, v} α} (hcomp : ibCompression ρ T = r)
    (hFeas : IsFeasibleEncoder ρ T)
    (hMax : ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
      ibLagrangian ρ T' beta ≤ ibLagrangian ρ T beta) :
    IsConvexIBLagrangianMaximizer ρ u betaU T := by
  refine ⟨hFeas, fun T' hT' ↦ ?_⟩
  let x := ibCompression ρ T'
  have hmul := mul_le_mul_of_nonneg_left
    (convexOn_tangent_ge hu (hcomp ▸ ibCompression_nonneg ρ T) (ibCompression_nonneg ρ T') hdu)
    (div_nonneg hβ hu'_pos.le)
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hu'_pos.ne'] at hmul
  have hib := hMax T' hT'
  rw [ibLagrangian_def, ibLagrangian_def, hcomp] at hib
  rw [convexIBLagrangian_def, convexIBLagrangian_def, hcomp, hβU]
  change ibRelevance ρ T' - beta / u' r * u x ≤ ibRelevance ρ T - beta / u' r * u r
  linarith

/-- **Corollary 1**: at $r = I(X; T) > 0$ with $\beta_u = \beta / u'(r)$ ($\beta \ge 0, u'(r) > 0$),
maximizing `ibLagrangian ρ · beta` is equivalent to maximizing `convexIBLagrangian ρ u · betaU`. -/
theorem ibLagrangian_maximizer_iff_isConvexIBLagrangianMaximizer
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {u u' : ℝ → ℝ} (hu_mono : MonotoneOn u (Ici 0)) (hu_conv : ConvexOn ℝ (Ici 0) u)
    {r beta betaU : ℝ} (hr : 0 < r) (hdu : HasDerivAt u (u' r) r) (hu'_pos : 0 < u' r)
    (hβ : 0 ≤ beta) (hβU : betaU = beta / u' r) {T : MarkovEncoder.{u, v} α}
    (hcomp : ibCompression ρ T = r) :
    (IsFeasibleEncoder ρ T ∧ ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
      ibLagrangian ρ T' beta ≤ ibLagrangian ρ T beta) ↔
      IsConvexIBLagrangianMaximizer ρ u betaU T := by
  refine ⟨fun ⟨hFeas, hMax⟩ ↦ isConvexIBLagrangianMaximizer_of_ibLagrangian_maximizer hu_conv hdu
    hu'_pos hβ hβU hcomp hFeas hMax, fun hMax ↦ ?_⟩
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  refine ⟨hMax.1, fun T' hT' ↦ ?_⟩
  have hβU_nonneg : 0 ≤ betaU := hβU ▸ div_nonneg hβ hu'_pos.le
  have hβ_eq : beta = betaU * u' r := by rw [hβU, div_mul_cancel₀ _ hu'_pos.ne']
  have hrelT :=
    ibRelevance_eq_ibFunctional_of_isConvexIBLagrangianMaximizer hρ hu_mono hβU_nonneg hMax hcomp
  let g := ibFunctional ρ
  have hg_conc : ConcaveOn ℝ (Ici 0) g := concaveOn_ibFunctional ρ hρ
  have hwd : ∀ t ≥ 0, g t ≤ g r + betaU * (u t - u r) := fun t ht ↦ by
    have h := ibFunctional_le_of_isConvexIBLagrangianMaximizer hu_mono hβU_nonneg ht hMax
    rwa [hcomp, hrelT] at h
  let z := ibCompression ρ T'
  have hz : 0 ≤ z := ibCompression_nonneg ρ T'
  have hgz : g z ≤ g r + beta * (z - r) := by
    rcases lt_trichotomy z r with hzr | rfl | hrz
    · have hlim : Tendsto (fun t ↦ betaU * slope u r t) (𝓝[<] r) (𝓝 (betaU * u' r)) :=
        Tendsto.const_mul betaU
          (by simpa [hasDerivWithinAt_iff_tendsto_slope] using hdu.hasDerivWithinAt (s := Iio r))
      have hev : ∀ᶠ t in 𝓝[<] r, betaU * slope u r t ≤ slope g r z := by
        filter_upwards [Ioo_mem_nhdsLT hzr] with t ht
        have ht0 : 0 ≤ t := hz.trans ht.1.le
        have hwdt := hwd t ht0
        have hsl_le : betaU * slope u r t ≤ slope g r t := by
          rw [slope_comm u r t, slope_comm g r t, slope_def_field, slope_def_field,
            ← mul_div_assoc, div_le_div_iff_of_pos_right (sub_pos.mpr ht.2)]; linarith
        exact hsl_le.trans (hg_conc.slope_anti hr.le ⟨hz, hzr.ne⟩ ⟨ht0, ht.2.ne⟩ ht.1.le)
      have hle := le_of_tendsto hlim hev
      rw [slope_comm g r z, slope_def_field, le_div_iff₀ (sub_pos.mpr hzr), ← hβ_eq] at hle
      linarith
    · simp
    · have hlim : Tendsto (fun t ↦ betaU * slope u r t) (𝓝[>] r) (𝓝 (betaU * u' r)) :=
        Tendsto.const_mul betaU
          (by simpa [hasDerivWithinAt_iff_tendsto_slope] using hdu.hasDerivWithinAt (s := Ioi r))
      have hev : ∀ᶠ t in 𝓝[>] r, slope g r z ≤ betaU * slope u r t := by
        filter_upwards [Ioo_mem_nhdsGT hrz] with t ht
        have ht0 : 0 ≤ t := hr.le.trans ht.1.le
        have hwdt := hwd t ht0
        have hsl_le : slope g r t ≤ betaU * slope u r t := by
          rw [slope_def_field, slope_def_field, ← mul_div_assoc,
            div_le_div_iff_of_pos_right (sub_pos.mpr ht.1)]; linarith
        exact (hg_conc.slope_anti hr.le ⟨ht0, ht.1.ne'⟩ ⟨hz, hrz.ne'⟩ ht.2.le).trans hsl_le
      have hle := ge_of_tendsto hlim hev
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hrz), ← hβ_eq] at hle
      linarith
  have hy' : ibRelevance ρ T' ≤ g z := le_ibFunctional_of_feasible hρ hT' le_rfl
  rw [ibLagrangian_def, ibLagrangian_def, hcomp, hrelT]
  change ibRelevance ρ T' - beta * z ≤ g r - beta * r; linarith

end IdentityAndMultiplierConnection

/-! ### Bijective Rate–Multiplier Mapping and Concavity vs. Convexity Remark -/

section BijectiveMapping

/-- **Bijection between compression rates and convex IB Lagrange multipliers**: on $(0, r_{\max})$
where $f'$ is antitone and positive and $u$ satisfies `IsConvexIBMultiplier u` with derivative $u'$,
`convexIBMultiplierMap f' u'` maps $(0, r_{\max})$ bijectively onto its image inside $(0, \infty)$.
-/
theorem bijOn_convexIBMultiplierMap {f' u u' : ℝ → ℝ} {rMax : ℝ}
    (hf'_anti : AntitoneOn f' (Ioo 0 rMax)) (hf'_pos : ∀ r ∈ Ioo 0 rMax, 0 < f' r)
    (hu : IsConvexIBMultiplier u) (hdu : ∀ r ∈ Ioo 0 rMax, HasDerivAt u (u' r) r) :
    BijOn (convexIBMultiplierMap f' u') (Ioo 0 rMax) (convexIBMultiplierMap f' u' '' Ioo 0 rMax) ∧
      convexIBMultiplierMap f' u' '' Ioo 0 rMax ⊆ Ioi 0 := by
  have hsub : Ioo 0 rMax ⊆ Ici 0 := fun _ hr ↦ hr.1.le
  have hu'_mono : StrictMonoOn u' (Ioo 0 rMax) :=
    strictMonoOn_deriv_of_isConvexIBMultiplier hu (convex_Ioo 0 rMax) hsub hdu
  have hu'_pos : ∀ r ∈ Ioo 0 rMax, 0 < u' r :=
    fun r hr ↦ deriv_pos_of_isConvexIBMultiplier hu hr.1 (hdu r hr)
  refine ⟨(injOn_convexIBMultiplierMap hf'_anti hf'_pos hu'_mono hu'_pos).bijOn_image, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact convexIBMultiplierMap_pos (hf'_pos r hr) (hu'_pos r hr)

/-- **Bijection between IB curve points $(r, f(r))$ and convex IB Lagrange multipliers**:
the coordinate projection $(r, f(r)) \mapsto \beta_u(r) = f'(r) / u'(r)$ is a bijection from the
open IB curve arc $\{(r, f(r)) : r \in (0, r_{\max})\}$ onto $\beta_u((0, r_{\max}))$. -/
theorem bijOn_convexIBMultiplier_curveArc {f f' u u' : ℝ → ℝ} {rMax : ℝ}
    (hf'_anti : AntitoneOn f' (Ioo 0 rMax)) (hf'_pos : ∀ r ∈ Ioo 0 rMax, 0 < f' r)
    (hu : IsConvexIBMultiplier u) (hdu : ∀ r ∈ Ioo 0 rMax, HasDerivAt u (u' r) r) :
    BijOn (fun p : ℝ × ℝ ↦ convexIBMultiplierMap f' u' p.1)
      {p : ℝ × ℝ | p.1 ∈ Ioo 0 rMax ∧ p.2 = f p.1}
      (convexIBMultiplierMap f' u' '' Ioo 0 rMax) := by
  obtain ⟨hbij, _⟩ := bijOn_convexIBMultiplierMap hf'_anti hf'_pos hu hdu
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, y⟩ ⟨hr, _⟩
    exact mem_image_of_mem _ hr
  · rintro ⟨r₁, y₁⟩ ⟨hr₁, hy₁⟩ ⟨r₂, y₂⟩ ⟨hr₂, hy₂⟩ heq
    dsimp only at hr₁ hy₁ hr₂ hy₂ heq
    have hr_eq : r₁ = r₂ := hbij.injOn hr₁ hr₂ heq
    exact Prod.ext hr_eq (hy₁.trans (hr_eq ▸ hy₂.symm))
  · intro betaU hβ
    obtain ⟨r, hr, rfl⟩ := hβ
    exact ⟨(r, f r), ⟨hr, rfl⟩, rfl⟩

/-- **Inverse formula for the convex IB multiplier** via any two-sided inverse $u'_{\mathrm{inv}}$
of $u'$ on $S$ and $T$: for $r \in S$, $f'(r) / \beta_u \in T$, $f'(r) > 0$, $u'(r) > 0$, and
$\beta_u > 0$, $\beta_u = f'(r) / u'(r) \iff r = u'_{\mathrm{inv}}(f'(r) / \beta_u)$. -/
theorem convexIBMultiplierMap_eq_iff_of_invOn {f' u' u'Inv : ℝ → ℝ} {S T : Set ℝ}
    (hInv : InvOn u'Inv u' S T) {r betaU : ℝ} (hr : r ∈ S) (hmem : f' r / betaU ∈ T)
    (hf'_pos : 0 < f' r) (hu'_pos : 0 < u' r) (hβ_pos : 0 < betaU) :
    betaU = convexIBMultiplierMap f' u' r ↔ r = u'Inv (f' r / betaU) := by
  rw [convexIBMultiplierMap_apply]
  constructor
  · rintro rfl
    rw [div_div_cancel₀ hf'_pos.ne']
    exact (hInv.1 hr).symm
  · intro hr_eq
    have hu'_eq : u' r = f' r / betaU := by
      rw [← hInv.2 hmem, ← hr_eq]
    rw [eq_div_iff hu'_pos.ne', hu'_eq, mul_div_cancel₀ _ hβ_pos.ne']

/-- **Inverse formula via `Function.invFunOn` on $(0, r_{\max})$**: if $u$ satisfies
`IsConvexIBMultiplier u` with derivative $u'$ on $(0, r_{\max})$, $r \in (0, r_{\max})$,
$f'(r) > 0$, and $\beta_u > 0$, then
$\beta_u = f'(r) / u'(r) \iff f'(r) / \beta_u \in u' '' (0, r_{\max}) \wedge
r = \mathrm{invFunOn}\ u'\ (0, r_{\max})\ (f'(r) / \beta_u)$. -/
theorem convexIBMultiplierMap_eq_iff_invFunOn {f' u u' : ℝ → ℝ} {rMax r betaU : ℝ}
    (hu : IsConvexIBMultiplier u) (hdu : ∀ x ∈ Ioo 0 rMax, HasDerivAt u (u' x) x)
    (hr : r ∈ Ioo 0 rMax) (hf'_pos : 0 < f' r) (hβ_pos : 0 < betaU) :
    betaU = convexIBMultiplierMap f' u' r ↔
      f' r / betaU ∈ u' '' Ioo 0 rMax ∧
        r = Function.invFunOn u' (Ioo 0 rMax) (f' r / betaU) := by
  have hsub : Ioo 0 rMax ⊆ Ici 0 := fun _ hx ↦ hx.1.le
  have hu'_inj : InjOn u' (Ioo 0 rMax) :=
    (strictMonoOn_deriv_of_isConvexIBMultiplier hu (convex_Ioo 0 rMax) hsub hdu).injOn
  have hu'_pos : 0 < u' r := deriv_pos_of_isConvexIBMultiplier hu hr.1 (hdu r hr)
  have hInv : InvOn (Function.invFunOn u' (Ioo 0 rMax)) u' (Ioo 0 rMax) (u' '' Ioo 0 rMax) :=
    hu'_inj.bijOn_image.invOn_invFunOn
  constructor
  · intro hβ
    have hdiv : f' r / betaU = u' r := by
      rw [hβ, convexIBMultiplierMap_apply, div_div_cancel₀ hf'_pos.ne']
    have hmem : f' r / betaU ∈ u' '' Ioo 0 rMax := hdiv ▸ mem_image_of_mem u' hr
    exact ⟨hmem, (convexIBMultiplierMap_eq_iff_of_invOn hInv hr hmem hf'_pos hu'_pos hβ_pos).mp hβ⟩
  · rintro ⟨hmem, hr_eq⟩
    exact (convexIBMultiplierMap_eq_iff_of_invOn hInv hr hmem hf'_pos hu'_pos hβ_pos).mpr hr_eq

/-- **Deterministic closed-form bijection**: on $(0, r_{\max})$ where $f'(r) = 1$, for every
$r \in (0, r_{\max})$ and every multiplier $\beta_u \in (\mathrm{fun}\ x \mapsto 1 / u'(x)) ''
(0, r_{\max})$, $\beta_u = 1 / u'(r) \iff r = \mathrm{invFunOn}\ u'\ (0, r_{\max})\ \beta_u^{-1}$.
-/
theorem deterministic_convexIBMultiplier_eq_iff {u u' : ℝ → ℝ} {rMax r betaU : ℝ}
    (hu : IsConvexIBMultiplier u) (hdu : ∀ x ∈ Ioo 0 rMax, HasDerivAt u (u' x) x)
    (hr : r ∈ Ioo 0 rMax) (hβ : betaU ∈ (fun x ↦ 1 / u' x) '' Ioo 0 rMax) :
    betaU = 1 / u' r ↔ r = Function.invFunOn u' (Ioo 0 rMax) betaU⁻¹ := by
  obtain ⟨x, hx, rfl⟩ := hβ
  dsimp only
  have hx_pos : 0 < u' x := deriv_pos_of_isConvexIBMultiplier hu hx.1 (hdu x hx)
  have hβ_pos : 0 < 1 / u' x := one_div_pos.mpr hx_pos
  have hiff := convexIBMultiplierMap_eq_iff_invFunOn (f' := fun _ ↦ 1) hu hdu hr zero_lt_one hβ_pos
  simp only [convexIBMultiplierMap_apply, one_div, inv_inv] at hiff ⊢
  exact ⟨fun h ↦ (hiff.mp h).2, fun h ↦ hiff.mpr ⟨mem_image_of_mem u' hx, h⟩⟩

/-- **Proposition 3 (`prop:bijective_mapping_beta_ixt`) on `ibCurve` and `ibFunctional`**:
for $\rho$ with $I(X; Y) < \infty$ and `IsConvexIBMultiplier u`, on $(0, r_{\max})$ where
`ibFunctional ρ` has positive derivative and $u$ has derivative $u'$:
1. `(r, y) ↦ deriv (ibFunctional ρ) r / u' r` maps `{p ∈ ibCurve ρ | p.1 ∈ Ioo 0 rMax}`
   bijectively onto `convexIBMultiplierMap (deriv (ibFunctional ρ)) u' '' Ioo 0 rMax ⊆ (0, ∞)`;
2. for $r \in (0, r_{\max})$ and feasible $T$ achieving $(r, F_{\mathrm{IB},\max}(r))$,
   `IsConvexIBLagrangianMaximizer ρ u betaU T ↔ betaU = deriv (ibFunctional ρ) r / u' r`, iff
   $\beta_u > 0$, $F'_{\mathrm{IB},\max}(r) / \beta_u \in u'((0, r_{\max}))$, and
   $r = \mathrm{invFunOn}\ u'\ (0, r_{\max})\ (F'_{\mathrm{IB},\max}(r) / \beta_u)$. -/
theorem bijOn_ibCurve_convexIBMultiplier.{u, v} {α : Type u} {β : Type v}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {u u' : ℝ → ℝ} (hu : IsConvexIBMultiplier u) {rMax : ℝ}
    (hdf : ∀ r ∈ Ioo 0 rMax, HasDerivAt (ibFunctional ρ) (deriv (ibFunctional ρ) r) r)
    (hf'_pos : ∀ r ∈ Ioo 0 rMax, 0 < deriv (ibFunctional ρ) r)
    (hdu : ∀ r ∈ Ioo 0 rMax, HasDerivAt u (u' r) r) :
    BijOn (fun p : ℝ × ℝ ↦ deriv (ibFunctional ρ) p.1 / u' p.1)
        {p ∈ ibCurve ρ | p.1 ∈ Ioo 0 rMax}
        (convexIBMultiplierMap (deriv (ibFunctional ρ)) u' '' Ioo 0 rMax) ∧
      convexIBMultiplierMap (deriv (ibFunctional ρ)) u' '' Ioo 0 rMax ⊆ Ioi 0 ∧
      ∀ r ∈ Ioo 0 rMax, ∀ {T : MarkovEncoder.{u, v} α},
        IsFeasibleEncoder ρ T → ibCompression ρ T = r → ibRelevance ρ T = ibFunctional ρ r →
        ∀ betaU : ℝ,
          (IsConvexIBLagrangianMaximizer ρ u betaU T ↔
            betaU = deriv (ibFunctional ρ) r / u' r) ∧
          (betaU = deriv (ibFunctional ρ) r / u' r ↔
            0 < betaU ∧ deriv (ibFunctional ρ) r / betaU ∈ u' '' Ioo 0 rMax ∧
              r = Function.invFunOn u' (Ioo 0 rMax) (deriv (ibFunctional ρ) r / betaU)) := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  have hf'_anti : AntitoneOn (deriv (ibFunctional ρ)) (Ioo 0 rMax) :=
    antitoneOn_deriv_of_concaveOn (concaveOn_ibFunctional ρ hρ) (convex_Ioo 0 rMax)
      (fun _ hr ↦ hr.1.le) hdf
  have hset : {p ∈ ibCurve ρ | p.1 ∈ Ioo 0 rMax} =
      {p : ℝ × ℝ | p.1 ∈ Ioo 0 rMax ∧ p.2 = ibFunctional ρ p.1} := by
    ext ⟨r, y⟩; rw [mem_sep_iff, ibCurve_def]
    exact ⟨fun ⟨⟨_, hy⟩, hr⟩ ↦ ⟨hr, hy⟩, fun ⟨hr, hy⟩ ↦ ⟨⟨hr.1.le, hy⟩, hr⟩⟩
  refine ⟨hset ▸ bijOn_convexIBMultiplier_curveArc hf'_anti hf'_pos hu hdu,
    (bijOn_convexIBMultiplierMap hf'_anti hf'_pos hu hdu).2, fun r hr T hT hcomp hrel betaU ↦ ?_⟩
  refine ⟨isConvexIBLagrangianMaximizer_iff_eq_multiplier hρ (eqOn_refl _ _) hu hr.1 (hdf r hr)
    (hdu r hr) (hf'_pos r hr) hT hcomp hrel, ⟨?_, fun ⟨hβ_pos, hmem, hr_eq⟩ ↦
      (convexIBMultiplierMap_eq_iff_invFunOn hu hdu hr (hf'_pos r hr) hβ_pos).mpr ⟨hmem, hr_eq⟩⟩⟩
  rintro rfl
  have hβ_pos := div_pos (hf'_pos r hr) (deriv_pos_of_isConvexIBMultiplier hu hr.1 (hdu r hr))
  obtain ⟨hmem, hr_eq⟩ :=
    (convexIBMultiplierMap_eq_iff_invFunOn hu hdu hr (hf'_pos r hr) hβ_pos).mp rfl
  exact ⟨hβ_pos, hmem, hr_eq⟩

/-- **Proposition 3 specialized to deterministic scenarios (`IsDeterministicPair ρ f`)**:
under $Y = f(X)$ a.e. with $I(X; Y) < \infty$ and `IsConvexIBMultiplier u` having derivative $u'$
on $(0, I(X; Y))$ (with zero extra regularity or attainment hypotheses on `ibFunctional ρ`),
`(r, y) ↦ (u' r)⁻¹` maps `{p ∈ ibCurve ρ | p.1 ∈ Ioo 0 (ibTargetInfo ρ)}` bijectively onto
`((u')⁻¹) '' Ioo 0 (ibTargetInfo ρ)`, and for $r \in (0, I(X; Y))$ and
$\beta_u \in ((u')^{-1})((0, I(X; Y)))$, an encoder $T$ maximizes $\mathcal{L}_{\mathrm{IB}, u}$
with $(I(X; T), I(T; Y)) = (r, r)$ iff $\beta_u = (u'(r))^{-1}$, iff
$r = \mathrm{invFunOn}\ u'\ (0, I(X; Y))\ \beta_u^{-1}$. -/
theorem deterministic_ibCurve_convexIBMultiplier_bijection.{u, v} {α : Type u} {β : Type v}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {f : α → β}
    (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {u u' : ℝ → ℝ} (hu : IsConvexIBMultiplier u)
    (hdu : ∀ r ∈ Ioo 0 (ibTargetInfo ρ), HasDerivAt u (u' r) r) :
    BijOn (fun p : ℝ × ℝ ↦ (u' p.1)⁻¹)
        {p ∈ ibCurve ρ | p.1 ∈ Ioo 0 (ibTargetInfo ρ)}
        ((fun r ↦ (u' r)⁻¹) '' Ioo 0 (ibTargetInfo ρ)) ∧
      ∀ r ∈ Ioo 0 (ibTargetInfo ρ),
        ∀ betaU ∈ (fun r ↦ (u' r)⁻¹) '' Ioo 0 (ibTargetInfo ρ),
          ((∃ T : MarkovEncoder.{u, v} α,
              IsConvexIBLagrangianMaximizer ρ u betaU T ∧
                ibCompression ρ T = r ∧ ibRelevance ρ T = r) ↔
            betaU = (u' r)⁻¹) ∧
          (betaU = (u' r)⁻¹ ↔ r = Function.invFunOn u' (Ioo 0 (ibTargetInfo ρ)) betaU⁻¹) := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  have hset : {p ∈ ibCurve ρ | p.1 ∈ Ioo 0 (ibTargetInfo ρ)} =
      {p : ℝ × ℝ | p.1 ∈ Ioo 0 (ibTargetInfo ρ) ∧ p.2 = ibFunctional ρ p.1} := by
    ext ⟨r, y⟩; rw [mem_sep_iff, ibCurve_def]
    exact ⟨fun ⟨⟨_, hy⟩, hr⟩ ↦ ⟨hr, hy⟩, fun ⟨hr, hy⟩ ↦ ⟨⟨hr.1.le, hy⟩, hr⟩⟩
  have hbij_div := bijOn_convexIBMultiplier_curveArc (f := ibFunctional ρ) (f' := fun _ ↦ 1)
    antitoneOn_const (fun _ _ ↦ zero_lt_one) hu hdu
  have hmap : convexIBMultiplierMap (fun _ ↦ 1) u' = fun r ↦ (u' r)⁻¹ :=
    funext fun r ↦ one_div (u' r)
  have hmap_prod : (fun p : ℝ × ℝ ↦ convexIBMultiplierMap (fun _ ↦ 1) u' p.1) =
      fun p : ℝ × ℝ ↦ (u' p.1)⁻¹ := funext fun p ↦ one_div (u' p.1)
  rw [hmap_prod, hmap, ← hset] at hbij_div
  refine ⟨hbij_div, fun r hr betaU hβ ↦ ⟨?_, ?_⟩⟩
  · have hfeq := ibFunctional_eq_self_of_isDeterministicPair hdet hρ ⟨hr.1.le, hr.2.le⟩
    have hdf := hasDerivAt_ibFunctional_one_of_isDeterministicPair hdet hρ hr
    constructor
    · rintro ⟨T, hMax, hcomp, hrel⟩
      have hm := (isConvexIBLagrangianMaximizer_iff_eq_multiplier (f' := fun _ ↦ 1)
        (betaU := betaU) hρ (eqOn_refl _ _) hu hr.1 hdf (hdu r hr) zero_lt_one
        hMax.1 hcomp (hrel.trans hfeq.symm)).mp hMax
      simpa only [convexIBMultiplierMap_apply, one_div] using hm
    · rintro rfl
      obtain ⟨T, hT, hcomp, hrel⟩ :=
        exists_feasibleEncoder_compression_eq_relevance hdet hρ ⟨hr.1.le, hr.2.le⟩
      have hm := (isConvexIBLagrangianMaximizer_iff_eq_multiplier (f' := fun _ ↦ 1)
        (betaU := (u' r)⁻¹) hρ (eqOn_refl _ _) hu hr.1 hdf (hdu r hr) zero_lt_one
        hT hcomp (hrel.trans hfeq.symm)).mpr (one_div (u' r)).symm
      exact ⟨T, hm, hcomp, hrel⟩
  · have hβ' : betaU ∈ (fun x ↦ 1 / u' x) '' Ioo 0 (ibTargetInfo ρ) := by
      simpa only [one_div] using hβ
    simpa only [one_div] using deterministic_convexIBMultiplier_eq_iff hu hdu hr hβ'

/-- **Concavity vs. convexity of $f_{\mathrm{IB}}$ remark**: `ibFunctional ρ` is concave on
$[0, \infty)$, and on a deterministic unit-slope segment $(0, r_{\max})$ ($r_{\max} > 0$) the
constant slope $\beta(r) = 1$ is not injective while $\beta_u(r) = 1 / u'(r)$ is strictly
decreasing and injective for every `IsConvexIBMultiplier u`. -/
theorem ibCurve_concavity_vs_convexity_remark.{u, v} {α : Type u} {β : Type v}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {rMax : ℝ} (hrMax : 0 < rMax) {u u' : ℝ → ℝ} (hu : IsConvexIBMultiplier u)
    (hdu : ∀ r ∈ Ioo 0 rMax, HasDerivAt u (u' r) r) :
    ConcaveOn ℝ (Ici 0) (ibFunctional ρ) ∧
      ¬ InjOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 rMax) ∧
      StrictAntiOn (fun r ↦ 1 / u' r) (Ioo 0 rMax) ∧
      InjOn (fun r ↦ 1 / u' r) (Ioo 0 rMax) := by
  have hu'_mono : StrictMonoOn u' (Ioo 0 rMax) :=
    strictMonoOn_deriv_of_isConvexIBMultiplier hu (convex_Ioo 0 rMax) (fun _ hr ↦ hr.1.le) hdu
  have hanti : StrictAntiOn (fun r ↦ 1 / u' r) (Ioo 0 rMax) :=
    strictAntiOn_convexIBMultiplierMap (f' := fun _ ↦ 1) antitoneOn_const (fun _ _ ↦ zero_lt_one)
      hu'_mono fun r hr ↦ deriv_pos_of_isConvexIBMultiplier hu hr.1 (hdu r hr)
  refine ⟨concaveOn_ibFunctional ρ hρ, fun hinj ↦ ?_, hanti, hanti.injOn⟩
  have h1 : rMax / 3 ∈ Ioo 0 rMax := ⟨by linarith, by linarith⟩
  have h2 : 2 * rMax / 3 ∈ Ioo 0 rMax := ⟨by linarith, by linarith⟩
  linarith [hinj h1 h2 rfl]

end BijectiveMapping

/-! ### Zero-Multiplier Supremum, Multiplier Domain, and Universal Bounds -/

section MultiplierDomainAndBounds

universe u v

variable {α : Type u} {β : Type v}

/-- At $\beta_u = 0$, the convex IB Lagrangian reduces to `ibRelevance ρ T` ($I(T; Y)$). -/
@[simp, grind =]
theorem convexIBLagrangian_zero [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) (u : ℝ → ℝ) (T : MarkovEncoder.{u, v} α) :
    convexIBLagrangian ρ u T 0 = ibRelevance ρ T := by
  simp [convexIBLagrangian_def]

/-- **Unrestricted zero-multiplier supremum**: $\sup_{T \in \Delta} \mathcal{L}_{\mathrm{IB}, u}(T;
0) = I(X; Y)$, achieved by `idEncoder`. -/
theorem sSup_convexIBLagrangian_zero_unrestricted
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) (u : ℝ → ℝ) :
    sSup {y : ℝ | ∃ T : MarkovEncoder.{u, v} α, convexIBLagrangian ρ u T 0 = y} =
      ibTargetInfo ρ := by
  have hmem : ibTargetInfo ρ ∈
      {y : ℝ | ∃ T : MarkovEncoder.{u, v} α, convexIBLagrangian ρ u T 0 = y} :=
    ⟨idEncoder.{u, v}, by simp⟩
  have hbdd : BddAbove {y : ℝ | ∃ T : MarkovEncoder.{u, v} α, convexIBLagrangian ρ u T 0 = y} :=
    ⟨ibTargetInfo ρ, by rintro y ⟨T, rfl⟩; simpa using ibRelevance_le_ibTargetInfo hρ T⟩
  refine le_antisymm (csSup_le ⟨ibTargetInfo ρ, hmem⟩ ?_) (le_csSup hbdd hmem)
  rintro y ⟨T, rfl⟩; simpa using ibRelevance_le_ibTargetInfo hρ T

/-- When `idEncoder` is feasible, it globally maximizes $\mathcal{L}_{\mathrm{IB}, u}(\cdot; 0)$. -/
theorem isConvexIBLagrangianMaximizer_zero_idEncoder
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    (u : ℝ → ℝ) (hId : IsFeasibleEncoder ρ (idEncoder.{u, v})) :
    IsConvexIBLagrangianMaximizer ρ u 0 (idEncoder.{u, v}) :=
  ⟨hId, fun T' _ ↦ by simpa using ibRelevance_le_ibTargetInfo hρ T'⟩

/-- **Feasible zero-multiplier supremum**: when `idEncoder` is feasible,
$\sup_{T \in \Delta, I(X;T) < \infty} \mathcal{L}_{\mathrm{IB}, u}(T; 0) = I(X; Y)$. -/
theorem sSup_convexIBLagrangian_zero
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    (u : ℝ → ℝ) (hId : IsFeasibleEncoder ρ (idEncoder.{u, v})) :
    sSup {y : ℝ | ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ convexIBLagrangian ρ u T 0 = y} = ibTargetInfo ρ := by
  let S := {y : ℝ | ∃ T : MarkovEncoder.{u, v} α,
    IsFeasibleEncoder ρ T ∧ convexIBLagrangian ρ u T 0 = y}
  have hmem : ibTargetInfo ρ ∈ S := ⟨idEncoder.{u, v}, hId, by simp⟩
  have hbdd : BddAbove S :=
    ⟨ibTargetInfo ρ, by rintro y ⟨T, _, rfl⟩; simpa using ibRelevance_le_ibTargetInfo hρ T⟩
  refine le_antisymm (csSup_le ⟨ibTargetInfo ρ, hmem⟩ ?_) (le_csSup hbdd hmem)
  rintro y ⟨T, _, rfl⟩; simpa using ibRelevance_le_ibTargetInfo hρ T

/-- Canonical saturation compression rate $r_{\max} = \inf \{r \ge 0 : F_{\mathrm{IB},\max}(r) =
I(X; Y)\}$ (`cor:domain_conv_ib_lagrange`). -/
def ibRMax [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β)) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ibFunctional ρ r = ibTargetInfo ρ}

lemma ibRMax_def [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β)) :
    ibRMax ρ = sInf {r : ℝ | 0 ≤ r ∧ ibFunctional ρ r = ibTargetInfo ρ} := rfl

/-- Nonnegativity of the canonical saturation rate `ibRMax ρ`. -/
theorem ibRMax_nonneg [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β)) :
    0 ≤ ibRMax ρ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

/-- Whenever `ibFunctional ρ` attains $I(X; Y)$ at some finite rate, DPI gives $I(X; Y) \le
r_{\max}$. -/
theorem ibTargetInfo_le_ibRMax
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hne : {r : ℝ | 0 ≤ r ∧ ibFunctional ρ r = ibTargetInfo ρ}.Nonempty) :
    ibTargetInfo ρ ≤ ibRMax ρ :=
  le_csInf hne fun _ ⟨hr0, hfeq⟩ ↦ hfeq ▸ ibFunctional_le_self ρ hr0

/-- Under `IsDeterministicPair ρ f` with $I(X; Y) < \infty$, `ibRMax ρ = ibTargetInfo ρ`. -/
theorem ibRMax_eq_ibTargetInfo_of_isDeterministicPair
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {f : α → β}
    (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤) :
    ibRMax ρ = ibTargetInfo ρ := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  have hmem : ibTargetInfo ρ ∈ {r : ℝ | 0 ≤ r ∧ ibFunctional ρ r = ibTargetInfo ρ} :=
    ⟨ibTargetInfo_nonneg ρ, ibFunctional_eq_ibTargetInfo_of_isDeterministicPair hdet hρ le_rfl⟩
  exact le_antisymm (csInf_le ⟨0, fun _ hr ↦ hr.1⟩ hmem)
    (ibTargetInfo_le_ibRMax ⟨ibTargetInfo ρ, hmem⟩)

/-- **Saturation plateau above `ibRMax`** (Appendix E): if `ibFunctional ρ` attains $I(X; Y)$ at
some finite rate, then $F_{\mathrm{IB},\max}(r) = I(X; Y)$ for all $r > r_{\max}$. -/
theorem ibFunctional_eq_ibTargetInfo_of_gt_ibRMax
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    (hne : {r : ℝ | 0 ≤ r ∧ ibFunctional ρ r = ibTargetInfo ρ}.Nonempty)
    {r : ℝ} (hr : ibRMax ρ < r) :
    ibFunctional ρ r = ibTargetInfo ρ := by
  obtain ⟨r₀, ⟨hr₀_nonneg, hr₀_eq⟩, hr₀_lt⟩ := exists_lt_of_csInf_lt hne hr
  have hr0 : 0 ≤ r := hr₀_nonneg.trans hr₀_lt.le
  exact le_antisymm (ibFunctional_le_ibTargetInfo ρ hρ hr0)
    (hr₀_eq ▸ monotoneOn_ibFunctional ρ hρ hr₀_nonneg hr0 hr₀_lt.le)

/-- **Vanishing derivative on the saturation plateau** (Appendix E, `main.tex` L599): if
`ibFunctional ρ` attains $I(X; Y)$ at some finite rate, then `HasDerivAt (ibFunctional ρ) 0 r` for
every $r > r_{\max}$. -/
theorem hasDerivAt_ibFunctional_zero_of_gt_ibRMax
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    (hne : {r : ℝ | 0 ≤ r ∧ ibFunctional ρ r = ibTargetInfo ρ}.Nonempty)
    {r : ℝ} (hr : ibRMax ρ < r) :
    HasDerivAt (ibFunctional ρ) 0 r := by
  refine (hasDerivAt_const r (ibTargetInfo ρ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact ibFunctional_eq_ibTargetInfo_of_gt_ibRMax hρ hne hx

private lemma continuousOn_deriv_of_convexOn_Ici {g g' : ℝ → ℝ} (hg : ConvexOn ℝ (Ici 0) g)
    {rMax : ℝ} (hdg : ∀ r ∈ Ioo 0 rMax, HasDerivAt g (g' r) r) :
    ContinuousOn g' (Ioo 0 rMax) := by
  refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlim : Tendsto (slope g x) (𝓝[<] x) (𝓝 (g' x)) := by
      simpa [hasDerivWithinAt_iff_tendsto_slope] using (hdg x hx).hasDerivWithinAt (s := Iio x)
    obtain ⟨z, ⟨hz0, hzx⟩, haz⟩ :=
      (Eventually.and (Ioo_mem_nhdsLT hx.1) (hlim.eventually (Ioi_mem_nhds ha))).exists
    rw [slope_comm, slope_def_field] at haz
    have hcont : ContinuousAt (fun y ↦ (g y - g z) / (y - z)) x :=
      ((hdg x hx).continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_pos.mpr hzx).ne'
    filter_upwards [Ioo_mem_nhds hzx hx.2, hcont.eventually (Ioi_mem_nhds haz)] with y hy hay
    have hy_mem : y ∈ Ioo 0 rMax := ⟨hz0.trans hy.1, hy.2⟩
    have hsl := hg.slope_le_of_hasDerivAt hz0.le hy_mem.1.le hy.1 (hdg y hy_mem)
    rw [slope_def_field] at hsl
    exact lt_of_lt_of_le hay hsl
  · have hlim : Tendsto (slope g x) (𝓝[>] x) (𝓝 (g' x)) := by
      simpa [hasDerivWithinAt_iff_tendsto_slope] using (hdg x hx).hasDerivWithinAt (s := Ioi x)
    obtain ⟨w, ⟨hxw, hwr⟩, hwb⟩ :=
      (Eventually.and (Ioo_mem_nhdsGT hx.2) (hlim.eventually (Iio_mem_nhds hb))).exists
    rw [slope_def_field] at hwb
    have hcont : ContinuousAt (fun y ↦ (g w - g y) / (w - y)) x :=
      (continuousAt_const.sub (hdg x hx).continuousAt).div
        (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hxw).ne'
    filter_upwards [Ioo_mem_nhds hx.1 hxw, hcont.eventually (Iio_mem_nhds hwb)] with y hy hyb
    have hy_mem : y ∈ Ioo 0 rMax := ⟨hy.1, hy.2.trans hwr⟩
    have hsl := hg.le_slope_of_hasDerivAt hy.1.le (hx.1.trans hxw).le hy.2 (hdg y hy_mem)
    rw [slope_def_field] at hsl
    exact lt_of_le_of_lt hsl hyb

private lemma closure_and_insert_of_eq_Ioo {s : Set ℝ} {a b : ℝ} (hlt : a < b) (hs : s = Ioo a b) :
    closure s = Icc a b ∧ insert a (insert b s) = Icc a b := by
  rw [hs, closure_Ioo hlt.ne]
  refine ⟨rfl, Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · rcases hx with rfl | rfl | hx'
    · exact ⟨le_rfl, hlt.le⟩
    · exact ⟨hlt.le, le_rfl⟩
    · exact ⟨hx'.1.le, hx'.2.le⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | h1
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hx.2 with rfl | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- **Multiplier image via Intermediate Value Theorem**: if $\beta_u$ is continuous and strictly
decreasing on $(0, r_{\max})$ ($r_{\max} > 0$) with limits $\beta_{u,\max}$ at $0^+$ and
$\beta_{u,\min}$ at $r_{\max}^-$, then $\beta_{u,\min} < \beta_{u,\max}$ and
$\beta_u((0, r_{\max})) = (\beta_{u,\min}, \beta_{u,\max})$. -/
theorem image_convexIBMultiplier_eq_Ioo {βMap : ℝ → ℝ} {rMax betaUMin betaUMax : ℝ}
    (hrMax : 0 < rMax) (hCont : ContinuousOn βMap (Ioo 0 rMax))
    (hAnti : StrictAntiOn βMap (Ioo 0 rMax))
    (hLimMax : Tendsto βMap (𝓝[>] 0) (𝓝 betaUMax))
    (hLimMin : Tendsto βMap (𝓝[<] rMax) (𝓝 betaUMin)) :
    betaUMin < betaUMax ∧ βMap '' Ioo 0 rMax = Ioo betaUMin betaUMax := by
  have h_in_Ioo : ∀ r ∈ Ioo 0 rMax, βMap r ∈ Ioo betaUMin betaUMax := fun r hr ↦ by
    have hr₁_mem : r / 2 ∈ Ioo 0 rMax := ⟨half_pos hr.1, (half_lt_self hr.1).trans hr.2⟩
    have hr₂_mem : (r + rMax) / 2 ∈ Ioo 0 rMax := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hle_top : βMap (r / 2) ≤ betaUMax := by
      refine ge_of_tendsto hLimMax ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr.1)] with t ht
      exact (hAnti ⟨ht.1, ht.2.trans hr₁_mem.2⟩ hr₁_mem ht.2).le
    have hge_bot : betaUMin ≤ βMap ((r + rMax) / 2) := by
      refine le_of_tendsto hLimMin ?_
      filter_upwards [Ioo_mem_nhdsLT hr₂_mem.2] with t ht
      exact (hAnti hr₂_mem ⟨hr₂_mem.1.trans ht.1, ht.2⟩ ht.1).le
    exact ⟨hge_bot.trans_lt (hAnti hr hr₂_mem (by linarith [hr.2])),
      (hAnti hr₁_mem hr (half_lt_self hr.1)).trans_le hle_top⟩
  have hmid : rMax / 2 ∈ Ioo 0 rMax := ⟨half_pos hrMax, half_lt_self hrMax⟩
  refine ⟨(h_in_Ioo _ hmid).1.trans (h_in_Ioo _ hmid).2,
    Subset.antisymm (by rintro _ ⟨r, hr, rfl⟩; exact h_in_Ioo r hr) ?_⟩
  exact @IsPreconnected.intermediate_value_Ioo _ _ _ _ _ _ _ isPreconnected_Ioo _ _
    (right_nhdsWithin_Ioo_neBot hrMax) (left_nhdsWithin_Ioo_neBot hrMax)
    inf_le_right inf_le_right _ hCont _ _
    (hLimMin.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self))
    (hLimMax.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self))

/-- **Closed multiplier domain**: taking the closure of (or adjoining $\beta_{u,\min},
\beta_{u,\max}$ to) $\beta_u((0, r_{\max}))$ yields $[\beta_{u,\min}, \beta_{u,\max}]$. -/
theorem closure_image_convexIBMultiplier_eq_Icc {βMap : ℝ → ℝ} {rMax betaUMin betaUMax : ℝ}
    (hrMax : 0 < rMax) (hCont : ContinuousOn βMap (Ioo 0 rMax))
    (hAnti : StrictAntiOn βMap (Ioo 0 rMax))
    (hLimMax : Tendsto βMap (𝓝[>] 0) (𝓝 betaUMax))
    (hLimMin : Tendsto βMap (𝓝[<] rMax) (𝓝 betaUMin)) :
    closure (βMap '' Ioo 0 rMax) = Icc betaUMin betaUMax ∧
      insert betaUMin (insert betaUMax (βMap '' Ioo 0 rMax)) = Icc betaUMin betaUMax := by
  obtain ⟨hlt, himg⟩ := image_convexIBMultiplier_eq_Ioo hrMax hCont hAnti hLimMax hLimMin
  exact closure_and_insert_of_eq_Ioo hlt himg

/-- **Corollary 2 (`cor:domain_conv_ib_lagrange`) — Open multiplier range on `ibFunctional`**:
for $\rho$ with $I(X; Y) < \infty$ and `IsConvexIBMultiplier u`, on $(0, r_{\max})$ ($r_{\max} > 0$)
where `ibFunctional ρ` has positive derivative $f'$ and $u$ has derivative $u'$ with limits
$\beta_{u,\max}$ at $0^+$ and $\beta_{u,\min}$ at $r_{\max}^-$, the multiplier image equals
$(\beta_{u,\min}, \beta_{u,\max})$ and every $\beta_u \in (\beta_{u,\min}, \beta_{u,\max})$
corresponds to a unique rate $r \in (0, r_{\max})$ on `ibCurve ρ`. -/
theorem ibFunctional_convexIBMultiplier_range_eq_Ioo
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {f' u u' : ℝ → ℝ} (hu : IsConvexIBMultiplier u) {rMax betaUMin betaUMax : ℝ}
    (hrMax : 0 < rMax) (hdf : ∀ r ∈ Ioo 0 rMax, HasDerivAt (ibFunctional ρ) (f' r) r)
    (hf'_pos : ∀ r ∈ Ioo 0 rMax, 0 < f' r) (hdu : ∀ r ∈ Ioo 0 rMax, HasDerivAt u (u' r) r)
    (hLimMax : Tendsto (convexIBMultiplierMap f' u') (𝓝[>] 0) (𝓝 betaUMax))
    (hLimMin : Tendsto (convexIBMultiplierMap f' u') (𝓝[<] rMax) (𝓝 betaUMin)) :
    betaUMin < betaUMax ∧
      convexIBMultiplierMap f' u' '' Ioo 0 rMax = Ioo betaUMin betaUMax ∧
      ∀ betaU ∈ Ioo betaUMin betaUMax,
        ∃! r : ℝ, r ∈ Ioo 0 rMax ∧ (r, ibFunctional ρ r) ∈ ibCurve ρ ∧
          convexIBMultiplierMap f' u' r = betaU := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  have hf'_cont : ContinuousOn f' (Ioo 0 rMax) := by
    simpa using (continuousOn_deriv_of_convexOn_Ici (concaveOn_ibFunctional ρ hρ).neg
      fun r hr ↦ (hdf r hr).neg).neg
  have hCont : ContinuousOn (convexIBMultiplierMap f' u') (Ioo 0 rMax) :=
    hf'_cont.div (continuousOn_deriv_of_convexOn_Ici hu.convexOn hdu)
      fun r hr ↦ (deriv_pos_of_isConvexIBMultiplier hu hr.1 (hdu r hr)).ne'
  have hAnti :=
    strictAntiOn_ibFunctional_convexIBMultiplier hρ hu Ioo_subset_Ioi_self hdf hf'_pos hdu
  obtain ⟨hlt, himg⟩ := image_convexIBMultiplier_eq_Ioo hrMax hCont hAnti hLimMax hLimMin
  refine ⟨hlt, himg, fun betaU hβ ↦ ?_⟩
  rw [← himg] at hβ
  obtain ⟨r, hr, rfl⟩ := hβ
  exact ⟨r, ⟨hr, ⟨hr.1.le, rfl⟩, rfl⟩, fun r' ⟨hr', _, heq⟩ ↦ hAnti.injOn hr' hr heq⟩

/-- **Corollary 2 (`cor:domain_conv_ib_lagrange`) — Closed multiplier domain $B_u$**:
under the hypotheses of `ibFunctional_convexIBMultiplier_range_eq_Ioo`, taking the closure of (or
adjoining $\beta_{u,\min}, \beta_{u,\max}$ to) $\beta_u((0, r_{\max}))$ yields
$[\beta_{u,\min}, \beta_{u,\max}]$. -/
theorem closure_ibFunctional_convexIBMultiplier_range_eq_Icc
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {f' u u' : ℝ → ℝ} (hu : IsConvexIBMultiplier u) {rMax betaUMin betaUMax : ℝ}
    (hrMax : 0 < rMax) (hdf : ∀ r ∈ Ioo 0 rMax, HasDerivAt (ibFunctional ρ) (f' r) r)
    (hf'_pos : ∀ r ∈ Ioo 0 rMax, 0 < f' r) (hdu : ∀ r ∈ Ioo 0 rMax, HasDerivAt u (u' r) r)
    (hLimMax : Tendsto (convexIBMultiplierMap f' u') (𝓝[>] 0) (𝓝 betaUMax))
    (hLimMin : Tendsto (convexIBMultiplierMap f' u') (𝓝[<] rMax) (𝓝 betaUMin)) :
    closure (convexIBMultiplierMap f' u' '' Ioo 0 rMax) = Icc betaUMin betaUMax ∧
      insert betaUMin (insert betaUMax (convexIBMultiplierMap f' u' '' Ioo 0 rMax)) =
        Icc betaUMin betaUMax := by
  obtain ⟨hlt, himg, _⟩ :=
    ibFunctional_convexIBMultiplier_range_eq_Ioo hρ hu hrMax hdf hf'_pos hdu hLimMax hLimMin
  exact closure_and_insert_of_eq_Ioo hlt himg

/-- Canonical critical IB threshold $\beta_0(\rho) = \inf_{T \in \Delta, I(T; Y) > 0}
I(X; T) / I(T; Y)$ (defaulting to $1$ when no feasible encoder has positive relevance), matching
Wu et al.'s inverse maximum Pareto-frontier slope (`cor:bound_domain`). -/
def ibCriticalBeta0 [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β)) : ℝ :=
  by classical exact (
    if ∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧ 0 < ibRelevance ρ T then
      sInf {q : ℝ | ∃ T : MarkovEncoder.{u, v} α,
        IsFeasibleEncoder ρ T ∧ 0 < ibRelevance ρ T ∧ q = ibCompression ρ T / ibRelevance ρ T}
    else 1)

lemma ibCriticalBeta0_def [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β)) :
    ibCriticalBeta0 ρ =
      (by classical exact (
        if ∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧ 0 < ibRelevance ρ T then
          sInf {q : ℝ | ∃ T : MarkovEncoder.{u, v} α,
            IsFeasibleEncoder ρ T ∧ 0 < ibRelevance ρ T ∧
              q = ibCompression ρ T / ibRelevance ρ T}
        else 1)) := rfl

private lemma ibCriticalBeta0_le_div [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure (α × β)} {T : MarkovEncoder.{u, v} α}
    (hT : IsFeasibleEncoder ρ T) (hpos : 0 < ibRelevance ρ T) :
    ibCriticalBeta0 ρ ≤ ibCompression ρ T / ibRelevance ρ T := by
  rw [ibCriticalBeta0_def]
  split_ifs with hex
  · refine csInf_le ⟨0, ?_⟩ ⟨T, hT, hpos, rfl⟩
    rintro _ ⟨T', _, hpos', rfl⟩
    exact div_nonneg (ibCompression_nonneg ρ T') hpos'.le
  · exact (hex ⟨T, hT, hpos⟩).elim

/-- By the Data Processing Inequality ($I(T; Y) \le I(X; T)$), $1 \le \beta_0(\rho)$ holds
unconditionally. -/
theorem one_le_ibCriticalBeta0
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    1 ≤ ibCriticalBeta0 ρ := by
  rw [ibCriticalBeta0_def]
  split_ifs with h
  · obtain ⟨T₀, hT₀, hpos₀⟩ := h
    refine le_csInf ⟨_, T₀, hT₀, hpos₀, rfl⟩ ?_
    rintro _ ⟨T, hT, hpos, rfl⟩
    exact (one_le_div hpos).mpr (ibRelevance_le_ibCompression hT)
  · exact le_rfl

/-- In any non-trivial deterministic scenario (`IsDeterministicPair ρ f` with
$0 < I(X; Y) < \infty$), `ibCriticalBeta0 ρ = 1` (`main.tex` L638). -/
theorem ibCriticalBeta0_eq_one_of_isDeterministicPair
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {f : α → β}
    (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤) (hpos : 0 < ibTargetInfo ρ) :
    ibCriticalBeta0 ρ = 1 := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  refine le_antisymm ?_ (one_le_ibCriticalBeta0 ρ)
  have hle := ibCriticalBeta0_le_div (isFeasibleEncoder_detTargetEncoder hdet hρ)
    (by rwa [ibRelevance_detTargetEncoder hdet])
  rwa [ibCompression_detTargetEncoder hdet, ibRelevance_detTargetEncoder hdet,
    div_self hpos.ne'] at hle

/-- **Linear Pareto-frontier bound via `ibCriticalBeta0`**: for all $r \ge 0$,
$F_{\mathrm{IB},\max}(r) \le \beta_0(\rho)^{-1} r$. -/
theorem ibFunctional_le_inv_ibCriticalBeta0_mul
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 ≤ r) :
    ibFunctional ρ r ≤ (ibCriticalBeta0 ρ)⁻¹ * r := by
  have hβ0_pos : 0 < ibCriticalBeta0 ρ := zero_lt_one.trans_le (one_le_ibCriticalBeta0 ρ)
  rw [ibFunctional_def]
  refine csSup_le (ibFeasibleRelevanceSet_nonempty ρ hr) ?_
  rintro _ ⟨T, hT, hcomp, rfl⟩
  rcases eq_or_lt_of_le (ibRelevance_nonneg ρ T) with hrel0 | hrel_pos
  · rw [← hrel0]; exact mul_nonneg (inv_nonneg.mpr hβ0_pos.le) hr
  · have hmul : ibCriticalBeta0 ρ * ibRelevance ρ T ≤ r :=
      ((le_div_iff₀ hrel_pos).mp (ibCriticalBeta0_le_div hT hrel_pos)).trans hcomp
    calc ibRelevance ρ T
        = (ibCriticalBeta0 ρ)⁻¹ * (ibCriticalBeta0 ρ * ibRelevance ρ T) := by
            rw [inv_mul_cancel_left₀ hβ0_pos.ne']
      _ ≤ (ibCriticalBeta0 ρ)⁻¹ * r :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hβ0_pos.le)

/-- Tight upper bound $\beta_{u,\mathrm{top}} = \beta_0^{-1} / u'_0$ for the multiplier domain. -/
def convexIBMultiplierTop (beta0 u'Zero : ℝ) : ℝ :=
  beta0⁻¹ / u'Zero

lemma convexIBMultiplierTop_def (beta0 u'Zero : ℝ) :
    convexIBMultiplierTop beta0 u'Zero = beta0⁻¹ / u'Zero := rfl

/-- Universal upper bound $\beta_{u,\mathrm{top}}^+ = 1 / u'_0$ for the multiplier domain. -/
def convexIBMultiplierTopPlus (u'Zero : ℝ) : ℝ :=
  1 / u'Zero

lemma convexIBMultiplierTopPlus_def (u'Zero : ℝ) :
    convexIBMultiplierTopPlus u'Zero = 1 / u'Zero := rfl

/-- **General slope-ratio domain enclosure**: if $0 \le \beta_{\min} \le f'(r) \le \beta_{\max}$ on
$(0, r_{\max})$ and $u'$ is monotone on $(0, r_{\max})$ with limits $u'_0 > 0$ at $0^+$ and
$u'_{\max}$ at $r_{\max}^-$, then
$[\beta_{u,\min}, \beta_{u,\max}] \subseteq [\beta_{\min} / u'_{\max}, \beta_{\max} / u'_0]$. -/
theorem convexIBMultiplier_domain_subset_Icc {f' u' : ℝ → ℝ}
    {rMax betaMin betaMax u'Zero u'Max betaUMin betaUMax : ℝ}
    (hrMax : 0 < rMax) (hβMin0 : 0 ≤ betaMin)
    (hf'_bounds : ∀ r ∈ Ioo 0 rMax, betaMin ≤ f' r ∧ f' r ≤ betaMax)
    (hu'_mono : MonotoneOn u' (Ioo 0 rMax))
    (hu'_lim0 : Tendsto u' (𝓝[>] 0) (𝓝 u'Zero)) (hu'0_pos : 0 < u'Zero)
    (hu'_limMax : Tendsto u' (𝓝[<] rMax) (𝓝 u'Max))
    (hLimMax : Tendsto (convexIBMultiplierMap f' u') (𝓝[>] 0) (𝓝 betaUMax))
    (hLimMin : Tendsto (convexIBMultiplierMap f' u') (𝓝[<] rMax) (𝓝 betaUMin)) :
    Icc betaUMin betaUMax ⊆ Icc (betaMin / u'Max) (betaMax / u'Zero) := by
  have hu'_ge : ∀ r ∈ Ioo 0 rMax, u'Zero ≤ u' r := fun r hr ↦ by
    refine le_of_tendsto hu'_lim0 ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
    exact hu'_mono ⟨ht.1, ht.2.trans hr.2⟩ hr ht.2.le
  have hu'_le : ∀ r ∈ Ioo 0 rMax, u' r ≤ u'Max := fun r hr ↦ by
    refine ge_of_tendsto hu'_limMax ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht
    exact hu'_mono hr ⟨hr.1.trans ht.1, ht.2⟩ ht.1.le
  have hmin_ge : betaMin / u'Max ≤ betaUMin := by
    refine ge_of_tendsto hLimMin ?_
    filter_upwards [Ioo_mem_nhdsLT hrMax] with r hr
    rw [convexIBMultiplierMap_apply]
    have hu'_pos : 0 < u' r := hu'0_pos.trans_le (hu'_ge r hr)
    exact (div_le_div_of_nonneg_left hβMin0 hu'_pos (hu'_le r hr)).trans
      (div_le_div_of_nonneg_right (hf'_bounds r hr).1 hu'_pos.le)
  have hmax_le : betaUMax ≤ betaMax / u'Zero := by
    refine le_of_tendsto hLimMax ?_
    filter_upwards [Ioo_mem_nhdsGT hrMax] with r hr
    exact (div_le_div_of_nonneg_left (hβMin0.trans (hf'_bounds r hr).1) hu'0_pos
      (hu'_ge r hr)).trans (div_le_div_of_nonneg_right (hf'_bounds r hr).2 hu'0_pos.le)
  exact Icc_subset_Icc hmin_ge hmax_le

/-- **Data Processing Inequality slope bounds on `ibFunctional`**: if $f$ agrees with
`ibFunctional ρ` on $[0, \infty)$ and has derivative $f'(r)$ at $r > 0$, then
$0 \le f'(r) \le 1$. -/
theorem ibFunctional_deriv_mem_Icc
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {f : ℝ → ℝ} (hf_eq : EqOn f (ibFunctional ρ) (Ici 0)) {r f'r : ℝ} (hr : 0 < r)
    (hdf : HasDerivAt f f'r r) :
    0 ≤ f'r ∧ f'r ≤ 1 := by
  have hf_mono : MonotoneOn f (Ici 0) := (monotoneOn_ibFunctional ρ hρ).congr hf_eq.symm
  have hf_conc : ConcaveOn ℝ (Ici 0) f := (concaveOn_ibFunctional ρ hρ).congr hf_eq.symm
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (slope f r) (𝓝[>] r) (𝓝 f'r) := by
      simpa [hasDerivWithinAt_iff_tendsto_slope] using hdf.hasDerivWithinAt (s := Ioi r)
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hf_mono hr.le (hr.trans ht).le ht.le)) (sub_pos.mpr ht).le
  · have hsl := hf_conc.le_slope_of_hasDerivAt (le_rfl : (0 : ℝ) ∈ Ici 0) hr.le hr hdf
    have hf0 : f 0 = 0 := by rw [hf_eq (le_rfl : (0 : ℝ) ∈ Ici 0), ibFunctional_zero ρ hρ]
    have hfr : f r ≤ r := by rw [hf_eq hr.le]; exact ibFunctional_le_self ρ hr.le
    rw [slope_def_field, hf0, sub_zero, sub_zero] at hsl
    exact hsl.trans ((div_le_one hr).mpr hfr)

/-- **Tightened slope bound on `ibFunctional` via `ibCriticalBeta0`** (Appendix F, `main.tex`
L638): at any $r > 0$ where `ibFunctional ρ` has derivative $f'(r)$,
$0 \le f'(r) \le \beta_0(\rho)^{-1}$. -/
theorem ibFunctional_deriv_le_inv_ibCriticalBeta0
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {r f'r : ℝ} (hr : 0 < r) (hdf : HasDerivAt (ibFunctional ρ) f'r r) :
    0 ≤ f'r ∧ f'r ≤ (ibCriticalBeta0 ρ)⁻¹ := by
  have : Nonempty α := nonempty_left_of_isProbabilityMeasure ρ
  refine ⟨(ibFunctional_deriv_mem_Icc hρ (eqOn_refl _ _) hr hdf).1, ?_⟩
  have hsl := (concaveOn_ibFunctional ρ hρ).le_slope_of_hasDerivAt
    (le_rfl : (0 : ℝ) ∈ Ici 0) hr.le hr hdf
  rw [slope_def_field, ibFunctional_zero ρ hρ, sub_zero, sub_zero] at hsl
  exact hsl.trans ((div_le_iff₀ hr).mpr (ibFunctional_le_inv_ibCriticalBeta0_mul ρ hr.le))

/-- **Universal multiplier domain bounds**: when $0 \le f'(r) \le \beta_0^{-1}$ on $(0, r_{\max})$
($\beta_0 \ge 1$) and $u'$ is monotone on $(0, r_{\max})$ with $\lim_{r \to 0^+} u'(r) = u'_0 > 0$,
$[\beta_{u,\min}, \beta_{u,\max}] \subseteq [0, \beta_{u,\mathrm{top}}] \subseteq
[0, \beta_{u,\mathrm{top}}^+]$. -/
theorem convexIBMultiplier_domain_bounds {f' u' : ℝ → ℝ}
    {rMax beta0 u'Zero betaUMin betaUMax : ℝ}
    (hrMax : 0 < rMax) (hβ0 : 1 ≤ beta0)
    (hf'_bounds : ∀ r ∈ Ioo 0 rMax, 0 ≤ f' r ∧ f' r ≤ beta0⁻¹)
    (hu'_mono : MonotoneOn u' (Ioo 0 rMax))
    (hu'_lim0 : Tendsto u' (𝓝[>] 0) (𝓝 u'Zero)) (hu'0_pos : 0 < u'Zero)
    (hLimMax : Tendsto (convexIBMultiplierMap f' u') (𝓝[>] 0) (𝓝 betaUMax))
    (hLimMin : Tendsto (convexIBMultiplierMap f' u') (𝓝[<] rMax) (𝓝 betaUMin)) :
    Icc betaUMin betaUMax ⊆ Icc 0 (convexIBMultiplierTop beta0 u'Zero) ∧
      Icc 0 (convexIBMultiplierTop beta0 u'Zero) ⊆ Icc 0 (convexIBMultiplierTopPlus u'Zero) := by
  have hu'_ge : ∀ r ∈ Ioo 0 rMax, u'Zero ≤ u' r := fun r hr ↦ by
    refine le_of_tendsto hu'_lim0 ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
    exact hu'_mono ⟨ht.1, ht.2.trans hr.2⟩ hr ht.2.le
  have hmin0 : 0 ≤ betaUMin := by
    refine ge_of_tendsto hLimMin ?_
    filter_upwards [Ioo_mem_nhdsLT hrMax] with r hr
    exact div_nonneg (hf'_bounds r hr).1 (hu'0_pos.trans_le (hu'_ge r hr)).le
  have hmax_top : betaUMax ≤ convexIBMultiplierTop beta0 u'Zero := by
    rw [convexIBMultiplierTop_def]
    refine le_of_tendsto hLimMax ?_
    filter_upwards [Ioo_mem_nhdsGT hrMax] with r hr
    exact (div_le_div_of_nonneg_left (hf'_bounds r hr).1 hu'0_pos (hu'_ge r hr)).trans
      (div_le_div_of_nonneg_right (hf'_bounds r hr).2 hu'0_pos.le)
  have htop_le : convexIBMultiplierTop beta0 u'Zero ≤ convexIBMultiplierTopPlus u'Zero := by
    rw [convexIBMultiplierTop_def, convexIBMultiplierTopPlus_def]
    exact div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ hβ0) hu'0_pos.le
  exact ⟨Icc_subset_Icc hmin0 hmax_top, Icc_subset_Icc le_rfl htop_le⟩

/-- **Corollary 3 (`cor:bound_domain`) — Universal multiplier domain bounds on `ibFunctional`**:
for $\rho$ with $I(X; Y) < \infty$ and `IsConvexIBMultiplier u` with derivative $u'$ on
$(0, r_{\max})$ ($r_{\max} > 0$) satisfying $\lim_{r \to 0^+} u'(r) = u'_0 > 0$,
$[\beta_{u,\min}, \beta_{u,\max}] \subseteq [0, \beta_{u,\mathrm{top}}] \subseteq
[0, \beta_{u,\mathrm{top}}^+]$ where $\beta_{u,\mathrm{top}} = \beta_0(\rho)^{-1} / u'_0$. -/
theorem ibFunctional_convexIBMultiplier_domain_bounds
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {f' u u' : ℝ → ℝ} (hu : IsConvexIBMultiplier u)
    {rMax u'Zero betaUMin betaUMax : ℝ} (hrMax : 0 < rMax)
    (hdf : ∀ r ∈ Ioo 0 rMax, HasDerivAt (ibFunctional ρ) (f' r) r)
    (hdu : ∀ r ∈ Ioo 0 rMax, HasDerivAt u (u' r) r)
    (hu'_lim0 : Tendsto u' (𝓝[>] 0) (𝓝 u'Zero)) (hu'0_pos : 0 < u'Zero)
    (hLimMax : Tendsto (convexIBMultiplierMap f' u') (𝓝[>] 0) (𝓝 betaUMax))
    (hLimMin : Tendsto (convexIBMultiplierMap f' u') (𝓝[<] rMax) (𝓝 betaUMin)) :
    Icc betaUMin betaUMax ⊆ Icc 0 (convexIBMultiplierTop (ibCriticalBeta0 ρ) u'Zero) ∧
      Icc 0 (convexIBMultiplierTop (ibCriticalBeta0 ρ) u'Zero) ⊆
        Icc 0 (convexIBMultiplierTopPlus u'Zero) :=
  convexIBMultiplier_domain_bounds hrMax (one_le_ibCriticalBeta0 ρ)
    (fun r hr ↦ ibFunctional_deriv_le_inv_ibCriticalBeta0 hρ hr.1 (hdf r hr))
    (strictMonoOn_deriv_of_isConvexIBMultiplier hu (convex_Ioo 0 rMax)
      (fun _ hr ↦ hr.1.le) hdu).monotoneOn
    hu'_lim0 hu'0_pos hLimMax hLimMin

end MultiplierDomainAndBounds

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness** on `diagonalBoolMeasure` ($I(X; Y) = \log 2 > 0$) with
$u(r) = r^2 + r$: $u$ satisfies `IsConvexIBMultiplier u`, the stochastic midpoint encoder
$T_{1/2}$ achieves $(\frac{1}{2}\log 2, \frac{1}{2}\log 2)$ and uniquely maximizes
$\mathcal{L}_{\mathrm{IB}, u}$ at $\beta_u = (\log 2 + 1)^{-1}$, and the multiplier range on
$(0, \log 2)$ is $((2 \log 2 + 1)^{-1}, 1)$ with $[(2 \log 2 + 1)^{-1}, 1] \subseteq [0, 1]$. -/
theorem convexIB_diagonalBool_midpoint_witness :
    let u : ℝ → ℝ := fun r ↦ r ^ 2 + r
    let u' : ℝ → ℝ := fun r ↦ 2 * r + 1
    let rMax : ℝ := Real.log 2
    let T_half : MarkovEncoder.{0, 0} Bool :=
      mixEncoder (a := 1 / 2) (b := 1 / 2) (by norm_num)
        (constEncoder (ULift Unit) ⟨()⟩) (idEncoder.{0, 0})
    IsConvexIBMultiplier u ∧
      ibCompression diagonalBoolMeasure T_half = rMax / 2 ∧
      ibRelevance diagonalBoolMeasure T_half = rMax / 2 ∧
      (∃! betaU : ℝ, 0 ≤ betaU ∧
        IsConvexIBLagrangianMaximizer diagonalBoolMeasure u betaU T_half) ∧
      (fun r ↦ 1 / u' r) '' Ioo 0 rMax = Ioo (1 / (2 * rMax + 1)) 1 ∧
      Icc (1 / (2 * rMax + 1)) 1 ⊆ Icc 0 (convexIBMultiplierTopPlus 1) := by
  intro u u' rMax T_half
  have hdet := isDeterministicPair_diagonalBoolMeasure
  obtain ⟨_, hpos_ti, hti, _, _⟩ := binaryChannelPairLaw_nondegenerate
  have hrMax_pos : 0 < rMax := by simpa [rMax, hti] using hpos_ti
  have hfin : mutualInfo diagonalBoolMeasure ≠ ⊤ := by
    rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top
  have hdu : ∀ r : ℝ, HasDerivAt u (u' r) r := fun r ↦ by
    dsimp only [u, u']; convert (hasDerivAt_pow 2 r).fun_add (hasDerivAt_id' r) using 1; ring
  have hu_mult : IsConvexIBMultiplier u := by
    have hderiv_mono : StrictMonoOn (deriv u) (interior (Ici (0 : ℝ))) := fun x _ y _ hxy ↦ by
      rw [(hdu x).deriv, (hdu y).deriv]; dsimp only [u']; linarith
    refine ⟨fun x hx y _ hxy ↦ ?_,
      hderiv_mono.strictConvexOn_of_deriv (convex_Ici 0)
        (fun r _ ↦ (hdu r).continuousAt.continuousWithinAt)⟩
    have hx0 : 0 ≤ x := hx; dsimp only [u]; nlinarith
  have hhalf_mem : rMax / 2 ∈ Ioo 0 (ibTargetInfo diagonalBoolMeasure) :=
    ⟨half_pos hrMax_pos, by simpa [rMax, hti] using half_lt_self hrMax_pos⟩
  have hdf_half := hasDerivAt_ibFunctional_one_of_isDeterministicPair hdet hfin hhalf_mem
  have hId_comp : ibCompression diagonalBoolMeasure (idEncoder.{0, 0}) = rMax :=
    (ibCompression_detTargetEncoder hdet).trans hti
  obtain ⟨hThalf_feas, hThalf_comp_raw⟩ := ibCompression_mixEncoder diagonalBoolMeasure
    (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (isFeasibleEncoder_constEncoder diagonalBoolMeasure (ULift Unit) ⟨()⟩)
    isFeasibleEncoder_idEncoder_diagonalBoolMeasure
  have hThalf_comp : ibCompression diagonalBoolMeasure T_half = rMax / 2 := by
    dsimp only [T_half]
    rw [hThalf_comp_raw, ibCompression_constEncoder, hId_comp]; norm_num; ring
  have hThalf_rel : ibRelevance diagonalBoolMeasure T_half = rMax / 2 := by
    dsimp only [T_half]
    rw [ibRelevance_mixEncoder diagonalBoolMeasure (by norm_num) hfin,
      ibRelevance_constEncoder, ibRelevance_idEncoder, hti]
    dsimp only [rMax]; norm_num; ring
  have hf_half := ibFunctional_eq_self_of_isDeterministicPair hdet hfin
    ⟨hhalf_mem.1.le, hhalf_mem.2.le⟩
  have hexistsU := existsUnique_nonneg_multiplier_of_achieves hfin
    (f := ibFunctional diagonalBoolMeasure) (f' := fun _ ↦ 1) (eqOn_refl _ _) hu_mult
    (half_pos hrMax_pos) hdf_half (hdu (rMax / 2)) zero_lt_one hThalf_feas hThalf_comp
    (hThalf_rel.trans hf_half.symm)
  have hlim_max : Tendsto (convexIBMultiplierMap (fun _ ↦ 1) u') (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (convexIBMultiplierMap (fun _ ↦ 1) u') 0 :=
      continuousAt_const.div (by dsimp [u']; fun_prop) (by dsimp [u']; norm_num)
    rw [show (𝓝 (1 : ℝ)) = 𝓝 (convexIBMultiplierMap (fun _ ↦ 1) u' 0) by simp [u']]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_min : Tendsto (convexIBMultiplierMap (fun _ ↦ 1) u') (𝓝[<] rMax)
      (𝓝 (1 / (2 * rMax + 1))) := by
    have hc : ContinuousAt (convexIBMultiplierMap (fun _ ↦ 1) u') rMax :=
      continuousAt_const.div (by dsimp [u']; fun_prop) (by dsimp [u']; linarith)
    rw [show (𝓝 (1 / (2 * rMax + 1))) = 𝓝 (convexIBMultiplierMap (fun _ ↦ 1) u' rMax) by simp [u']]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hu'_lim0 : Tendsto u' (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt u' 0 := by dsimp [u']; fun_prop
    rw [show (𝓝 (1 : ℝ)) = 𝓝 (u' 0) by simp [u']]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdf_on : ∀ r ∈ Ioo 0 rMax, HasDerivAt (ibFunctional diagonalBoolMeasure) 1 r :=
    fun r hr ↦ hasDerivAt_ibFunctional_one_of_isDeterministicPair hdet hfin
      ⟨hr.1, by simpa [rMax, hti] using hr.2⟩
  have himg := (ibFunctional_convexIBMultiplier_range_eq_Ioo (f' := fun _ ↦ 1) hfin hu_mult
    hrMax_pos hdf_on (fun _ _ ↦ zero_lt_one) (fun r _ ↦ hdu r) hlim_max hlim_min).2.1
  have hbnds := ibFunctional_convexIBMultiplier_domain_bounds (f' := fun _ ↦ 1) hfin hu_mult
    hrMax_pos hdf_on (fun r _ ↦ hdu r) hu'_lim0 zero_lt_one hlim_max hlim_min
  exact ⟨hu_mult, hThalf_comp, hThalf_rel, hexistsU, himg, hbnds.1.trans hbnds.2⟩

end NonVacuityWitness

end Papers.arxiv_1911_11000

end
