module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidyn Kassymov, Michael Ruzhansky,
   Durvudkhan Suragan, "Reverse integral Hardy inequality on metric measure spaces",
   arXiv:1911.11187 (v1), https://arxiv.org/abs/1911.11187. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Metric Measure Polar Decomposition and Reverse Hardy Operators

Core definitions and foundational properties for the metric measure space framework of
Aidyn Kassymov, Michael Ruzhansky, and Durvudkhan Suragan, *Reverse integral Hardy inequality on
metric measure spaces*, `arXiv:1911.11187v1`.

## Main declarations

* `Papers.arxiv_1911_11187.conjugateExponent`: Hölder conjugate $p' = p / (p - 1)$ for
  $p \in (0, 1)$.
* `Papers.arxiv_1911_11187.ennreal_neg_rpow_zero_top`: extended-real negative-exponent
  identities $0^q = (+\infty)^{-q} = +\infty$ and $0^{-q} = (+\infty)^q = 0$ for $q < 0$.
* `Papers.arxiv_1911_11187.distFrom`: basepoint distance $|x|_a = d(a, x)$.
* `Papers.arxiv_1911_11187.PolarDecomposition`: polar coordinate decomposition of a Borel metric
  measure space at a basepoint $a$, instantiated on finite-dimensional normed spaces via
  `Papers.arxiv_1911_11187.normedSpacePolarDecomposition` and on Euclidean spaces $\mathbb{R}^n$
  ($n \ge 1$) via `Papers.arxiv_1911_11187.euclideanPolarDecomposition`.
* `Papers.arxiv_1911_11187.reverseHardyLHS`, `Papers.arxiv_1911_11187.conjugateReverseHardyLHS`,
  `Papers.arxiv_1911_11187.reverseHardyRHS`, `Papers.arxiv_1911_11187.ReverseHardyInequality`,
  `Papers.arxiv_1911_11187.ConjugateReverseHardyInequality`: direct and conjugate reverse integral
  Hardy functionals and inequalities.
* `Papers.arxiv_1911_11187.hardyConstantD1`, `Papers.arxiv_1911_11187.hardyConstantD2`,
  `Papers.arxiv_1911_11187.hardyLowerFactor`: Muckenhoupt-type infimum quantities $D_1$, $D_2$
  and variational factor $\left(\frac{p'}{p'+q}\right)^{-1/q}\left(\frac{q}{p'+q}\right)^{-1/p'}$.

## Source correspondence

* Equation `(1.4)` (`main.tex:278-283`) and Example `(I)` (`main.tex:288`):
  `PolarDecomposition`, `normedSpacePolarDecomposition`, and `euclideanPolarDecomposition`.
* Remark 2.3 (`main.tex:340-345`): `ennreal_neg_rpow_zero_top`.
* Ball and basepoint distance (`main.tex:346-352`): `Metric.ball` and `distFrom`.
* Equations `(2.9)`, `(2.10)`, `(2.11)` (`main.tex:356-366`):
  `reverseHardyLHS`, `reverseHardyRHS`, `ReverseHardyInequality`, `hardyConstantD1`,
  `hardyLowerFactor`.
* Equations `(2.25)`, `(2.26)` (`main.tex:506-516`):
  `conjugateReverseHardyLHS`, `ConjugateReverseHardyInequality`, `hardyConstantD2`.

All definitions in this module are mathematically well-posed. See `MainDisproofs.lean`,
`NilGroup.lean`, `ManifoldConsequences.lean`, and `README.md#formalization-notes` for formal
refutations of the main reverse Hardy characterizations and their consequences.
-/

public section

namespace Papers.arxiv_1911_11187

open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology

universe u

/-- Hölder conjugate exponent $p' = \frac{p}{p - 1}$ associated with $p \in \mathbb{R}$. -/
noncomputable def conjugateExponent (p : ℝ) : ℝ :=
  p / (p - 1)

theorem conjugateExponent_def (p : ℝ) : conjugateExponent p = p / (p - 1) := by
  rfl

/-- For $p \in (0, 1)$, the conjugate exponent $p' = \frac{p}{p - 1}$ is strictly negative. -/
theorem conjugateExponent_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    conjugateExponent p < 0 :=
  div_neg_of_pos_of_neg hp0 (sub_neg.mpr hp1)

/-- Reciprocal relation $\frac{1}{p} + \frac{1}{p'} = 1$ for $p \neq 0$ and $p \neq 1$. -/
theorem one_div_add_one_div_conjugateExponent {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    1 / p + 1 / conjugateExponent p = 1 := by
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  rw [conjugateExponent_def, one_div_div]
  field_simp
  ring

/-- Identity $1 - p' = \frac{1}{1 - p}$ for $p \neq 1$. -/
theorem one_sub_conjugateExponent {p : ℝ} (hp1 : p ≠ 1) :
    1 - conjugateExponent p = 1 / (1 - p) := by
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hsub' : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [conjugateExponent_def]
  field_simp
  ring

/-- Extended-real negative-exponent conventions on $[0, +\infty]$: for $q < 0$,
$0^q = +\infty$, $(+\infty)^{-q} = +\infty$, $0^{-q} = 0$, and $(+\infty)^q = 0$. -/
theorem ennreal_neg_rpow_zero_top {q : ℝ} (hq : q < 0) :
    (0 : ℝ≥0∞) ^ q = ⊤ ∧ (⊤ : ℝ≥0∞) ^ (-q) = ⊤ ∧
      (0 : ℝ≥0∞) ^ (-q) = 0 ∧ (⊤ : ℝ≥0∞) ^ q = 0 := by
  have hnq : 0 < -q := neg_pos.mpr hq
  exact ⟨ENNReal.zero_rpow_of_neg hq, ENNReal.top_rpow_of_pos hnq,
    ENNReal.zero_rpow_of_pos hnq, ENNReal.top_rpow_of_neg hq⟩

/-- Distance $|x|_a := d(a, x)$ from a fixed basepoint $a$ in a metric space. -/
def distFrom {X : Type u} [MetricSpace X] (a x : X) : ℝ :=
  dist a x

theorem distFrom_def {X : Type u} [MetricSpace X] (a x : X) : distFrom a x = dist a x := by
  rfl

@[simp]
theorem distFrom_self {X : Type u} [MetricSpace X] (a : X) : distFrom a a = 0 :=
  dist_self a

theorem distFrom_comm {X : Type u} [MetricSpace X] (a x : X) : distFrom a x = dist x a :=
  dist_comm a x

@[simp]
theorem distFrom_pos_iff {X : Type u} [MetricSpace X] {a x : X} :
    0 < distFrom a x ↔ x ≠ a := by
  rw [distFrom_def, dist_comm, dist_pos]

/-- Polar coordinate decomposition of a Borel measure $\mu$ on a metric space $X$ at a basepoint
$a \in X$: a sigma-finite angular measure space $(\Omega, \sigma)$, a measurable polar map
$\Phi : \mathbb{R} \times \Omega \to X$ mapping $\{r\} \times \Omega$ into the sphere
$\Sigma_r = \{x \in X : d(x, a) = r\}$ for $r > 0$ and converging to $a$ as $r \to 0^+$, and a
non-negative locally integrable Jacobian weight $\lambda : \mathbb{R} \times \Omega \to \mathbb{R}$
representing integration on $(X, \mu)$ in polar coordinates. -/
structure PolarDecomposition {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (a : X) where
  /-- Angular parameter space $\Omega$ parametrizing directions around $a$. -/
  Angular : Type u
  /-- Measurable space structure on the angular space. -/
  instMeasurableAngular : MeasurableSpace Angular
  /-- Surface measure $d\omega$ on the angular space. -/
  angularMeasure : @Measure Angular instMeasurableAngular
  /-- Sigma-finiteness of the angular surface measure. -/
  instSigmaFiniteAngular : @SigmaFinite Angular instMeasurableAngular angularMeasure
  /-- Polar coordinate map $(r, \omega) \mapsto \Phi(r, \omega) \in X$. -/
  polarMap : ℝ × Angular → X
  /-- Polar density $\lambda(r, \omega)$ with respect to $d\omega \, dr$. -/
  density : ℝ × Angular → ℝ
  /-- Measurability of the polar map. -/
  measurable_polarMap :
    let _ := instMeasurableAngular
    Measurable polarMap
  /-- Measurability of the polar density. -/
  measurable_density :
    let _ := instMeasurableAngular
    Measurable density
  /-- Non-negativity of the polar density on $(0, \infty) \times \Omega$. -/
  density_nonneg : ∀ r > 0, ∀ ω, 0 ≤ density (r, ω)
  /-- Local integrability of $\lambda(r, \omega)$ on $[0, R] \times K$ for finite-measure angular
  sets $K$. -/
  integrableOn_Icc_prod :
    let _ := instMeasurableAngular
    ∀ R ≥ (0 : ℝ), ∀ K : Set Angular, MeasurableSet K → angularMeasure K < ⊤ →
      IntegrableOn density (Icc 0 R ×ˢ K) (volume.prod angularMeasure)
  /-- For every $r > 0$ and $\omega \in \Omega$, $\Phi(r, \omega)$ lies on $\Sigma_r$. -/
  dist_polarMap : ∀ {r : ℝ}, 0 < r → ∀ ω, dist (polarMap (r, ω)) a = r
  /-- Convergence $\Phi(r, \omega) \to a$ as $r \to 0^+$ for every $\omega \in \Omega$. -/
  tendsto_polarMap_zero : ∀ ω, Tendsto (fun r ↦ polarMap (r, ω)) (𝓝[>] 0) (𝓝 a)
  /-- Non-negative measurable polar integration formula. -/
  lintegral_eq :
    let _ := instMeasurableAngular
    ∀ ⦃f : X → ℝ≥0∞⦄, Measurable f →
      ∫⁻ x, f x ∂μ =
        ∫⁻ r in Ioi (0 : ℝ),
          ∫⁻ ω, f (polarMap (r, ω)) * ENNReal.ofReal (density (r, ω)) ∂angularMeasure
  /-- Bochner $L^1(X, \mu)$ polar integration formula. -/
  integral_eq :
    let _ := instMeasurableAngular
    ∀ ⦃f : X → ℝ⦄, Integrable f μ →
      ∫ x, f x ∂μ =
        ∫ r in Ioi (0 : ℝ), ∫ ω, f (polarMap (r, ω)) * density (r, ω) ∂angularMeasure

attribute [instance] PolarDecomposition.instMeasurableAngular
attribute [instance] PolarDecomposition.instSigmaFiniteAngular

/-- On any metric measure space admitting a polar decomposition at $a$, the radial ball measure
$\mu(B(a, R))$ equals $\int_{(0, R)} \int_\Omega \lambda(r, \omega)\,d\omega\,dr$ for $R > 0$. -/
theorem PolarDecomposition.measure_ball {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {a : X} (P : PolarDecomposition μ a) {R : ℝ} (hR : 0 < R) :
    μ (Metric.ball a R) =
      ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ ω, ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure := by
  have hmeas : Measurable ((Metric.ball a R).indicator (1 : X → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_ball
  rw [← lintegral_indicator_one measurableSet_ball, P.lintegral_eq hmeas]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hr
      rcases lt_or_ge r R with hlt | hge
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr hge
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · exact hR.trans_le hr
  have hdisj : Disjoint (Ioo (0 : ℝ) R) (Ici R) :=
    disjoint_left.mpr fun _ hr1 hr2 ↦ not_lt_of_ge hr2 hr1.2
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have h1 :
      (∫⁻ r in Ioo (0 : ℝ) R,
        ∫⁻ ω, (Metric.ball a R).indicator (1 : X → ℝ≥0∞) (P.polarMap (r, ω)) *
          ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure) =
      ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ ω, ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    refine lintegral_congr fun ω ↦ ?_
    have hmem : P.polarMap (r, ω) ∈ Metric.ball a R := by
      rw [Metric.mem_ball, P.dist_polarMap hr.1 ω]
      exact hr.2
    simp [hmem]
  have h2 :
      (∫⁻ r in Ici R,
        ∫⁻ ω, (Metric.ball a R).indicator (1 : X → ℝ≥0∞) (P.polarMap (r, ω)) *
          ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure) = 0 := by
    have hzero :
        ∀ r ∈ Ici R,
          (∫⁻ ω, (Metric.ball a R).indicator (1 : X → ℝ≥0∞) (P.polarMap (r, ω)) *
            ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure) = 0 := by
      intro r hr
      have hrpos : 0 < r := hR.trans_le hr
      have : ∀ ω, (Metric.ball a R).indicator (1 : X → ℝ≥0∞) (P.polarMap (r, ω)) *
          ENNReal.ofReal (P.density (r, ω)) = 0 := by
        intro ω
        have hnmem : P.polarMap (r, ω) ∉ Metric.ball a R := by
          rw [Metric.mem_ball, P.dist_polarMap hrpos ω]
          exact not_lt_of_ge hr
        simp [hnmem]
      simp [this]
    rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]
  rw [h1, h2, add_zero]

/-- On any metric measure space admitting a polar decomposition at $a$, the exterior measure
$\mu(X \setminus B(a, R))$ equals
$\int_{[R, \infty)} \int_\Omega \lambda(r, \omega) \, d\omega \, dr$ for $R > 0$. -/
theorem PolarDecomposition.measure_compl_ball {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {a : X} (P : PolarDecomposition μ a) {R : ℝ} (hR : 0 < R) :
    μ (Metric.ball a R)ᶜ =
      ∫⁻ r in Ici R, ∫⁻ ω, ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure := by
  have hmc : MeasurableSet (Metric.ball a R)ᶜ := measurableSet_ball.compl
  have hmeas : Measurable ((Metric.ball a R)ᶜ.indicator (1 : X → ℝ≥0∞)) :=
    measurable_const.indicator hmc
  rw [← lintegral_indicator_one hmc, P.lintegral_eq hmeas]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hr
      rcases lt_or_ge r R with hlt | hge
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr hge
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · exact hR.trans_le hr
  have hdisj : Disjoint (Ioo (0 : ℝ) R) (Ici R) :=
    disjoint_left.mpr fun _ hr1 hr2 ↦ not_lt_of_ge hr2 hr1.2
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have h1 :
      (∫⁻ r in Ioo (0 : ℝ) R,
        ∫⁻ ω, (Metric.ball a R)ᶜ.indicator (1 : X → ℝ≥0∞) (P.polarMap (r, ω)) *
          ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure) = 0 := by
    have hzero :
        ∀ r ∈ Ioo (0 : ℝ) R,
          (∫⁻ ω, (Metric.ball a R)ᶜ.indicator (1 : X → ℝ≥0∞) (P.polarMap (r, ω)) *
            ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure) = 0 := by
      intro r hr
      have : ∀ ω, (Metric.ball a R)ᶜ.indicator (1 : X → ℝ≥0∞) (P.polarMap (r, ω)) *
          ENNReal.ofReal (P.density (r, ω)) = 0 := by
        intro ω
        have hmem : P.polarMap (r, ω) ∈ Metric.ball a R := by
          rw [Metric.mem_ball, P.dist_polarMap hr.1 ω]
          exact hr.2
        simp [hmem]
      simp [this]
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
  have h2 :
      (∫⁻ r in Ici R,
        ∫⁻ ω, (Metric.ball a R)ᶜ.indicator (1 : X → ℝ≥0∞) (P.polarMap (r, ω)) *
          ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure) =
      ∫⁻ r in Ici R, ∫⁻ ω, ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure := by
    refine setLIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
    refine lintegral_congr fun ω ↦ ?_
    have hrpos : 0 < r := hR.trans_le hr
    have hmem : P.polarMap (r, ω) ∈ (Metric.ball a R)ᶜ := by
      rw [mem_compl_iff, Metric.mem_ball, P.dist_polarMap hrpos ω]
      exact not_lt_of_ge hr
    simp [hmem]
  rw [h1, h2, zero_add]

/-- Every non-zero measure admitting a polar decomposition at $a$ splits at some positive radius
$r_0 > 0$ into a ball $B(a, r_0)$ and complement $X \setminus B(a, r_0)$ both of strictly positive
measure. -/
theorem PolarDecomposition.exists_radius_ball_pos_compl_pos {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {a : X}
    (P : PolarDecomposition μ a) (hμ : μ ≠ 0) :
    ∃ r₀ > 0, 0 < μ (Metric.ball a r₀) ∧ 0 < μ (Metric.ball a r₀)ᶜ := by
  let g : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ ω, ENNReal.ofReal (P.density (r, ω)) ∂P.angularMeasure
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp P.measurable_density).lintegral_prod_right'
  have htot : 0 < ∫⁻ r in Ioi (0 : ℝ), g r := by
    have huniv : μ univ = ∫⁻ r in Ioi (0 : ℝ), g r := by
      have h1 := P.lintegral_eq (f := 1) measurable_const
      simpa [g] using h1
    rw [← huniv, Measure.measure_univ_pos]
    exact hμ
  let S : Set ℝ := Ioi 0 ∩ {r | 0 < g r}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioi.inter (measurableSet_lt measurable_const hg_meas)
  have hS_pos : 0 < volume S := by
    by_contra h0
    have hS0 : volume S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    have hzero : ∫⁻ r in Ioi (0 : ℝ), g r = 0 := by
      rw [lintegral_eq_zero_iff hg_meas]
      change ∀ᵐ r ∂(volume.restrict (Ioi 0)), g r = 0
      rw [ae_restrict_iff' measurableSet_Ioi]
      have hae : ∀ᵐ r ∂volume, r ∉ S := ae_iff.mpr (by simpa using hS0)
      filter_upwards [hae] with r hr hrpos
      by_contra hne
      exact hr ⟨hrpos, pos_iff_ne_zero.mpr hne⟩
    exact htot.ne' hzero
  have hcov : S = ⋃ m : ℕ, S ∩ Ioo (0 : ℝ) (m + 1) := by
    ext r
    simp only [mem_iUnion, mem_inter_iff, mem_Ioo]
    constructor
    · intro hr
      obtain ⟨m, hm⟩ := exists_nat_gt r
      exact ⟨m, hr, hr.1, hm.trans (by linarith)⟩
    · rintro ⟨_, hr, _⟩
      exact hr
  have hexM : ∃ m : ℕ, 0 < volume (S ∩ Ioo (0 : ℝ) (m + 1)) := by
    by_contra hall
    push Not at hall
    have h0 : volume S ≤ ∑' m : ℕ, volume (S ∩ Ioo (0 : ℝ) (m + 1)) := by
      conv_lhs => rw [hcov]
      exact measure_iUnion_le _
    have hsum0 : (∑' m : ℕ, volume (S ∩ Ioo (0 : ℝ) (m + 1))) = 0 :=
      tsum_eq_zero_iff.mpr fun m ↦ nonpos_iff_eq_zero.mp (hall m)
    exact hS_pos.not_ge (h0.trans_eq hsum0)
  obtain ⟨m, hm_pos⟩ := hexM
  let A : Set ℝ := S ∩ Ioo (0 : ℝ) (m + 1)
  have hA_meas : MeasurableSet A := hS_meas.inter measurableSet_Ioo
  have hA_lt_top : volume A < ⊤ := by
    refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
    simp
  let φ : ℝ → ℝ := fun t ↦ (volume (A ∩ Ioo 0 t)).toReal
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_M : 0 < φ (m + 1) := by
    have hAM : A ∩ Ioo (0 : ℝ) (m + 1) = A := inter_eq_left.mpr inter_subset_right
    dsimp [φ]
    rw [hAM]
    exact ENNReal.toReal_pos hm_pos.ne' hA_lt_top.ne
  have hφ_cont : Continuous φ := by
    have hlip : LipschitzWith 1 φ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      wlog hxy : x ≤ y generalizing x y
      · rw [dist_comm (φ x), dist_comm x]
        exact this y x (le_of_not_ge hxy)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      have hmono : volume (A ∩ Ioo 0 x) ≤ volume (A ∩ Ioo 0 y) :=
        measure_mono (inter_subset_inter_right _ (Ioo_subset_Ioo_right hxy))
      have hfin_x : volume (A ∩ Ioo 0 x) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono inter_subset_left) hA_lt_top).ne
      have hfin_y : volume (A ∩ Ioo 0 y) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono inter_subset_left) hA_lt_top).ne
      have hsub : (A ∩ Ioo 0 y) \ (A ∩ Ioo 0 x) ⊆ Ico (max 0 x) y := by
        rintro r ⟨⟨hrA, hr0, hry⟩, hnr⟩
        refine ⟨max_le_iff.mpr ⟨hr0.le, ?_⟩, hry⟩
        by_contra hrx
        exact hnr ⟨hrA, hr0, lt_of_not_ge hrx⟩
      have hdiff : volume (A ∩ Ioo 0 y) - volume (A ∩ Ioo 0 x) ≤ ENNReal.ofReal (y - x) := by
        rw [← measure_sdiff (inter_subset_inter_right _ (Ioo_subset_Ioo_right hxy))
          (hA_meas.inter measurableSet_Ioo).nullMeasurableSet hfin_x]
        refine (measure_mono hsub).trans ?_
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right (0 : ℝ) x])
      have hreal : φ y - φ x ≤ y - x := by
        have h1 : φ y - φ x = (volume (A ∩ Ioo 0 y) - volume (A ∩ Ioo 0 x)).toReal := by
          rw [ENNReal.toReal_sub_of_le hmono hfin_y]
        rw [h1]
        exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hxy) hdiff
      have hnonneg : 0 ≤ φ y - φ x :=
        sub_nonneg.mpr (ENNReal.toReal_mono hfin_y hmono)
      rw [abs_sub_comm, abs_of_nonneg hnonneg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hreal
    exact hlip.continuous
  have hivt : φ (m + 1) / 2 ∈ Icc (φ 0) (φ (m + 1)) := by
    rw [hφ_zero]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r₀, _, hr₀_eq⟩ :=
    intermediate_value_Icc (by positivity : (0 : ℝ) ≤ m + 1) hφ_cont.continuousOn hivt
  have hr₀_pos : 0 < r₀ := by
    by_contra hle
    have h0 : A ∩ Ioo 0 r₀ = ∅ := by
      ext r
      simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro _ hr0 hrr0
      linarith
    have : φ r₀ = 0 := by simp [φ, h0]
    linarith
  have hleft_pos : 0 < volume (A ∩ Ioo 0 r₀) := by
    by_contra h0
    have : φ r₀ = 0 := by simp [φ, nonpos_iff_eq_zero.mp (le_of_not_gt h0)]
    linarith
  have hright_pos : 0 < volume (A ∩ Ici r₀) := by
    by_contra h0
    have hsplitA : A = (A ∩ Ioo 0 r₀) ∪ (A ∩ Ici r₀) := by
      ext r
      simp only [mem_union, mem_inter_iff, mem_Ioo, mem_Ici]
      constructor
      · intro hr
        rcases lt_or_ge r r₀ with hlt | hge
        · exact Or.inl ⟨hr, hr.1.1, hlt⟩
        · exact Or.inr ⟨hr, hge⟩
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    have hvolA : volume A ≤ volume (A ∩ Ioo 0 r₀) + volume (A ∩ Ici r₀) := by
      conv_lhs => rw [hsplitA]
      exact measure_union_le _ _
    have hr00 : volume (A ∩ Ici r₀) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    have hle : φ (m + 1) ≤ φ r₀ := by
      have hAM : A ∩ Ioo (0 : ℝ) (m + 1) = A := inter_eq_left.mpr inter_subset_right
      dsimp [φ]
      rw [hAM]
      refine ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono inter_subset_left) hA_lt_top).ne ?_
      simpa [hr00] using hvolA
    linarith
  refine ⟨r₀, hr₀_pos, ?_, ?_⟩
  · rw [P.measure_ball hr₀_pos]
    by_contra h0
    have h0' : ∫⁻ r in Ioo 0 r₀, g r = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    rw [lintegral_eq_zero_iff hg_meas] at h0'
    change ∀ᵐ r ∂(volume.restrict (Ioo 0 r₀)), g r = 0 at h0'
    rw [ae_restrict_iff' measurableSet_Ioo] at h0'
    have hsub : A ∩ Ioo 0 r₀ ⊆ {r | ¬ (r ∈ Ioo 0 r₀ → g r = 0)} := by
      rintro r ⟨⟨⟨_, hgr⟩, _⟩, hmem⟩ h
      exact hgr.ne' (h hmem)
    exact hleft_pos.ne' (measure_mono_null hsub (ae_iff.mp h0'))
  · rw [P.measure_compl_ball hr₀_pos]
    by_contra h0
    have h0' : ∫⁻ r in Ici r₀, g r = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    rw [lintegral_eq_zero_iff hg_meas] at h0'
    change ∀ᵐ r ∂(volume.restrict (Ici r₀)), g r = 0 at h0'
    rw [ae_restrict_iff' measurableSet_Ici] at h0'
    have hsub : A ∩ Ici r₀ ⊆ {r | ¬ (r ∈ Ici r₀ → g r = 0)} := by
      rintro r ⟨⟨⟨_, hgr⟩, _⟩, hmem⟩ h
      exact hgr.ne' (h hmem)
    exact hright_pos.ne' (measure_mono_null hsub (ae_iff.mp h0'))

/-- Canonical polar coordinate decomposition of an additive Haar measure $\mu$ on a non-trivial
finite-dimensional real normed space $E$ around any basepoint $a \in E$, with angular measure
$\mu.\mathrm{toSphere}$ on the unit sphere $S(0, 1)$, polar map $(r, \omega) \mapsto a + r \omega$,
and radial density $\lambda(r, \omega) = r^{\dim_{\mathbb{R}} E - 1}$. -/
noncomputable def normedSpacePolarDecomposition (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (a : E) :
    PolarDecomposition μ a where
  Angular := Metric.sphere (0 : E) 1
  instMeasurableAngular := inferInstance
  angularMeasure := μ.toSphere
  instSigmaFiniteAngular := inferInstance
  polarMap p := a + p.1 • (p.2 : E)
  density p := p.1 ^ (Module.finrank ℝ E - 1)
  measurable_polarMap :=
    (continuous_const.add
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).measurable
  measurable_density := (continuous_fst.pow _).measurable
  density_nonneg r hr _ := pow_nonneg hr.le _
  integrableOn_Icc_prod R _ K _ _ := by
    have : CompactSpace (Metric.sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    have hcont : Continuous fun p : ℝ × Metric.sphere (0 : E) 1 ↦
        p.1 ^ (Module.finrank ℝ E - 1) := continuous_fst.pow _
    have hcpt : IsCompact (Icc (0 : ℝ) R ×ˢ (univ : Set (Metric.sphere (0 : E) 1))) :=
      isCompact_Icc.prod isCompact_univ
    refine (hcont.continuousOn.integrableOn_compact hcpt).mono_set ?_
    exact prod_mono Subset.rfl (subset_univ K)
  dist_polarMap {r} hr ω := by
    simp [dist_eq_norm, norm_smul, abs_of_pos hr]
  tendsto_polarMap_zero ω := by
    have hcont : Continuous fun r : ℝ ↦ a + r • (ω : E) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  lintegral_eq {f} hf := by
    let fa : E → ℝ≥0∞ := fun z ↦ f (a + z)
    have hfa : Measurable fa := hf.comp (measurable_const_add a)
    have htrans : ∫⁻ x, f x ∂μ = ∫⁻ z, fa z ∂μ := by
      simpa [fa] using (lintegral_add_left_eq_self f a).symm
    rw [htrans, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := μ) hfa]
    have hmeas_prod :
        Measurable fun p : Metric.sphere (0 : E) 1 × ℝ ↦
          ENNReal.ofReal (p.2 ^ (Module.finrank ℝ E - 1)) * fa (p.2 • (p.1 : E)) :=
      (ENNReal.measurable_ofReal.comp (continuous_snd.pow _).measurable).mul
        (hfa.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable)
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    refine lintegral_congr fun ω ↦ ?_
    simpa [fa] using mul_comm _ _
  integral_eq {f} hf := by
    let fa : E → ℝ := fun z ↦ f (a + z)
    have hfa : Integrable fa μ := hf.comp_add_left a
    have htrans : ∫ x, f x ∂μ = ∫ z, fa z ∂μ := by
      simpa [fa] using (integral_add_left_eq_self f a).symm
    rw [htrans, TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := μ) fa hfa]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa [fa, smul_eq_mul] using mul_comm _ _

/-- Canonical polar coordinate decomposition of Lebesgue volume on Euclidean space $\mathbb{R}^n$
($n \ge 1$) at any basepoint $a \in \mathbb{R}^n$, with density $\lambda(r, \omega) = r^{n - 1}$. -/
noncomputable def euclideanPolarDecomposition (n : ℕ) [NeZero n]
    (a : EuclideanSpace ℝ (Fin n)) :
    PolarDecomposition (volume : Measure (EuclideanSpace ℝ (Fin n))) a := by
  have hpos : 0 < n := NeZero.pos n
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  exact normedSpacePolarDecomposition (EuclideanSpace ℝ (Fin n)) volume a

@[simp]
theorem euclideanPolarDecomposition_density (n : ℕ) [NeZero n]
    (a : EuclideanSpace ℝ (Fin n)) (p : ℝ × (euclideanPolarDecomposition n a).Angular) :
    (euclideanPolarDecomposition n a).density p = p.1 ^ (n - 1) := by
  have hpos : 0 < n := NeZero.pos n
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  change p.1 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) = p.1 ^ (n - 1)
  rw [finrank_euclideanSpace_fin]

theorem euclideanPolarDecomposition_angularMeasure_univ_ne_zero (n : ℕ) [NeZero n]
    (a : EuclideanSpace ℝ (Fin n)) :
    (euclideanPolarDecomposition n a).angularMeasure univ ≠ 0 := by
  have hpos : 0 < n := NeZero.pos n
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  change (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ ≠ 0
  rw [Measure.measure_univ_ne_zero]
  exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- Left-hand side functional of the reverse integral Hardy inequality:
$$\left[\int_X \left(\int_{B(a, |x|_a)} f(y)\,d\mu(y)\right)^q u(x)\,d\mu(x)\right]^{1/q}$$
evaluated in $[0, +\infty]$ using the extended-real convention $0^q = +\infty$,
$(+\infty)^q = 0$ for $q < 0$. -/
noncomputable def reverseHardyLHS {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (q : ℝ) (u f : X → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) ^ q *
    ENNReal.ofReal (u x) ∂μ) ^ (1 / q)

theorem reverseHardyLHS_def {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (q : ℝ) (u f : X → ℝ) :
    reverseHardyLHS μ a q u f =
      (∫⁻ x, (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) ^ q *
        ENNReal.ofReal (u x) ∂μ) ^ (1 / q) := by
  rfl

/-- Left-hand side functional of the conjugate reverse integral Hardy inequality, integrating
$f$ over the exterior $X \setminus B(a, |x|_a)$ in $[0, +\infty]$. -/
noncomputable def conjugateReverseHardyLHS {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (q : ℝ) (u f : X → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) ^ q *
    ENNReal.ofReal (u x) ∂μ) ^ (1 / q)

theorem conjugateReverseHardyLHS_def {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (q : ℝ) (u f : X → ℝ) :
    conjugateReverseHardyLHS μ a q u f =
      (∫⁻ x, (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) ^ q *
        ENNReal.ofReal (u x) ∂μ) ^ (1 / q) := by
  rfl

/-- Right-hand side weighted $L^p$ functional
$\left(\int_X f(x)^p v(x)\,d\mu(x)\right)^{1/p}$ evaluated in $[0, +\infty]$. -/
noncomputable def reverseHardyRHS {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ) (v f : X → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ) ^ (1 / p)

theorem reverseHardyRHS_def {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ) (v f : X → ℝ) :
    reverseHardyRHS μ p v f =
      (∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ) ^ (1 / p) := by
  rfl

/-- Validity of the reverse integral Hardy inequality with constant $C > 0$ for all non-negative
real-valued measurable functions $f : X \to \mathbb{R}$. -/
def ReverseHardyInequalityWith {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) (C : ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
    ENNReal.ofReal C * reverseHardyRHS μ p v f ≤ reverseHardyLHS μ a q u f

@[simp]
theorem reverseHardyInequalityWith_iff {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) (C : ℝ) :
    ReverseHardyInequalityWith μ a p q u v C ↔
      ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
        ENNReal.ofReal C * reverseHardyRHS μ p v f ≤ reverseHardyLHS μ a q u f := by
  rfl

/-- Existence of a constant $C > 0$ for which the reverse integral Hardy inequality holds for all
non-negative real-valued measurable functions $f : X \to \mathbb{R}$. -/
def ReverseHardyInequality {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ReverseHardyInequalityWith μ a p q u v C

@[simp]
theorem reverseHardyInequality_iff {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) :
    ReverseHardyInequality μ a p q u v ↔
      ∃ C : ℝ, 0 < C ∧ ReverseHardyInequalityWith μ a p q u v C := by
  rfl

/-- Validity of the conjugate reverse integral Hardy inequality with constant $C > 0$ for all
non-negative real-valued measurable functions $f : X \to \mathbb{R}$. -/
def ConjugateReverseHardyInequalityWith {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) (C : ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
    ENNReal.ofReal C * reverseHardyRHS μ p v f ≤ conjugateReverseHardyLHS μ a q u f

@[simp]
theorem conjugateReverseHardyInequalityWith_iff {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) (C : ℝ) :
    ConjugateReverseHardyInequalityWith μ a p q u v C ↔
      ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
        ENNReal.ofReal C * reverseHardyRHS μ p v f ≤ conjugateReverseHardyLHS μ a q u f := by
  rfl

/-- Existence of a constant $C > 0$ for which the conjugate reverse integral Hardy inequality holds
for all non-negative real-valued measurable functions $f : X \to \mathbb{R}$. -/
def ConjugateReverseHardyInequality {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ConjugateReverseHardyInequalityWith μ a p q u v C

@[simp]
theorem conjugateReverseHardyInequality_iff {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) :
    ConjugateReverseHardyInequality μ a p q u v ↔
      ∃ C : ℝ, 0 < C ∧ ConjugateReverseHardyInequalityWith μ a p q u v C := by
  rfl

/-- Infimum quantity $D_1$ associated with the reverse integral Hardy inequality:
$$D_1 := \inf_{x \neq a} \left[\left(\int_{X \setminus B(a, |x|_a)} u(y)\,d\mu(y)\right)^{1/q}
  \left(\int_{B(a, |x|_a)} v(y)^{1 - p'}\,d\mu(y)\right)^{1/p'}\right].$$ -/
noncomputable def hardyConstantD1 {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) : ℝ≥0∞ :=
  let p' := conjugateExponent p
  ⨅ (x : X) (_ : x ≠ a),
    (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (u y) ∂μ) ^ (1 / q) *
      (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (v y) ^ (1 - p') ∂μ) ^ (1 / p')

theorem hardyConstantD1_def {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) :
    hardyConstantD1 μ a p q u v =
      ⨅ (x : X) (_ : x ≠ a),
        (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (u y) ∂μ) ^ (1 / q) *
          (∫⁻ y in Metric.ball a (distFrom a x),
            ENNReal.ofReal (v y) ^ (1 - conjugateExponent p) ∂μ) ^
            (1 / conjugateExponent p) := by
  rfl

/-- Infimum quantity $D_2$ associated with the conjugate reverse integral Hardy inequality:
$$D_2 := \inf_{x \neq a} \left[\left(\int_{B(a, |x|_a)} u(y)\,d\mu(y)\right)^{1/q}
  \left(\int_{X \setminus B(a, |x|_a)} v(y)^{1 - p'}\,d\mu(y)\right)^{1/p'}\right].$$ -/
noncomputable def hardyConstantD2 {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) : ℝ≥0∞ :=
  let p' := conjugateExponent p
  ⨅ (x : X) (_ : x ≠ a),
    (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (u y) ∂μ) ^ (1 / q) *
      (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (v y) ^ (1 - p') ∂μ) ^ (1 / p')

theorem hardyConstantD2_def {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) (p q : ℝ) (u v : X → ℝ) :
    hardyConstantD2 μ a p q u v =
      ⨅ (x : X) (_ : x ≠ a),
        (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (u y) ∂μ) ^ (1 / q) *
          (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ,
            ENNReal.ofReal (v y) ^ (1 - conjugateExponent p) ∂μ) ^
            (1 / conjugateExponent p) := by
  rfl

/-- Variational constant factor
$\left(\frac{p'}{p' + q}\right)^{-1/q} \left(\frac{q}{p' + q}\right)^{-1/p'}$ for $p \in (0, 1)$
and $q < 0$. -/
noncomputable def hardyLowerFactor (p q : ℝ) : ℝ :=
  let p' := conjugateExponent p
  (p' / (p' + q)) ^ (-(1 / q)) * (q / (p' + q)) ^ (-(1 / p'))

theorem hardyLowerFactor_def (p q : ℝ) :
    hardyLowerFactor p q =
      (conjugateExponent p / (conjugateExponent p + q)) ^ (-(1 / q)) *
        (q / (conjugateExponent p + q)) ^ (-(1 / conjugateExponent p)) := by
  rfl

/-- Strict positivity of the variational constant factor for $p \in (0, 1)$ and $q < 0$. -/
theorem hardyLowerFactor_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) :
    0 < hardyLowerFactor p q := by
  have hp' : conjugateExponent p < 0 := conjugateExponent_neg hp0 hp1
  have hsum : conjugateExponent p + q < 0 := add_neg hp' hq
  have h1 : 0 < conjugateExponent p / (conjugateExponent p + q) :=
    div_pos_of_neg_of_neg hp' hsum
  have h2 : 0 < q / (conjugateExponent p + q) :=
    div_pos_of_neg_of_neg hq hsum
  rw [hardyLowerFactor_def]
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

end Papers.arxiv_1911_11187
