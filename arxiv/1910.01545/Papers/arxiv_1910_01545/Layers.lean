module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Guss, Ruslan Salakhutdinov, "On
   Universal Approximation by Neural Networks with Uniform Guarantees on Approximation of
   Infinite Dimensional Maps", arXiv:1910.01545 (v1), https://arxiv.org/abs/1910.01545. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Infinite-Dimensional Neural Network Layers and Approximate Commutativity

This module formalizes the foundational definitions of infinite-dimensional affine neural network
layers (`Definition 1`, `\label{def:layer_types}`) and approximate commutativity of diagrams
(`\natural_\delta` and `\natural_0`, Section 5) from Guss and Salakhutdinov (`arXiv:1910.01545v1`).

## Main declarations

- `Papers.arxiv_1910_01545.ApproxCommutesOn`: uniform `\delta`-approximate commutativity
  `\sup_{x \in S} d(f₁(x), f₂(x)) < \delta` of two maps on a subset `S`.
- `Papers.arxiv_1910_01545.ExactlyCommutesOn`: exact commutativity (`\natural_0`) on `S`.
- `Papers.arxiv_1910_01545.lebesgueSubMeasure`: restriction of `d`-dimensional Lebesgue measure
  to a compact subset `K ⊆ EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_1910_01545.HasFullLebesgueSupport`: non-null intersection of `K` with every
  positive-radius ball centered in `K`.
- `Papers.arxiv_1910_01545.OperatorLayer`: integral operator layer `T^\mathfrak{o}` with a
  continuous Radon–Nikodym kernel `w : K × K' → ℝ` and bias `b ∈ C(K', ℝ)`.
- `Papers.arxiv_1910_01545.FunctionalLayer`: functional layer `T^\mathfrak{f}` with
  `L¹`-integrable Radon–Nikodym densities `w_i` and bias `b ∈ ℝ^N`.
- `Papers.arxiv_1910_01545.BasisLayer`: basis layer `T^\mathfrak{b}` with basis functions
  `w_i ∈ C(K', ℝ)` and bias `b ∈ C(K', ℝ)`.

## Source correspondence

In `arXiv:1910.01545v1`:
- `sections/problem_setup.tex:7-19` (`Definition 1`, `\label{def:layer_types}`): `OperatorLayer`,
  `FunctionalLayer`, `BasisLayer`, and `NeuralNetwork.AffineLayer`.
- `sections/proofs.tex:14`: `ApproxCommutesOn`, `ExactlyCommutesOn`.
-/

public section

namespace Papers.arxiv_1910_01545

open MeasureTheory Set

/-! ### Approximately Commutative Diagrams -/

section ApproxCommutes

/-- Two maps `f₁, f₂ : X → Y` into a pseudometric space `Y` approximately commute with error
`δ` on a subset `S ⊆ X` (`\natural_δ`) when `sup_{x ∈ S} dist (f₁ x) (f₂ x) < δ`, formalized
constructively as the existence of a uniform threshold `η < δ` bounding `dist (f₁ x) (f₂ x)`
on `S`. -/
def ApproxCommutesOn {X Y : Type*} [PseudoMetricSpace Y]
    (S : Set X) (δ : ℝ) (f₁ f₂ : X → Y) : Prop :=
  ∃ η < δ, ∀ x ∈ S, dist (f₁ x) (f₂ x) ≤ η

lemma approxCommutesOn_def {X Y : Type*} [PseudoMetricSpace Y]
    (S : Set X) (δ : ℝ) (f₁ f₂ : X → Y) :
    ApproxCommutesOn S δ f₁ f₂ ↔ ∃ η < δ, ∀ x ∈ S, dist (f₁ x) (f₂ x) ≤ η :=
  Iff.rfl

/-- Strict uniform bound `∀ x ∈ S, dist (f₁ x) (f₂ x) < δ` implied by `ApproxCommutesOn`. -/
theorem ApproxCommutesOn.lt {X Y : Type*} [PseudoMetricSpace Y]
    {S : Set X} {δ : ℝ} {f₁ f₂ : X → Y}
    (h : ApproxCommutesOn S δ f₁ f₂) {x : X} (hx : x ∈ S) :
    dist (f₁ x) (f₂ x) < δ := by
  obtain ⟨η, hηδ, hη⟩ := h
  exact lt_of_le_of_lt (hη x hx) hηδ

/-- On a compact set `S`, `ApproxCommutesOn S δ f₁ f₂` is equivalent to pointwise strict
inequality `dist (f₁ x) (f₂ x) < δ` whenever `f₁, f₂` are continuous on `S` and `0 < δ`. -/
theorem approxCommutesOn_iff_forall_lt_of_isCompact {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y]
    {S : Set X} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ)
    {f₁ f₂ : X → Y} (hf₁ : ContinuousOn f₁ S) (hf₂ : ContinuousOn f₂ S) :
    ApproxCommutesOn S δ f₁ f₂ ↔ ∀ x ∈ S, dist (f₁ x) (f₂ x) < δ := by
  refine ⟨fun h x hx ↦ h.lt hx, fun hlt ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, hδ, fun _ hx ↦ False.elim hx⟩
  · have hcont : ContinuousOn (fun x ↦ dist (f₁ x) (f₂ x)) S :=
      continuous_dist.comp_continuousOn (hf₁.prodMk hf₂)
    obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn hne hcont
    exact ⟨dist (f₁ x₀) (f₂ x₀), hlt x₀ hx₀, fun x hx ↦ hmax hx⟩

/-- Triangle inequality for approximate commutativity. -/
theorem ApproxCommutesOn.trans {X Y : Type*} [PseudoMetricSpace Y]
    {S : Set X} {δ₁ δ₂ : ℝ} {f₁ f₂ f₃ : X → Y}
    (h₁ : ApproxCommutesOn S δ₁ f₁ f₂) (h₂ : ApproxCommutesOn S δ₂ f₂ f₃) :
    ApproxCommutesOn S (δ₁ + δ₂) f₁ f₃ := by
  obtain ⟨η₁, hη₁, hb₁⟩ := h₁
  obtain ⟨η₂, hη₂, hb₂⟩ := h₂
  refine ⟨η₁ + η₂, add_lt_add hη₁ hη₂, fun x hx ↦ ?_⟩
  exact (dist_triangle _ _ _).trans (add_le_add (hb₁ x hx) (hb₂ x hx))

/-- Precomposing an approximately commutative diagram preserves the error bound. -/
theorem ApproxCommutesOn.comp_right {W X Y : Type*} [PseudoMetricSpace Y]
    {T : Set W} {S : Set X} {δ : ℝ} {f₁ f₂ : X → Y} {g : W → X}
    (hg : MapsTo g T S) (h : ApproxCommutesOn S δ f₁ f₂) :
    ApproxCommutesOn T δ (f₁ ∘ g) (f₂ ∘ g) := by
  obtain ⟨η, hηδ, hη⟩ := h
  exact ⟨η, hηδ, fun w hw ↦ hη (g w) (hg hw)⟩

/-- Exact commutativity of two maps on a subset `S ⊆ X` (`\natural_0`). -/
def ExactlyCommutesOn {X Y : Type*} (S : Set X) (f₁ f₂ : X → Y) : Prop :=
  ∀ x ∈ S, f₁ x = f₂ x

lemma exactlyCommutesOn_def {X Y : Type*} (S : Set X) (f₁ f₂ : X → Y) :
    ExactlyCommutesOn S f₁ f₂ ↔ ∀ x ∈ S, f₁ x = f₂ x :=
  Iff.rfl

theorem ExactlyCommutesOn.approxCommutesOn {X Y : Type*} [PseudoMetricSpace Y]
    {S : Set X} {f₁ f₂ : X → Y} (h : ExactlyCommutesOn S f₁ f₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ApproxCommutesOn S δ f₁ f₂ :=
  ⟨0, hδ, fun x hx ↦ by simp [h x hx]⟩

end ApproxCommutes

/-! ### Lebesgue Measure on Compact Domains -/

section LebesgueDomain

/-- Canonical Borel measure on a subtype `K : Set (EuclideanSpace ℝ (Fin d))` obtained by
pulling back `d`-dimensional Lebesgue measure along `Subtype.val`. -/
noncomputable def lebesgueSubMeasure {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measure K :=
  Measure.comap Subtype.val volume

lemma lebesgueSubMeasure_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    lebesgueSubMeasure K = Measure.comap Subtype.val volume := by
  simp [lebesgueSubMeasure]

/-- For a compact set `K ⊆ EuclideanSpace ℝ (Fin d)`, `lebesgueSubMeasure K` is a finite
measure. -/
theorem isFiniteMeasure_lebesgueSubMeasure {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IsFiniteMeasure (lebesgueSubMeasure K) := by
  have hemb : MeasurableEmbedding (Subtype.val : K → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  refine ⟨?_⟩
  rw [lebesgueSubMeasure, hemb.comap_apply, image_univ, Subtype.range_coe]
  exact hK.measure_lt_top

/-- A domain `K ⊆ EuclideanSpace ℝ (Fin d)` has full Lebesgue support when every ball centered at
a point of `K` intersects `K` in positive Lebesgue measure. This rules out isolated points and
Lebesgue-null domains on which integral operators vanish identically. -/
def HasFullLebesgueSupport {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ K, ∀ r > 0, 0 < volume (K ∩ Metric.ball x r)

lemma hasFullLebesgueSupport_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    HasFullLebesgueSupport K ↔ ∀ x ∈ K, ∀ r > 0, 0 < volume (K ∩ Metric.ball x r) :=
  Iff.rfl

/-- Every closed ball of positive radius in `EuclideanSpace ℝ (Fin d)` has full Lebesgue
support. -/
theorem hasFullLebesgueSupport_closedBall {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasFullLebesgueSupport (Metric.closedBall x₀ R) := by
  intro x hx r hr
  by_cases hxr : dist x x₀ + r ≤ R
  · have hsub : Metric.ball x r ⊆ Metric.closedBall x₀ R := by
      intro z hz
      rw [Metric.mem_closedBall]
      exact (dist_triangle z x x₀).trans (by linarith [Metric.mem_ball.mp hz])
    rw [inter_eq_right.mpr hsub]
    exact Metric.measure_ball_pos volume x hr
  · push Not at hxr
    rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hx) with heq | hlt
    · set t : ℝ := min (r / 2) (R / 2)
      have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hR)
      have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      have ht_le_R : t ≤ R := (min_le_right _ _).trans (half_le_self hR.le)
      set s : ℝ := min ((r - t) / 2) (t / 2)
      have hs_pos : 0 < s := lt_min (half_pos (sub_pos.mpr ht_lt_r)) (half_pos ht_pos)
      set c : EuclideanSpace ℝ (Fin d) := x + (t / R) • (x₀ - x)
      have hsub : Metric.ball c s ⊆ Metric.closedBall x₀ R ∩ Metric.ball x r := by
        intro z hz
        rw [Metric.mem_ball] at hz
        have hcx₀ : dist c x₀ = R - t := by
          have hc_eq : c - x₀ = (1 - t / R) • (x - x₀) := by
            simp only [c]
            module
          rw [dist_eq_norm, hc_eq, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hR).mpr ht_le_R)),
            ← dist_eq_norm, heq]
          field_simp [hR.ne']
        have hcx : dist c x = t := by
          have hc_eq : c - x = (t / R) • (x₀ - x) := by simp [c]
          rw [dist_eq_norm, hc_eq, norm_smul,
            Real.norm_of_nonneg (div_nonneg ht_pos.le hR.le),
            ← dist_eq_norm, dist_comm, heq]
          field_simp [hR.ne']
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall]
          have hs_le : s ≤ t := (min_le_right _ _).trans (half_le_self ht_pos.le)
          linarith [dist_triangle z c x₀]
        · rw [Metric.mem_ball]
          have hs_lt : s < r - t :=
            lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr ht_lt_r))
          linarith [dist_triangle z c x]
      exact (Metric.measure_ball_pos volume c hs_pos).trans_le (measure_mono hsub)
    · set s : ℝ := min r (R - dist x x₀)
      have hs_pos : 0 < s := lt_min hr (sub_pos.mpr hlt)
      have hsub : Metric.ball x s ⊆ Metric.closedBall x₀ R ∩ Metric.ball x r := by
        intro z hz
        rw [Metric.mem_ball] at hz
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall]
          have hs_le : s ≤ R - dist x x₀ := min_le_right _ _
          linarith [dist_triangle z x x₀]
        · rw [Metric.mem_ball]
          exact hz.trans_le (min_le_left _ _)
      exact (Metric.measure_ball_pos volume x hs_pos).trans_le (measure_mono hsub)

/-- Compact witness `K'' ⊆ EuclideanSpace ℝ (Fin d'')` with full Lebesgue support
(`closedBall 0 1`), used as the hidden-layer domain in Theorem 2 (`thm:operator`). -/
theorem exists_isCompact_hasFullLebesgueSupport (d : ℕ) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ HasFullLebesgueSupport K :=
  ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1,
    hasFullLebesgueSupport_closedBall 0 zero_lt_one⟩

end LebesgueDomain

/-! ### Infinite-Dimensional Neural Network Layers (`Definition 1`) -/

section LayerDefinitions

/-- **Operator layer** (`T^\mathfrak{o}`, Definition 1(1)): an integral operator
`T^\mathfrak{o}(ξ)(t) = ∫_K ξ(u) w(u, t) dμ(u) + b(t)` parameterized by a jointly continuous
Radon–Nikodym kernel `w : K × K' → ℝ` (defining the continuous family of absolutely continuous
measures `dW_t(u) = w(u, t) dμ(u)`) and a continuous bias `b ∈ C(K', ℝ)`. -/
@[ext]
structure OperatorLayer {d d' : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (K' : Set (EuclideanSpace ℝ (Fin d'))) where
  /-- Radon–Nikodym kernel `w(u, t)` of the family `W_t ≪ μ`. -/
  kernel : K × K' → ℝ
  /-- Joint continuity of the kernel `w(u, t)`. -/
  continuous_kernel : Continuous kernel
  /-- Continuous bias function `b ∈ C(K', ℝ)`. -/
  bias : C(K', ℝ)

namespace OperatorLayer

/-- Pointwise evaluation `(T^\mathfrak{o} ξ)(t) = ∫_{u : K} ξ(u) * w(u, t) dμ(u) + b(t)`. -/
noncomputable def evalAt {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (L : OperatorLayer K K') (ξ : C(K, ℝ)) (t : K') : ℝ :=
  (∫ u : K, ξ u * L.kernel (u, t) ∂(lebesgueSubMeasure K)) + L.bias t

lemma evalAt_def {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (L : OperatorLayer K K') (ξ : C(K, ℝ)) (t : K') :
    L.evalAt ξ t = (∫ u : K, ξ u * L.kernel (u, t) ∂(lebesgueSubMeasure K)) + L.bias t := by
  simp [evalAt]

/-- Continuity of `t ↦ L.evalAt ξ t` on `K'` when `K` and `K'` are compact. -/
theorem continuous_evalAt {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (hK : IsCompact K) (hK' : IsCompact K')
    (L : OperatorLayer K K') (ξ : C(K, ℝ)) :
    Continuous (L.evalAt ξ) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  have : IsFiniteMeasure (lebesgueSubMeasure K) := isFiniteMeasure_lebesgueSubMeasure hK
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    L.continuous_kernel.continuousOn
  have hM' : ∀ p : K × K', |L.kernel p| ≤ M := fun p ↦ by
    simpa [Real.norm_eq_abs] using hM p (mem_univ p)
  have hint_cont : Continuous (fun t : K' ↦
      ∫ u : K, ξ u * L.kernel (u, t) ∂(lebesgueSubMeasure K)) := by
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    refine continuousAt_of_dominated
      (bound := fun _ : K ↦ ‖ξ‖ * max M 0) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun t ↦
        (ξ.continuous.mul
          (L.continuous_kernel.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ξ.norm_coe_le_norm u)
          ((hM' (u, t)).trans (le_max_left M 0)) (abs_nonneg _) (norm_nonneg ξ)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun u ↦
        (continuous_const.mul
          (L.continuous_kernel.comp (continuous_const.prodMk continuous_id))).continuousAt
  exact hint_cont.add L.bias.continuous

/-- Evaluation of an `OperatorLayer` as a continuous map `C(K, ℝ) → C(K', ℝ)`. -/
noncomputable def eval {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (hK : IsCompact K) (hK' : IsCompact K')
    (L : OperatorLayer K K') (ξ : C(K, ℝ)) : C(K', ℝ) where
  toFun := L.evalAt ξ
  continuous_toFun := L.continuous_evalAt hK hK' ξ

@[simp]
lemma eval_apply {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (hK : IsCompact K) (hK' : IsCompact K')
    (L : OperatorLayer K K') (ξ : C(K, ℝ)) (t : K') :
    L.eval hK hK' ξ t = L.evalAt ξ t := by
  simp [eval]

/-- Continuity of `L.eval hK hK' : C(K, ℝ) → C(K', ℝ)` in the supremum norm topology. -/
theorem continuous_eval {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (hK : IsCompact K) (hK' : IsCompact K')
    (L : OperatorLayer K K') :
    Continuous (L.eval hK hK') := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  have : IsFiniteMeasure (lebesgueSubMeasure K) := isFiniteMeasure_lebesgueSubMeasure hK
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    L.continuous_kernel.continuousOn
  set C₀ : ℝ := max M 0 * (lebesgueSubMeasure K).real univ
  have hC₀_nonneg : 0 ≤ C₀ := mul_nonneg (le_max_right M 0) measureReal_nonneg
  refine Metric.continuous_iff.mpr fun ξ₀ ε hε ↦ ?_
  refine ⟨ε / (C₀ + 1), div_pos hε (by positivity), fun ξ hξ ↦ ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro t
  rw [ContinuousMap.coe_sub, Pi.sub_apply]
  have hsub : L.eval hK hK' ξ t - L.eval hK hK' ξ₀ t =
      ∫ u : K, (ξ u - ξ₀ u) * L.kernel (u, t) ∂(lebesgueSubMeasure K) := by
    simp only [eval_apply, evalAt_def, add_sub_add_right_eq_sub]
    rw [← integral_sub]
    · congr 1 with u
      ring
    · exact (ξ.continuous.mul
        (L.continuous_kernel.comp
          (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (ξ₀.continuous.mul
        (L.continuous_kernel.comp
          (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [Real.norm_eq_abs, hsub]
  have hint_le : |∫ u : K, (ξ u - ξ₀ u) * L.kernel (u, t) ∂(lebesgueSubMeasure K)| ≤
      dist ξ ξ₀ * C₀ := by
    calc |∫ u : K, (ξ u - ξ₀ u) * L.kernel (u, t) ∂(lebesgueSubMeasure K)|
      _ ≤ ∫ u : K, |(ξ u - ξ₀ u) * L.kernel (u, t)| ∂(lebesgueSubMeasure K) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : K, dist ξ ξ₀ * max M 0 ∂(lebesgueSubMeasure K) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [abs_mul]
          have h1 : |ξ u - ξ₀ u| ≤ dist ξ ξ₀ := by
            rw [dist_eq_norm]
            exact (ξ - ξ₀).norm_coe_le_norm u
          have h2 : |L.kernel (u, t)| ≤ max M 0 := by
            have := hM (u, t) (mem_univ _)
            rw [Real.norm_eq_abs] at this
            exact this.trans (le_max_left M 0)
          exact mul_le_mul h1 h2 (abs_nonneg _) dist_nonneg
      _ = dist ξ ξ₀ * C₀ := by
          rw [integral_const, smul_eq_mul]
          simp only [C₀]
          ring
  calc |∫ u : K, (ξ u - ξ₀ u) * L.kernel (u, t) ∂(lebesgueSubMeasure K)|
    _ ≤ dist ξ ξ₀ * C₀ := hint_le
    _ ≤ (ε / (C₀ + 1)) * C₀ := mul_le_mul_of_nonneg_right hξ.le hC₀_nonneg
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

end OperatorLayer

/-- **Functional layer** (`T^\mathfrak{f}`, Definition 1(2)): an affine map
`C(K, ℝ) → (Fin outDim → ℝ)` parameterized by `L¹(K, μ)` Radon–Nikodym densities `w_i : K → ℝ`
and bias `b : Fin outDim → ℝ`: `(T^\mathfrak{f} ξ)_i = ∫_{u : K} ξ(u) * w_i(u) dμ(u) + b_i`. -/
@[ext]
structure FunctionalLayer {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (outDim : ℕ) where
  /-- Radon–Nikodym densities `w_i ∈ L¹(K, μ)` for each output unit `i`. -/
  weight : Fin outDim → K → ℝ
  /-- Integrability of each density `w_i` with respect to `lebesgueSubMeasure K`. -/
  integrable_weight : ∀ i : Fin outDim, Integrable (weight i) (lebesgueSubMeasure K)
  /-- Bias vector `b ∈ ℝ^{outDim}`. -/
  bias : Fin outDim → ℝ

namespace FunctionalLayer

/-- Evaluation `(T^\mathfrak{f} ξ)_i = ∫_{u : K} ξ(u) * w_i(u) dμ(u) + b_i`. -/
noncomputable def eval {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {outDim : ℕ}
    (L : FunctionalLayer K outDim) (ξ : C(K, ℝ)) (i : Fin outDim) : ℝ :=
  (∫ u : K, ξ u * L.weight i u ∂(lebesgueSubMeasure K)) + L.bias i

lemma eval_def {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {outDim : ℕ}
    (L : FunctionalLayer K outDim) (ξ : C(K, ℝ)) (i : Fin outDim) :
    L.eval ξ i = (∫ u : K, ξ u * L.weight i u ∂(lebesgueSubMeasure K)) + L.bias i := by
  simp [eval]

/-- Continuity of `L.eval : C(K, ℝ) → (Fin outDim → ℝ)` when `K` is compact. -/
theorem continuous_eval {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {outDim : ℕ}
    (L : FunctionalLayer K outDim) :
    Continuous L.eval := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine continuous_pi fun i ↦ ?_
  set Cᵢ : ℝ := ∫ u : K, |L.weight i u| ∂(lebesgueSubMeasure K)
  have hCᵢ_nonneg : 0 ≤ Cᵢ := integral_nonneg fun _ ↦ abs_nonneg _
  refine Metric.continuous_iff.mpr fun ξ₀ ε hε ↦ ?_
  refine ⟨ε / (Cᵢ + 1), div_pos hε (by positivity), fun ξ hξ ↦ ?_⟩
  have hsub : L.eval ξ i - L.eval ξ₀ i =
      ∫ u : K, (ξ u - ξ₀ u) * L.weight i u ∂(lebesgueSubMeasure K) := by
    simp only [eval_def, add_sub_add_right_eq_sub]
    rw [← integral_sub]
    · congr 1 with u
      ring
    · exact (L.integrable_weight i).bdd_mul ξ.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ ξ.norm_coe_le_norm u)
    · exact (L.integrable_weight i).bdd_mul ξ₀.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ ξ₀.norm_coe_le_norm u)
  rw [Real.dist_eq, hsub]
  have hint_le : |∫ u : K, (ξ u - ξ₀ u) * L.weight i u ∂(lebesgueSubMeasure K)| ≤
      dist ξ ξ₀ * Cᵢ := by
    calc |∫ u : K, (ξ u - ξ₀ u) * L.weight i u ∂(lebesgueSubMeasure K)|
      _ ≤ ∫ u : K, |(ξ u - ξ₀ u) * L.weight i u| ∂(lebesgueSubMeasure K) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u : K, dist ξ ξ₀ * |L.weight i u| ∂(lebesgueSubMeasure K) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((L.integrable_weight i).abs.const_mul _) (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [dist_eq_norm]
          exact (ξ - ξ₀).norm_coe_le_norm u
      _ = dist ξ ξ₀ * Cᵢ := integral_const_mul _ _
  calc |∫ u : K, (ξ u - ξ₀ u) * L.weight i u ∂(lebesgueSubMeasure K)|
    _ ≤ dist ξ ξ₀ * Cᵢ := hint_le
    _ ≤ (ε / (Cᵢ + 1)) * Cᵢ := mul_le_mul_of_nonneg_right hξ.le hCᵢ_nonneg
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

end FunctionalLayer

/-- **Basis layer** (`T^\mathfrak{b}`, Definition 1(3)): an affine map `(Fin inDim → ℝ) → C(K', ℝ)`
parameterized by continuous basis functions `w_i ∈ C(K', ℝ)` and bias `b ∈ C(K', ℝ)`:
`(T^\mathfrak{b} y)(t) = ∑_{i=1}^{inDim} y_i w_i(t) + b(t)`. -/
@[ext]
structure BasisLayer {d' : ℕ}
    (K' : Set (EuclideanSpace ℝ (Fin d'))) (inDim : ℕ) where
  /-- Continuous basis functions `w_i ∈ C(K', ℝ)`. -/
  weight : Fin inDim → C(K', ℝ)
  /-- Continuous bias function `b ∈ C(K', ℝ)`. -/
  bias : C(K', ℝ)

namespace BasisLayer

/-- Evaluation `(T^\mathfrak{b} y)(t) = ∑ i, y i * w_i(t) + b(t)` as an element of `C(K', ℝ)`. -/
def eval {d' : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))} {inDim : ℕ}
    (L : BasisLayer K' inDim) (y : Fin inDim → ℝ) : C(K', ℝ) where
  toFun t := (∑ i : Fin inDim, y i * L.weight i t) + L.bias t
  continuous_toFun := by fun_prop

@[simp]
lemma eval_apply {d' : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))} {inDim : ℕ}
    (L : BasisLayer K' inDim) (y : Fin inDim → ℝ) (t : K') :
    L.eval y t = (∑ i : Fin inDim, y i * L.weight i t) + L.bias t := by
  simp [eval]

/-- Continuity of `L.eval : (Fin inDim → ℝ) → C(K', ℝ)` when `K'` is compact. -/
theorem continuous_eval {d' : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K') {inDim : ℕ}
    (L : BasisLayer K' inDim) :
    Continuous L.eval := by
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  set C₀ : ℝ := ∑ i : Fin inDim, ‖L.weight i‖
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine Metric.continuous_iff.mpr fun y₀ ε hε ↦ ?_
  refine ⟨ε / (C₀ + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro t
  rw [ContinuousMap.coe_sub, Pi.sub_apply]
  have hsub : L.eval y t - L.eval y₀ t =
      ∑ i : Fin inDim, (y i - y₀ i) * L.weight i t := by
    simp only [eval_apply, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Real.norm_eq_abs, hsub]
  have hsum_le : |∑ i : Fin inDim, (y i - y₀ i) * L.weight i t| ≤ dist y y₀ * C₀ := by
    calc |∑ i : Fin inDim, (y i - y₀ i) * L.weight i t|
      _ ≤ ∑ i : Fin inDim, |(y i - y₀ i) * L.weight i t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin inDim, dist y y₀ * ‖L.weight i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (dist_le_pi_dist y y₀ i) ((L.weight i).norm_coe_le_norm t)
            (abs_nonneg _) dist_nonneg
      _ = dist y y₀ * C₀ := by rw [← Finset.mul_sum]
  calc |∑ i : Fin inDim, (y i - y₀ i) * L.weight i t|
    _ ≤ dist y y₀ * C₀ := hsum_le
    _ ≤ (ε / (C₀ + 1)) * C₀ := mul_le_mul_of_nonneg_right hy.le hC₀_nonneg
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

end BasisLayer

/-! ### Two-Layer Infinite-Dimensional Neural Network Realizations -/

/-- Two-layer operator network `T^\mathfrak{o}_2 ∘ g ∘ T^\mathfrak{o}_1 : C(K, ℝ) → C(K', ℝ)`
from Theorem 2 (`thm:operator`). -/
noncomputable def realizeOperatorNet {d d'' d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {K'' : Set (EuclideanSpace ℝ (Fin d''))} (hK'' : IsCompact K'')
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K')
    (L₁ : OperatorLayer K K'') (g : C(ℝ, ℝ)) (L₂ : OperatorLayer K'' K')
    (f : C(K, ℝ)) : C(K', ℝ) :=
  L₂.eval hK'' hK' (g.comp (L₁.eval hK hK'' f))

lemma realizeOperatorNet_def {d d'' d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {K'' : Set (EuclideanSpace ℝ (Fin d''))} (hK'' : IsCompact K'')
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K')
    (L₁ : OperatorLayer K K'') (g : C(ℝ, ℝ)) (L₂ : OperatorLayer K'' K')
    (f : C(K, ℝ)) :
    realizeOperatorNet hK hK'' hK' L₁ g L₂ f =
      L₂.eval hK'' hK' (g.comp (L₁.eval hK hK'' f)) := by
  simp [realizeOperatorNet]

@[simp]
lemma realizeOperatorNet_apply {d d'' d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {K'' : Set (EuclideanSpace ℝ (Fin d''))} (hK'' : IsCompact K'')
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K')
    (L₁ : OperatorLayer K K'') (g : C(ℝ, ℝ)) (L₂ : OperatorLayer K'' K')
    (f : C(K, ℝ)) (y : K') :
    realizeOperatorNet hK hK'' hK' L₁ g L₂ f y =
      (∫ v : K'', g ((∫ u : K, f u * L₁.kernel (u, v) ∂(lebesgueSubMeasure K)) + L₁.bias v) *
        L₂.kernel (v, y) ∂(lebesgueSubMeasure K'')) + L₂.bias y := by
  simp [realizeOperatorNet, OperatorLayer.evalAt]

/-- Two-layer functional–basis network `T^\mathfrak{b} ∘ g ∘ T^\mathfrak{f} : C(K, ℝ) → C(K', ℝ)`
from Theorem 3 (`thm:fb`). -/
noncomputable def realizeFunctionalBasisNet {d d' N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (L₁ : FunctionalLayer K N) (g : ℝ → ℝ) (L₂ : BasisLayer K' N)
    (f : C(K, ℝ)) : C(K', ℝ) :=
  L₂.eval (NeuralNetwork.multidimAct g (L₁.eval f))

lemma realizeFunctionalBasisNet_def {d d' N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (L₁ : FunctionalLayer K N) (g : ℝ → ℝ) (L₂ : BasisLayer K' N)
    (f : C(K, ℝ)) :
    realizeFunctionalBasisNet L₁ g L₂ f =
      L₂.eval (NeuralNetwork.multidimAct g (L₁.eval f)) := by
  simp [realizeFunctionalBasisNet]

@[simp]
lemma realizeFunctionalBasisNet_apply {d d' N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (L₁ : FunctionalLayer K N) (g : ℝ → ℝ) (L₂ : BasisLayer K' N)
    (f : C(K, ℝ)) (y : K') :
    realizeFunctionalBasisNet L₁ g L₂ f y =
      (∑ i : Fin N, g ((∫ u : K, f u * L₁.weight i u ∂(lebesgueSubMeasure K)) + L₁.bias i) *
        L₂.weight i y) + L₂.bias y := by
  simp [realizeFunctionalBasisNet, FunctionalLayer.eval]

/-- Two-layer finite-to-basis network
`T^\mathfrak{b} ∘ g ∘ T^\mathfrak{n} : (Fin d → ℝ) → C(K', ℝ)` from Theorem 4 (`thm:basis`). -/
def realizeBasisNet {d d' N : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (L₁ : NeuralNetwork.AffineLayer d N) (g : ℝ → ℝ) (L₂ : BasisLayer K' N)
    (x : Fin d → ℝ) : C(K', ℝ) :=
  L₂.eval (NeuralNetwork.multidimAct g (L₁.eval x))

lemma realizeBasisNet_def {d d' N : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (L₁ : NeuralNetwork.AffineLayer d N) (g : ℝ → ℝ) (L₂ : BasisLayer K' N)
    (x : Fin d → ℝ) :
    realizeBasisNet L₁ g L₂ x =
      L₂.eval (NeuralNetwork.multidimAct g (L₁.eval x)) := by
  simp [realizeBasisNet]

@[simp]
lemma realizeBasisNet_apply {d d' N : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))}
    (L₁ : NeuralNetwork.AffineLayer d N) (g : ℝ → ℝ) (L₂ : BasisLayer K' N)
    (x : Fin d → ℝ) (y : K') :
    realizeBasisNet L₁ g L₂ x y =
      (∑ i : Fin N, g ((L₁.weight.mulVec x) i + L₁.bias i) * L₂.weight i y) + L₂.bias y := by
  simp [realizeBasisNet]

end LayerDefinitions

end Papers.arxiv_1910_01545
