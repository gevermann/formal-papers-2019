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

public import Papers.arxiv_1911_11187.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.Riemannian.Convex
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Hyperbolic Space and Cartan–Hadamard Manifold Reverse Hardy Refutations

Formalization of Subsections 3.2 and 3.3 (hyperbolic spaces $\mathbb{H}^n$ and Cartan–Hadamard
manifolds of constant sectional curvature $K_M \le 0$, together with concrete instantiations on
the upper half-space hyperbolic plane `TauCeti.UpperHalfSpace` and Euclidean plane $\mathbb{R}^2$,
joint non-vacuity witnesses, and formal refutations of Corollaries 3.3, 3.4, and 3.5(i)–(iv)) of
Aidyn Kassymov, Michael Ruzhansky, and Durvudkhan Suragan, *Reverse integral Hardy inequality on
metric measure spaces*, `arXiv:1911.11187v1`.

## Main declarations

* `Papers.arxiv_1911_11187.not_reverseHardyInequalityWith_of_connected_nontrivial`,
  `Papers.arxiv_1911_11187.not_conjugateReverseHardyInequalityWith_of_connected_nontrivial`:
  general refutations on any connected nontrivial Borel metric space equipped with an open-positive
  measure, requiring weight positivity $u(x) > 0$, $v(x) > 0$ only away from $x = a$.
* `Papers.arxiv_1911_11187.CartanHadamardManifold`: bundled $n$-dimensional ($n \ge 2$) complete
  simply connected smooth Riemannian manifold of constant sectional curvature $K \le 0$ equipped
  with its Riemannian distance and Riemannian volume `TauCeti.riemannianVolume`.
* `Papers.arxiv_1911_11187.upperHalfSpaceHyperbolic2`: concrete 2-dimensional hyperbolic space
  instantiation (`CartanHadamardManifold 2 (-1)`) built from `TauCeti.UpperHalfSpace`.
* `Papers.arxiv_1911_11187.euclideanCartanHadamard2`: concrete 2-dimensional flat Cartan–Hadamard
  manifold instantiation (`CartanHadamardManifold 2 0`) on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_1911_11187.corollary_3_3_hypotheses_nonvacuous`,
  `Papers.arxiv_1911_11187.not_corollary_3_3`: joint non-vacuity and refutation of Corollary 3.3.
* `Papers.arxiv_1911_11187.corollary_3_4_hypotheses_nonvacuous`,
  `Papers.arxiv_1911_11187.not_corollary_3_4`: joint non-vacuity and refutation of Corollary 3.4.
* `Papers.arxiv_1911_11187.corollary_3_5_i_hypotheses_nonvacuous`,
  `Papers.arxiv_1911_11187.not_corollary_3_5_i`,
  `Papers.arxiv_1911_11187.corollary_3_5_ii_hypotheses_nonvacuous`,
  `Papers.arxiv_1911_11187.not_corollary_3_5_ii`,
  `Papers.arxiv_1911_11187.corollary_3_5_iii_hypotheses_nonvacuous`,
  `Papers.arxiv_1911_11187.not_corollary_3_5_iii`,
  `Papers.arxiv_1911_11187.corollary_3_5_iv_hypotheses_nonvacuous`,
  `Papers.arxiv_1911_11187.not_corollary_3_5_iv`: joint non-vacuity and refutations of all four
  clauses of Corollary 3.5.

## Source correspondence

* Corollary 3.3 (`main.tex:747-756`): `corollary_3_3_hypotheses_nonvacuous`, `not_corollary_3_3`.
* Corollary 3.4 (`main.tex:803-810`): `corollary_3_4_hypotheses_nonvacuous`, `not_corollary_3_4`.
* Corollary 3.5(i)–(iv) (`main.tex:864-894`): `corollary_3_5_i_hypotheses_nonvacuous`,
  `not_corollary_3_5_i`, `corollary_3_5_ii_hypotheses_nonvacuous`, `not_corollary_3_5_ii`,
  `corollary_3_5_iii_hypotheses_nonvacuous`, `not_corollary_3_5_iii`,
  `corollary_3_5_iv_hypotheses_nonvacuous`, `not_corollary_3_5_iv`.

## Mathematical notes

1. In Corollary 3.4 (`main.tex:806, 808`), the outer complement domain is printed as
   $\mathbb{X} \setminus B(a, |x|_a)$ (standing for $\mathbb{H}^n \setminus B(a, |x|_a)$), and the
   prose omits the condition $C > 0$ present in the companion statements (`main.tex:752, 871, 876,
   883, 889`).
2. In Corollary 3.5(i)–(ii) (`main.tex:869, 874`), the basepoint subscript $a$ is omitted on
   $|x|^\beta$ and $|x|^\alpha$ in the displayed equations, although `main.tex:857, 867, 872`
   explicitly specify $u(x) = |x|_a^\alpha$, $v(x) = |x|_a^\beta$. In Corollary 3.5(iii)
   (`main.tex:878`), the inline text writes $v(x) = (\sinh |x|_a)^\beta$ whereas `main.tex:861` and
   display equation `(3.32)` (`main.tex:881`) write $(\sinh \sqrt{-K_M} |x|_a)^\beta$ (both coincide
   at $K_M = -1$).
3. Corollaries 3.3, 3.4, and 3.5(i)–(iv) all apply the false sufficiency claims of Theorems 2.4 and
   2.5 and fail on every hyperbolic space $\mathbb{H}^n$ and Cartan–Hadamard manifold ($n \ge 2$)
   for every $C > 0$.
-/

public section

namespace Papers.arxiv_1911_11187

open Bundle CovariantDerivative MeasureTheory Metric Filter Set Manifold
open scoped ENNReal NNReal Topology ContDiff Manifold

universe u

/-- On any connected nontrivial metric space $(M, d)$, around every point $a \in M$ there exist a
radius $r_0 > 0$ and nonempty open subsets $U_{\mathrm{in}} \subseteq B(a, r_0) \setminus \{a\}$ and
$U_{\mathrm{out}} \subseteq \{y \in M : r_0 < d(a, y)\}$. -/
private lemma exists_punctured_ball_and_exterior_open {M : Type u}
    [MetricSpace M] [ConnectedSpace M] [Nontrivial M] (a : M) :
    ∃ (r₀ : ℝ) (U_in U_out : Set M),
      0 < r₀ ∧
      IsOpen U_in ∧ U_in.Nonempty ∧ U_in ⊆ Metric.ball a r₀ \ {a} ∧
      IsOpen U_out ∧ U_out.Nonempty ∧ U_out ⊆ {y : M | r₀ < dist a y} := by
  obtain ⟨b, hab⟩ := exists_ne a
  let r₀ : ℝ := dist a b / 2
  have hr₀ : 0 < r₀ := half_pos (dist_pos.mpr hab.symm)
  let U_in : Set M := Metric.ball a r₀ \ {a}
  let U_out : Set M := Metric.ball b r₀
  have hU_in_open : IsOpen U_in := Metric.isOpen_ball.sdiff isClosed_singleton
  have hU_in_ne : U_in.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hsub : Metric.ball a r₀ ⊆ ({a} : Set M) := sdiff_eq_empty.mp h_empty
    have heq : Metric.ball a r₀ = ({a} : Set M) :=
      Subset.antisymm hsub (singleton_subset_iff.mpr (Metric.mem_ball_self hr₀))
    have hclopen : IsClopen ({a} : Set M) :=
      ⟨isClosed_singleton, heq ▸ Metric.isOpen_ball⟩
    have huniv : ({a} : Set M) = univ := hclopen.eq_univ ⟨a, rfl⟩
    have hb_mem : b ∈ ({a} : Set M) := huniv ▸ mem_univ b
    exact hab (mem_singleton_iff.mp hb_mem)
  have hU_out_open : IsOpen U_out := Metric.isOpen_ball
  have hU_out_ne : U_out.Nonempty := ⟨b, Metric.mem_ball_self hr₀⟩
  have hU_out_sub : U_out ⊆ {y : M | r₀ < dist a y} := by
    intro y hy
    have hyb : dist y b < r₀ := Metric.mem_ball.mp hy
    have htri : dist a b ≤ dist a y + dist y b := dist_triangle a y b
    dsimp [r₀] at hyb ⊢
    linarith
  exact ⟨r₀, U_in, U_out, hr₀, hU_in_open, hU_in_ne, Subset.rfl, hU_out_open, hU_out_ne,
    hU_out_sub⟩

/-- On any connected nontrivial Borel metric space $(M, \mu)$ with `[μ.IsOpenPosMeasure]`, no
constant $C > 0$ satisfies `ReverseHardyInequalityWith μ a p q u v C` for $p \in (0, 1)$, $q < 0$,
and weights $u, v$ strictly positive on $M \setminus \{a\}$ with $v$ measurable. -/
theorem not_reverseHardyInequalityWith_of_connected_nontrivial {M : Type u}
    [MetricSpace M] [ConnectedSpace M] [Nontrivial M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [μ.IsOpenPosMeasure] (a : M)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0)
    {u v : M → ℝ} (hu : ∀ x ≠ a, 0 < u x) (hv : ∀ x ≠ a, 0 < v x) (hv_meas : Measurable v)
    {C : ℝ} (hC : 0 < C) :
    ¬ ReverseHardyInequalityWith μ a p q u v C := by
  intro hHardy
  obtain ⟨r₀, U_in, U_out, hr₀, hU_in_open, hU_in_ne, hU_in_sub, hU_out_open, hU_out_ne,
    hU_out_sub⟩ := exists_punctured_ball_and_exterior_open a
  have hU_in_pos : 0 < μ U_in := hU_in_open.measure_pos μ hU_in_ne
  have hU_out_pos : 0 < μ U_out := hU_out_open.measure_pos μ hU_out_ne
  let f : M → ℝ := U_out.indicator fun _ ↦ (1 : ℝ)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_meas : Measurable f := measurable_const.indicator hU_out_open.measurableSet
  have hineq := (reverseHardyInequalityWith_iff μ a p q u v C).mp hHardy f hf0 hf_meas
  have hLHS_zero : reverseHardyLHS μ a q u f = 0 := by
    rw [reverseHardyLHS_def]
    have houter_top :
        (∫⁻ x, (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) ^ q *
          ENNReal.ofReal (u x) ∂μ) = ⊤ := by
      have hge :
          ∫⁻ _ in U_in, (⊤ : ℝ≥0∞) ∂μ ≤
            ∫⁻ x, (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) ^ q *
              ENNReal.ofReal (u x) ∂μ := by
        calc
          ∫⁻ _ in U_in, (⊤ : ℝ≥0∞) ∂μ =
              ∫⁻ x in U_in,
                (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) ^ q *
                  ENNReal.ofReal (u x) ∂μ := by
            refine setLIntegral_congr_fun hU_in_open.measurableSet fun x hx ↦ ?_
            obtain ⟨hx_ball, hx_ne⟩ := hU_in_sub hx
            have hrx : distFrom a x < r₀ := by
              rw [distFrom_def, dist_comm]
              exact Metric.mem_ball.mp hx_ball
            have hinner0 :
                (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) = 0 := by
              have hzero :
                  ∀ y ∈ Metric.ball a (distFrom a x), ENNReal.ofReal (f y) = 0 := by
                intro y hy
                have hy_lt : dist a y < r₀ := by
                  rw [dist_comm]
                  exact Metric.mem_ball.mp (Metric.ball_subset_ball hrx.le hy)
                have hy_not : y ∉ U_out := fun hyo ↦ hy_lt.not_gt (hU_out_sub hyo)
                simp [f, hy_not]
              rw [setLIntegral_congr_fun measurableSet_ball hzero, lintegral_zero]
            rw [hinner0, ENNReal.zero_rpow_of_neg hq,
              ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hu x hx_ne)).ne']
          _ ≤ _ := setLIntegral_le_lintegral _ _
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hU_in_pos.ne'] at hge
      exact top_le_iff.mp hge
    rw [houter_top, ENNReal.top_rpow_of_neg (one_div_neg.mpr hq)]
  have hRHS_pos : 0 < ENNReal.ofReal C * reverseHardyRHS μ p v f := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' ?_
    rw [reverseHardyRHS_def]
    intro hrpow0
    rcases ENNReal.rpow_eq_zero_iff.mp hrpow0 with ⟨hint0, _⟩ | ⟨_, hneg⟩
    · have hU_int0 : ∫⁻ x in U_out, ENNReal.ofReal (v x) ∂μ = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          ∫⁻ x in U_out, ENNReal.ofReal (v x) ∂μ =
              ∫⁻ x in U_out, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ := by
            refine setLIntegral_congr_fun hU_out_open.measurableSet fun x hx ↦ ?_
            simp [f, hx]
          _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ :=
            setLIntegral_le_lintegral _ _
          _ = 0 := hint0
      rw [lintegral_eq_zero_iff (f := fun x ↦ ENNReal.ofReal (v x))
        (ENNReal.measurable_ofReal.comp hv_meas)] at hU_int0
      have hfalse : ∀ᵐ _ ∂(μ.restrict U_out), False := by
        filter_upwards [hU_int0, ae_restrict_mem hU_out_open.measurableSet] with x hx hxo
        have hx_ne : x ≠ a := by
          intro hxa
          have hgt := hU_out_sub hxo
          simp [hxa, hr₀.not_gt] at hgt
        exact (ENNReal.ofReal_pos.mpr (hv x hx_ne)).ne' hx
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hU_out_pos.ne' hfalse
    · linarith [one_div_pos.mpr hp.1]
  rw [hLHS_zero] at hineq
  exact hRHS_pos.not_ge hineq

/-- On any connected nontrivial Borel metric space $(M, \mu)$ with `[μ.IsOpenPosMeasure]`, no
constant $C > 0$ satisfies `ConjugateReverseHardyInequalityWith μ a p q u v C` for $p \in (0, 1)$,
$q < 0$, and weights $u, v$ strictly positive on $M \setminus \{a\}$ with $v$ measurable. -/
theorem not_conjugateReverseHardyInequalityWith_of_connected_nontrivial {M : Type u}
    [MetricSpace M] [ConnectedSpace M] [Nontrivial M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [μ.IsOpenPosMeasure] (a : M)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0)
    {u v : M → ℝ} (hu : ∀ x ≠ a, 0 < u x) (hv : ∀ x ≠ a, 0 < v x) (hv_meas : Measurable v)
    {C : ℝ} (hC : 0 < C) :
    ¬ ConjugateReverseHardyInequalityWith μ a p q u v C := by
  intro hHardy
  obtain ⟨r₀, U_in, U_out, hr₀, hU_in_open, hU_in_ne, hU_in_sub, hU_out_open, hU_out_ne,
    hU_out_sub⟩ := exists_punctured_ball_and_exterior_open a
  have hU_in_pos : 0 < μ U_in := hU_in_open.measure_pos μ hU_in_ne
  have hU_out_pos : 0 < μ U_out := hU_out_open.measure_pos μ hU_out_ne
  let f : M → ℝ := U_in.indicator fun _ ↦ (1 : ℝ)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_meas : Measurable f := measurable_const.indicator hU_in_open.measurableSet
  have hineq := (conjugateReverseHardyInequalityWith_iff μ a p q u v C).mp hHardy f hf0 hf_meas
  have hLHS_zero : conjugateReverseHardyLHS μ a q u f = 0 := by
    rw [conjugateReverseHardyLHS_def]
    have houter_top :
        (∫⁻ x, (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) ^ q *
          ENNReal.ofReal (u x) ∂μ) = ⊤ := by
      have hge :
          ∫⁻ _ in U_out, (⊤ : ℝ≥0∞) ∂μ ≤
            ∫⁻ x, (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) ^ q *
              ENNReal.ofReal (u x) ∂μ := by
        calc
          ∫⁻ _ in U_out, (⊤ : ℝ≥0∞) ∂μ =
              ∫⁻ x in U_out,
                (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) ^ q *
                  ENNReal.ofReal (u x) ∂μ := by
            refine setLIntegral_congr_fun hU_out_open.measurableSet fun x hx ↦ ?_
            have hrx : r₀ < distFrom a x := by
              rw [distFrom_def]
              exact hU_out_sub hx
            have hx_ne : x ≠ a := by
              intro hxa
              rw [hxa, distFrom_self] at hrx
              exact hr₀.not_gt hrx
            have hinner0 :
                (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) = 0 := by
              have hzero :
                  ∀ y ∈ (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) = 0 := by
                intro y hy
                have hy_not : y ∉ U_in := fun hyi ↦
                  hy (Metric.ball_subset_ball hrx.le (hU_in_sub hyi).1)
                simp [f, hy_not]
              rw [setLIntegral_congr_fun measurableSet_ball.compl hzero, lintegral_zero]
            rw [hinner0, ENNReal.zero_rpow_of_neg hq,
              ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hu x hx_ne)).ne']
          _ ≤ _ := setLIntegral_le_lintegral _ _
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hU_out_pos.ne'] at hge
      exact top_le_iff.mp hge
    rw [houter_top, ENNReal.top_rpow_of_neg (one_div_neg.mpr hq)]
  have hRHS_pos : 0 < ENNReal.ofReal C * reverseHardyRHS μ p v f := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' ?_
    rw [reverseHardyRHS_def]
    intro hrpow0
    rcases ENNReal.rpow_eq_zero_iff.mp hrpow0 with ⟨hint0, _⟩ | ⟨_, hneg⟩
    · have hU_int0 : ∫⁻ x in U_in, ENNReal.ofReal (v x) ∂μ = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          ∫⁻ x in U_in, ENNReal.ofReal (v x) ∂μ =
              ∫⁻ x in U_in, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ := by
            refine setLIntegral_congr_fun hU_in_open.measurableSet fun x hx ↦ ?_
            simp [f, hx]
          _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ :=
            setLIntegral_le_lintegral _ _
          _ = 0 := hint0
      rw [lintegral_eq_zero_iff (f := fun x ↦ ENNReal.ofReal (v x))
        (ENNReal.measurable_ofReal.comp hv_meas)] at hU_int0
      have hfalse : ∀ᵐ _ ∂(μ.restrict U_in), False := by
        filter_upwards [hU_int0, ae_restrict_mem hU_in_open.measurableSet] with x hx hxi
        exact (ENNReal.ofReal_pos.mpr (hv x (hU_in_sub hxi).2)).ne' hx
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hU_in_pos.ne' hfalse
    · linarith [one_div_pos.mpr hp.1]
  rw [hLHS_zero] at hineq
  exact hRHS_pos.not_ge hineq

/-! ### Bundled Cartan–Hadamard Manifolds and Hyperbolic Spaces -/

/-- An $n$-dimensional ($n \ge 2$) Cartan–Hadamard manifold of constant sectional curvature
$K \le 0$: a complete, simply connected, smooth Riemannian manifold modeled on an $n$-dimensional
real inner product space, equipped with its Riemannian distance and Riemannian volume. -/
structure CartanHadamardManifold (n : ℕ) (K : ℝ) where
  /-- Underlying manifold carrier $M$. -/
  Carrier : Type
  dim_ge_two : 2 ≤ n
  curvature_nonpos : K ≤ 0
  /-- Model $n$-dimensional real inner product space. -/
  Model : Type
  [normedModel : NormedAddCommGroup Model]
  [innerModel : InnerProductSpace ℝ Model]
  [finDimModel : FiniteDimensional ℝ Model]
  finrank_model : Module.finrank ℝ Model = n
  [metricSpace : MetricSpace Carrier]
  [measSpace : MeasurableSpace Carrier]
  [borelSpace : BorelSpace Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  [nontrivial : Nontrivial Carrier]
  [charted : ChartedSpace Model Carrier]
  [isManifold : IsManifold 𝓘(ℝ, Model) ∞ Carrier]
  [riemBundle : RiemannianBundle (fun x : Carrier ↦ TangentSpace 𝓘(ℝ, Model) x)]
  [contRiem :
    IsContinuousRiemannianBundle Model
      (fun x : Carrier ↦ TangentSpace 𝓘(ℝ, Model) x)]
  [contMDiffRiem :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Model) ∞ Model
      (fun x : Carrier ↦ TangentSpace 𝓘(ℝ, Model) x)]
  [isRiemManifold : IsRiemannianManifold 𝓘(ℝ, Model) Carrier]
  [complete : CompleteSpace Carrier]
  [simplyConnected : SimplyConnectedSpace Carrier]
  /-- Constant sectional curvature $K$ of the Levi-Civita connection. -/
  constantSectionalCurvature :
    (leviCivitaConnection 𝓘(ℝ, Model) Carrier).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Model)) K

attribute [local instance] CartanHadamardManifold.normedModel CartanHadamardManifold.innerModel
  CartanHadamardManifold.finDimModel CartanHadamardManifold.metricSpace
  CartanHadamardManifold.measSpace CartanHadamardManifold.borelSpace
  CartanHadamardManifold.secondCountable CartanHadamardManifold.nontrivial
  CartanHadamardManifold.charted CartanHadamardManifold.isManifold
  CartanHadamardManifold.riemBundle CartanHadamardManifold.contRiem
  CartanHadamardManifold.contMDiffRiem
  CartanHadamardManifold.isRiemManifold CartanHadamardManifold.complete
  CartanHadamardManifold.simplyConnected

namespace CartanHadamardManifold

/-- Canonical Riemannian volume measure on a Cartan–Hadamard manifold. -/
noncomputable def volumeMeasure {n : ℕ} {K : ℝ} (M : CartanHadamardManifold n K) :
    Measure M.Carrier :=
  TauCeti.riemannianVolume 𝓘(ℝ, M.Model) M.Carrier

instance {n : ℕ} {K : ℝ} (M : CartanHadamardManifold n K) :
    (M.volumeMeasure).IsOpenPosMeasure :=
  TauCeti.isOpenPosMeasure_riemannianVolume

instance {n : ℕ} {K : ℝ} (M : CartanHadamardManifold n K) : ConnectedSpace M.Carrier :=
  inferInstance

end CartanHadamardManifold

/-- An $n$-dimensional ($n \ge 2$) hyperbolic space $\mathbb{H}^n$: a complete simply connected
Riemannian manifold of dimension $n$ and constant sectional curvature $-1$. -/
abbrev HyperbolicSpaceManifold (n : ℕ) : Type _ := CartanHadamardManifold n (-1)

section ConcreteManifolds

private abbrev P₂ : Type := WithLp 2 (ℝ × ℝ)
private abbrev H₂ : Type := TauCeti.UpperHalfSpace ℝ

@[instance_reducible]
private noncomputable def h₂MetricSpace : MetricSpace H₂ :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, P₂) H₂

@[instance_reducible]
private noncomputable def h₂MeasSpace : MeasurableSpace H₂ :=
  borel H₂

private lemma h₂BorelSpace : @BorelSpace H₂ inferInstance h₂MeasSpace := by
  let _ : MeasurableSpace H₂ := h₂MeasSpace
  exact ⟨rfl⟩

private lemma h₂SecondCountable : SecondCountableTopology H₂ := by
  let toOpens : H₂ → TauCeti.upperHalfSpaceOpens ℝ :=
    fun x ↦ ⟨(x : P₂), TauCeti.mem_upperHalfSpaceOpens.mpr
      ((TauCeti.UpperHalfSpace.snd_coe x).symm ▸ TauCeti.UpperHalfSpace.height_pos x)⟩
  let fromOpens : TauCeti.upperHalfSpaceOpens ℝ → H₂ :=
    fun p ↦ TauCeti.UpperHalfSpace.mk p.1 (TauCeti.mem_upperHalfSpaceOpens.mp p.2)
  have hto : Continuous toOpens :=
    TauCeti.UpperHalfSpace.contMDiff_coe.continuous.subtype_mk _
  have hfrom_mdiff : ContMDiff 𝓘(ℝ, P₂) 𝓘(ℝ, P₂) ∞ fromOpens := by
    rw [← TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff]
    have hcomp : TauCeti.UpperHalfSpace.coe ∘ fromOpens = Subtype.val :=
      funext fun p ↦ TauCeti.UpperHalfSpace.coe_mk p.1 _
    rw [hcomp]
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff (TauCeti.upperHalfSpaceOpens ℝ) id).mpr
      contMDiff_id
  have hhomeo : H₂ ≃ₜ TauCeti.upperHalfSpaceOpens ℝ :=
    { toFun := toOpens
      invFun := fromOpens
      left_inv := fun x ↦ by simp [toOpens, fromOpens]
      right_inv := fun p ↦ by ext; simp [toOpens, fromOpens]
      continuous_toFun := hto
      continuous_invFun := hfrom_mdiff.continuous }
  exact hhomeo.secondCountableTopology

private lemma h₂Nontrivial : Nontrivial H₂ := by
  let p₁ : P₂ := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  let p₂ : P₂ := WithLp.toLp 2 ((0 : ℝ), (2 : ℝ))
  refine ⟨TauCeti.UpperHalfSpace.mk p₁ zero_lt_one,
    TauCeti.UpperHalfSpace.mk p₂ zero_lt_two, fun h ↦ ?_⟩
  have hh1 := TauCeti.UpperHalfSpace.height_mk p₁ zero_lt_one
  have hh2 := TauCeti.UpperHalfSpace.height_mk p₂ zero_lt_two
  have hh : (TauCeti.UpperHalfSpace.mk p₁ zero_lt_one).height =
      (TauCeti.UpperHalfSpace.mk p₂ zero_lt_two).height :=
    congrArg TauCeti.UpperHalfSpace.height h
  rw [hh1, hh2] at hh
  norm_num [p₁, p₂] at hh

/-- Concrete 2-dimensional hyperbolic space $\mathbb{H}^2$ built from the upper half-space model
`TauCeti.UpperHalfSpace ℝ` with its complete Riemannian metric of constant sectional curvature
$-1$. -/
noncomputable def upperHalfSpaceHyperbolic2 : HyperbolicSpaceManifold 2 where
  Carrier := H₂
  dim_ge_two := le_rfl
  curvature_nonpos := by norm_num
  Model := P₂
  normedModel := inferInstance
  innerModel := inferInstance
  finDimModel := inferInstance
  finrank_model := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  metricSpace := h₂MetricSpace
  measSpace := h₂MeasSpace
  borelSpace := h₂BorelSpace
  secondCountable := h₂SecondCountable
  nontrivial := h₂Nontrivial
  charted := inferInstance
  isManifold := inferInstance
  riemBundle := inferInstance
  contRiem := inferInstance
  contMDiffRiem := inferInstance
  isRiemManifold := by
    let _ : MetricSpace H₂ := h₂MetricSpace
    exact inferInstance
  complete := TauCeti.UpperHalfSpace.completeSpace_of_riemannianMetric
  simplyConnected := inferInstance
  constantSectionalCurvature := TauCeti.UpperHalfSpace.hasConstantSectionalCurvature (E := ℝ)

/-- Concrete 2-dimensional flat Cartan–Hadamard manifold ($K_M = 0$) on Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanCartanHadamard2 : CartanHadamardManifold 2 0 where
  Carrier := EuclideanSpace ℝ (Fin 2)
  dim_ge_two := le_rfl
  curvature_nonpos := le_rfl
  Model := EuclideanSpace ℝ (Fin 2)
  normedModel := inferInstance
  innerModel := inferInstance
  finDimModel := inferInstance
  finrank_model := finrank_euclideanSpace_fin
  metricSpace := inferInstance
  measSpace := inferInstance
  borelSpace := inferInstance
  secondCountable := inferInstance
  nontrivial := inferInstance
  charted := inferInstance
  isManifold := inferInstance
  riemBundle := inferInstance
  contRiem :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞)
  contMDiffRiem := inferInstance
  isRiemManifold := inferInstance
  complete := inferInstance
  simplyConnected := inferInstance
  constantSectionalCurvature :=
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space

end ConcreteManifolds

/-- Basepoint in `upperHalfSpaceHyperbolic2` (`(0, 1)` in the upper half-plane). -/
noncomputable def hyperbolicBasepoint2 : upperHalfSpaceHyperbolic2.Carrier :=
  TauCeti.UpperHalfSpace.mk (E := ℝ) (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) zero_lt_one

/-- Origin basepoint in `euclideanCartanHadamard2`. -/
noncomputable def euclideanBasepoint2 : euclideanCartanHadamard2.Carrier :=
  (0 : EuclideanSpace ℝ (Fin 2))

/-- Hyperbolic-sine radial weight $x \mapsto (\sinh(\sqrt{-K}\,|x|_a))^\gamma$ on a metric space. -/
noncomputable def sinhDistWeight {X : Type u} [MetricSpace X] (K : ℝ) (a : X) (γ : ℝ)
    (x : X) : ℝ :=
  Real.sinh (Real.sqrt (-K) * distFrom a x) ^ γ

/-- Power radial weight $x \mapsto |x|_a^\gamma$ on a metric space. -/
noncomputable def powerDistWeight {X : Type u} [MetricSpace X] (a : X) (γ : ℝ) (x : X) : ℝ :=
  distFrom a x ^ γ

private lemma continuous_distFrom_aux {X : Type u} [MetricSpace X] (a : X) :
    Continuous (distFrom a) := by
  have heq : distFrom a = fun x : X ↦ dist a x := funext (distFrom_def a)
  rw [heq]
  exact continuous_const.dist continuous_id

private lemma sinhDistWeight_pos_of_ne {X : Type u} [MetricSpace X] {K : ℝ} (hK : K < 0)
    (a : X) (γ : ℝ) {x : X} (hx : x ≠ a) :
    0 < sinhDistWeight K a γ x := by
  dsimp [sinhDistWeight]
  have hd : 0 < distFrom a x := by
    rw [distFrom_def]
    exact dist_pos.mpr hx.symm
  have hs : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have ht : 0 < Real.sqrt (-K) * distFrom a x := mul_pos hs hd
  have hsinh : 0 < Real.sinh (Real.sqrt (-K) * distFrom a x) := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-(Real.sqrt (-K) * distFrom a x)) <
        Real.exp (Real.sqrt (-K) * distFrom a x) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  exact Real.rpow_pos_of_pos hsinh γ

private lemma measurable_sinhDistWeight {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (K : ℝ) (a : X) (γ : ℝ) :
    Measurable (sinhDistWeight K a γ) := by
  have hcont : Continuous fun x : X ↦ Real.sinh (Real.sqrt (-K) * distFrom a x) :=
    Real.continuous_sinh.comp (continuous_const.mul (continuous_distFrom_aux a))
  exact hcont.measurable.pow_const γ

private lemma powerDistWeight_pos_of_ne {X : Type u} [MetricSpace X] (a : X) (γ : ℝ)
    {x : X} (hx : x ≠ a) :
    0 < powerDistWeight a γ x := by
  dsimp [powerDistWeight]
  have hd : 0 < distFrom a x := by
    rw [distFrom_def]
    exact dist_pos.mpr hx.symm
  exact Real.rpow_pos_of_pos hd γ

private lemma measurable_powerDistWeight {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (a : X) (γ : ℝ) :
    Measurable (powerDistWeight a γ) :=
  (continuous_distFrom_aux a).measurable.pow_const γ

/-! ### Subsection 3.2: Hyperbolic Space Refutations -/

/-- Joint non-vacuity of all standing and local hypotheses of the hyperbolic-space reverse Hardy
inequality on $\mathbb{H}^2$ (`upperHalfSpaceHyperbolic2`): with $n = 2$, $p = 1/2 \in (0, 1)$,
$q = -1 < 0$, $\alpha = -3/2$, and $\beta = -3/4$, we have $0 \le \alpha + n < 1$,
$\beta(1 - p') + n > 0$, and $\frac{\alpha + n}{q} + \frac{\beta(1 - p') + n}{p'} \ge \frac{1}{q} +
\frac{1}{p'}$. -/
theorem corollary_3_3_hypotheses_nonvacuous :
    ∃ (n : ℕ) (H : HyperbolicSpaceManifold n) (_a : H.Carrier) (p q α β : ℝ),
      q < 0 ∧
      p ∈ Ioo (0 : ℝ) 1 ∧
      0 ≤ α + (n : ℝ) ∧
      α + (n : ℝ) < 1 ∧
      β * (1 - conjugateExponent p) + (n : ℝ) > 0 ∧
      (α + (n : ℝ)) / q + (β * (1 - conjugateExponent p) + (n : ℝ)) / conjugateExponent p ≥
        1 / q + 1 / conjugateExponent p := by
  refine ⟨2, upperHalfSpaceHyperbolic2, hyperbolicBasepoint2, 1 / 2, -1, -3 / 2, -3 / 4,
    by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_, ?_⟩
  · rw [conjugateExponent_def]
    norm_num
  · rw [conjugateExponent_def]
    norm_num

/-- Formal refutation of the hyperbolic-space reverse Hardy sufficiency claim: even when all
standing and parameter hypotheses hold on $\mathbb{H}^n$, no constant $C > 0$ satisfies the reverse
integral Hardy inequality with weights $(\sinh |x|_a)^\alpha$ and $(\sinh |x|_a)^\beta$. -/
theorem not_corollary_3_3 :
    ¬ (∀ (n : ℕ) (H : HyperbolicSpaceManifold n) (a : H.Carrier) {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        0 ≤ α + (n : ℝ) → α + (n : ℝ) < 1 →
        β * (1 - conjugateExponent p) + (n : ℝ) > 0 →
        (α + (n : ℝ)) / q + (β * (1 - conjugateExponent p) + (n : ℝ)) / conjugateExponent p ≥
          1 / q + 1 / conjugateExponent p →
        ∃ C : ℝ, 0 < C ∧
          ReverseHardyInequalityWith H.volumeMeasure a p q
            (fun x ↦ Real.sinh (distFrom a x) ^ α)
            (fun x ↦ Real.sinh (distFrom a x) ^ β) C) := by
  intro hall
  obtain ⟨n, H, a, p, q, α, β, hq, hp, h1, h2, h3, h4⟩ := corollary_3_3_hypotheses_nonvacuous
  obtain ⟨C, hC, hHardy⟩ := hall n H a hq hp h1 h2 h3 h4
  have hrew : ∀ γ : ℝ, (fun x : H.Carrier ↦ Real.sinh (distFrom a x) ^ γ) =
      sinhDistWeight (-1) a γ := by
    intro γ
    ext x
    simp [sinhDistWeight]
  rw [hrew α, hrew β] at hHardy
  exact not_reverseHardyInequalityWith_of_connected_nontrivial H.volumeMeasure a hp hq
    (fun _ hx ↦ sinhDistWeight_pos_of_ne (by norm_num) a α hx)
    (fun _ hx ↦ sinhDistWeight_pos_of_ne (by norm_num) a β hx)
    (measurable_sinhDistWeight (-1) a β) hC hHardy

/-- Joint non-vacuity of all standing and local hypotheses of the hyperbolic-space conjugate reverse
Hardy inequality on $\mathbb{H}^2$ (`upperHalfSpaceHyperbolic2`): with $n = 2$, $p = 1/2$,
$q = -1 < 0$, $\alpha = -3/2$, and $\beta = -3/4$, we have $\alpha + n > 0$,
$0 \le \beta(1 - p') + n < 1$, and
$\frac{\alpha + n}{q} + \frac{\beta(1 - p') + n}{p'} \ge \frac{1}{q} + \frac{1}{p'}$. -/
theorem corollary_3_4_hypotheses_nonvacuous :
    ∃ (n : ℕ) (H : HyperbolicSpaceManifold n) (_a : H.Carrier) (p q α β : ℝ),
      q < 0 ∧
      p ∈ Ioo (0 : ℝ) 1 ∧
      α + (n : ℝ) > 0 ∧
      1 > β * (1 - conjugateExponent p) + (n : ℝ) ∧
      β * (1 - conjugateExponent p) + (n : ℝ) ≥ 0 ∧
      (α + (n : ℝ)) / q + (β * (1 - conjugateExponent p) + (n : ℝ)) / conjugateExponent p ≥
        1 / q + 1 / conjugateExponent p := by
  refine ⟨2, upperHalfSpaceHyperbolic2, hyperbolicBasepoint2, 1 / 2, -1, -3 / 2, -3 / 4,
    by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_⟩
  · rw [conjugateExponent_def]
    norm_num
  · rw [conjugateExponent_def]
    norm_num
  · rw [conjugateExponent_def]
    norm_num

/-- Formal refutation of the hyperbolic-space conjugate reverse Hardy sufficiency claim: even when
all standing and parameter hypotheses hold on $\mathbb{H}^n$, no constant $C > 0$ satisfies the
conjugate reverse integral Hardy inequality with weights $(\sinh |x|_a)^\alpha$ and
$(\sinh |x|_a)^\beta$. -/
theorem not_corollary_3_4 :
    ¬ (∀ (n : ℕ) (H : HyperbolicSpaceManifold n) (a : H.Carrier) {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        α + (n : ℝ) > 0 →
        1 > β * (1 - conjugateExponent p) + (n : ℝ) →
        β * (1 - conjugateExponent p) + (n : ℝ) ≥ 0 →
        (α + (n : ℝ)) / q + (β * (1 - conjugateExponent p) + (n : ℝ)) / conjugateExponent p ≥
          1 / q + 1 / conjugateExponent p →
        ∃ C : ℝ, 0 < C ∧
          ConjugateReverseHardyInequalityWith H.volumeMeasure a p q
            (fun x ↦ Real.sinh (distFrom a x) ^ α)
            (fun x ↦ Real.sinh (distFrom a x) ^ β) C) := by
  intro hall
  obtain ⟨n, H, a, p, q, α, β, hq, hp, h1, h2, h3, h4⟩ := corollary_3_4_hypotheses_nonvacuous
  obtain ⟨C, hC, hHardy⟩ := hall n H a hq hp h1 h2 h3 h4
  have hrew : ∀ γ : ℝ, (fun x : H.Carrier ↦ Real.sinh (distFrom a x) ^ γ) =
      sinhDistWeight (-1) a γ := by
    intro γ
    ext x
    simp [sinhDistWeight]
  rw [hrew α, hrew β] at hHardy
  exact not_conjugateReverseHardyInequalityWith_of_connected_nontrivial H.volumeMeasure a hp hq
    (fun _ hx ↦ sinhDistWeight_pos_of_ne (by norm_num) a α hx)
    (fun _ hx ↦ sinhDistWeight_pos_of_ne (by norm_num) a β hx)
    (measurable_sinhDistWeight (-1) a β) hC hHardy

/-! ### Subsection 3.3: Cartan–Hadamard Manifold Refutations -/

/-- Joint non-vacuity of all standing and local hypotheses of the flat ($K_M = 0$) Cartan–Hadamard
reverse Hardy characterization (`euclideanCartanHadamard2`, $n = 2$, $p = 1/2$, $q = -1$,
$\alpha = -4$, $\beta = 0$). -/
theorem corollary_3_5_i_hypotheses_nonvacuous :
    ∃ (n : ℕ) (M : CartanHadamardManifold n 0) (_a : M.Carrier) (p q α β : ℝ),
      q < 0 ∧
      p ∈ Ioo (0 : ℝ) 1 ∧
      α + (n : ℝ) < 0 ∧
      β * (1 - conjugateExponent p) + (n : ℝ) > 0 ∧
      ((n : ℝ) + α) / q + ((n : ℝ) + β * (1 - conjugateExponent p)) / conjugateExponent p = 0 := by
  refine ⟨2, euclideanCartanHadamard2, euclideanBasepoint2, 1 / 2, -1, -4, 0,
    by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · rw [conjugateExponent_def]
    norm_num
  · rw [conjugateExponent_def]
    norm_num

/-- Formal refutation of the flat ($K_M = 0$) Cartan–Hadamard reverse Hardy characterization. -/
theorem not_corollary_3_5_i :
    ¬ (∀ (n : ℕ) (M : CartanHadamardManifold n 0) (a : M.Carrier) {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        ((∃ C : ℝ, 0 < C ∧
            ReverseHardyInequalityWith M.volumeMeasure a p q
              (powerDistWeight a α) (powerDistWeight a β) C) ↔
          (α + (n : ℝ) < 0 ∧
            β * (1 - conjugateExponent p) + (n : ℝ) > 0 ∧
            ((n : ℝ) + α) / q +
              ((n : ℝ) + β * (1 - conjugateExponent p)) / conjugateExponent p = 0))) := by
  intro hall
  obtain ⟨n, M, a, p, q, α, β, hq, hp, h1, h2, h3⟩ := corollary_3_5_i_hypotheses_nonvacuous
  obtain ⟨C, hC, hHardy⟩ := (hall n M a hq hp).mpr ⟨h1, h2, h3⟩
  exact not_reverseHardyInequalityWith_of_connected_nontrivial M.volumeMeasure a hp hq
    (fun _ hx ↦ powerDistWeight_pos_of_ne a α hx)
    (fun _ hx ↦ powerDistWeight_pos_of_ne a β hx)
    (measurable_powerDistWeight a β) hC hHardy

/-- Joint non-vacuity of all standing and local hypotheses of the flat ($K_M = 0$) Cartan–Hadamard
conjugate reverse Hardy characterization (`euclideanCartanHadamard2`, $n = 2$, $p = 1/2$, $q = -1$,
$\alpha = 0$, $\beta = -2$). -/
theorem corollary_3_5_ii_hypotheses_nonvacuous :
    ∃ (n : ℕ) (M : CartanHadamardManifold n 0) (_a : M.Carrier) (p q α β : ℝ),
      q < 0 ∧
      p ∈ Ioo (0 : ℝ) 1 ∧
      α + (n : ℝ) > 0 ∧
      β * (1 - conjugateExponent p) + (n : ℝ) < 0 ∧
      ((n : ℝ) + α) / q + ((n : ℝ) + β * (1 - conjugateExponent p)) / conjugateExponent p = 0 := by
  refine ⟨2, euclideanCartanHadamard2, euclideanBasepoint2, 1 / 2, -1, 0, -2,
    by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · rw [conjugateExponent_def]
    norm_num
  · rw [conjugateExponent_def]
    norm_num

/-- Formal refutation of the flat ($K_M = 0$) Cartan–Hadamard conjugate reverse Hardy
characterization. -/
theorem not_corollary_3_5_ii :
    ¬ (∀ (n : ℕ) (M : CartanHadamardManifold n 0) (a : M.Carrier) {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        ((∃ C : ℝ, 0 < C ∧
            ConjugateReverseHardyInequalityWith M.volumeMeasure a p q
              (powerDistWeight a α) (powerDistWeight a β) C) ↔
          (α + (n : ℝ) > 0 ∧
            β * (1 - conjugateExponent p) + (n : ℝ) < 0 ∧
            ((n : ℝ) + α) / q +
              ((n : ℝ) + β * (1 - conjugateExponent p)) / conjugateExponent p = 0))) := by
  intro hall
  obtain ⟨n, M, a, p, q, α, β, hq, hp, h1, h2, h3⟩ := corollary_3_5_ii_hypotheses_nonvacuous
  obtain ⟨C, hC, hHardy⟩ := (hall n M a hq hp).mpr ⟨h1, h2, h3⟩
  exact not_conjugateReverseHardyInequalityWith_of_connected_nontrivial M.volumeMeasure a hp hq
    (fun _ hx ↦ powerDistWeight_pos_of_ne a α hx)
    (fun _ hx ↦ powerDistWeight_pos_of_ne a β hx)
    (measurable_powerDistWeight a β) hC hHardy

/-- Joint non-vacuity of all standing and local hypotheses of the negatively curved ($K_M < 0$)
Cartan–Hadamard reverse Hardy claim (`upperHalfSpaceHyperbolic2`, $K_M = -1 < 0$, $n = 2$). -/
theorem corollary_3_5_iii_hypotheses_nonvacuous :
    ∃ (n : ℕ) (K : ℝ) (_hK : K < 0) (M : CartanHadamardManifold n K) (_a : M.Carrier)
      (p q α β : ℝ),
      q < 0 ∧
      p ∈ Ioo (0 : ℝ) 1 ∧
      0 ≤ α + (n : ℝ) ∧
      α + (n : ℝ) < 1 ∧
      β * (1 - conjugateExponent p) + (n : ℝ) > 0 ∧
      (α + (n : ℝ)) / q + (β * (1 - conjugateExponent p) + (n : ℝ)) / conjugateExponent p ≥
        1 / q + 1 / conjugateExponent p := by
  refine ⟨2, -1, by norm_num, upperHalfSpaceHyperbolic2, hyperbolicBasepoint2,
    1 / 2, -1, -3 / 2, -3 / 4, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ?_, ?_⟩
  · rw [conjugateExponent_def]
    norm_num
  · rw [conjugateExponent_def]
    norm_num

/-- Formal refutation of the negatively curved ($K_M < 0$) Cartan–Hadamard reverse Hardy claim. -/
theorem not_corollary_3_5_iii :
    ¬ (∀ (n : ℕ) (K : ℝ), K < 0 → ∀ (M : CartanHadamardManifold n K) (a : M.Carrier)
        {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        0 ≤ α + (n : ℝ) → α + (n : ℝ) < 1 →
        β * (1 - conjugateExponent p) + (n : ℝ) > 0 →
        (α + (n : ℝ)) / q + (β * (1 - conjugateExponent p) + (n : ℝ)) / conjugateExponent p ≥
          1 / q + 1 / conjugateExponent p →
        ∃ C : ℝ, 0 < C ∧
          ReverseHardyInequalityWith M.volumeMeasure a p q
            (sinhDistWeight K a α) (sinhDistWeight K a β) C) := by
  intro hall
  obtain ⟨n, K, hK, M, a, p, q, α, β, hq, hp, h1, h2, h3, h4⟩ :=
    corollary_3_5_iii_hypotheses_nonvacuous
  obtain ⟨C, hC, hHardy⟩ := hall n K hK M a hq hp h1 h2 h3 h4
  exact not_reverseHardyInequalityWith_of_connected_nontrivial M.volumeMeasure a hp hq
    (fun _ hx ↦ sinhDistWeight_pos_of_ne hK a α hx)
    (fun _ hx ↦ sinhDistWeight_pos_of_ne hK a β hx)
    (measurable_sinhDistWeight K a β) hC hHardy

/-- Joint non-vacuity of all standing and local hypotheses of the negatively curved ($K_M < 0$)
Cartan–Hadamard conjugate reverse Hardy claim (`upperHalfSpaceHyperbolic2`, $K_M = -1 < 0$,
$n = 2$). -/
theorem corollary_3_5_iv_hypotheses_nonvacuous :
    ∃ (n : ℕ) (K : ℝ) (_hK : K < 0) (M : CartanHadamardManifold n K) (_a : M.Carrier)
      (p q α β : ℝ),
      q < 0 ∧
      p ∈ Ioo (0 : ℝ) 1 ∧
      α + (n : ℝ) > 0 ∧
      1 > β * (1 - conjugateExponent p) + (n : ℝ) ∧
      β * (1 - conjugateExponent p) + (n : ℝ) ≥ 0 ∧
      (α + (n : ℝ)) / q + (β * (1 - conjugateExponent p) + (n : ℝ)) / conjugateExponent p ≥
        1 / q + 1 / conjugateExponent p := by
  refine ⟨2, -1, by norm_num, upperHalfSpaceHyperbolic2, hyperbolicBasepoint2,
    1 / 2, -1, -3 / 2, -3 / 4, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, ?_, ?_, ?_⟩
  · rw [conjugateExponent_def]
    norm_num
  · rw [conjugateExponent_def]
    norm_num
  · rw [conjugateExponent_def]
    norm_num

/-- Formal refutation of the negatively curved ($K_M < 0$) Cartan–Hadamard conjugate reverse Hardy
claim. -/
theorem not_corollary_3_5_iv :
    ¬ (∀ (n : ℕ) (K : ℝ), K < 0 → ∀ (M : CartanHadamardManifold n K) (a : M.Carrier)
        {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        α + (n : ℝ) > 0 →
        1 > β * (1 - conjugateExponent p) + (n : ℝ) →
        β * (1 - conjugateExponent p) + (n : ℝ) ≥ 0 →
        (α + (n : ℝ)) / q + (β * (1 - conjugateExponent p) + (n : ℝ)) / conjugateExponent p ≥
          1 / q + 1 / conjugateExponent p →
        ∃ C : ℝ, 0 < C ∧
          ConjugateReverseHardyInequalityWith M.volumeMeasure a p q
            (sinhDistWeight K a α) (sinhDistWeight K a β) C) := by
  intro hall
  obtain ⟨n, K, hK, M, a, p, q, α, β, hq, hp, h1, h2, h3, h4⟩ :=
    corollary_3_5_iv_hypotheses_nonvacuous
  obtain ⟨C, hC, hHardy⟩ := hall n K hK M a hq hp h1 h2 h3 h4
  exact not_conjugateReverseHardyInequalityWith_of_connected_nontrivial M.volumeMeasure a hp hq
    (fun _ hx ↦ sinhDistWeight_pos_of_ne hK a α hx)
    (fun _ hx ↦ sinhDistWeight_pos_of_ne hK a β hx)
    (measurable_sinhDistWeight K a β) hC hHardy

end Papers.arxiv_1911_11187
