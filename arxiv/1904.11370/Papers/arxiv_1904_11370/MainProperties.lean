module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New integral
   transform: Shehu transform a generalization of Sumudu and Laplace transform for solving
   differential equations", arXiv:1904.11370 (v1), https://arxiv.org/abs/1904.11370v1, DOI:
   https://doi.org/10.28924/2291-8639-17-2019-167. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1904_11370.Defs

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Main Properties of the Shehu Integral Transform

Formalization of Section 2 of Maitama and Zhao (`arXiv:1904.11370v1`, `Template.tex` lines
243–434), stated under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_1904_11370.tendsto_intervalIntegral_shehuTransform`: improper integral
  convergence (`eq2.1`).
* `Papers.arxiv_1904_11370.shehuInverse_eq_bromwichHalfPlane`,
  `Papers.arxiv_1904_11370.shehuTransform_shehuInverseReal`,
  `Papers.arxiv_1904_11370.eq_of_shehuTransform_eq_of_continuousOn`,
  `Papers.arxiv_1904_11370.shehuInverseReal_shehuTransform_eq`: Bromwich inversion (`eq2.3`)
  and Lerch uniqueness.
* `Papers.arxiv_1904_11370.shehuTransform_tail_bound`,
  `Papers.arxiv_1904_11370.shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn`:
  Theorem 1 (existence).
* `Papers.arxiv_1904_11370.shehuTransform_linear`: Property 1 (linearity).
* `Papers.arxiv_1904_11370.shehuTransform_comp_mul`: Property 2 (change of scale, repaired).
* `Papers.arxiv_1904_11370.shehuTransform_hasDerivAt`,
  `Papers.arxiv_1904_11370.shehuTransform_iteratedDeriv`: Theorem 2 ($t$-derivatives).
* `Papers.arxiv_1904_11370.hasDerivAt_shehuTransform_param`,
  `Papers.arxiv_1904_11370.iteratedDeriv_shehuTransform_param`: spatial Leibniz rules.

## Formalization Notes

In Property 2 (`Template.tex` line 343), the source writes $(u / \beta) V(s / \beta, u)$; the true
formula for $\beta > 0$ is $\beta^{-1} V(s / \beta, u) = \beta^{-1} V(s, \beta u)$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1904_11370

open Filter MeasureTheory Set Topology

/-! ### Improper integral representation (`eq2.1`) -/

/-- If `v` is Shehu integrable at `(s, u)`, then the truncated integrals
$\int_0^\alpha e^{-st/u} v(t)\,dt$ converge to $\mathbb{S}[v](s, u)$ as $\alpha \to \infty$. -/
theorem tendsto_intervalIntegral_shehuTransform {v : ℝ → ℝ} {s u : ℝ}
    (hv : ShehuIntegrable v s u) :
    Tendsto (fun α : ℝ ↦ ∫ t in (0 : ℝ)..α, Real.exp (-s * t / u) * v t)
      atTop (𝓝 (shehuTransform v s u)) := by
  rw [shehuTransform_eq_integral]
  exact intervalIntegral_tendsto_integral_Ioi 0 (shehuIntegrable_iff.mp hv) tendsto_id

/-- Monotonicity of Shehu integrability in the frequency parameter $s$ for $u > 0$. -/
theorem shehuIntegrable_of_le {v : ℝ → ℝ} {s₀ s u : ℝ} (hu : 0 < u) (hs : s₀ ≤ s)
    (hv : ShehuIntegrable v s₀ u) : ShehuIntegrable v s u := by
  rw [shehuIntegrable_iff_laplace] at hv ⊢
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-((s₀ / u) * t)) * v t) (Ioi 0) :=
    hv.congr_fun (fun t _ ↦ by simp only [neg_mul]) measurableSet_Ioi
  have h2 := integrableOn_exp_neg_mul_of_le h1 (div_le_div_of_nonneg_right hs hu.le)
  exact h2.congr_fun (fun t _ ↦ by simp only [neg_mul]) measurableSet_Ioi

/-! ### Bromwich inversion (`eq2.3`) and Lerch uniqueness -/

/-- For $u > 0$, the complex Bromwich inverse Shehu transform along $\mathrm{Re}(s) = \alpha$
coincides with the half-plane Bromwich integral of $z \mapsto V(z u, u)$ along
$\mathrm{Re}(z) = \alpha / u$. -/
theorem shehuInverse_eq_bromwichHalfPlane (α : ℝ) {u : ℝ} (hu : 0 < u)
    (V : ℂ → ℝ → ℂ) (t : ℝ) :
    shehuInverse α u V t =
      bromwichHalfPlane (α / u) (fun z : ℂ ↦ V (z * (u : ℂ)) u) t := by
  rw [shehuInverse_def, bromwichHalfPlane_def]
  have hscale := verticalLineIntegral_scale (a := α / u) hu
    (fun s : ℂ ↦ Complex.exp (s * (t : ℂ) / (u : ℂ)) * V s u)
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [mul_div_cancel₀ α hu.ne'] at hscale
  have hcongr : verticalLineIntegral (α / u)
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * V (z * (u : ℂ)) u) =
      verticalLineIntegral (α / u)
        (fun z : ℂ ↦ Complex.exp (((u : ℂ) * z) * (t : ℂ) / (u : ℂ)) * V ((u : ℂ) * z) u) := by
    refine verticalLineIntegral_congr fun y ↦ ?_
    have hexp : ((u : ℂ) * ((α / u : ℝ) + (y : ℂ) * Complex.I)) * (t : ℂ) / (u : ℂ) =
        ((α / u : ℝ) + (y : ℂ) * Complex.I) * (t : ℂ) := by field_simp [huC]
    rw [hexp, mul_comm (u : ℂ)]
  rw [hcongr, hscale, ← verticalLineIntegral_const_mul]
  exact verticalLineIntegral_congr fun y ↦ by ring

/-- Real-part version of `shehuInverse_eq_bromwichHalfPlane`. -/
theorem shehuInverseReal_eq_bromwichHalfPlaneReal (α : ℝ) {u : ℝ} (hu : 0 < u)
    (V : ℂ → ℝ → ℂ) (t : ℝ) :
    shehuInverseReal α u V t =
      bromwichHalfPlaneReal (α / u) (fun z : ℂ ↦ V (z * (u : ℂ)) u) t := by
  rw [shehuInverseReal_def, bromwichHalfPlaneReal_def,
    shehuInverse_eq_bromwichHalfPlane α hu V t]

/-- Right-inverse property of the Bromwich inverse Shehu transform: if
$F(z) = V(z u, u)$ satisfies `HasHalfPlaneDecay σ₀ 0 F` with $\sigma_0 < \alpha / u$ and
$\sigma_0 < s / u$, then `shehuInverseReal α u V` is Shehu integrable at `(s, u)` and its Shehu
transform equals $\mathrm{Re}(V(s, u))$. -/
theorem shehuTransform_shehuInverseReal {α u s σ₀ : ℝ} {V : ℂ → ℝ → ℂ}
    (hu : 0 < u)
    (hV : HasHalfPlaneDecay σ₀ 0 (fun z : ℂ ↦ V (z * (u : ℂ)) u))
    (hα : σ₀ < α / u) (hs : σ₀ < s / u) :
    ShehuIntegrable (shehuInverseReal α u V) s u ∧
      shehuTransform (shehuInverseReal α u V) s u = (V (s : ℂ) u).re := by
  have heq_fn : shehuInverseReal α u V =
      bromwichHalfPlaneReal (α / u) (fun z : ℂ ↦ V (z * (u : ℂ)) u) :=
    funext (shehuInverseReal_eq_bromwichHalfPlaneReal α hu V)
  constructor
  · rw [heq_fn, shehuIntegrable_iff_laplace]
    exact integrableOn_exp_neg_mul_bromwichHalfPlaneReal hV hα hs
  · rw [heq_fn, shehuTransform_def, LaplaceTransform.realLaplaceTransform_def,
      integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hV hα hs]
    congr 2; rw [← Complex.ofReal_mul, div_mul_cancel₀ s hu.ne']

/-- Lerch uniqueness for the Shehu transform on $(0, \infty)$: two functions continuous on
$(0, \infty)$ whose Shehu transforms exist at $(s_0, u)$ ($u > 0$) and agree for all
$s \ge s_0$ coincide on $(0, \infty)$. -/
theorem eq_of_shehuTransform_eq_of_continuousOn {v w : ℝ → ℝ} {s₀ u : ℝ}
    (hv_cont : ContinuousOn v (Ioi 0)) (hw_cont : ContinuousOn w (Ioi 0))
    (hu : 0 < u)
    (hv_int : ShehuIntegrable v s₀ u) (hw_int : ShehuIntegrable w s₀ u)
    (heq : ∀ s ≥ s₀, shehuTransform v s u = shehuTransform w s u) :
    ∀ t > 0, v t = w t := by
  have hv_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-((s₀ / u) * t)) * v t) (Ioi 0) :=
    (shehuIntegrable_iff_laplace.mp hv_int).congr_fun
      (fun t _ ↦ by simp only [neg_mul]) measurableSet_Ioi
  have hw_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-((s₀ / u) * t)) * w t) (Ioi 0) :=
    (shehuIntegrable_iff_laplace.mp hw_int).congr_fun
      (fun t _ ↦ by simp only [neg_mul]) measurableSet_Ioi
  have hlap : ∀ σ ≥ s₀ / u,
      (∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) * v t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) * w t := by
    intro σ hσ
    have hst := heq (σ * u) ((div_le_iff₀ hu).mp hσ)
    rw [shehuTransform_eq_integral, shehuTransform_eq_integral] at hst
    have hcongr (f : ℝ → ℝ) : (∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) * f t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(σ * u) * t / u) * f t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by congr 2; field_simp [hu.ne']
    rw [hcongr v, hcongr w, hst]
  exact eq_of_laplace_eq_of_continuousOn hv_cont hw_cont hv_lap hw_lap hlap

/-- Lerch uniqueness for the Shehu transform on $[0, \infty)$ when both functions are continuous
on $[0, \infty)$. -/
theorem eq_of_shehuTransform_eq_of_continuousOn_Ici {v w : ℝ → ℝ} {s₀ u : ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hw_cont : ContinuousOn w (Ici 0))
    (hu : 0 < u)
    (hv_int : ShehuIntegrable v s₀ u) (hw_int : ShehuIntegrable w s₀ u)
    (heq : ∀ s ≥ s₀, shehuTransform v s u = shehuTransform w s u) :
    ∀ t ≥ 0, v t = w t := by
  have hpos : ∀ t > 0, v t = w t :=
    eq_of_shehuTransform_eq_of_continuousOn
      (hv_cont.mono Ioi_subset_Ici_self) (hw_cont.mono Ioi_subset_Ici_self)
      hu hv_int hw_int heq
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hv0 : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) :=
      (hv_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hw0 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) :=
      (hw_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hev : v =ᶠ[𝓝[>] (0 : ℝ)] w :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hpos x hx
    exact tendsto_nhds_unique hv0 (hw0.congr' hev.symm)
  · exact hpos t hlt

/-- Left-inverse property of the Bromwich inverse Shehu transform: if $v$ is continuous on
$(0, \infty)$, Shehu integrable at $(s_0, u)$ ($u > 0$), and
$z \mapsto \mathbb{S}_{\mathbb{C}}[v](z u, u)$ satisfies `HasHalfPlaneDecay σ₀ 0` with
$\sigma_0 < \alpha / u$, then $\mathbb{S}^{-1}[\mathbb{S}[v]](t) = v(t)$ for all $t > 0$. -/
theorem shehuInverseReal_shehuTransform_eq {v : ℝ → ℝ} {α u s₀ σ₀ : ℝ}
    (hv_cont : ContinuousOn v (Ioi 0))
    (hu : 0 < u)
    (hv_int : ShehuIntegrable v s₀ u)
    (hV : HasHalfPlaneDecay σ₀ 0 (fun z : ℂ ↦ shehuTransformComplex v (z * (u : ℂ)) u))
    (hα : σ₀ < α / u) :
    ∀ t > 0, shehuInverseReal α u (shehuTransformComplex v) t = v t := by
  set s₁ : ℝ := max s₀ ((σ₀ + 1) * u)
  have hσ₀_lt : σ₀ < s₁ / u := by
    have h2 : σ₀ + 1 ≤ s₁ / u := (le_div_iff₀ hu).mpr (le_max_right _ _)
    linarith
  have hinv_cont : ContinuousOn (shehuInverseReal α u (shehuTransformComplex v)) (Ioi 0) := by
    rw [show shehuInverseReal α u (shehuTransformComplex v) =
        bromwichHalfPlaneReal (α / u) (fun z : ℂ ↦ shehuTransformComplex v (z * (u : ℂ)) u) from
      funext (shehuInverseReal_eq_bromwichHalfPlaneReal α hu (shehuTransformComplex v))]
    exact (continuous_bromwichHalfPlaneReal hV hα).continuousOn
  refine eq_of_shehuTransform_eq_of_continuousOn hinv_cont hv_cont hu
    (shehuTransform_shehuInverseReal hu hV hα hσ₀_lt).1
    (shehuIntegrable_of_le hu (le_max_left _ _) hv_int) fun s hs ↦ ?_
  have hs_gt : σ₀ < s / u := hσ₀_lt.trans_le (div_le_div_of_nonneg_right hs hu.le)
  rw [(shehuTransform_shehuInverseReal hu hV hα hs_gt).2, shehuTransformComplex_ofReal,
    Complex.ofReal_re]

/-! ### Theorem 1: Sufficient condition for existence -/

/-- A function piecewise continuous on every compact interval $[0, \beta]$ is
a.e. strongly measurable on $(0, \infty)$. -/
theorem aestronglyMeasurable_Ioi_of_isPiecewiseContinuousOnIci {v : ℝ → ℝ}
    (hv : IsPiecewiseContinuousOnIci v) :
    AEStronglyMeasurable v (volume.restrict (Ioi (0 : ℝ))) := by
  have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, ht, hn⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hunion, aestronglyMeasurable_iUnion_iff]
  intro n
  obtain ⟨_, s, hcont⟩ := isPiecewiseContinuousOnIci_iff.mp hv n (Nat.cast_nonneg n)
  have hae_diff :=
    hcont.aestronglyMeasurable (μ := volume) (measurableSet_Icc.diff s.measurableSet)
  rw [Measure.restrict_congr_set
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
      (s.countable_toSet.measure_zero volume)))] at hae_diff
  exact hae_diff.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

/-- If `v` is piecewise continuous on every compact interval $[0, \beta]$, then
$t \mapsto e^{-st/u} v(t)$ is integrable on $(0, \beta]$ for every $\beta \ge 0$, and $v$ is
a.e. strongly measurable on $(0, \infty)$. -/
theorem integrableOn_Ioc_of_isPiecewiseContinuousOnIci {v : ℝ → ℝ} {s u β : ℝ}
    (hv : IsPiecewiseContinuousOnIci v) (hβ : 0 ≤ β) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) (Ioc 0 β) ∧
      AEStronglyMeasurable v (volume.restrict (Ioi (0 : ℝ))) := by
  have hae_v := aestronglyMeasurable_Ioi_of_isPiecewiseContinuousOnIci hv
  refine ⟨?_, hae_v⟩
  obtain ⟨⟨M, hM⟩, _⟩ := isPiecewiseContinuousOnIci_iff.mp hv β hβ
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-s * t / u)) := by fun_prop
  have hcomp : IsCompact (Icc (0 : ℝ) β) := isCompact_Icc
  obtain ⟨K, hK⟩ := (hcomp.image_of_continuousOn hexp_cont.continuousOn).bddAbove
  have hae_prod : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-s * t / u) * v t)
      (volume.restrict (Ioc 0 β)) :=
    hexp_cont.aestronglyMeasurable.mul
      (hae_v.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
  refine (integrableOn_const (C := max K 0 * max M 0) (by simp)).mono' hae_prod ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_cc : t ∈ Icc (0 : ℝ) β := Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((hK ⟨t, ht_cc, rfl⟩).trans (le_max_left K 0))
    ((hM ⟨t, ht_cc, rfl⟩).trans (le_max_left M 0)) (abs_nonneg _) (le_max_right K 0)

/-- Tail integrability and exponential bound in Theorem 1 (`Template.tex`, lines 293–300):
for $u > 0$, $\alpha u < s$, $\beta \ge 0$, piecewise continuous $v$, and
$|v(t)| \le N e^{\alpha t}$ on $(\beta, \infty)$ ($N > 0$), the tail integral converges and
satisfies
$$\left|\int_\beta^\infty e^{-st/u} v(t)\,dt\right| \le
  \frac{u N}{s - \alpha u} e^{-(s - \alpha u)\beta/u} \le \frac{u N}{s - \alpha u}.$$ -/
theorem shehuTransform_tail_bound {v : ℝ → ℝ} {s u α β N : ℝ}
    (hu : 0 < u) (hs : α * u < s) (hβ : 0 ≤ β)
    (hv : IsPiecewiseContinuousOnIci v) (hN : 0 < N)
    (hbound : ∀ t > β, |v t| ≤ N * Real.exp (α * t)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) (Ioi β) ∧
      |∫ t in Ioi β, Real.exp (-s * t / u) * v t| ≤
        u * N / (s - α * u) * Real.exp (-(s - α * u) * β / u) ∧
      |∫ t in Ioi β, Real.exp (-s * t / u) * v t| ≤ u * N / (s - α * u) := by
  set c : ℝ := (s - α * u) / u
  have hneg_c : -c < 0 := neg_lt_zero.mpr (div_pos (sub_pos.mpr hs) hu)
  have hexp_int : IntegrableOn (fun t : ℝ ↦ N * Real.exp (-c * t)) (Ioi β) :=
    (integrableOn_exp_mul_Ioi hneg_c β).const_mul N
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-s * t / u)) := by fun_prop
  have hae_v : AEStronglyMeasurable v (volume.restrict (Ioi β)) :=
    (aestronglyMeasurable_Ioi_of_isPiecewiseContinuousOnIci hv).mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi hβ) le_rfl)
  have hdom : ∀ t ∈ Ioi β, ‖Real.exp (-s * t / u) * v t‖ ≤ N * Real.exp (-c * t) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * t / u) * |v t|
        ≤ Real.exp (-s * t / u) * (N * Real.exp (α * t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_nonneg _)
      _ = N * (Real.exp (-s * t / u) * Real.exp (α * t)) := by ring
      _ = N * Real.exp (-s * t / u + α * t) := by rw [← Real.exp_add]
      _ = N * Real.exp (-c * t) := by
          congr 2; simp only [c]; field_simp [hu.ne']; ring
  have hint_tail : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) (Ioi β) :=
    hexp_int.mono' (hexp_cont.aestronglyMeasurable.mul hae_v)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hdom t ht)
  have htail_eval : (∫ t in Ioi β, N * Real.exp (-c * t)) =
      u * N / (s - α * u) * Real.exp (-(s - α * u) * β / u) := by
    rw [integral_const_mul, integral_exp_mul_Ioi hneg_c β,
      show -c * β = -(s - α * u) * β / u by simp only [c]; field_simp [hu.ne']]
    have h2 : s - α * u ≠ 0 := (sub_pos.mpr hs).ne'
    simp only [c]; field_simp [hu.ne', h2]
  have hbound₁ : |∫ t in Ioi β, Real.exp (-s * t / u) * v t| ≤
      u * N / (s - α * u) * Real.exp (-(s - α * u) * β / u) := by
    rw [← Real.norm_eq_abs, ← htail_eval]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint_tail.norm hexp_int measurableSet_Ioi hdom)
  have hbound₂ : |∫ t in Ioi β, Real.exp (-s * t / u) * v t| ≤ u * N / (s - α * u) := by
    refine hbound₁.trans ?_
    have hexp_le : Real.exp (-(s - α * u) * β / u) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_pos.mpr hs).le) hβ) hu.le)
    simpa using mul_le_mul_of_nonneg_left hexp_le
      (div_nonneg (mul_nonneg hu.le hN.le) (sub_pos.mpr hs).le)
  exact ⟨hint_tail, hbound₁, hbound₂⟩

/-- **Theorem 1** (sufficient condition for existence of the Shehu transform): if $v$ is
piecewise continuous on every finite interval $[0, \beta]$ and of exponential order $\alpha$ for
$t > \beta$ ($\beta \ge 0$), then for $u > 0$ and $\alpha u < s$, the Shehu transform exists,
equals the improper integral limit, and splits at $\beta$ as
$\int_0^\beta + \int_\beta^\infty$. -/
theorem shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn {v : ℝ → ℝ} {s u α β : ℝ}
    (hv : IsPiecewiseContinuousOnIci v) (hβ : 0 ≤ β) (hexp : IsExpOrderOn v α β)
    (hu : 0 < u) (hs : α * u < s) :
    ShehuIntegrable v s u ∧
      Tendsto (fun γ : ℝ ↦ ∫ t in (0 : ℝ)..γ, Real.exp (-s * t / u) * v t)
        atTop (𝓝 (shehuTransform v s u)) ∧
      shehuTransform v s u =
        (∫ t in Ioc (0 : ℝ) β, Real.exp (-s * t / u) * v t) +
          (∫ t in Ioi β, Real.exp (-s * t / u) * v t) := by
  obtain ⟨N, hN, hbound⟩ := isExpOrderOn_iff.mp hexp
  have hint_left := (integrableOn_Ioc_of_isPiecewiseContinuousOnIci hv hβ (s := s) (u := u)).1
  have hint_right := (shehuTransform_tail_bound hu hs hβ hv hN hbound).1
  have hint : ShehuIntegrable v s u := by
    rw [shehuIntegrable_iff, ← Ioc_union_Ioi_eq_Ioi hβ]
    exact hint_left.union hint_right
  refine ⟨hint, tendsto_intervalIntegral_shehuTransform hint, ?_⟩
  rw [shehuTransform_eq_integral, ← Ioc_union_Ioi_eq_Ioi hβ,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_left hint_right]

/-- Existence of the Shehu transform for functions satisfying
`ProbabilityTheory.IsPiecewiseContinuous` and one-sided exponential order. -/
theorem shehuIntegrable_of_isPiecewiseContinuous_isExpOrderOn {v : ℝ → ℝ} {s u α β : ℝ}
    (hv : ProbabilityTheory.IsPiecewiseContinuous v) (hβ : 0 ≤ β) (hexp : IsExpOrderOn v α β)
    (hu : 0 < u) (hs : α * u < s) :
    ShehuIntegrable v s u :=
  (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
    (isPiecewiseContinuousOnIci_of_isPiecewiseContinuous hv) hβ hexp hu hs).1

/-- Every piecewise continuous function in `ExpOrderSet` admits a positive exponential-order
abscissa $\alpha > 0$ above which its Shehu transform exists. -/
theorem exists_shehuIntegrable_of_mem_expOrderSet {v : ℝ → ℝ}
    (hv_pc : IsPiecewiseContinuousOnIci v) (hv_exp : v ∈ ExpOrderSet) :
    ∃ α : ℝ, 0 < α ∧ ∀ s u : ℝ, 0 < u → α * u < s → ShehuIntegrable v s u := by
  obtain ⟨α, hα, hexp⟩ := exists_isExpOrderOn_of_mem_expOrderSet hv_exp
  exact ⟨α, hα, fun s u hu hs ↦
    (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
      hv_pc le_rfl (hexp 0 le_rfl) hu hs).1⟩

/-! ### Property 1: Linearity -/

private theorem abs_mul_lt_add_one_mul {α x N η t : ℝ} (hN : 0 < N)
    (hlt : |x| < N * Real.exp (|t| / η)) :
    |α * x| < (|α| + 1) * N * Real.exp (|t| / η) := by
  rw [abs_mul]
  calc |α| * |x| ≤ |α| * (N * Real.exp (|t| / η)) :=
        mul_le_mul_of_nonneg_left hlt.le (abs_nonneg α)
    _ < (|α| + 1) * (N * Real.exp (|t| / η)) :=
        mul_lt_mul_of_pos_right (lt_add_one |α|) (by positivity)
    _ = (|α| + 1) * N * Real.exp (|t| / η) := by ring

/-- Scalar multiples of functions in `ExpOrderSet` remain in `ExpOrderSet`. -/
theorem mem_expOrderSet_const_mul {v : ℝ → ℝ} (α : ℝ) (hv : v ∈ ExpOrderSet) :
    (fun t ↦ α * v t) ∈ ExpOrderSet := by
  obtain ⟨N, η₁, η₂, hN, hη₁, hη₂, hneg, hpos⟩ := mem_expOrderSet_iff.mp hv
  exact mem_expOrderSet_iff.mpr ⟨(|α| + 1) * N, η₁, η₂, by positivity, hη₁, hη₂,
    fun t ht ↦ abs_mul_lt_add_one_mul hN (hneg t ht),
    fun t ht ↦ abs_mul_lt_add_one_mul hN (hpos t ht)⟩

private theorem abs_add_lt_sum_min {x y Nv Nw ηv ηw t : ℝ}
    (hNv : 0 < Nv) (hNw : 0 < Nw) (hηv : 0 < ηv) (hηw : 0 < ηw)
    (hx : |x| < Nv * Real.exp (|t| / ηv)) (hy : |y| < Nw * Real.exp (|t| / ηw)) :
    |x + y| < (Nv + Nw) * Real.exp (|t| / min ηv ηw) := by
  have h1 : Real.exp (|t| / ηv) ≤ Real.exp (|t| / min ηv ηw) := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_left (abs_nonneg t) (lt_min hηv hηw) (min_le_left _ _))
  have h2 : Real.exp (|t| / ηw) ≤ Real.exp (|t| / min ηv ηw) := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_left (abs_nonneg t) (lt_min hηv hηw) (min_le_right _ _))
  calc |x + y| ≤ |x| + |y| := abs_add_le _ _
    _ < Nv * Real.exp (|t| / ηv) + Nw * Real.exp (|t| / ηw) := add_lt_add hx hy
    _ ≤ Nv * Real.exp (|t| / min ηv ηw) + Nw * Real.exp (|t| / min ηv ηw) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hNv.le) (mul_le_mul_of_nonneg_left h2 hNw.le)
    _ = (Nv + Nw) * Real.exp (|t| / min ηv ηw) := by ring

/-- Sums of functions in `ExpOrderSet` remain in `ExpOrderSet`. -/
theorem mem_expOrderSet_add {v w : ℝ → ℝ} (hv : v ∈ ExpOrderSet) (hw : w ∈ ExpOrderSet) :
    (fun t ↦ v t + w t) ∈ ExpOrderSet := by
  obtain ⟨Nv, η₁v, η₂v, hNv, hη₁v, hη₂v, hneg_v, hpos_v⟩ := mem_expOrderSet_iff.mp hv
  obtain ⟨Nw, η₁w, η₂w, hNw, hη₁w, hη₂w, hneg_w, hpos_w⟩ := mem_expOrderSet_iff.mp hw
  exact mem_expOrderSet_iff.mpr
    ⟨Nv + Nw, min η₁v η₁w, min η₂v η₂w, add_pos hNv hNw,
      lt_min hη₁v hη₁w, lt_min hη₂v hη₂w,
      fun t ht ↦ abs_add_lt_sum_min hNv hNw hη₁v hη₁w (hneg_v t ht) (hneg_w t ht),
      fun t ht ↦ abs_add_lt_sum_min hNv hNw hη₂v hη₂w (hpos_v t ht) (hpos_w t ht)⟩

/-- Closure of `ExpOrderSet` under linear combinations. -/
theorem mem_expOrderSet_linear {v w : ℝ → ℝ} {α β : ℝ}
    (hv : (fun t ↦ α * v t) ∈ ExpOrderSet) (hw : (fun t ↦ β * w t) ∈ ExpOrderSet) :
    (fun t ↦ α * v t + β * w t) ∈ ExpOrderSet :=
  mem_expOrderSet_add hv hw

/-- Closure of `ShehuIntegrable` under linear combinations. -/
theorem shehuIntegrable_linear {v w : ℝ → ℝ} {s u : ℝ} (α β : ℝ)
    (hv : ShehuIntegrable v s u) (hw : ShehuIntegrable w s u) :
    ShehuIntegrable (fun t ↦ α * v t + β * w t) s u := by
  have hsum : IntegrableOn
      ((fun t : ℝ ↦ α * (Real.exp (-s * t / u) * v t)) +
        (fun t : ℝ ↦ β * (Real.exp (-s * t / u) * w t))) (Ioi 0) :=
    ((shehuIntegrable_iff.mp hv).const_mul α).add ((shehuIntegrable_iff.mp hw).const_mul β)
  exact shehuIntegrable_iff.mpr
    (hsum.congr_fun (fun t _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi)

/-- Scalar multiplication rule for the Shehu transform:
$\mathbb{S}[\alpha v](s, u) = \alpha \mathbb{S}[v](s, u)$. -/
theorem shehuTransform_const_mul (v : ℝ → ℝ) (α s u : ℝ) :
    shehuTransform (fun t ↦ α * v t) s u = α * shehuTransform v s u := by
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Division by a constant under the Shehu transform:
$\mathbb{S}[v / \alpha](s, u) = \mathbb{S}[v](s, u) / \alpha$. -/
theorem shehuTransform_div_const (v : ℝ → ℝ) (α s u : ℝ) :
    shehuTransform (fun t ↦ v t / α) s u = shehuTransform v s u / α := by
  rw [show (fun t ↦ v t / α) = (fun t ↦ α⁻¹ * v t) by ext t; rw [div_eq_inv_mul],
    shehuTransform_const_mul, div_eq_inv_mul]

/-- Additivity of the Shehu transform:
$\mathbb{S}[v + w](s, u) = \mathbb{S}[v](s, u) + \mathbb{S}[w](s, u)$. -/
theorem shehuTransform_add {v w : ℝ → ℝ} {s u : ℝ}
    (hv : ShehuIntegrable v s u) (hw : ShehuIntegrable w s u) :
    shehuTransform (fun t ↦ v t + w t) s u =
      shehuTransform v s u + shehuTransform w s u := by
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral, shehuTransform_eq_integral,
    show (fun t : ℝ ↦ Real.exp (-s * t / u) * (v t + w t)) =
      (fun t : ℝ ↦ Real.exp (-s * t / u) * v t + Real.exp (-s * t / u) * w t) by ext t; ring,
    integral_add (shehuIntegrable_iff.mp hv) (shehuIntegrable_iff.mp hw)]

/-- Subtractivity of the Shehu transform:
$\mathbb{S}[v - w](s, u) = \mathbb{S}[v](s, u) - \mathbb{S}[w](s, u)$. -/
theorem shehuTransform_sub {v w : ℝ → ℝ} {s u : ℝ}
    (hv : ShehuIntegrable v s u) (hw : ShehuIntegrable w s u) :
    shehuTransform (fun t ↦ v t - w t) s u =
      shehuTransform v s u - shehuTransform w s u := by
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral, shehuTransform_eq_integral,
    show (fun t : ℝ ↦ Real.exp (-s * t / u) * (v t - w t)) =
      (fun t : ℝ ↦ Real.exp (-s * t / u) * v t - Real.exp (-s * t / u) * w t) by ext t; ring,
    integral_sub (shehuIntegrable_iff.mp hv) (shehuIntegrable_iff.mp hw)]

/-- **Property 1** (linearity of the Shehu transform, ):
$$\mathbb{S}[\alpha v + \beta w](s, u) = \alpha \mathbb{S}[v](s, u) +
  \beta \mathbb{S}[w](s, u).$$ -/
theorem shehuTransform_linear {v w : ℝ → ℝ} {s u : ℝ} (α β : ℝ)
    (hv : ShehuIntegrable v s u) (hw : ShehuIntegrable w s u) :
    shehuTransform (fun t ↦ α * v t + β * w t) s u =
      α * shehuTransform v s u + β * shehuTransform w s u := by
  have hmul {f : ℝ → ℝ} (c : ℝ) (hf : ShehuIntegrable f s u) :
      ShehuIntegrable (fun t ↦ c * f t) s u := by
    simpa [zero_mul, add_zero] using shehuIntegrable_linear c 0 hf hf
  rw [shehuTransform_add (hmul α hv) (hmul β hw), shehuTransform_const_mul,
    shehuTransform_const_mul]

/-! ### Property 2: Change of scale (, repaired) -/

/-- Positive time-scaling preserves `ExpOrderSet`. -/
theorem mem_expOrderSet_comp_mul {v : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hv : v ∈ ExpOrderSet) :
    (fun t ↦ v (β * t)) ∈ ExpOrderSet := by
  obtain ⟨N, η₁, η₂, hN, hη₁, hη₂, hneg, hpos⟩ := mem_expOrderSet_iff.mp hv
  refine mem_expOrderSet_iff.mpr
    ⟨N, η₁ / β, η₂ / β, hN, div_pos hη₁ hβ, div_pos hη₂ hβ, ?_, ?_⟩
  · intro t ht
    have hlt := hneg (β * t) (mul_nonpos_of_nonneg_of_nonpos hβ.le ht)
    rwa [show |β * t| / η₁ = |t| / (η₁ / β) by
      rw [abs_mul, abs_of_pos hβ]; field_simp [hβ.ne', hη₁.ne']] at hlt
  · intro t ht
    have hlt := hpos (β * t) (mul_nonneg hβ.le ht)
    rwa [show |β * t| / η₂ = |t| / (η₂ / β) by
      rw [abs_mul, abs_of_pos hβ]; field_simp [hβ.ne', hη₂.ne']] at hlt

/-- Change-of-scale equivalence for Shehu integrability ($\beta > 0$):
$v$ is Shehu integrable at $(s / \beta, u)$ iff $t \mapsto v(\beta t)$ is Shehu integrable at
$(s, u)$. -/
theorem shehuIntegrable_comp_mul {v : ℝ → ℝ} {s u β : ℝ} (hβ : 0 < β) :
    ShehuIntegrable v (s / β) u ↔ ShehuIntegrable (fun t ↦ v (β * t)) s u := by
  rw [shehuIntegrable_iff, shehuIntegrable_iff]
  have hcomp := integrableOn_Ioi_comp_mul_left_iff
    (f := fun η : ℝ ↦ Real.exp (-(s / β) * η / u) * v η) (c := (0 : ℝ)) hβ
  rw [mul_zero] at hcomp
  rw [← hcomp, show (fun t : ℝ ↦ Real.exp (-(s / β) * (β * t) / u) * v (β * t)) =
    (fun t : ℝ ↦ Real.exp (-s * t / u) * v (β * t)) by ext t; congr 2; field_simp [hβ.ne']]

/-- **Property 2** (change of scale, repaired from `Template.tex` line 343): for $\beta > 0$,
$\mathbb{S}[v(\beta\,\cdot)](s, u) = \beta^{-1} \mathbb{S}[v](s / \beta, u)$. -/
theorem shehuTransform_comp_mul (v : ℝ → ℝ) (s u : ℝ) {β : ℝ} (hβ : 0 < β) :
    shehuTransform (fun t ↦ v (β * t)) s u = β⁻¹ * shehuTransform v (s / β) u := by
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral]
  have hsub := integral_comp_mul_left_Ioi'
    (g := fun η : ℝ ↦ Real.exp (-(s / β) * η / u) * v η) 0 hβ
  rw [mul_zero, smul_eq_mul,
    show (fun t : ℝ ↦ Real.exp (-(s / β) * (β * t) / u) * v (β * t)) =
      (fun t : ℝ ↦ Real.exp (-s * t / u) * v (β * t)) by
        ext t; congr 2; field_simp [hβ.ne']] at hsub
  rw [← hsub, inv_mul_cancel_left₀ hβ.ne']

/-- Equivalent form of the change-of-scale property: for $\beta > 0$,
$\mathbb{S}[v(\beta\,\cdot)](s, u) = \beta^{-1} \mathbb{S}[v](s, \beta u)$. -/
theorem shehuTransform_comp_mul_eq_mul_u (v : ℝ → ℝ) (s u : ℝ) {β : ℝ} (hβ : 0 < β) :
    shehuTransform (fun t ↦ v (β * t)) s u = β⁻¹ * shehuTransform v s (β * u) := by
  rw [shehuTransform_comp_mul v s u hβ, shehuTransform_eq_integral, shehuTransform_eq_integral]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by congr 2; ring

/-! ### Theorem 2: Derivative of the Shehu transform -/

/-- Sufficient exponential-order condition for the boundary term $e^{-st/u} v(t)$ to vanish as
$t \to \infty$. -/
theorem tendsto_exp_neg_mul_of_isExpOrderOn {v : ℝ → ℝ} {s u α β : ℝ}
    (hexp : IsExpOrderOn v α β) (hu : 0 < u) (hs : α * u < s) :
    Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) atTop (𝓝 0) := by
  obtain ⟨N, _, hbound⟩ := isExpOrderOn_iff.mp hexp
  set c : ℝ := (s - α * u) / u
  have hlim : Tendsto (fun t : ℝ ↦ N * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (div_pos (sub_pos.mpr hs) hu)) tendsto_id
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul N
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop β] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * t / u) * |v t|
      ≤ Real.exp (-s * t / u) * (N * Real.exp (α * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_nonneg _)
    _ = N * (Real.exp (-s * t / u) * Real.exp (α * t)) := by ring
    _ = N * Real.exp (-s * t / u + α * t) := by rw [← Real.exp_add]
    _ = N * Real.exp (-c * t) := by congr 2; simp only [c]; field_simp [hu.ne']; ring

/-- First-derivative identity (`eq2.9`) for a function with explicit derivative `v'`:
$\mathbb{S}[v'](s, u) = (s / u)\,\mathbb{S}[v](s, u) - v(0)$. -/
theorem shehuTransform_hasDerivAt {v v' : ℝ → ℝ} {s u : ℝ}
    (hcont : ContinuousWithinAt v (Ici 0) 0)
    (hderiv : ∀ t > 0, HasDerivAt v (v' t) t)
    (hv : ShehuIntegrable v s u) (hv' : ShehuIntegrable v' s u)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) atTop (𝓝 0)) :
    shehuTransform v' s u = (s / u) * shehuTransform v s u - v 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t / u) * v t
  let g' : ℝ → ℝ := fun t ↦
    Real.exp (-s * t / u) * v' t - (s / u) * (Real.exp (-s * t / u) * v t)
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 :=
    (show Continuous (fun t : ℝ ↦ Real.exp (-s * t / u)) by fun_prop).continuousWithinAt.mul hcont
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun x : ℝ ↦ -s * x / u) (-(s / u)) t := by
      rw [show (fun x : ℝ ↦ -s * x / u) = (fun x : ℝ ↦ -(s / u) * x) by ext x; ring]
      simpa using (hasDerivAt_id t).const_mul (-(s / u))
    convert hlin.exp.mul (hderiv t ht) using 1
    dsimp only [g']; ring
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    (shehuIntegrable_iff.mp hv').sub ((shehuIntegrable_iff.mp hv).const_mul (s / u))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int htend
  rw [show g 0 = v 0 by simp [g], zero_sub] at hftc
  have hsplit : (∫ t in Ioi (0 : ℝ), g' t) =
      shehuTransform v' s u - (s / u) * shehuTransform v s u := by
    rw [shehuTransform_eq_integral, shehuTransform_eq_integral]
    dsimp only [g']
    rw [integral_sub (shehuIntegrable_iff.mp hv') ((shehuIntegrable_iff.mp hv).const_mul (s / u)),
      integral_const_mul]
  linarith

/-- First-derivative identity (`eq2.9`) expressed via `deriv v`:
$\mathbb{S}[v'](s, u) = (s / u)\,\mathbb{S}[v](s, u) - v(0)$. -/
theorem shehuTransform_deriv {v : ℝ → ℝ} {s u : ℝ}
    (hcont : ContinuousWithinAt v (Ici 0) 0)
    (hdiff : ∀ t > 0, DifferentiableAt ℝ v t)
    (hv : ShehuIntegrable v s u) (hv' : ShehuIntegrable (deriv v) s u)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) atTop (𝓝 0)) :
    shehuTransform (deriv v) s u = (s / u) * shehuTransform v s u - v 0 :=
  shehuTransform_hasDerivAt hcont (fun t ht ↦ (hdiff t ht).hasDerivAt) hv hv' htend

/-- **Theorem 2** ($n$-th derivative of the Shehu transform, ):
$$\mathbb{S}[v^{(n)}](s, u) = \left(\frac{s}{u}\right)^n \mathbb{S}[v](s, u) -
  \sum_{k=0}^{n-1} \left(\frac{s}{u}\right)^{n-(k+1)} v^{(k)}(0).$$ -/
theorem shehuTransform_iteratedDeriv {v : ℝ → ℝ} {s u : ℝ} (n : ℕ)
    (hcont : ∀ k < n, ContinuousWithinAt (iteratedDeriv k v) (Ici 0) 0)
    (hdiff : ∀ k < n, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hint : ∀ k ≤ n, ShehuIntegrable (iteratedDeriv k v) s u)
    (htend : ∀ k < n,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k v t) atTop (𝓝 0)) :
    shehuTransform (iteratedDeriv n v) s u =
      (s / u) ^ n * shehuTransform v s u -
        ∑ k ∈ Finset.range n, (s / u) ^ (n - (k + 1)) * iteratedDeriv k v 0 := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hstep := shehuTransform_deriv (hcont n (Nat.lt_succ_self n))
      (hdiff n (Nat.lt_succ_self n)) (hint n (Nat.le_succ n))
      (by simpa only [← iteratedDeriv_succ] using hint (n + 1) le_rfl)
      (htend n (Nat.lt_succ_self n))
    rw [← iteratedDeriv_succ,
      ih (fun k hk ↦ hcont k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hint k (Nat.le_succ_of_le hk))
        (fun k hk ↦ htend k (Nat.lt_succ_of_lt hk))] at hstep
    rw [hstep, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_sub,
      ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum : (∑ k ∈ Finset.range n,
        s / u * ((s / u) ^ (n - (k + 1)) * iteratedDeriv k v 0)) =
        ∑ k ∈ Finset.range n, (s / u) ^ (n + 1 - (k + 1)) * iteratedDeriv k v 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, pow_succ', mul_assoc]
    rw [hsum]; ring

/-- Smooth exponential-order corollary of Theorem 2: if $v \in C^n(\mathbb{R})$ and every
derivative $v^{(k)}$ ($k \le n$) has exponential order $\alpha$ for $t > \beta$ ($\beta \ge 0$),
then `eq2.8` holds for all $u > 0$ and $\alpha u < s$. -/
theorem shehuTransform_iteratedDeriv_of_contDiff {v : ℝ → ℝ} {s u α β : ℝ} (n : ℕ)
    (hv : ContDiff ℝ n v) (hβ : 0 ≤ β)
    (hexp : ∀ k ≤ n, IsExpOrderOn (iteratedDeriv k v) α β)
    (hu : 0 < u) (hs : α * u < s) :
    shehuTransform (iteratedDeriv n v) s u =
      (s / u) ^ n * shehuTransform v s u -
        ∑ k ∈ Finset.range n, (s / u) ^ (n - (k + 1)) * iteratedDeriv k v 0 :=
  shehuTransform_iteratedDeriv n
    (fun k hk ↦ (hv.continuous_iteratedDeriv k (by exact_mod_cast hk.le)).continuousWithinAt)
    (fun k hk _ _ ↦ (hv.differentiable_iteratedDeriv k (by exact_mod_cast hk)).differentiableAt)
    (fun k hk ↦ (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
      (isPiecewiseContinuousOnIci_of_continuous
        (hv.continuous_iteratedDeriv k (by exact_mod_cast hk))) hβ (hexp k hk) hu hs).1)
    (fun k hk ↦ tendsto_exp_neg_mul_of_isExpOrderOn (hexp k hk.le) hu hs)

/-- Explicit $n = 1$ specialization of Theorem 2 (`Template.tex`, `eq2.9`, line 379). -/
theorem shehuTransform_deriv_one {v : ℝ → ℝ} {s u : ℝ}
    (hcont : ContinuousWithinAt v (Ici 0) 0)
    (hdiff : ∀ t > 0, DifferentiableAt ℝ v t)
    (hv : ShehuIntegrable v s u) (hv' : ShehuIntegrable (deriv v) s u)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) atTop (𝓝 0)) :
    shehuTransform (deriv v) s u = (s / u) * shehuTransform v s u - v 0 :=
  shehuTransform_deriv hcont hdiff hv hv' htend

/-- Explicit $n = 2$ specialization of Theorem 2 (`Template.tex`, line 382). -/
theorem shehuTransform_deriv_two {v : ℝ → ℝ} {s u : ℝ}
    (hcont : ∀ k < 2, ContinuousWithinAt (iteratedDeriv k v) (Ici 0) 0)
    (hdiff : ∀ k < 2, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hint : ∀ k ≤ 2, ShehuIntegrable (iteratedDeriv k v) s u)
    (htend : ∀ k < 2,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k v t) atTop (𝓝 0)) :
    shehuTransform (iteratedDeriv 2 v) s u =
      (s ^ 2 / u ^ 2) * shehuTransform v s u - (s / u) * v 0 - deriv v 0 := by
  rw [shehuTransform_iteratedDeriv 2 hcont hdiff hint htend,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, div_pow]; norm_num; ring

/-- Explicit $n = 3$ specialization of Theorem 2 (`Template.tex`, line 386). -/
theorem shehuTransform_deriv_three {v : ℝ → ℝ} {s u : ℝ}
    (hcont : ∀ k < 3, ContinuousWithinAt (iteratedDeriv k v) (Ici 0) 0)
    (hdiff : ∀ k < 3, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hint : ∀ k ≤ 3, ShehuIntegrable (iteratedDeriv k v) s u)
    (htend : ∀ k < 3,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k v t) atTop (𝓝 0)) :
    shehuTransform (iteratedDeriv 3 v) s u =
      (s ^ 3 / u ^ 3) * shehuTransform v s u -
        (s ^ 2 / u ^ 2) * v 0 - (s / u) * deriv v 0 - iteratedDeriv 2 v 0 := by
  rw [shehuTransform_iteratedDeriv 3 hcont hdiff hint htend,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, div_pow]; norm_num; ring

/-! ### Leibniz rule for spatial partial derivatives (lines 402–433) -/

/-- Differentiation under the Shehu integral sign with respect to a spatial parameter $x$:
under dominated local derivative bounds on `Metric.ball x₀ ε`,
$\frac{d}{dx} \mathbb{S}[v(x, \cdot)](s, u) = \mathbb{S}[\partial_x v(x, \cdot)](s, u)$. -/
theorem hasDerivAt_shehuTransform_param {v v' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    {s u x₀ ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ᶠ y in 𝓝 x₀,
      AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-s * t / u) * v y t)
        (volume.restrict (Ioi (0 : ℝ))))
    (hint : ShehuIntegrable (v x₀) s u)
    (hmeas' : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-s * t / u) * v' x₀ t)
      (volume.restrict (Ioi (0 : ℝ))))
    (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hderiv : ∀ t > 0, ∀ y ∈ Metric.ball x₀ ε, HasDerivAt (fun x ↦ v x t) (v' y t) y)
    (hbound : ∀ t > 0, ∀ y ∈ Metric.ball x₀ ε,
      |Real.exp (-s * t / u) * v' y t| ≤ bound t) :
    ShehuIntegrable (v' x₀) s u ∧
      HasDerivAt (fun x ↦ shehuTransform (v x) s u) (shehuTransform (v' x₀) s u) x₀ := by
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y t ↦ Real.exp (-s * t / u) * v y t)
    (F' := fun y t ↦ Real.exp (-s * t / u) * v' y t)
    (Metric.ball_mem_nhds x₀ hε) hmeas (shehuIntegrable_iff.mp hint) hmeas'
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      rw [Real.norm_eq_abs]; exact hbound t ht y hy)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      exact (hderiv t ht y hy).const_mul (Real.exp (-s * t / u)))
  refine ⟨shehuIntegrable_iff.mpr hmain.1, ?_⟩
  rw [show (fun x ↦ shehuTransform (v x) s u) =
      (fun x ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t / u) * v x t) by
        ext x; exact shehuTransform_eq_integral (v x) s u,
    shehuTransform_eq_integral]
  exact hmain.2

/-- First-order spatial Leibniz rule (`Template.tex`, lines 404–412):
$\frac{d}{dx} \mathbb{S}[v(x, \cdot)](s, u) = \mathbb{S}[\partial_x v(x, \cdot)](s, u)$. -/
theorem deriv_shehuTransform_param {v : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    {s u x₀ ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ᶠ y in 𝓝 x₀, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * v y t) (volume.restrict (Ioi (0 : ℝ))))
    (hint : ShehuIntegrable (v x₀) s u)
    (hmeas' : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * deriv (fun x ↦ v x t) x₀)
      (volume.restrict (Ioi (0 : ℝ))))
    (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hdiff : ∀ t > 0, ∀ y ∈ Metric.ball x₀ ε, DifferentiableAt ℝ (fun x ↦ v x t) y)
    (hbound : ∀ t > 0, ∀ y ∈ Metric.ball x₀ ε,
      |Real.exp (-s * t / u) * deriv (fun x ↦ v x t) y| ≤ bound t) :
    deriv (fun x ↦ shehuTransform (v x) s u) x₀ =
      shehuTransform (fun t ↦ deriv (fun x ↦ v x t) x₀) s u :=
  (hasDerivAt_shehuTransform_param hε hmeas hint hmeas' hbound_int
    (fun t ht y hy ↦ (hdiff t ht y hy).hasDerivAt) hbound).2.deriv

private theorem iteratedDeriv_shehuTransform_param_aux {v : ℝ → ℝ → ℝ} {bound : ℕ → ℝ → ℝ}
    {U : Set ℝ} {s u : ℝ} (n : ℕ) (hU : IsOpen U)
    (hmeas : ∀ k ≤ n, ∀ y ∈ U, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k (fun x ↦ v x t) y)
      (volume.restrict (Ioi (0 : ℝ))))
    (hint0 : ∀ y ∈ U, ShehuIntegrable (v y) s u)
    (hbound_int : ∀ k < n, IntegrableOn (bound k) (Ioi (0 : ℝ)))
    (hdiff : ∀ k < n, ∀ t > 0, ∀ y ∈ U, DifferentiableAt ℝ (iteratedDeriv k (fun x ↦ v x t)) y)
    (hbound : ∀ k < n, ∀ t > 0, ∀ y ∈ U,
      |Real.exp (-s * t / u) * iteratedDeriv (k + 1) (fun x ↦ v x t) y| ≤ bound k t) :
    ∀ y ∈ U,
      ShehuIntegrable (fun t ↦ iteratedDeriv n (fun x ↦ v x t) y) s u ∧
        iteratedDeriv n (fun x ↦ shehuTransform (v x) s u) y =
          shehuTransform (fun t ↦ iteratedDeriv n (fun x ↦ v x t) y) s u := by
  induction n with
  | zero => intro y hy; simpa [iteratedDeriv_zero] using hint0 y hy
  | succ n ih =>
    have hih := ih (fun k hk ↦ hmeas k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hbound_int k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hbound k (Nat.lt_succ_of_lt hk))
    intro y₀ hy₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
    have hstep := hasDerivAt_shehuTransform_param
      (v := fun y t ↦ iteratedDeriv n (fun x ↦ v x t) y)
      (v' := fun y t ↦ iteratedDeriv (n + 1) (fun x ↦ v x t) y) (bound := bound n) hε
      (Filter.eventually_of_mem (hU.mem_nhds hy₀) fun y hy ↦ hmeas n (Nat.le_succ n) y hy)
      (hih y₀ hy₀).1 (hmeas (n + 1) le_rfl y₀ hy₀) (hbound_int n (Nat.lt_succ_self n))
      (fun t ht y hy ↦ by
        rw [iteratedDeriv_succ]
        exact (hdiff n (Nat.lt_succ_self n) t ht y (hball hy)).hasDerivAt)
      (fun t ht y hy ↦ hbound n (Nat.lt_succ_self n) t ht y (hball hy))
    refine ⟨hstep.1, ?_⟩
    have hev : iteratedDeriv n (fun x ↦ shehuTransform (v x) s u) =ᶠ[𝓝 y₀]
        (fun y ↦ shehuTransform (fun t ↦ iteratedDeriv n (fun x ↦ v x t) y) s u) :=
      Filter.eventually_of_mem (hU.mem_nhds hy₀) fun y hy ↦ (hih y hy).2
    rw [iteratedDeriv_succ]
    exact (hstep.2.congr_of_eventuallyEq hev).deriv

/-- General $n$-th order spatial Leibniz rule (`Template.tex`, lines 424–433):
$$\frac{d^n}{dx^n} \mathbb{S}[v(x, \cdot)](s, u) =
  \mathbb{S}\!\left[\frac{\partial^n v}{\partial x^n}(x, \cdot)\right](s, u).$$ -/
theorem iteratedDeriv_shehuTransform_param {v : ℝ → ℝ → ℝ} {bound : ℕ → ℝ → ℝ}
    {U : Set ℝ} {s u x₀ : ℝ} (n : ℕ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hmeas : ∀ k ≤ n, ∀ y ∈ U, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k (fun x ↦ v x t) y)
      (volume.restrict (Ioi (0 : ℝ))))
    (hint0 : ∀ y ∈ U, ShehuIntegrable (v y) s u)
    (hbound_int : ∀ k < n, IntegrableOn (bound k) (Ioi (0 : ℝ)))
    (hdiff : ∀ k < n, ∀ t > 0, ∀ y ∈ U, DifferentiableAt ℝ (iteratedDeriv k (fun x ↦ v x t)) y)
    (hbound : ∀ k < n, ∀ t > 0, ∀ y ∈ U,
      |Real.exp (-s * t / u) * iteratedDeriv (k + 1) (fun x ↦ v x t) y| ≤ bound k t) :
    iteratedDeriv n (fun x ↦ shehuTransform (v x) s u) x₀ =
      shehuTransform (fun t ↦ iteratedDeriv n (fun x ↦ v x t) x₀) s u :=
  (iteratedDeriv_shehuTransform_param_aux n hU hmeas hint0 hbound_int hdiff hbound x₀ hx₀).2

/-- Second-order spatial Leibniz rule (`Template.tex`, lines 413–422):
$$\frac{d^2}{dx^2} \mathbb{S}[v(x, \cdot)](s, u) =
  \mathbb{S}\!\left[\frac{\partial^2 v}{\partial x^2}(x, \cdot)\right](s, u).$$ -/
theorem iteratedDeriv_two_shehuTransform_param {v : ℝ → ℝ → ℝ} {bound : ℕ → ℝ → ℝ}
    {U : Set ℝ} {s u x₀ : ℝ} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hmeas : ∀ k ≤ 2, ∀ y ∈ U, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k (fun x ↦ v x t) y)
      (volume.restrict (Ioi (0 : ℝ))))
    (hint0 : ∀ y ∈ U, ShehuIntegrable (v y) s u)
    (hbound_int : ∀ k < 2, IntegrableOn (bound k) (Ioi (0 : ℝ)))
    (hdiff : ∀ k < 2, ∀ t > 0, ∀ y ∈ U, DifferentiableAt ℝ (iteratedDeriv k (fun x ↦ v x t)) y)
    (hbound : ∀ k < 2, ∀ t > 0, ∀ y ∈ U,
      |Real.exp (-s * t / u) * iteratedDeriv (k + 1) (fun x ↦ v x t) y| ≤ bound k t) :
    iteratedDeriv 2 (fun x ↦ shehuTransform (v x) s u) x₀ =
      shehuTransform (fun t ↦ iteratedDeriv 2 (fun x ↦ v x t) x₀) s u :=
  iteratedDeriv_shehuTransform_param 2 hU hx₀ hmeas hint0 hbound_int hdiff hbound

end Papers.arxiv_1904_11370

end
