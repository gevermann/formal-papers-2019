module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Stokes, Josh Izaac, Nathan Killoran,
   Giuseppe Carleo, "Quantum Natural Gradient", arXiv:1909.02108,
   https://arxiv.org/abs/1909.02108, DOI: https://doi.org/10.22331/q-2020-05-25-269. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_1909_02108.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Fisher-Rao and Fubini-Study Metrics and Second-Order Calculus Helpers (`arXiv:1909.02108`, §2.1)

This module proves the metric axioms for the Fisher-Rao distance on the probability simplex
`Δ^{N-1}` (§2.1, Eq. (2)) and the Fubini-Study distance on pure quantum states `ℂℙ^{N-1}`
(§2.1, Eq. (5)), together with unitary invariance and shared real-calculus helpers (real-bilinear
complex inner-product differentiation and multivariable second-order Taylor expansion).

## Main results

* `Papers.arxiv_1909_02108.isBoundedBilinearMap_complexInner`,
  `Papers.arxiv_1909_02108.fderiv_complexInner_apply`,
  `Papers.arxiv_1909_02108.coordDeriv_complexInner`,
  `Papers.arxiv_1909_02108.contDiffAt_complexInner`: real differentiation and `C^n` regularity
  of the complex inner product `⟪f ·, g ·⟫_ℂ`.
* `Papers.arxiv_1909_02108.isLittleO_taylor_two`: multivariable second-order Taylor expansion
  for `C²` real-valued maps on a real normed space.
* `Papers.arxiv_1909_02108.instMetricSpaceProbabilitySimplex`,
  `Papers.arxiv_1909_02108.fisherRaoDist_triangle`: Fisher-Rao metric on `Δ^{N-1}`.
* `Papers.arxiv_1909_02108.instMetricSpacePureState`,
  `Papers.arxiv_1909_02108.fubiniStudyDistVec_triangle`,
  `Papers.arxiv_1909_02108.fubiniStudyDist_triangle`,
  `Papers.arxiv_1909_02108.fubiniStudyDist_unitary`: Fubini-Study metric on pure states and
  its unitary invariance.
-/

public section

namespace Papers.arxiv_1909_02108

open scoped RealInnerProductSpace InnerProductSpace Topology Matrix
open Filter Asymptotics

/-! ### Real-bilinear complex inner product and multivariable 2nd-order Taylor expansion -/

section AnalysisHelpers

/-- The complex inner product `⟪·, ·⟫_ℂ` is a bounded `ℝ`-bilinear map on any complex inner
product space `H`. -/
theorem isBoundedBilinearMap_complexInner (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    IsBoundedBilinearMap ℝ (fun p : H × H ↦ ⟪p.1, p.2⟫_ℂ) where
  add_left := fun x₁ x₂ y ↦ inner_add_left x₁ x₂ y
  smul_left := fun r x y ↦ by
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.real_smul]
  add_right := fun x y₁ y₂ ↦ inner_add_right x y₁ y₂
  smul_right := fun r x y ↦ by
    rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul]
  bound := ⟨1, zero_lt_one, fun x y ↦ by
    simpa [one_mul] using norm_inner_le_norm x y⟩

/-- First Fréchet derivative over `ℝ` of `y ↦ ⟪f y, g y⟫_ℂ`. -/
theorem hasFDerivAt_complexInner {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : E → H} {f' g' : E →L[ℝ] H} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ ⟪f y, g y⟫_ℂ)
      ((isBoundedBilinearMap_complexInner H).deriv (f x, g x) |>.comp (f'.prod g')) x := by
  simpa [Function.comp_def] using
    ((isBoundedBilinearMap_complexInner H).hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)

/-- Explicit evaluation of `fderiv ℝ (fun y ↦ ⟪f y, g y⟫_ℂ) x v`. -/
theorem fderiv_complexInner_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : E → H} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y ↦ ⟪f y, g y⟫_ℂ) x v =
      ⟪fderiv ℝ f x v, g x⟫_ℂ + ⟪f x, fderiv ℝ g x v⟫_ℂ := by
  have h := hasFDerivAt_complexInner hf.hasFDerivAt hg.hasFDerivAt
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv]
  exact add_comm _ _

/-- Product rule for `coordDeriv` of a complex inner product `⟪f θ, g θ⟫_ℂ`. -/
theorem coordDeriv_complexInner {P H : Type*} [Finite P] [DecidableEq P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (i : P) :
    coordDeriv (fun y ↦ ⟪f y, g y⟫_ℂ) i θ =
      ⟪coordDeriv f i θ, g θ⟫_ℂ + ⟪f θ, coordDeriv g i θ⟫_ℂ := by
  have : Fintype P := Fintype.ofFinite P
  rw [coordDeriv_eq_fderiv, coordDeriv_eq_fderiv, coordDeriv_eq_fderiv]
  exact fderiv_complexInner_apply hf hg (EuclideanSpace.single i (1 : ℝ))

/-- `C^n` regularity of `y ↦ ⟪f y, g y⟫_ℂ` over `ℝ`. -/
theorem contDiffAt_complexInner {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : WithTop ℕ∞} {f g : E → H} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ ⟪f y, g y⟫_ℂ) x :=
  ((isBoundedBilinearMap_complexInner H).contDiff.contDiffAt).comp x (hf.prodMk hg)

/-- Multivariable second-order Taylor expansion for a `C²` real-valued function on any real
normed space `E`:
`f(x + h) = f(x) + Df(x) h + (1/2) D²f(x)(h, h) + o(‖h‖²)` as `h → 0`. -/
theorem isLittleO_taylor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    (fun h : E ↦ f (x + h) -
      (f x + fderiv ℝ f x h + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x h h)) =o[𝓝 0]
      (fun h : E ↦ ‖h‖ ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
    hf.continuousAt_fderiv_fderiv le_rfl
  have hcont_ball :
      ∀ᶠ y in 𝓝 x, ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ 2 * c :=
    (Metric.tendsto_nhds.mp hcont.tendsto (2 * c) (by positivity)).mono fun y hy ↦ by
      rw [dist_eq_norm] at hy
      exact hy.le
  have hC2_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hboth := hcont_ball.and hC2_ev
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨δ, hδpos, hδ⟩ := hboth
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδpos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  let γ : ℝ → E := fun t ↦ x + t • h
  have hγ_C2 : ∀ t : ℝ, ContDiffAt ℝ 2 γ t := fun t ↦
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hγ_deriv : ∀ t : ℝ, deriv γ t = h := fun t ↦ by
    have hd : HasDerivAt γ h t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • h) ((1 : ℝ) • h) t :=
        (hasDerivAt_id t).smul_const h
      simpa [γ, one_smul] using h1.const_add x
    exact hd.deriv
  have hγ_deriv2 : ∀ t : ℝ, iteratedDeriv 2 γ t = 0 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv γ = fun _ : ℝ ↦ h := funext hγ_deriv
    rw [hfun]
    exact deriv_const t h
  have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, dist (γ t) x < δ := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [dist_eq_norm]
    have hsub : γ t - x = t • h := by simp [γ]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh
  have hfγ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 (f ∘ γ) t := fun t ht ↦
    (hδ (hmem t ht)).2.comp t (hγ_C2 t)
  have hosc : ∀ t ∈ Set.uIoo (0 : ℝ) 1,
      |iteratedDeriv 2 (f ∘ γ) t - iteratedDeriv 2 (f ∘ γ) 0| ≤ (2 * c) * ‖h‖ ^ 2 := by
    intro t ht
    have ht_icc : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoo_subset_uIcc_self ht
    have h0_icc : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.left_mem_uIcc
    have ht2 := TauCeti.iteratedDeriv_two_comp (hδ (hmem t ht_icc)).2 (hγ_C2 t)
    have h02 := TauCeti.iteratedDeriv_two_comp (hδ (hmem 0 h0_icc)).2 (hγ_C2 0)
    rw [ht2, h02, hγ_deriv t, hγ_deriv 0, hγ_deriv2 t, hγ_deriv2 0]
    simp only [map_zero, add_zero, γ, zero_smul]
    have hdiff : fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h =
        ((fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x) h) h := by
      simp
    rw [hdiff, ← Real.norm_eq_abs]
    have hbd1 : ‖((fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x) h) h‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ * ‖h‖ := by
      calc
        ‖((fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x) h) h‖
            ≤ ‖(fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x) h‖ * ‖h‖ :=
              ContinuousLinearMap.le_opNorm _ h
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h)
    have hnorm := (hδ (hmem t ht_icc)).1
    calc
      ‖((fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x) h) h‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ * ‖h‖ := hbd1
      _ ≤ (2 * c) * ‖h‖ * ‖h‖ := by gcongr
      _ = (2 * c) * ‖h‖ ^ 2 := by ring
  have htaylor := TauCeti.abs_sub_taylorWithinEval_two_le_of_abs_iteratedDeriv_two_sub_le hfγ hosc
  rw [TauCeti.taylorWithinEval_univ_two] at htaylor
  have h1 : (f ∘ γ) 1 = f (x + h) := by simp [γ]
  have h0 : (f ∘ γ) 0 = f x := by simp [γ]
  have hd0 : deriv (f ∘ γ) 0 = fderiv ℝ f x h := by
    have hhd : HasDerivAt (f ∘ γ) (fderiv ℝ f x h) 0 := by
      have hf' : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by
        simpa [γ] using (hf.differentiableAt (by norm_num)).hasFDerivAt
      have hγ' : HasDerivAt γ h 0 := by
        have h1' : HasDerivAt (fun s : ℝ ↦ s • h) ((1 : ℝ) • h) 0 :=
          (hasDerivAt_id 0).smul_const h
        simpa [γ, one_smul] using h1'.const_add x
      exact hf'.comp_hasDerivAt 0 hγ'
    exact hhd.deriv
  have hd20 : deriv (deriv (f ∘ γ)) 0 = fderiv ℝ (fderiv ℝ f) x h h := by
    have h2 := TauCeti.iteratedDeriv_two_comp (by simpa [γ] using hf) (hγ_C2 0)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    rw [h2, hγ_deriv 0, hγ_deriv2 0]
    simp [γ]
  rw [h1, h0, hd0, hd20] at htaylor
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖h‖)]
  have hsimp : f (x + h) - (f x + fderiv ℝ f x h * (1 - 0) +
      1 / 2 * fderiv ℝ (fderiv ℝ f) x h h * (1 - 0) ^ 2) =
      f (x + h) - (f x + fderiv ℝ f x h + 1 / 2 * fderiv ℝ (fderiv ℝ f) x h h) := by
    ring
  rw [hsimp] at htaylor
  linarith

end AnalysisHelpers

/-! ### Metric axioms for Fisher-Rao and Fubini-Study distances (§2.1, Eqs. (2), (5)) -/

section Metrics

private theorem arccos_inner_triangle_of_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v w : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : 0 ≤ ⟪u, v⟫_ℝ) (hvw : 0 ≤ ⟪v, w⟫_ℝ) :
    Real.arccos ⟪u, w⟫_ℝ ≤ Real.arccos ⟪u, v⟫_ℝ + Real.arccos ⟪v, w⟫_ℝ := by
  have huv_le : ⟪u, v⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm u v
    rwa [hu, hv, mul_one] at this
  have hvw_le : ⟪v, w⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm v w
    rwa [hv, hw, mul_one] at this
  set a := ⟪u, v⟫_ℝ
  set b := ⟪v, w⟫_ℝ
  let uPerp : H := u - a • v
  let wPerp : H := w - b • v
  have huPerp_sq : ‖uPerp‖ ^ 2 = 1 - a ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hu, hv, Real.norm_of_nonneg huv, inner_smul_right]
    ring
  have hwPerp_sq : ‖wPerp‖ ^ 2 = 1 - b ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hw, hv, Real.norm_of_nonneg hvw, inner_smul_right,
      real_inner_comm]
    ring
  have huPerp_norm : ‖uPerp‖ = Real.sqrt (1 - a ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg uPerp), huPerp_sq]
  have hwPerp_norm : ‖wPerp‖ = Real.sqrt (1 - b ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg wPerp), hwPerp_sq]
  have hinner_decomp : ⟪u, w⟫_ℝ = a * b + ⟪uPerp, wPerp⟫_ℝ := by
    have hcalc : ⟪uPerp, wPerp⟫_ℝ = ⟪u, w⟫_ℝ - a * b := by
      simp only [uPerp, wPerp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
      rw [hvv]
      simp only [a, b]
      ring
    linarith
  have hcs : -‖uPerp‖ * ‖wPerp‖ ≤ ⟪uPerp, wPerp⟫_ℝ := by
    have h := neg_abs_le ⟪uPerp, wPerp⟫_ℝ
    have habs : |⟪uPerp, wPerp⟫_ℝ| ≤ ‖uPerp‖ * ‖wPerp‖ := abs_real_inner_le_norm uPerp wPerp
    linarith
  have hcos_le : Real.cos (Real.arccos a + Real.arccos b) ≤ ⟪u, w⟫_ℝ := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) huv_le, Real.cos_arccos (by linarith) hvw_le,
      Real.sin_arccos, Real.sin_arccos]
    rw [huPerp_norm, hwPerp_norm] at hcs
    linarith
  have hsum_nonneg : 0 ≤ Real.arccos a + Real.arccos b :=
    add_nonneg (Real.arccos_nonneg a) (Real.arccos_nonneg b)
  have hsum_le_pi : Real.arccos a + Real.arccos b ≤ Real.pi := by
    have h1 : Real.arccos a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr huv
    have h2 : Real.arccos b ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hvw
    linarith
  calc
    Real.arccos ⟪u, w⟫_ℝ ≤ Real.arccos (Real.cos (Real.arccos a + Real.arccos b)) :=
      Real.arccos_le_arccos hcos_le
    _ = Real.arccos a + Real.arccos b := Real.arccos_cos hsum_nonneg hsum_le_pi

/-- The Bhattacharyya coefficient `⟨√p, √q⟩` lies in `[0, 1]`. -/
theorem sum_sqrt_mul_sqrt_mem_Icc {ι : Type*} [Fintype ι]
    (p q : ProbabilitySimplex ι) :
    0 ≤ ∑ x : ι, Real.sqrt (p.val x) * Real.sqrt (q.val x) ∧
      ∑ x : ι, Real.sqrt (p.val x) * Real.sqrt (q.val x) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun x ↦ Real.sqrt (p.val x))
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun x ↦ Real.sqrt (q.val x))
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [u, Real.norm_eq_abs, sq_abs]
        simp_rw [Real.sq_sqrt (p.nonneg _)]
        exact p.sum_eq_one
      nlinarith [norm_nonneg u]
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [v, Real.norm_eq_abs, sq_abs]
        simp_rw [Real.sq_sqrt (q.nonneg _)]
        exact q.sum_eq_one
      nlinarith [norm_nonneg v]
    have hinner : ⟪u, v⟫_ℝ = ∑ x : ι, Real.sqrt (p.val x) * Real.sqrt (q.val x) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [u, v, mul_comm]
    rw [← hinner]
    have := real_inner_le_norm u v
    rwa [hu, hv, mul_one] at this

/-- Nonnegativity of the Fisher-Rao distance (§2.1, Eq. (2)). -/
theorem fisherRaoDist_nonneg {ι : Type*} [Fintype ι] (p q : ProbabilitySimplex ι) :
    0 ≤ fisherRaoDist p q := by
  rw [fisherRaoDist_eq_arccos]
  exact Real.arccos_nonneg _

/-- The Fisher-Rao distance from a distribution to itself is zero (§2.1, Eq. (2)). -/
@[simp] theorem fisherRaoDist_self {ι : Type*} [Fintype ι] (p : ProbabilitySimplex ι) :
    fisherRaoDist p p = 0 := by
  rw [fisherRaoDist_eq_arccos]
  have h : ∑ x : ι, Real.sqrt (p.val x) * Real.sqrt (p.val x) = 1 := by
    simp_rw [Real.mul_self_sqrt (p.nonneg _)]
    exact p.sum_eq_one
  rw [h, Real.arccos_one]

/-- Symmetry of the Fisher-Rao distance (§2.1, Eq. (2)). -/
theorem fisherRaoDist_comm {ι : Type*} [Fintype ι] (p q : ProbabilitySimplex ι) :
    fisherRaoDist p q = fisherRaoDist q p := by
  rw [fisherRaoDist_eq_arccos, fisherRaoDist_eq_arccos]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Definiteness of the Fisher-Rao distance: `d(p, q) = 0 ↔ p = q` (§2.1, Eq. (2)). -/
theorem fisherRaoDist_eq_zero_iff {ι : Type*} [Fintype ι] (p q : ProbabilitySimplex ι) :
    fisherRaoDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hb := sum_sqrt_mul_sqrt_mem_Icc p q
    have hcos : ∑ x : ι, Real.sqrt (p.val x) * Real.sqrt (q.val x) = 1 := by
      have hc := congrArg Real.cos h
      rw [Real.cos_zero, fisherRaoDist_eq_arccos, Real.cos_arccos (by linarith) hb.2] at hc
      exact hc
    have hsq : ∑ x : ι, (Real.sqrt (p.val x) - Real.sqrt (q.val x)) ^ 2 = 0 := by
      have hexp : ∀ x : ι, (Real.sqrt (p.val x) - Real.sqrt (q.val x)) ^ 2 =
          p.val x + q.val x - 2 * (Real.sqrt (p.val x) * Real.sqrt (q.val x)) := fun x ↦ by
        have hp := Real.sq_sqrt (p.nonneg x)
        have hq := Real.sq_sqrt (q.nonneg x)
        nlinarith
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [p.sum_eq_one, q.sum_eq_one, hcos]
      ring
    ext x
    have hterm : (Real.sqrt (p.val x) - Real.sqrt (q.val x)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ sq_nonneg _)).mp hsq x (Finset.mem_univ x)
    have hsqrt : Real.sqrt (p.val x) = Real.sqrt (q.val x) := by nlinarith
    have := congrArg (fun r ↦ r ^ 2) hsqrt
    simpa only [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)] using this
  · rintro rfl
    exact fisherRaoDist_self p

/-- Triangle inequality for the Fisher-Rao distance (§2.1, Eq. (2)). -/
theorem fisherRaoDist_triangle {ι : Type*} [Fintype ι]
    (p q r : ProbabilitySimplex ι) :
    fisherRaoDist p r ≤ fisherRaoDist p q + fisherRaoDist q r := by
  have hnorm : ∀ s : ProbabilitySimplex ι,
      ‖(WithLp.toLp 2 (fun x ↦ Real.sqrt (s.val x)) : EuclideanSpace ℝ ι)‖ = 1 := fun s ↦ by
    have hsq : ‖(WithLp.toLp 2 (fun x ↦ Real.sqrt (s.val x)) : EuclideanSpace ℝ ι)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simp_rw [Real.sq_sqrt (s.nonneg _)]
      exact s.sum_eq_one
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun x ↦ Real.sqrt (s.val x)) : EuclideanSpace ℝ ι)]
  have hinner : ∀ a b : ProbabilitySimplex ι,
      ⟪(WithLp.toLp 2 (fun x ↦ Real.sqrt (a.val x)) : EuclideanSpace ℝ ι),
        (WithLp.toLp 2 (fun x ↦ Real.sqrt (b.val x)) : EuclideanSpace ℝ ι)⟫_ℝ =
        ∑ x : ι, Real.sqrt (a.val x) * Real.sqrt (b.val x) := fun a b ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [mul_comm]
  have htri := arccos_inner_triangle_of_unit (hnorm p) (hnorm q) (hnorm r)
    (by rw [hinner]; exact (sum_sqrt_mul_sqrt_mem_Icc p q).1)
    (by rw [hinner]; exact (sum_sqrt_mul_sqrt_mem_Icc q r).1)
  rw [fisherRaoDist_eq_arccos, fisherRaoDist_eq_arccos, fisherRaoDist_eq_arccos]
  simpa only [hinner] using htri

/-- The Fisher-Rao metric endows `ProbabilitySimplex ι` with a `MetricSpace` structure
(§2.1, Eq. (2)). -/
noncomputable instance instMetricSpaceProbabilitySimplex {ι : Type*} [Fintype ι] :
    MetricSpace (ProbabilitySimplex ι) where
  dist := fisherRaoDist
  dist_self := fisherRaoDist_self
  dist_comm := fisherRaoDist_comm
  dist_triangle := fisherRaoDist_triangle
  eq_of_dist_eq_zero := fun h ↦ (fisherRaoDist_eq_zero_iff _ _).mp h

/-- Nonnegativity of `fubiniStudyDistVec`. -/
theorem fubiniStudyDistVec_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : 0 ≤ fubiniStudyDistVec ψ φ := by
  rw [fubiniStudyDistVec_eq_arccos]
  exact Real.arccos_nonneg _

/-- Zero self-distance for unit vectors under `fubiniStudyDistVec`. -/
theorem fubiniStudyDistVec_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ : H} (hψ : ‖ψ‖ = 1) : fubiniStudyDistVec ψ ψ = 0 := by
  rw [fubiniStudyDistVec_eq_arccos, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- Symmetry of `fubiniStudyDistVec`. -/
theorem fubiniStudyDistVec_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : fubiniStudyDistVec ψ φ = fubiniStudyDistVec φ ψ := by
  rw [fubiniStudyDistVec_eq_arccos, fubiniStudyDistVec_eq_arccos, norm_inner_symm]

/-- Unitary invariance of `fubiniStudyDistVec` under any complex linear isometry `U`. -/
theorem fubiniStudyDistVec_isometry {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H →ₗᵢ[ℂ] H') (ψ φ : H) :
    fubiniStudyDistVec (U ψ) (U φ) = fubiniStudyDistVec ψ φ := by
  rw [fubiniStudyDistVec_eq_arccos, fubiniStudyDistVec_eq_arccos, U.inner_map_map]

/-- Two unit vectors have zero Fubini-Study distance iff they differ by a unit complex phase. -/
theorem fubiniStudyDistVec_eq_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    fubiniStudyDistVec ψ φ = 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  constructor
  · intro h
    have hle : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by
      have := norm_inner_le_norm (𝕜 := ℂ) ψ φ
      rwa [hψ, hφ, mul_one] at this
    have hnorm : ‖⟪ψ, φ⟫_ℂ‖ = 1 := by
      have hc := congrArg Real.cos h
      rw [Real.cos_zero, fubiniStudyDistVec_eq_arccos,
        Real.cos_arccos (by linarith [norm_nonneg ⟪ψ, φ⟫_ℂ]) hle] at hc
      exact hc
    refine ⟨⟪ψ, φ⟫_ℂ, hnorm, ?_⟩
    have hdiff_sq : ‖φ - ⟪ψ, φ⟫_ℂ • ψ‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hφ, hψ, hnorm, inner_smul_right,
        RCLike.re_to_complex]
      have hre : (⟪ψ, φ⟫_ℂ * ⟪φ, ψ⟫_ℂ).re = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by
        rw [← inner_conj_symm (φ) (ψ), Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      rw [hre, hnorm]
      ring
    have hzero : φ - ⟪ψ, φ⟫_ℂ • ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
    exact sub_eq_zero.mp hzero
  · rintro ⟨c, hc, rfl⟩
    rw [fubiniStudyDistVec_eq_arccos, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp [hc]

/-- Triangle inequality for the Fubini-Study distance on unit vectors in any complex Hilbert
space `H` (§2.1, Eq. (5)). -/
theorem fubiniStudyDistVec_triangle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ χ φ : H} (hψ : ‖ψ‖ = 1) (hχ : ‖χ‖ = 1) (hφ : ‖φ‖ = 1) :
    fubiniStudyDistVec ψ φ ≤ fubiniStudyDistVec ψ χ + fubiniStudyDistVec χ φ := by
  set a := ‖⟪ψ, χ⟫_ℂ‖
  set b := ‖⟪χ, φ⟫_ℂ‖
  have ha_nonneg : 0 ≤ a := norm_nonneg _
  have hb_nonneg : 0 ≤ b := norm_nonneg _
  have ha_le : a ≤ 1 := by simpa [a, hψ, hχ] using norm_inner_le_norm (𝕜 := ℂ) ψ χ
  have hb_le : b ≤ 1 := by simpa [b, hχ, hφ] using norm_inner_le_norm (𝕜 := ℂ) χ φ
  let α : ℂ := if ⟪χ, ψ⟫_ℂ = 0 then 1 else (a : ℂ) / ⟪χ, ψ⟫_ℂ
  let β : ℂ := if ⟪χ, φ⟫_ℂ = 0 then 1 else (b : ℂ) / ⟪χ, φ⟫_ℂ
  have hα_norm : ‖α‖ = 1 := by
    by_cases h0 : ⟪χ, ψ⟫_ℂ = 0
    · simp [α, h0]
    · simp only [α, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg ha_nonneg, a]
      rw [norm_inner_symm]
      exact div_self (norm_ne_zero_iff.mpr h0)
  have hβ_norm : ‖β‖ = 1 := by
    by_cases h0 : ⟪χ, φ⟫_ℂ = 0
    · simp [β, h0]
    · simp only [β, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hb_nonneg, b]
      exact div_self (norm_ne_zero_iff.mpr h0)
  let ψ' : H := α • ψ
  let φ' : H := β • φ
  have hψ' : ‖ψ'‖ = 1 := by simp [ψ', norm_smul, hα_norm, hψ]
  have hφ' : ‖φ'‖ = 1 := by simp [φ', norm_smul, hβ_norm, hφ]
  have hχψ' : ⟪χ, ψ'⟫_ℂ = (a : ℂ) := by
    by_cases h0 : ⟪χ, ψ⟫_ℂ = 0
    · have ha0 : a = 0 := by
        rw [show a = ‖⟪χ, ψ⟫_ℂ‖ from norm_inner_symm _ _, h0, norm_zero]
      simp [ψ', α, h0, ha0]
    · simp only [ψ', α, h0, ↓reduceIte, inner_smul_right]
      exact div_mul_cancel₀ _ h0
  have hχφ' : ⟪χ, φ'⟫_ℂ = (b : ℂ) := by
    by_cases h0 : ⟪χ, φ⟫_ℂ = 0
    · have hb0 : b = 0 := by simp [b, h0]
      simp [φ', β, h0, hb0]
    · simp only [φ', β, h0, ↓reduceIte, inner_smul_right]
      exact div_mul_cancel₀ _ h0
  let uPerp : H := ψ' - (a : ℂ) • χ
  let wPerp : H := φ' - (b : ℂ) • χ
  have huPerp_sq : ‖uPerp‖ ^ 2 = 1 - a ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hψ', norm_smul, hχ, Complex.norm_real,
      Real.norm_of_nonneg ha_nonneg, inner_smul_right, RCLike.re_to_complex]
    have h1 : ⟪ψ', χ⟫_ℂ = (a : ℂ) := by
      rw [← inner_conj_symm, hχψ', Complex.conj_ofReal]
    rw [h1]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hwPerp_sq : ‖wPerp‖ ^ 2 = 1 - b ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hφ', norm_smul, hχ, Complex.norm_real,
      Real.norm_of_nonneg hb_nonneg, inner_smul_right, RCLike.re_to_complex]
    have h1 : ⟪φ', χ⟫_ℂ = (b : ℂ) := by
      rw [← inner_conj_symm, hχφ', Complex.conj_ofReal]
    rw [h1]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have huPerp_norm : ‖uPerp‖ = Real.sqrt (1 - a ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg uPerp), huPerp_sq]
  have hwPerp_norm : ‖wPerp‖ = Real.sqrt (1 - b ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg wPerp), hwPerp_sq]
  have hinner_eq : ⟪ψ', φ'⟫_ℂ = ((a * b : ℝ) : ℂ) + ⟪uPerp, wPerp⟫_ℂ := by
    have hcalc : ⟪uPerp, wPerp⟫_ℂ = ⟪ψ', φ'⟫_ℂ - ((a * b : ℝ) : ℂ) := by
      simp only [uPerp, wPerp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hχ, hχφ']
      have h1 : ⟪ψ', χ⟫_ℂ = (a : ℂ) := by
        rw [← inner_conj_symm, hχψ', Complex.conj_ofReal]
      rw [h1]
      push_cast
      ring
    linear_combination -hcalc
  have hnorm_eq : ‖⟪ψ', φ'⟫_ℂ‖ = ‖⟪ψ, φ⟫_ℂ‖ := by
    simp [ψ', φ', inner_smul_left, inner_smul_right, hα_norm, hβ_norm]
  have hcos_le : Real.cos (Real.arccos a + Real.arccos b) ≤ ‖⟪ψ, φ⟫_ℂ‖ := by
    rw [← hnorm_eq, Real.cos_add, Real.cos_arccos (by linarith) ha_le,
      Real.cos_arccos (by linarith) hb_le, Real.sin_arccos, Real.sin_arccos]
    have hre_le : (⟪ψ', φ'⟫_ℂ).re ≤ ‖⟪ψ', φ'⟫_ℂ‖ := Complex.re_le_norm _
    have hre_decomp : (⟪ψ', φ'⟫_ℂ).re = a * b + (⟪uPerp, wPerp⟫_ℂ).re := by
      rw [hinner_eq, Complex.add_re, Complex.ofReal_re]
    have hcs : -‖uPerp‖ * ‖wPerp‖ ≤ (⟪uPerp, wPerp⟫_ℂ).re := by
      have h1 : |(⟪uPerp, wPerp⟫_ℂ).re| ≤ ‖⟪uPerp, wPerp⟫_ℂ‖ := Complex.abs_re_le_norm _
      have h2 : ‖⟪uPerp, wPerp⟫_ℂ‖ ≤ ‖uPerp‖ * ‖wPerp‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      linarith [(abs_le.mp (h1.trans h2)).1]
    rw [huPerp_norm, hwPerp_norm] at hcs
    linarith
  have hsum_nonneg : 0 ≤ Real.arccos a + Real.arccos b :=
    add_nonneg (Real.arccos_nonneg a) (Real.arccos_nonneg b)
  have hsum_le_pi : Real.arccos a + Real.arccos b ≤ Real.pi := by
    have h1 : Real.arccos a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr ha_nonneg
    have h2 : Real.arccos b ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hb_nonneg
    linarith
  rw [fubiniStudyDistVec_eq_arccos, fubiniStudyDistVec_eq_arccos, fubiniStudyDistVec_eq_arccos]
  calc
    Real.arccos ‖⟪ψ, φ⟫_ℂ‖ ≤ Real.arccos (Real.cos (Real.arccos a + Real.arccos b)) :=
      Real.arccos_le_arccos hcos_le
    _ = Real.arccos a + Real.arccos b := Real.arccos_cos hsum_nonneg hsum_le_pi

/-- Two unit vectors in `EuclideanSpace ℂ ι` define the same pure state projector iff they differ
by a unit complex phase. -/
theorem pureState_eq_iff_exists_phase {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Cslib.Quantum.pureState ψ = Cslib.Quantum.pureState φ ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  constructor
  · intro heq
    have htr : (Cslib.Quantum.pureState ψ * Cslib.Quantum.pureState φ).trace = 1 := by
      rw [heq]
      have hmul : Cslib.Quantum.pureState φ * Cslib.Quantum.pureState φ =
          Cslib.Quantum.pureState φ := by
        ext i j
        simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply]
        have hsum : ∑ k : ι, φ.ofLp i * star (φ.ofLp k) * (φ.ofLp k * star (φ.ofLp j)) =
            (φ.ofLp i * star (φ.ofLp j)) * ∑ k : ι, star (φ.ofLp k) * φ.ofLp k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hsum]
        have h1 : (∑ k : ι, star (φ.ofLp k) * φ.ofLp k) = 1 := by
          have h2 : (∑ k : ι, star (φ.ofLp k) * φ.ofLp k) = ⟪φ, φ⟫_ℂ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, mul_comm]
          rw [h2, inner_self_eq_norm_sq_to_K, hφ]
          simp
        rw [h1, mul_one]
      rw [hmul, Cslib.Quantum.trace_pureState, hφ]
      simp
    rw [trace_pureState_mul_pureState] at htr
    have hre : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = 1 := by
      have := congrArg Complex.re htr
      simpa only [Complex.ofReal_re, Complex.one_re] using this
    have hnorm : ‖⟪ψ, φ⟫_ℂ‖ = 1 := by nlinarith [norm_nonneg ⟪ψ, φ⟫_ℂ]
    exact (fubiniStudyDistVec_eq_zero_iff hψ hφ).mp
      (by rw [fubiniStudyDistVec_eq_arccos, hnorm, Real.arccos_one])
  · rintro ⟨c, hc, rfl⟩
    ext i j
    simp only [Cslib.Quantum.pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      star_mul']
    have hcc : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      simp
    calc
      ψ.ofLp i * star (ψ.ofLp j) = (c * star c) * (ψ.ofLp i * star (ψ.ofLp j)) := by
        rw [hcc, one_mul]
      _ = c * ψ.ofLp i * (star c * star (ψ.ofLp j)) := by ring

/-- Nonnegativity of the Fubini-Study metric on `PureState ι`. -/
theorem fubiniStudyDist_nonneg {ι : Type*} [Fintype ι] (P Q : PureState ι) :
    0 ≤ fubiniStudyDist P Q := by
  rw [fubiniStudyDist_eq_arccos]
  exact Real.arccos_nonneg _

/-- Zero self-distance for `PureState ι`. -/
@[simp] theorem fubiniStudyDist_self {ι : Type*} [Fintype ι] (P : PureState ι) :
    fubiniStudyDist P P = 0 := by
  obtain ⟨ψ, hψ, hP⟩ := P.exists_unit
  rw [PureState.eq_ofUnit hψ hP, fubiniStudyDist_ofUnit hψ hψ, fubiniStudyDistVec_self hψ]

/-- Symmetry of the Fubini-Study metric on `PureState ι`. -/
theorem fubiniStudyDist_comm {ι : Type*} [Fintype ι] (P Q : PureState ι) :
    fubiniStudyDist P Q = fubiniStudyDist Q P := by
  obtain ⟨ψ, hψ, hP⟩ := P.exists_unit
  obtain ⟨φ, hφ, hQ⟩ := Q.exists_unit
  rw [PureState.eq_ofUnit hψ hP, PureState.eq_ofUnit hφ hQ, fubiniStudyDist_ofUnit,
    fubiniStudyDist_ofUnit, fubiniStudyDistVec_comm]

/-- Definiteness of the Fubini-Study metric on `PureState ι`: `d(P, Q) = 0 ↔ P = Q`. -/
theorem fubiniStudyDist_eq_zero_iff {ι : Type*} [Fintype ι] (P Q : PureState ι) :
    fubiniStudyDist P Q = 0 ↔ P = Q := by
  obtain ⟨ψ, hψ, hP⟩ := P.exists_unit
  obtain ⟨φ, hφ, hQ⟩ := Q.exists_unit
  rw [PureState.eq_ofUnit hψ hP, PureState.eq_ofUnit hφ hQ, fubiniStudyDist_ofUnit,
    fubiniStudyDistVec_eq_zero_iff hψ hφ, ← pureState_eq_iff_exists_phase hψ hφ]
  exact ⟨fun h ↦ PureState.ext (by simpa using h),
    fun h ↦ by simpa using congrArg PureState.proj h⟩

/-- Triangle inequality for the Fubini-Study metric on `PureState ι` (§2.1, Eq. (5)). -/
theorem fubiniStudyDist_triangle {ι : Type*} [Fintype ι] (P R Q : PureState ι) :
    fubiniStudyDist P Q ≤ fubiniStudyDist P R + fubiniStudyDist R Q := by
  obtain ⟨ψ, hψ, hP⟩ := P.exists_unit
  obtain ⟨χ, hχ, hR⟩ := R.exists_unit
  obtain ⟨φ, hφ, hQ⟩ := Q.exists_unit
  rw [PureState.eq_ofUnit hψ hP, PureState.eq_ofUnit hχ hR, PureState.eq_ofUnit hφ hQ,
    fubiniStudyDist_ofUnit, fubiniStudyDist_ofUnit, fubiniStudyDist_ofUnit]
  exact fubiniStudyDistVec_triangle hψ hχ hφ

/-- Unitary invariance of the Fubini-Study distance on `PureState ι`. -/
theorem fubiniStudyDist_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hUψ : ‖(Matrix.toEuclideanLin U) ψ‖ = 1) (hUφ : ‖(Matrix.toEuclideanLin U) φ‖ = 1) :
    fubiniStudyDist (PureState.ofUnit ((Matrix.toEuclideanLin U) ψ) hUψ)
        (PureState.ofUnit ((Matrix.toEuclideanLin U) φ) hUφ) =
      fubiniStudyDist (PureState.ofUnit ψ hψ) (PureState.ofUnit φ hφ) := by
  rw [fubiniStudyDist_ofUnit, fubiniStudyDist_ofUnit, fubiniStudyDistVec_eq_arccos,
    fubiniStudyDistVec_eq_arccos]
  have hinner : ⟪(Matrix.toEuclideanLin U) ψ, (Matrix.toEuclideanLin U) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hUU : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hact : (Matrix.toEuclideanLin Uᴴ) ((Matrix.toEuclideanLin U) φ) = φ := by
      ext i
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hUU,
        Matrix.one_mulVec]
    rw [hact]
  rw [hinner]

/-- The Fubini-Study metric endows `PureState ι` (`ℂℙ^{N-1}`) with a `MetricSpace` structure
(§2.1, Eq. (5)). -/
noncomputable instance instMetricSpacePureState {ι : Type*} [Fintype ι] :
    MetricSpace (PureState ι) where
  dist := fubiniStudyDist
  dist_self := fubiniStudyDist_self
  dist_comm := fubiniStudyDist_comm
  dist_triangle := fubiniStudyDist_triangle
  eq_of_dist_eq_zero := fun h ↦ (fubiniStudyDist_eq_zero_iff _ _).mp h

end Metrics

end Papers.arxiv_1909_02108
