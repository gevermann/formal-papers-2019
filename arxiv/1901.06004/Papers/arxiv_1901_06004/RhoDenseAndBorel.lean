module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifu Zheng, "Generalized Watson Transforms
   II: The Complementary Series of GL(2, R)", arXiv:1901.06004 (v1),
   https://arxiv.org/abs/1901.06004. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_06004.DiagAndLaplace
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Fourier Image Density on $H_s$ and Unitary Borel Action

Formalization of Lemma 4.2 and Lemma 5.2 of Qifu Zheng, *"Generalized Watson Transforms II:
The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$"* (`arXiv:1901.06004v1`), under standard
Lean axioms:

1. For $0 < s < 1$, $V_s = L^2(\mathbb{R}, (1 + x^2)^s\,dx)$ embeds continuously into
   $L^2(\mathbb{R})$, and Pitt's weighted inequality induces an injective bounded linear map
   $\mathcal{F}_{V \to H} : V_s \toL[\mathbb{C}] H_s$.
2. The Gaussian $\lambda(x) = e^{-x^2/2}$ and first Hermite function $\mu(x) = x e^{-x^2/2}$
   belong to $V_s$ and $H_s$, satisfy $\mathcal{F}\lambda = \sqrt{2\pi}\,\lambda$ and
   $\mathcal{F}\mu = -i\sqrt{2\pi}\,\mu$, and have dense dilation spans in $V_s$ and $H_s$,
   implying that $\mathcal{F}_{V \to H}$ has dense range in $H_s$.
3. The upper-triangular Borel subgroup $Q \le \mathrm{GL}(2, \mathbb{R})$ acts unitarily on
   $H_s$ via $(U_Q(q)f)(x) = \exp(i q_{0,1} q_{1,1}^{-1} x) |q_{0,0}|^{(1-s)/2}
   |q_{1,1}|^{(s-1)/2} f(q_{1,1}^{-1} x q_{0,0})$, intertwining $\pi_s|_Q$ under
   $\mathcal{F}_{V \to H}$ and restricting on $D \le Q$ to the diagonal representation $R$.

## Main declarations

* `toL2OfWeightedL2V`, `fourierVToH`, `injective_fourierVToH`: continuous embedding
  $V_s \hookrightarrow L^2(\mathbb{R})$ and injective bounded angular Fourier map
  $V_s \toL[\mathbb{C}] H_s$.
* `gaussianFun`, `hermiteOneFun`, `angularFourierIntegral_gaussianFun`,
  `angularFourierIntegral_hermiteOneFun`, `dense_span_dilation_gaussian_hermite_weightedL2V`,
  `dense_span_dilation_gaussian_hermite_weightedL2H`, `denseRange_fourierVToH`: Gaussian/Hermite
  eigenfunctions, dense dilation spans in $V_s$ and $H_s$, and dense range of
  $\mathcal{F}_{V \to H}$.
* `borelActionH`, `borelActionH_comp_fourierVToH`, `borelActionH_diagonalSubgroup_eq_diagRep`:
  explicit unitary Borel representation on $H_s$ intertwining $\pi_s|_Q$ and extending $R|_D$.

## Source correspondence

* `main.tex`, Section 4, Lemma 4.2 (Eq. (4.2), lines 179--221) and Section 5, Lemma 5.2
  (lines 236--261).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Real Topology

namespace Papers.arxiv_1901_06004

/-! ### 1. Continuous Embedding $V_s \hookrightarrow L^2(\mathbb{R})$ and $\mathcal{F}_{V \to H}$ -/

private lemma volume_le_measureV {s : ℝ} (hs0 : 0 < s) :
    (volume : Measure ℝ) ≤ measureV s := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [measureV_def, withDensity_apply _ hE, ← setLIntegral_one]
  refine setLIntegral_mono' hE fun x _ ↦ ?_
  simpa using ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith [sq_nonneg x]) hs0.le)

/-- For $s > 0$, every function in $V_s = L^2(\mathbb{R}, (1 + x^2)^s\,dx)$ belongs to
unweighted $L^2(\mathbb{R})$, since $1 \le (1 + x^2)^s$. -/
theorem memLp_volume_of_memLp_measureV {s : ℝ} (hs0 : 0 < s) {f : ℝ → ℂ}
    (hf : MemLp f 2 (measureV s)) : MemLp f 2 volume :=
  hf.mono_measure (volume_le_measureV hs0)

/-- For $s > 0$ and $f \in V_s$, the weighted square $x \mapsto \|f(x)\|^2 |x|^s$ is Lebesgue
integrable on $\mathbb{R}$, since $|x|^s \le (1 + x^2)^s$. -/
theorem integrable_norm_sq_mul_rpow_of_memLp_measureV {s : ℝ} (hs0 : 0 < s) {f : ℝ → ℂ}
    (hf : MemLp f 2 (measureV s)) :
    Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ s) volume := by
  have hmeas_V : AEStronglyMeasurable f (measureV s) := hf.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable f volume :=
    hmeas_V.mono_ac (volume_absolutelyContinuous_measureV s)
  have hsq_V : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) (measureV s) :=
    (memLp_two_iff_integrable_sq_norm hmeas_V).mp hf
  rw [measureV_def, integrable_withDensity_iff_integrable_smul₀'
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq_V
  have hdom : Integrable (fun x : ℝ ↦ ((1 + x ^ 2) ^ s) * ‖f x‖ ^ 2) volume :=
    hsq_V.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul])
  refine hdom.mono' ((hmeas.norm.pow 2).mul (Measurable.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg x) s)),
    mul_comm (‖f x‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs_le : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  exact Real.rpow_le_rpow (abs_nonneg x) habs_le hs0.le

/-- For $s > 0$, the canonical continuous linear embedding $V_s \hookrightarrow L^2(\mathbb{R})$.
-/
def toL2OfWeightedL2V {s : ℝ} (hs0 : 0 < s) :
    weightedL2V s →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_volume_of_memLp_measureV hs0 (Lp.memLp f)).toLp f
      map_add' := fun f g ↦ by
        ext1
        have h1 := (memLp_volume_of_memLp_measureV hs0 (Lp.memLp (f + g))).coeFn_toLp
        have h2 := (ae_eq_measureV_iff s).mp (Lp.coeFn_add f g)
        have h3 := Lp.coeFn_add
          ((memLp_volume_of_memLp_measureV hs0 (Lp.memLp f)).toLp f)
          ((memLp_volume_of_memLp_measureV hs0 (Lp.memLp g)).toLp g)
        have h4 := (memLp_volume_of_memLp_measureV hs0 (Lp.memLp f)).coeFn_toLp
        have h5 := (memLp_volume_of_memLp_measureV hs0 (Lp.memLp g)).coeFn_toLp
        filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
        rw [hx1, hx2, hx3, Pi.add_apply, Pi.add_apply, hx4, hx5]
      map_smul' := fun c f ↦ by
        ext1
        have h1 := (memLp_volume_of_memLp_measureV hs0 (Lp.memLp (c • f))).coeFn_toLp
        have h2 := (ae_eq_measureV_iff s).mp (Lp.coeFn_smul c f)
        have h3 := Lp.coeFn_smul c ((memLp_volume_of_memLp_measureV hs0 (Lp.memLp f)).toLp f)
        have h4 := (memLp_volume_of_memLp_measureV hs0 (Lp.memLp f)).coeFn_toLp
        filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
        rw [hx1, hx2, RingHom.id_apply, hx3, Pi.smul_apply, Pi.smul_apply, hx4] }
    1
    fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      change (eLpNorm ↑((memLp_volume_of_memLp_measureV hs0 (Lp.memLp f)).toLp f) 2
        volume).toReal ≤ _
      rw [eLpNorm_congr_ae (memLp_volume_of_memLp_measureV hs0 (Lp.memLp f)).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure (f : ℝ → ℂ) (volume_le_measureV hs0))

theorem coeFn_toL2OfWeightedL2V {s : ℝ} (hs0 : 0 < s) (f : weightedL2V s) :
    (toL2OfWeightedL2V hs0 f : ℝ → ℂ) =ᵐ[volume] f :=
  (memLp_volume_of_memLp_measureV hs0 (Lp.memLp f)).coeFn_toLp

/-- The embedding `toL2OfWeightedL2V hs0` from $V_s$ into $L^2(\mathbb{R})$ is injective. -/
theorem injective_toL2OfWeightedL2V {s : ℝ} (hs0 : 0 < s) :
    Function.Injective (toL2OfWeightedL2V hs0) := by
  intro f g hfg
  apply Lp.ext
  rw [ae_eq_measureV_iff]
  have hae : (toL2OfWeightedL2V hs0 f : ℝ → ℂ) =ᵐ[volume] (toL2OfWeightedL2V hs0 g : ℝ → ℂ) := by
    rw [hfg]
  exact (coeFn_toL2OfWeightedL2V hs0 f).symm.trans (hae.trans (coeFn_toL2OfWeightedL2V hs0 g))

private lemma integrable_toL2OfWeightedL2V_norm_sq_mul_rpow {s : ℝ} (hs0 : 0 < s)
    (f : weightedL2V s) :
    Integrable (fun x : ℝ ↦ ‖toL2OfWeightedL2V hs0 f x‖ ^ 2 * |x| ^ s) volume := by
  refine (integrable_norm_sq_mul_rpow_of_memLp_measureV hs0 (Lp.memLp f)).congr ?_
  filter_upwards [coeFn_toL2OfWeightedL2V hs0 f] with x hx
  rw [hx]

private lemma integrable_norm_sq_mul_weightV_of_weightedL2V (s : ℝ) (f : weightedL2V s) :
    Integrable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2 * (1 + x ^ 2) ^ s) volume := by
  let g₀ : ℝ → ℂ := f
  have hsq : Integrable (fun x : ℝ ↦ ‖g₀ x‖ ^ 2) (measureV s) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [measureV_def, integrable_withDensity_iff_integrable_smul₀'
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
  exact hsq.congr (ae_of_all _ fun x ↦ by
    dsimp only [g₀]; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm])

/-- Membership of $\mathcal{F}(f)$ in $H_s$ for $f \in V_s$ ($0 < s < 1$). -/
theorem memLp_angularFourierEquiv_toL2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : weightedL2V s) :
    MemLp (angularFourierEquiv (toL2OfWeightedL2V hs0 f)) 2 (measureH s) :=
  ((pitt_fourier_inequality_of_lp hs0 hs1).choose_spec.2
    (toL2OfWeightedL2V hs0 f) (integrable_toL2OfWeightedL2V_norm_sq_mul_rpow hs0 f)).1

/-- For $0 < s < 1$, the bounded angular Fourier operator
$\mathcal{F}_{V \to H} : V_s \toL[\mathbb{C}] H_s$ induced by Pitt's weighted inequality. -/
def fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    weightedL2V s →L[ℂ] weightedL2H s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_angularFourierEquiv_toL2 hs0 hs1 f).toLp
        (angularFourierEquiv (toL2OfWeightedL2V hs0 f))
      map_add' := fun f g ↦ by
        apply Lp.ext
        rw [ae_eq_measureH_iff]
        have hF : angularFourierEquiv (toL2OfWeightedL2V hs0 (f + g)) =
            angularFourierEquiv (toL2OfWeightedL2V hs0 f) +
              angularFourierEquiv (toL2OfWeightedL2V hs0 g) := by
          rw [map_add, map_add]
        have h1 := ae_eq_measureH_iff.mp
          (memLp_angularFourierEquiv_toL2 hs0 hs1 (f + g)).coeFn_toLp
        have h2 := ae_eq_measureH_iff.mp (Lp.coeFn_add
          ((memLp_angularFourierEquiv_toL2 hs0 hs1 f).toLp _)
          ((memLp_angularFourierEquiv_toL2 hs0 hs1 g).toLp _))
        have h3 := ae_eq_measureH_iff.mp (memLp_angularFourierEquiv_toL2 hs0 hs1 f).coeFn_toLp
        have h4 := ae_eq_measureH_iff.mp (memLp_angularFourierEquiv_toL2 hs0 hs1 g).coeFn_toLp
        have h5 := Lp.coeFn_add
          (angularFourierEquiv (toL2OfWeightedL2V hs0 f))
          (angularFourierEquiv (toL2OfWeightedL2V hs0 g))
        filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
        rw [hx1, hF, hx5, hx2, Pi.add_apply, Pi.add_apply, hx3, hx4]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        rw [ae_eq_measureH_iff]
        have hF : angularFourierEquiv (toL2OfWeightedL2V hs0 (c • f)) =
            c • angularFourierEquiv (toL2OfWeightedL2V hs0 f) := by
          rw [map_smul, map_smul]
        have h1 := ae_eq_measureH_iff.mp
          (memLp_angularFourierEquiv_toL2 hs0 hs1 (c • f)).coeFn_toLp
        have h2 := ae_eq_measureH_iff.mp
          (Lp.coeFn_smul c ((memLp_angularFourierEquiv_toL2 hs0 hs1 f).toLp _))
        have h3 := ae_eq_measureH_iff.mp (memLp_angularFourierEquiv_toL2 hs0 hs1 f).coeFn_toLp
        have h4 := Lp.coeFn_smul c (angularFourierEquiv (toL2OfWeightedL2V hs0 f))
        filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
        rw [hx1, hF, hx4, RingHom.id_apply, hx2, Pi.smul_apply, Pi.smul_apply, hx3] }
    (Real.sqrt (pitt_fourier_inequality_of_lp hs0 hs1).choose)
    fun f ↦ by
      set C := (pitt_fourier_inequality_of_lp hs0 hs1).choose
      have hCpos : 0 < C := (pitt_fourier_inequality_of_lp hs0 hs1).choose_spec.1
      have hC := (pitt_fourier_inequality_of_lp hs0 hs1).choose_spec.2
        (toL2OfWeightedL2V hs0 f) (integrable_toL2OfWeightedL2V_norm_sq_mul_rpow hs0 f)
      have hsq_lhs : ‖(memLp_angularFourierEquiv_toL2 hs0 hs1 f).toLp
          (angularFourierEquiv (toL2OfWeightedL2V hs0 f))‖ ^ 2 =
          ∫ x : ℝ, ‖angularFourierEquiv (toL2OfWeightedL2V hs0 f) x‖ ^ 2 * |x| ^ (-s) := by
        rw [norm_sq_weightedL2H_eq_integral]
        refine integral_congr_ae ?_
        have hae := ae_eq_measureH_iff.mp (memLp_angularFourierEquiv_toL2 hs0 hs1 f).coeFn_toLp
        filter_upwards [hae] with x hx; rw [hx]
      have hsq_rhs : ∫ x : ℝ, ‖toL2OfWeightedL2V hs0 f x‖ ^ 2 * |x| ^ s ≤ ‖f‖ ^ 2 := by
        rw [norm_sq_weightedL2V_eq_integral]
        have hae : (fun x : ℝ ↦ ‖toL2OfWeightedL2V hs0 f x‖ ^ 2 * |x| ^ s) =ᵐ[volume]
            fun x : ℝ ↦ ‖f x‖ ^ 2 * |x| ^ s := by
          filter_upwards [coeFn_toL2OfWeightedL2V hs0 f] with x hx; rw [hx]
        rw [integral_congr_ae hae]
        refine integral_mono (integrable_norm_sq_mul_rpow_of_memLp_measureV hs0 (Lp.memLp f))
          (integrable_norm_sq_mul_weightV_of_weightedL2V s f)
          fun x ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have habs_le : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
        exact Real.rpow_le_rpow (abs_nonneg x) habs_le hs0.le
      have hsq_bound : ‖(memLp_angularFourierEquiv_toL2 hs0 hs1 f).toLp
          (angularFourierEquiv (toL2OfWeightedL2V hs0 f))‖ ^ 2 ≤ (Real.sqrt C * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hCpos.le, hsq_lhs]
        exact hC.2.2.trans (mul_le_mul_of_nonneg_left hsq_rhs hCpos.le)
      have hnonneg : 0 ≤ Real.sqrt C * ‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      exact le_of_sq_le_sq hsq_bound hnonneg

theorem coeFn_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f : weightedL2V s) :
    (fourierVToH hs0 hs1 f : ℝ → ℂ) =ᵐ[volume]
      angularFourierEquiv (toL2OfWeightedL2V hs0 f) :=
  ae_eq_measureH_iff.mp (memLp_angularFourierEquiv_toL2 hs0 hs1 f).coeFn_toLp

/-- The bounded angular Fourier operator $\mathcal{F}_{V \to H} : V_s \toL[\mathbb{C}] H_s$ is
injective for $0 < s < 1$. -/
theorem injective_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Function.Injective (fourierVToH hs0 hs1) := by
  intro f g hfg
  apply injective_toL2OfWeightedL2V hs0
  apply angularFourierEquiv.injective
  apply Lp.ext
  have hae : (fourierVToH hs0 hs1 f : ℝ → ℂ) =ᵐ[volume] (fourierVToH hs0 hs1 g : ℝ → ℂ) := by
    rw [hfg]
  exact (coeFn_fourierVToH hs0 hs1 f).symm.trans (hae.trans (coeFn_fourierVToH hs0 hs1 g))

/-! ### 2. Gaussian, Hermite-1, and Dense Dilation Spans in $V_s$ and $H_s$ -/

/-- The standard Gaussian $\lambda(x) = e^{-x^2 / 2}$ on $\mathbb{R}$. -/
def gaussianFun (x : ℝ) : ℂ :=
  Real.exp (-x ^ 2 / 2)

/-- The first Hermite function $\mu(x) = x e^{-x^2 / 2}$ on $\mathbb{R}$. -/
def hermiteOneFun (x : ℝ) : ℂ :=
  (x : ℂ) * Real.exp (-x ^ 2 / 2)

private lemma integrable_pow_mul_exp_neg_mul_sq (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ x ^ (2 * n) * Real.exp (-c * x ^ 2)) volume := by
  have hdom : Integrable (fun x : ℝ ↦
      ((n.factorial : ℝ) * (2 / c) ^ n) * Real.exp (-(c / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).const_mul _
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
  have hnonneg : 0 ≤ x ^ (2 * n) * Real.exp (-c * x ^ 2) :=
    mul_nonneg (Even.pow_nonneg (even_two_mul n) x) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hnonneg]
  have hu : 0 ≤ (c / 2) * x ^ 2 := by positivity
  have hterm : ((c / 2) * x ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp ((c / 2) * x ^ 2) :=
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
      (Finset.self_mem_range_succ n)).trans (Real.sum_le_exp_of_nonneg hu (n + 1))
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul := (div_le_iff₀' hfac).mp hterm
  have hc_one : c / 2 * (2 / c) = 1 := by field_simp [hc.ne']
  have hc_pow : (c / 2) ^ n * (2 / c) ^ n = 1 := by rw [← mul_pow, hc_one, one_pow]
  have hbound_x : x ^ (2 * n) ≤ (n.factorial : ℝ) * (2 / c) ^ n * Real.exp ((c / 2) * x ^ 2) := by
    rw [pow_mul]
    calc
      (x ^ 2) ^ n = ((c / 2) ^ n * (x ^ 2) ^ n) * (2 / c) ^ n := by
        rw [mul_right_comm, hc_pow, one_mul]
      _ = (((c / 2) * x ^ 2) ^ n) * (2 / c) ^ n := by rw [mul_pow]
      _ ≤ (n.factorial : ℝ) * Real.exp ((c / 2) * x ^ 2) * (2 / c) ^ n :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (n.factorial : ℝ) * (2 / c) ^ n * Real.exp ((c / 2) * x ^ 2) := by ring
  calc
    x ^ (2 * n) * Real.exp (-c * x ^ 2)
      ≤ ((n.factorial : ℝ) * (2 / c) ^ n * Real.exp ((c / 2) * x ^ 2)) *
          Real.exp (-c * x ^ 2) :=
        mul_le_mul_of_nonneg_right hbound_x (Real.exp_nonneg _)
    _ = ((n.factorial : ℝ) * (2 / c) ^ n) *
          (Real.exp ((c / 2) * x ^ 2) * Real.exp (-c * x ^ 2)) := by ring
    _ = ((n.factorial : ℝ) * (2 / c) ^ n) * Real.exp (-(c / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integrableOn_abs_rpow_Icc_neg_one_one {s : ℝ} (hs1 : s < 1) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (-s)) (Icc (-1 : ℝ) 1) volume := by
  have hIoc : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s)) (Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s))).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
  have hIcc_pos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s)) (Icc 0 1) volume := by
    have hu : Icc (0 : ℝ) 1 = {0} ∪ Ioc 0 1 := by
      ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun hlt ↦ ⟨hlt, h2⟩),
        fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ zero_le_one⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
    rw [hu, integrableOn_union]; exact ⟨integrableOn_singleton (hx := by simp), hIoc⟩
  have hIcc_neg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s)) (Icc (-1) 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc 0 1 = Icc (-1) 0 := by
      ext x; simp only [mem_preimage, mem_Icc]
      constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ |x| ^ (-s)) (s := Icc 0 1)
    rw [hpre] at hcomp
    exact (hcomp.mpr hIcc_pos).congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Icc
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one, integrableOn_union]
  exact ⟨hIcc_neg, hIcc_pos⟩

private lemma one_le_abs_of_not_mem_Icc {x : ℝ} (hx : x ∈ (Icc (-1 : ℝ) 1)ᶜ) : 1 ≤ |x| := by
  rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hlt | hgt
  · linarith [neg_le_abs x]
  · exact hgt.le.trans (le_abs_self x)

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {s c : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ |x| ^ (-s) * Real.exp (-c * x ^ 2)) volume := by
  have hmeas : Measurable fun x : ℝ ↦ |x| ^ (-s) * Real.exp (-c * x ^ 2) := by fun_prop
  have h_in : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s) * Real.exp (-c * x ^ 2))
      (Icc (-1) 1) volume := by
    refine (integrableOn_abs_rpow_Icc_neg_one_one hs1).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg x) _)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  have h_out : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s) * Real.exp (-c * x ^ 2))
      (Icc (-1) 1)ᶜ volume := by
    refine (integrable_exp_neg_mul_sq hc).integrableOn.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_left (Real.exp_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_abs_of_not_mem_Icc hx) (by linarith))
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1), integrableOn_union]
  exact ⟨h_in, h_out⟩

private lemma integrable_sq_mul_abs_rpow_mul_exp_neg_mul_sq {s c : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ x ^ 2 * |x| ^ (-s) * Real.exp (-c * x ^ 2)) volume := by
  have hmeas : Measurable fun x : ℝ ↦ x ^ 2 * |x| ^ (-s) * Real.exp (-c * x ^ 2) := by fun_prop
  have h_in : IntegrableOn (fun x : ℝ ↦ x ^ 2 * |x| ^ (-s) * Real.exp (-c * x ^ 2))
      (Icc (-1) 1) volume := by
    refine (integrable_abs_rpow_mul_exp_neg_mul_sq hs0 hs1 hc).integrableOn.mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x)
      (Real.rpow_nonneg (abs_nonneg x) _)) (Real.exp_nonneg _))]
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg x) _) hxsq) (Real.exp_nonneg _)
  have h_out : IntegrableOn (fun x : ℝ ↦ x ^ 2 * |x| ^ (-s) * Real.exp (-c * x ^ 2))
      (Icc (-1) 1)ᶜ volume := by
    have hpow1 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * x ^ 2)) volume :=
      (integrable_pow_mul_exp_neg_mul_sq 1 hc).congr
        (ae_of_all _ fun x ↦ by simp [show 2 * 1 = 2 by norm_num])
    refine hpow1.integrableOn.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x)
      (Real.rpow_nonneg (abs_nonneg x) _)) (Real.exp_nonneg _))]
    have hrpow : |x| ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_abs_of_not_mem_Icc hx) (by linarith)
    calc
      x ^ 2 * |x| ^ (-s) * Real.exp (-c * x ^ 2)
        ≤ (x ^ 2 * 1) * Real.exp (-c * x ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow (sq_nonneg x)) (Real.exp_nonneg _)
      _ = x ^ 2 * Real.exp (-c * x ^ 2) := by ring
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1), integrableOn_union]
  exact ⟨h_in, h_out⟩

private lemma norm_sq_gaussianFun_mul (a x : ℝ) :
    ‖gaussianFun (a * x)‖ ^ 2 = Real.exp (-a ^ 2 * x ^ 2) := by
  unfold gaussianFun
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), sq, ← Real.exp_add]
  congr 1; ring

private lemma norm_sq_hermiteOneFun_mul (a x : ℝ) :
    ‖hermiteOneFun (a * x)‖ ^ 2 = a ^ 2 * x ^ 2 * Real.exp (-a ^ 2 * x ^ 2) := by
  unfold hermiteOneFun
  rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, sq_abs, sq (Real.exp _),
    ← Real.exp_add]
  have h1 : (a * x) ^ 2 = a ^ 2 * x ^ 2 := by ring
  rw [h1]
  congr 2; ring

/-- For $s < 1$ and $a \in \mathbb{R}^\times$, $x \mapsto \lambda(a x)$ belongs to $V_s$. -/
theorem memLp_gaussianFun_dilated_measureV {s : ℝ} (hs1 : s < 1) (a : ℝˣ) :
    MemLp (fun x : ℝ ↦ gaussianFun ((a : ℝ) * x)) 2 (measureV s) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ gaussianFun ((a : ℝ) * x)) (measureV s) :=
    Measurable.aestronglyMeasurable (by unfold gaussianFun; fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hmeas, measureV_def,
    integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have ha2 : 0 < (a : ℝ) ^ 2 := sq_pos_of_ne_zero a.ne_zero
  have hpow1 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(a : ℝ) ^ 2 * x ^ 2)) volume :=
    (integrable_pow_mul_exp_neg_mul_sq 1 ha2).congr
      (ae_of_all _ fun x ↦ by simp [show 2 * 1 = 2 by norm_num])
  have hdom : Integrable (fun x : ℝ ↦
      Real.exp (-(a : ℝ) ^ 2 * x ^ 2) + x ^ 2 * Real.exp (-(a : ℝ) ^ 2 * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq ha2).add hpow1
  refine hdom.mono' (Measurable.aestronglyMeasurable (by unfold gaussianFun; fun_prop))
    (ae_of_all _ fun x ↦ ?_)
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), norm_sq_gaussianFun_mul]
  have hweight : (1 + x ^ 2) ^ s ≤ 1 + x ^ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) hs1.le
  nlinarith [Real.exp_pos (-(a : ℝ) ^ 2 * x ^ 2)]

/-- For $s < 1$ and $a \in \mathbb{R}^\times$, $x \mapsto \mu(a x)$ belongs to $V_s$. -/
theorem memLp_hermiteOneFun_dilated_measureV {s : ℝ} (hs1 : s < 1) (a : ℝˣ) :
    MemLp (fun x : ℝ ↦ hermiteOneFun ((a : ℝ) * x)) 2 (measureV s) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ hermiteOneFun ((a : ℝ) * x)) (measureV s) :=
    Measurable.aestronglyMeasurable (by unfold hermiteOneFun; fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hmeas, measureV_def,
    integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have ha2 : 0 < (a : ℝ) ^ 2 := sq_pos_of_ne_zero a.ne_zero
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(a : ℝ) ^ 2 * x ^ 2)) volume :=
    (integrable_pow_mul_exp_neg_mul_sq 1 ha2).congr
      (ae_of_all _ fun x ↦ by simp [show 2 * 1 = 2 by norm_num])
  have h2 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-(a : ℝ) ^ 2 * x ^ 2)) volume :=
    (integrable_pow_mul_exp_neg_mul_sq 2 ha2).congr
      (ae_of_all _ fun x ↦ by simp [show 2 * 2 = 4 by norm_num])
  refine ((h1.add h2).const_mul ((a : ℝ) ^ 2)).mono'
    (Measurable.aestronglyMeasurable (by unfold hermiteOneFun; fun_prop))
    (ae_of_all _ fun x ↦ ?_)
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), norm_sq_hermiteOneFun_mul]
  have hweight : (1 + x ^ 2) ^ s ≤ 1 + x ^ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) hs1.le
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg (sq_nonneg (a : ℝ)) (mul_nonneg (sq_nonneg x)
    (Real.exp_nonneg (-(a : ℝ) ^ 2 * x ^ 2)))]

/-- For $0 \le s < 1$ and $a \in \mathbb{R}^\times$, $x \mapsto \lambda(a x)$ belongs to $H_s$. -/
theorem memLp_gaussianFun_dilated_measureH {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (a : ℝˣ) :
    MemLp (fun x : ℝ ↦ gaussianFun ((a : ℝ) * x)) 2 (measureH s) := by
  rw [memLp_two_measureH_iff]
  refine ⟨Measurable.aestronglyMeasurable (by unfold gaussianFun; fun_prop), ?_⟩
  refine (integrable_abs_rpow_mul_exp_neg_mul_sq hs0 hs1 (sq_pos_of_ne_zero a.ne_zero)).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [norm_sq_gaussianFun_mul, mul_comm]

/-- For $0 \le s < 1$ and $a \in \mathbb{R}^\times$, $x \mapsto \mu(a x)$ belongs to $H_s$. -/
theorem memLp_hermiteOneFun_dilated_measureH {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (a : ℝˣ) :
    MemLp (fun x : ℝ ↦ hermiteOneFun ((a : ℝ) * x)) 2 (measureH s) := by
  rw [memLp_two_measureH_iff]
  refine ⟨Measurable.aestronglyMeasurable (by unfold hermiteOneFun; fun_prop), ?_⟩
  refine ((integrable_sq_mul_abs_rpow_mul_exp_neg_mul_sq hs0 hs1
    (sq_pos_of_ne_zero a.ne_zero)).const_mul ((a : ℝ) ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [norm_sq_hermiteOneFun_mul]; ring

/-- The dilated Gaussian $x \mapsto \lambda(a x)$ as an element of $V_s$ for $s < 1$. -/
def gaussianDilatedVecV {s : ℝ} (hs1 : s < 1) (a : ℝˣ) : weightedL2V s :=
  (memLp_gaussianFun_dilated_measureV hs1 a).toLp (fun x : ℝ ↦ gaussianFun ((a : ℝ) * x))

/-- The dilated first Hermite function $x \mapsto \mu(a x)$ as an element of $V_s$ for $s < 1$. -/
def hermiteOneDilatedVecV {s : ℝ} (hs1 : s < 1) (a : ℝˣ) : weightedL2V s :=
  (memLp_hermiteOneFun_dilated_measureV hs1 a).toLp (fun x : ℝ ↦ hermiteOneFun ((a : ℝ) * x))

/-- The Gaussian $\lambda(x) = e^{-x^2 / 2}$ as an element of $V_s$ for $s < 1$. -/
def gaussianVecV {s : ℝ} (hs1 : s < 1) : weightedL2V s :=
  gaussianDilatedVecV hs1 1

/-- The first Hermite function $\mu(x) = x e^{-x^2 / 2}$ as an element of $V_s$ for $s < 1$. -/
def hermiteOneVecV {s : ℝ} (hs1 : s < 1) : weightedL2V s :=
  hermiteOneDilatedVecV hs1 1

/-- The dilated Gaussian $x \mapsto \lambda(a x)$ as an element of $H_s$ for $0 \le s < 1$. -/
def gaussianDilatedVecH {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (a : ℝˣ) : weightedL2H s :=
  (memLp_gaussianFun_dilated_measureH hs0 hs1 a).toLp (fun x : ℝ ↦ gaussianFun ((a : ℝ) * x))

/-- The dilated first Hermite function $x \mapsto \mu(a x)$ as an element of $H_s$ for
$0 \le s < 1$. -/
def hermiteOneDilatedVecH {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (a : ℝˣ) : weightedL2H s :=
  (memLp_hermiteOneFun_dilated_measureH hs0 hs1 a).toLp (fun x : ℝ ↦ hermiteOneFun ((a : ℝ) * x))

/-- The Gaussian $\lambda(x) = e^{-x^2 / 2}$ as an element of $H_s$ for $0 \le s < 1$. -/
def gaussianVecH {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : weightedL2H s :=
  gaussianDilatedVecH hs0 hs1 1

/-- The first Hermite function $\mu(x) = x e^{-x^2 / 2}$ as an element of $H_s$ for
$0 \le s < 1$. -/
def hermiteOneVecH {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : weightedL2H s :=
  hermiteOneDilatedVecH hs0 hs1 1

private lemma coeFn_gaussianDilatedVecV {s : ℝ} (hs1 : s < 1) (a : ℝˣ) :
    (gaussianDilatedVecV hs1 a : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ gaussianFun ((a : ℝ) * x) :=
  (ae_eq_measureV_iff s).mp (memLp_gaussianFun_dilated_measureV hs1 a).coeFn_toLp

private lemma coeFn_hermiteOneDilatedVecV {s : ℝ} (hs1 : s < 1) (a : ℝˣ) :
    (hermiteOneDilatedVecV hs1 a : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ hermiteOneFun ((a : ℝ) * x) :=
  (ae_eq_measureV_iff s).mp (memLp_hermiteOneFun_dilated_measureV hs1 a).coeFn_toLp

private lemma coeFn_gaussianDilatedVecH {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (a : ℝˣ) :
    (gaussianDilatedVecH hs0 hs1 a : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ gaussianFun ((a : ℝ) * x) :=
  ae_eq_measureH_iff.mp (memLp_gaussianFun_dilated_measureH hs0 hs1 a).coeFn_toLp

private lemma coeFn_hermiteOneDilatedVecH {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (a : ℝˣ) :
    (hermiteOneDilatedVecH hs0 hs1 a : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ hermiteOneFun ((a : ℝ) * x) :=
  ae_eq_measureH_iff.mp (memLp_hermiteOneFun_dilated_measureH hs0 hs1 a).coeFn_toLp

/-- Exact angular Fourier transform of the Gaussian $\lambda(x) = e^{-x^2 / 2}$:
$$\int_{\mathbb{R}} e^{-i x y} e^{-y^2 / 2}\,dy = \sqrt{2\pi}\,e^{-x^2 / 2}.$$ -/
theorem angularFourierIntegral_gaussianFun (x : ℝ) :
    angularFourierIntegral gaussianFun x =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * gaussianFun x := by
  rw [angularFourierIntegral_def]
  have hfg := fourierIntegral_gaussian (by norm_num : 0 < ((1 / 2 : ℝ) : ℂ).re) (-(x : ℂ))
  have hcongr : (fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * gaussianFun y) =
      fun y : ℝ ↦ Complex.exp (Complex.I * (-(x : ℂ)) * (y : ℂ)) *
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) := by
    ext y; unfold gaussianFun
    have hexp1 : -Complex.I * (x : ℂ) * (y : ℂ) = Complex.I * (-(x : ℂ)) * (y : ℂ) := by ring
    have hexp2 : ((-y ^ 2 / 2 : ℝ) : ℂ) = -((1 / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2 := by push_cast; ring
    rw [hexp1, Complex.ofReal_exp, hexp2]
  rw [hcongr, hfg]
  have hpi : ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have hc1 : ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; field_simp
    have hc2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc1, hc2, ← Complex.ofReal_cpow Real.two_pi_pos.le, Real.sqrt_eq_rpow]
  have hexp : -(-(x : ℂ)) ^ 2 / (4 * ((1 / 2 : ℝ) : ℂ)) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by
    have h4 : (4 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 2 := by push_cast; norm_num
    rw [h4]; push_cast; field_simp
  rw [hpi, hexp, ← Complex.ofReal_exp]; rfl

/-- Exact angular Fourier transform of the first Hermite function $\mu(x) = x e^{-x^2 / 2}$:
$$\int_{\mathbb{R}} e^{-i x y} y e^{-y^2 / 2}\,dy = -i \sqrt{2\pi}\,x e^{-x^2 / 2}.$$ -/
theorem angularFourierIntegral_hermiteOneFun (x : ℝ) :
    angularFourierIntegral hermiteOneFun x =
      -Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * hermiteOneFun x := by
  let F : ℝ → ℝ → ℂ := fun t y ↦ Complex.exp (-Complex.I * t * y) * gaussianFun y
  let F' : ℝ → ℝ → ℂ := fun t y ↦
    (-Complex.I * (y : ℂ)) * (Complex.exp (-Complex.I * t * y) * gaussianFun y)
  let bound : ℝ → ℝ := fun y ↦ |y| * Real.exp (-y ^ 2 / 2)
  have hbound_int : Integrable bound volume := by
    have hdom : Integrable (fun y : ℝ ↦ (4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4
    refine hdom.mono' (Measurable.aestronglyMeasurable (by unfold bound; fun_prop))
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [bound]
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg y) (Real.exp_nonneg _))]
    have hy_exp : |y| ≤ 4 * Real.exp ((1 / 4 : ℝ) * y ^ 2) := by
      have h1 : |y| ≤ 1 + (1 / 4 : ℝ) * y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 2)]
      have h2 := Real.add_one_le_exp ((1 / 4 : ℝ) * y ^ 2)
      linarith [Real.exp_pos ((1 / 4 : ℝ) * y ^ 2)]
    calc
      |y| * Real.exp (-y ^ 2 / 2) ≤ (4 * Real.exp ((1 / 4 : ℝ) * y ^ 2)) * Real.exp (-y ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hy_exp (Real.exp_nonneg _)
      _ = 4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun _ ↦
    Measurable.aestronglyMeasurable (by unfold F gaussianFun; fun_prop)
  have hF_int : Integrable (F x) volume := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mono' (hF_meas x)
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [F]; unfold gaussianFun
    have hexp : -Complex.I * (x : ℂ) * (y : ℂ) = (-(x * y) : ℝ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have harg : -y ^ 2 / 2 = -(1 / 2) * y ^ 2 := by ring
    rw [harg]
  have hdiff : ∀ y : ℝ, ∀ t ∈ (univ : Set ℝ), HasDerivAt (F · y) (F' t y) t := by
    intro y t _
    have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * (r : ℂ) * (y : ℂ))
        (-Complex.I * (1 : ℂ) * (y : ℂ)) t :=
      (((Complex.ofRealCLM.hasDerivAt).const_mul (-Complex.I)).mul_const (y : ℂ))
    exact (hlin.cexp.mul_const (gaussianFun y)).congr_deriv (by dsimp only [F']; ring)
  have hderiv1 : HasDerivAt (angularFourierIntegral gaussianFun) (∫ y : ℝ, F' x y) x := by
    have hrew : angularFourierIntegral gaussianFun = fun t : ℝ ↦ ∫ y : ℝ, F t y :=
      funext fun t ↦ angularFourierIntegral_def gaussianFun t
    rw [hrew]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
      (Eventually.of_forall hF_meas) hF_int
      (Measurable.aestronglyMeasurable (by unfold F' gaussianFun; fun_prop))
      (ae_of_all _ fun y t _ ↦ by
        dsimp only [F', bound]; unfold gaussianFun
        have hexp : -Complex.I * (t : ℂ) * (y : ℂ) = (-(t * y) : ℝ) * Complex.I := by
          push_cast; ring
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, hexp, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)])
      hbound_int (ae_of_all _ hdiff)).2
  have hderiv2 : HasDerivAt (angularFourierIntegral gaussianFun)
      (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-hermiteOneFun x)) x := by
    have heq : angularFourierIntegral gaussianFun =
        fun t : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * gaussianFun t :=
      funext angularFourierIntegral_gaussianFun
    rw [heq]
    have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
      norm_num; ring
    have hg : HasDerivAt gaussianFun (-hermiteOneFun x) x := by
      have hc := (Complex.ofRealCLM.hasDerivAt (x := Real.exp (-x ^ 2 / 2))).scomp x hsq.exp
      exact hc.congr_deriv (by simp [hermiteOneFun]; ring)
    exact hg.const_mul _
  have hint_eq : ∫ y : ℝ, F' x y = -Complex.I * angularFourierIntegral hermiteOneFun x := by
    rw [angularFourierIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [F']; unfold gaussianFun hermiteOneFun; ring
  have huniq := hderiv1.unique hderiv2
  rw [hint_eq] at huniq
  calc
    angularFourierIntegral hermiteOneFun x =
        Complex.I * (-Complex.I * angularFourierIntegral hermiteOneFun x) := by
      rw [← mul_assoc]; simp
    _ = Complex.I * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-hermiteOneFun x)) := by rw [huniq]
    _ = -Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * hermiteOneFun x := by ring

private lemma integrable_gaussianFun_dilated (a : ℝˣ) :
    Integrable (fun y : ℝ ↦ gaussianFun ((a : ℝ) * y)) volume := by
  refine (integrable_exp_neg_mul_sq (div_pos (sq_pos_of_ne_zero a.ne_zero) two_pos)).mono'
    (Measurable.aestronglyMeasurable (by unfold gaussianFun; fun_prop))
    (ae_of_all _ fun y ↦ ?_)
  unfold gaussianFun
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have harg : -((a : ℝ) * y) ^ 2 / 2 = -((a : ℝ) ^ 2 / 2) * y ^ 2 := by ring
  rw [harg]

private lemma integrable_hermiteOneFun_dilated (a : ℝˣ) :
    Integrable (fun y : ℝ ↦ hermiteOneFun ((a : ℝ) * y)) volume := by
  have ha2 : 0 < (a : ℝ) ^ 2 / 2 := div_pos (sq_pos_of_ne_zero a.ne_zero) two_pos
  have hpow1 : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-((a : ℝ) ^ 2 / 2) * y ^ 2)) volume :=
    (integrable_pow_mul_exp_neg_mul_sq 1 ha2).congr
      (ae_of_all _ fun y ↦ by simp [show 2 * 1 = 2 by norm_num])
  have hdom := (((integrable_exp_neg_mul_sq ha2).add hpow1).const_mul |(a : ℝ)|)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by unfold hermiteOneFun; fun_prop))
    (ae_of_all _ fun y ↦ ?_)
  unfold hermiteOneFun
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_nonneg _), abs_mul]
  have hexp : -((a : ℝ) * y) ^ 2 / 2 = -((a : ℝ) ^ 2 / 2) * y ^ 2 := by ring
  have hy_le : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  rw [hexp]
  simp only [Pi.add_apply]
  calc
    |(a : ℝ)| * |y| * Real.exp (-((a : ℝ) ^ 2 / 2) * y ^ 2)
      = |(a : ℝ)| * (|y| * Real.exp (-((a : ℝ) ^ 2 / 2) * y ^ 2)) := by ring
    _ ≤ |(a : ℝ)| * ((1 + y ^ 2) * Real.exp (-((a : ℝ) ^ 2 / 2) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hy_le (Real.exp_nonneg _)) (abs_nonneg _)
    _ = |(a : ℝ)| * (Real.exp (-((a : ℝ) ^ 2 / 2) * y ^ 2) +
          y ^ 2 * Real.exp (-((a : ℝ) ^ 2 / 2) * y ^ 2)) := by ring

private lemma memLp_gaussianFun_dilated_volume (a : ℝˣ) :
    MemLp (fun y : ℝ ↦ gaussianFun ((a : ℝ) * y)) 2 volume :=
  memLp_volume_of_memLp_measureV (by norm_num : (0 : ℝ) < 1 / 2)
    (memLp_gaussianFun_dilated_measureV (by norm_num : (1 / 2 : ℝ) < 1) a)

private lemma memLp_hermiteOneFun_dilated_volume (a : ℝˣ) :
    MemLp (fun y : ℝ ↦ hermiteOneFun ((a : ℝ) * y)) 2 volume :=
  memLp_volume_of_memLp_measureV (by norm_num : (0 : ℝ) < 1 / 2)
    (memLp_hermiteOneFun_dilated_measureV (by norm_num : (1 / 2 : ℝ) < 1) a)

private lemma fourierVToH_gaussianDilatedVecV {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (a : ℝˣ) :
    fourierVToH hs0 hs1 (gaussianDilatedVecV hs1 a) =
      (((|(a : ℝ)|⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) •
        gaussianDilatedVecH hs0.le hs1 a⁻¹ := by
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  let g : ℝ → ℂ := fun y ↦ gaussianFun ((a : ℝ) * y)
  have hg_mem : MemLp g 2 volume := memLp_gaussianFun_dilated_volume a
  have htoL2 : toL2OfWeightedL2V hs0 (gaussianDilatedVecV hs1 a) = hg_mem.toLp g :=
    Lp.ext ((coeFn_toL2OfWeightedL2V hs0 _).trans
      ((coeFn_gaussianDilatedVecV hs1 a).trans hg_mem.coeFn_toLp.symm))
  filter_upwards [coeFn_fourierVToH hs0 hs1 (gaussianDilatedVecV hs1 a),
    coeFn_angularFourierEquiv_of_integrable (integrable_gaussianFun_dilated a) hg_mem,
    ae_eq_measureH_iff.mp (Lp.coeFn_smul (((|(a : ℝ)|⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ))
      (gaussianDilatedVecH hs0.le hs1 a⁻¹)),
    coeFn_gaussianDilatedVecH hs0.le hs1 a⁻¹] with x hx1 hx2 hx3 hx4
  rw [hx1, htoL2, hx2, hx3, Pi.smul_apply, hx4, smul_eq_mul, angularFourierIntegral_def]
  have hcov := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (-Complex.I * ((↑a⁻¹ : ℝ) * x : ℝ) * (u : ℂ)) * gaussianFun u)
    (a : ℝ)
  have hcongr : (fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * g y) =
      fun y : ℝ ↦ Complex.exp (-Complex.I * ((↑a⁻¹ : ℝ) * x : ℝ) * (((a : ℝ) * y : ℝ) : ℂ)) *
        gaussianFun ((a : ℝ) * y) := by
    ext y; dsimp only [g]; congr 2; push_cast
    have ha_c : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne_zero
    field_simp [ha_c]
  rw [hcongr, hcov, Complex.real_smul, ← angularFourierIntegral_def,
    angularFourierIntegral_gaussianFun, Units.val_inv_eq_inv_val, abs_inv, Complex.ofReal_mul]
  ring

private lemma fourierVToH_hermiteOneDilatedVecV {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (a : ℝˣ) :
    fourierVToH hs0 hs1 (hermiteOneDilatedVecV hs1 a) =
      (-Complex.I * (((|(a : ℝ)|⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ))) •
        hermiteOneDilatedVecH hs0.le hs1 a⁻¹ := by
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  let g : ℝ → ℂ := fun y ↦ hermiteOneFun ((a : ℝ) * y)
  have hg_mem : MemLp g 2 volume := memLp_hermiteOneFun_dilated_volume a
  have htoL2 : toL2OfWeightedL2V hs0 (hermiteOneDilatedVecV hs1 a) = hg_mem.toLp g :=
    Lp.ext ((coeFn_toL2OfWeightedL2V hs0 _).trans
      ((coeFn_hermiteOneDilatedVecV hs1 a).trans hg_mem.coeFn_toLp.symm))
  filter_upwards [coeFn_fourierVToH hs0 hs1 (hermiteOneDilatedVecV hs1 a),
    coeFn_angularFourierEquiv_of_integrable (integrable_hermiteOneFun_dilated a) hg_mem,
    ae_eq_measureH_iff.mp (Lp.coeFn_smul
      (-Complex.I * (((|(a : ℝ)|⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)))
      (hermiteOneDilatedVecH hs0.le hs1 a⁻¹)),
    coeFn_hermiteOneDilatedVecH hs0.le hs1 a⁻¹] with x hx1 hx2 hx3 hx4
  rw [hx1, htoL2, hx2, hx3, Pi.smul_apply, hx4, smul_eq_mul, angularFourierIntegral_def]
  have hcov := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (-Complex.I * ((↑a⁻¹ : ℝ) * x : ℝ) * (u : ℂ)) * hermiteOneFun u)
    (a : ℝ)
  have hcongr : (fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * g y) =
      fun y : ℝ ↦ Complex.exp (-Complex.I * ((↑a⁻¹ : ℝ) * x : ℝ) * (((a : ℝ) * y : ℝ) : ℂ)) *
        hermiteOneFun ((a : ℝ) * y) := by
    ext y; dsimp only [g]; congr 2; push_cast
    have ha_c : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne_zero
    field_simp [ha_c]
  rw [hcongr, hcov, Complex.real_smul, ← angularFourierIntegral_def,
    angularFourierIntegral_hermiteOneFun, Units.val_inv_eq_inv_val, abs_inv, Complex.ofReal_mul]
  ring

private lemma ae_eq_zero_of_gaussian_and_hermite_integral_eq_zero {w : ℝ → ℂ}
    (hw_int0 : ∀ ξ > 0, Integrable (fun x : ℝ ↦ w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) volume)
    (hw_int1 : ∀ ξ > 0,
      Integrable (fun x : ℝ ↦ (x : ℂ) * w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) volume)
    (hw_zero0 : ∀ ξ > 0, ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) = 0)
    (hw_zero1 : ∀ ξ > 0, ∫ x : ℝ, (x : ℂ) * w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) = 0) :
    w =ᵐ[volume] 0 := by
  let we : ℝ → ℂ := fun x ↦ (2 : ℂ)⁻¹ * (w x + w (-x))
  let wo : ℝ → ℂ := fun x ↦ (2 : ℂ)⁻¹ * (w x - w (-x))
  have hmp_neg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb_neg : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hwe_zero : we =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_even_gaussian_integral_eq_zero (ae_of_all _ fun x ↦ ?_)
      (fun ξ hξ ↦ ?_)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun ξ (hξ : 0 < ξ) ↦ ?_))
    · dsimp only [we]; rw [neg_neg, add_comm]
    · have hcomb : (fun x : ℝ ↦ we x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) =
          fun x : ℝ ↦ (2 : ℂ)⁻¹ * (w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) +
            w (-x) * (Real.exp (-(-x) ^ 2 / (4 * ξ)) : ℂ)) := by
        ext x; dsimp only [we]; rw [neg_sq]; ring
      rw [hcomb]
      exact ((hw_int0 ξ hξ).add (hw_int0 ξ hξ).comp_neg).const_mul _
    · have hneg_int : ∫ x : ℝ, w (-x) * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) = 0 := by
        have hcomp := hmp_neg.integral_comp hemb_neg
          (fun x : ℝ ↦ w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ))
        simpa [neg_sq] using hcomp.trans (hw_zero0 ξ hξ)
      have hcomb : (fun x : ℝ ↦ we x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) =
          fun x : ℝ ↦ (2 : ℂ)⁻¹ * (w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) +
            w (-x) * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) := by
        ext x; dsimp only [we]; ring
      rw [hcomb, integral_const_mul, integral_add (hw_int0 ξ hξ)
        ((hw_int0 ξ hξ).comp_neg.congr (ae_of_all _ fun x ↦ by dsimp only; rw [neg_sq])),
        hw_zero0 ξ hξ, hneg_int, add_zero, mul_zero]
  let u : ℝ → ℂ := fun x ↦ (x : ℂ) * wo x
  have hu_zero : u =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_even_gaussian_integral_eq_zero (ae_of_all _ fun x ↦ ?_)
      (fun ξ hξ ↦ ?_)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun ξ (hξ : 0 < ξ) ↦ ?_))
    · dsimp only [u, wo]; rw [neg_neg, Complex.ofReal_neg]; ring
    · have hcomb : (fun x : ℝ ↦ u x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) =
          fun x : ℝ ↦ (2 : ℂ)⁻¹ * ((x : ℂ) * w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) +
            ((-x : ℝ) : ℂ) * w (-x) * (Real.exp (-(-x) ^ 2 / (4 * ξ)) : ℂ)) := by
        ext x; dsimp only [u, wo]; rw [neg_sq, Complex.ofReal_neg]; ring
      rw [hcomb]
      exact ((hw_int1 ξ hξ).add (hw_int1 ξ hξ).comp_neg).const_mul _
    · have hneg_int :
          ∫ x : ℝ, ((-x : ℝ) : ℂ) * w (-x) * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) = 0 := by
        have hcomp := hmp_neg.integral_comp hemb_neg
          (fun x : ℝ ↦ (x : ℂ) * w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ))
        simpa [neg_sq] using hcomp.trans (hw_zero1 ξ hξ)
      have hcomb : (fun x : ℝ ↦ u x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) =
          fun x : ℝ ↦ (2 : ℂ)⁻¹ * ((x : ℂ) * w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) +
            ((-x : ℝ) : ℂ) * w (-x) * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ)) := by
        ext x; dsimp only [u, wo]; rw [Complex.ofReal_neg]; ring
      rw [hcomb, integral_const_mul, integral_add (hw_int1 ξ hξ)
        ((hw_int1 ξ hξ).comp_neg.congr (ae_of_all _ fun x ↦ by dsimp only; rw [neg_sq])),
        hw_zero1 ξ hξ, hneg_int, add_zero, mul_zero]
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hwe_zero, hu_zero, hne0] with x hwe hu hx0
  have hwo : wo x = 0 := (mul_eq_zero.mp hu).resolve_left (Complex.ofReal_ne_zero.mpr hx0)
  have hsum : w x = we x + wo x := by dsimp only [we, wo]; ring
  rw [hsum, hwe, hwo, add_zero]

private lemma ae_eq_zero_of_inner_dilated_eq_zero {g : ℝ → ℂ} {wt : ℝ → ℝ}
    (hwt_pos : ∀ᵐ x : ℝ, 0 < wt x)
    (hint0 : ∀ a : ℝˣ,
      Integrable (fun x : ℝ ↦ inner ℂ (gaussianFun ((a : ℝ) * x)) (g x) * (wt x : ℂ)) volume)
    (hint1 : ∀ a : ℝˣ,
      Integrable (fun x : ℝ ↦ inner ℂ (hermiteOneFun ((a : ℝ) * x)) (g x) * (wt x : ℂ)) volume)
    (hzero0 : ∀ a : ℝˣ,
      ∫ x : ℝ, inner ℂ (gaussianFun ((a : ℝ) * x)) (g x) * (wt x : ℂ) = 0)
    (hzero1 : ∀ a : ℝˣ,
      ∫ x : ℝ, inner ℂ (hermiteOneFun ((a : ℝ) * x)) (g x) * (wt x : ℂ) = 0) :
    g =ᵐ[volume] 0 := by
  let w : ℝ → ℂ := fun x ↦ g x * (wt x : ℂ)
  have hparam : ∀ ξ > 0, ∃ a : ℝˣ, (a : ℝ) ^ 2 / 2 = (4 * ξ)⁻¹ := by
    intro ξ hξ
    have ha_pos : 0 < Real.sqrt (2 * ξ)⁻¹ := Real.sqrt_pos.mpr (by positivity)
    refine ⟨Units.mk0 (Real.sqrt (2 * ξ)⁻¹) ha_pos.ne', ?_⟩
    simp only [Units.val_mk0, Real.sq_sqrt (by positivity : 0 ≤ (2 * ξ)⁻¹)]
    field_simp [hξ.ne']; norm_num
  have h_id0 : ∀ (a : ℝˣ) (ξ : ℝ), (a : ℝ) ^ 2 / 2 = (4 * ξ)⁻¹ →
      (fun x : ℝ ↦ inner ℂ (gaussianFun ((a : ℝ) * x)) (g x) * (wt x : ℂ)) =
        fun x : ℝ ↦ w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) := by
    intro a ξ ha; ext x; dsimp only [w]
    rw [RCLike.inner_apply, gaussianFun, Complex.conj_ofReal]
    have hexp : -((a : ℝ) * x) ^ 2 / 2 = -x ^ 2 / (4 * ξ) := by
      have : ((a : ℝ) * x) ^ 2 / 2 = ((a : ℝ) ^ 2 / 2) * x ^ 2 := by ring
      rw [neg_div, this, ha]; ring
    rw [hexp]; ring
  have h_id1 : ∀ (a : ℝˣ) (ξ : ℝ), (a : ℝ) ^ 2 / 2 = (4 * ξ)⁻¹ →
      (fun x : ℝ ↦ ((a : ℝ) : ℂ)⁻¹ *
          (inner ℂ (hermiteOneFun ((a : ℝ) * x)) (g x) * (wt x : ℂ))) =
        fun x : ℝ ↦ (x : ℂ) * w x * (Real.exp (-x ^ 2 / (4 * ξ)) : ℂ) := by
    intro a ξ ha; ext x; dsimp only [w]
    rw [RCLike.inner_apply, hermiteOneFun, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have hexp : -((a : ℝ) * x) ^ 2 / 2 = -x ^ 2 / (4 * ξ) := by
      have : ((a : ℝ) * x) ^ 2 / 2 = ((a : ℝ) ^ 2 / 2) * x ^ 2 := by ring
      rw [neg_div, this, ha]; ring
    have ha_c : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne_zero
    rw [hexp]; push_cast; field_simp [ha_c]
  have hw_ae := ae_eq_zero_of_gaussian_and_hermite_integral_eq_zero
    (fun ξ hξ ↦ by obtain ⟨a, ha⟩ := hparam ξ hξ; rw [← h_id0 a ξ ha]; exact hint0 a)
    (fun ξ hξ ↦ by
      obtain ⟨a, ha⟩ := hparam ξ hξ; rw [← h_id1 a ξ ha]; exact (hint1 a).const_mul _)
    (fun ξ hξ ↦ by obtain ⟨a, ha⟩ := hparam ξ hξ; rw [← h_id0 a ξ ha]; exact hzero0 a)
    (fun ξ hξ ↦ by
      obtain ⟨a, ha⟩ := hparam ξ hξ; rw [← h_id1 a ξ ha, integral_const_mul, hzero1 a, mul_zero])
  filter_upwards [hw_ae, hwt_pos] with x hx hwt
  exact (mul_eq_zero.mp hx).resolve_right (Complex.ofReal_ne_zero.mpr hwt.ne')

/-- For $0 < s < 1$, the complex linear span of the dilated Gaussians $x \mapsto \lambda(a x)$
and dilated first Hermite functions $x \mapsto \mu(a x)$ ($a \in \mathbb{R}^\times$) is dense in
$V_s$. -/
theorem dense_span_dilation_gaussian_hermite_weightedL2V {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Dense (Submodule.span ℂ
      ({f : weightedL2V s | ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ gaussianFun (a * x)} ∪
        {f : weightedL2V s |
          ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ hermiteOneFun (a * x)}) :
      Set (weightedL2V s)) := by
  let S : Set (weightedL2V s) :=
    {f : weightedL2V s | ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ gaussianFun (a * x)} ∪
      {f : weightedL2V s | ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ hermiteOneFun (a * x)}
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  have hinner_int : ∀ f : weightedL2V s,
      Integrable (fun x : ℝ ↦ inner ℂ ((f : ℝ → ℂ) x) ((g : ℝ → ℂ) x) *
        (((1 + x ^ 2) ^ s : ℝ) : ℂ)) volume := by
    intro f
    let h₀ : ℝ → ℂ := fun x ↦ inner ℂ ((f : ℝ → ℂ) x) ((g : ℝ → ℂ) x)
    have hL2 : Integrable h₀ (measureV s) := L2.integrable_inner f g
    rw [measureV_def, integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hL2
    exact hL2.congr (ae_of_all _ fun x ↦ by
      dsimp only [h₀]; rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_comm])
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_inner_dilated_eq_zero
      (ae_of_all _ fun x ↦ lt_of_lt_of_le zero_lt_one
        (Real.one_le_rpow (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2) hs0.le))
      (fun a ↦ (hinner_int (gaussianDilatedVecV hs1 a)).congr ?_)
      (fun a ↦ (hinner_int (hermiteOneDilatedVecV hs1 a)).congr ?_)
      (fun a ↦ ?_) (fun a ↦ ?_)
    · filter_upwards [coeFn_gaussianDilatedVecV hs1 a] with x hx; rw [hx]
    · filter_upwards [coeFn_hermiteOneDilatedVecV hs1 a] with x hx; rw [hx]
    · have h0 := hg _ (Submodule.subset_span (Or.inl ⟨a, coeFn_gaussianDilatedVecV hs1 a⟩))
      rw [inner_weightedL2V_eq_integral] at h0; rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_gaussianDilatedVecV hs1 a] with x hx; rw [hx]
    · have h0 := hg _ (Submodule.subset_span (Or.inr ⟨a, coeFn_hermiteOneDilatedVecV hs1 a⟩))
      rw [inner_weightedL2V_eq_integral] at h0; rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_hermiteOneDilatedVecV hs1 a] with x hx; rw [hx]
  exact Lp.ext (((ae_eq_measureV_iff s).mpr hg_ae).trans (Lp.coeFn_zero ℂ 2 (measureV s)).symm)

/-- For $0 < s < 1$, the complex linear span of the dilated Gaussians $x \mapsto \lambda(a x)$
and dilated first Hermite functions $x \mapsto \mu(a x)$ ($a \in \mathbb{R}^\times$) is dense in
$H_s$. -/
theorem dense_span_dilation_gaussian_hermite_weightedL2H {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Dense (Submodule.span ℂ
      ({f : weightedL2H s | ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ gaussianFun (a * x)} ∪
        {f : weightedL2H s |
          ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ hermiteOneFun (a * x)}) :
      Set (weightedL2H s)) := by
  let S : Set (weightedL2H s) :=
    {f : weightedL2H s | ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ gaussianFun (a * x)} ∪
      {f : weightedL2H s | ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ hermiteOneFun (a * x)}
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_inner_dilated_eq_zero
      (hne0.mono fun x hx0 ↦ Real.rpow_pos_of_pos (abs_pos.mpr hx0) (-s))
      (fun a ↦ (integrable_inner_mul_rpow_of_weightedL2H s
        (gaussianDilatedVecH hs0.le hs1 a) g).congr ?_)
      (fun a ↦ (integrable_inner_mul_rpow_of_weightedL2H s
        (hermiteOneDilatedVecH hs0.le hs1 a) g).congr ?_)
      (fun a ↦ ?_) (fun a ↦ ?_)
    · filter_upwards [coeFn_gaussianDilatedVecH hs0.le hs1 a] with x hx; rw [hx]
    · filter_upwards [coeFn_hermiteOneDilatedVecH hs0.le hs1 a] with x hx; rw [hx]
    · have h0 := hg _ (Submodule.subset_span (Or.inl ⟨a, coeFn_gaussianDilatedVecH hs0.le hs1 a⟩))
      rw [inner_weightedL2H_eq_integral] at h0; rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_gaussianDilatedVecH hs0.le hs1 a] with x hx; rw [hx]
    · have h0 := hg _
        (Submodule.subset_span (Or.inr ⟨a, coeFn_hermiteOneDilatedVecH hs0.le hs1 a⟩))
      rw [inner_weightedL2H_eq_integral] at h0; rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_hermiteOneDilatedVecH hs0.le hs1 a] with x hx; rw [hx]
  exact Lp.ext ((ae_eq_measureH_iff.mpr hg_ae).trans (Lp.coeFn_zero ℂ 2 (measureH s)).symm)

/-- For $0 < s < 1$, the bounded angular Fourier operator
$\mathcal{F}_{V \to H} : V_s \toL[\mathbb{C}] H_s$ has dense range in $H_s$. -/
theorem denseRange_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    DenseRange (fourierVToH hs0 hs1) := by
  let S : Set (weightedL2H s) :=
    {f : weightedL2H s | ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ gaussianFun (a * x)} ∪
      {f : weightedL2H s | ∃ a : ℝˣ, (f : ℝ → ℂ) =ᵐ[volume] fun x ↦ hermiteOneFun (a * x)}
  have hsub : (Submodule.span ℂ S : Set (weightedL2H s)) ⊆ Set.range (fourierVToH hs0 hs1) := by
    change (Submodule.span ℂ S : Set (weightedL2H s)) ⊆
      (LinearMap.range (fourierVToH hs0 hs1).toLinearMap : Set (weightedL2H s))
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro h (⟨b, hb⟩ | ⟨b, hb⟩)
    · have hh_eq : h = gaussianDilatedVecH hs0.le hs1 b :=
        Lp.ext (ae_eq_measureH_iff.mpr (hb.trans (coeFn_gaussianDilatedVecH hs0.le hs1 b).symm))
      let c : ℂ := ((|((b⁻¹ : ℝˣ) : ℝ)|⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (inv_ne_zero (abs_pos.mpr (b⁻¹ : ℝˣ).ne_zero).ne')
          (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
      refine ⟨c⁻¹ • gaussianDilatedVecV hs1 b⁻¹, ?_⟩
      change fourierVToH hs0 hs1 (c⁻¹ • gaussianDilatedVecV hs1 b⁻¹) = h
      rw [map_smul, fourierVToH_gaussianDilatedVecV hs0 hs1 b⁻¹, inv_inv, ← hh_eq,
        show (((|((b⁻¹ : ℝˣ) : ℝ)|⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) = c from rfl,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    · have hh_eq : h = hermiteOneDilatedVecH hs0.le hs1 b :=
        Lp.ext (ae_eq_measureH_iff.mpr (hb.trans (coeFn_hermiteOneDilatedVecH hs0.le hs1 b).symm))
      let c : ℂ := -Complex.I * (((|((b⁻¹ : ℝˣ) : ℝ)|⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ))
      have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (inv_ne_zero (abs_pos.mpr (b⁻¹ : ℝˣ).ne_zero).ne')
          (Real.sqrt_pos.mpr Real.two_pi_pos).ne'))
      refine ⟨c⁻¹ • hermiteOneDilatedVecV hs1 b⁻¹, ?_⟩
      change fourierVToH hs0 hs1 (c⁻¹ • hermiteOneDilatedVecV hs1 b⁻¹) = h
      rw [map_smul, fourierVToH_hermiteOneDilatedVecV hs0 hs1 b⁻¹, inv_inv, ← hh_eq,
        show (-Complex.I * (((|((b⁻¹ : ℝˣ) : ℝ)|⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ))) = c
          from rfl,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact (dense_span_dilation_gaussian_hermite_weightedL2H hs0 hs1).mono hsub

/-! ### 3. Unitary Borel Action on $H_s$ and Intertwining with $\pi_s|_Q$ -/

private lemma borel_entries_ne_zero (q : upperTriangularSubgroup) :
    (q : GL (Fin 2) ℝ) 0 0 ≠ 0 ∧ (q : GL (Fin 2) ℝ) 1 1 ≠ 0 := by
  obtain ⟨a, d, c, hq⟩ := forall_mem_upperTriangularSubgroup q.2
  simp [hq]

private lemma map_smul_measureH_loc (σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (measureH σ).map (r • ·) = ENNReal.ofReal (|r| ^ (σ - 1)) • measureH σ := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hemb : MeasurableEmbedding (r • · : ℝ → ℝ) := measurableEmbedding_const_smul₀ hr
  ext E hE
  rw [Measure.map_apply (measurable_const_smul r) hE, smul_apply, smul_eq_mul,
    measureH_def, withDensity_apply _ hE, withDensity_apply _ (measurable_const_smul r hE)]
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (|r⁻¹ * y| ^ (-σ))
  have hconv : ∫⁻ x in (r • ·) ⁻¹' E, ENNReal.ofReal (|x| ^ (-σ)) =
      ∫⁻ y in E, g y ∂(volume.map (r • ·)) := by
    rw [← lintegral_indicator (measurable_const_smul r hE), ← lintegral_indicator hE,
      lintegral_map (by unfold g; fun_prop) hemb.measurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : r * x ∈ E
    · simp only [g, Set.mem_preimage, smul_eq_mul, hx, Set.indicator_of_mem,
        inv_mul_cancel_left₀ hr]
    · simp [hx]
  rw [hconv, Measure.map_addHaar_smul volume hr, Module.finrank_self, pow_one,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hpt : ∀ y : ℝ, g y = ENNReal.ofReal (|r| ^ σ) * ENNReal.ofReal (|y| ^ (-σ)) := fun y ↦ by
    dsimp only [g]
    rw [abs_mul, abs_inv, Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (abs_nonneg y),
      Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, neg_neg,
      ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le σ)]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg r⁻¹)]
  congr 2
  rw [abs_inv, ← Real.rpow_neg_one |r|, ← Real.rpow_add hr_pos]
  congr 1; ring

lemma map_smul_measureH_loc_le (σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (measureH σ).map (r • ·) ≤ ENNReal.ofReal (|r| ^ (σ - 1)) • measureH σ :=
  (map_smul_measureH_loc σ hr).le

section BorelAuxiliary

/-- Scaling rate $q_{1,1}^{-1} q_{0,0}$ for an upper-triangular matrix $q \in Q$. -/
def borelScaleRate (q : upperTriangularSubgroup) : ℝ :=
  ((q : GL (Fin 2) ℝ) 1 1)⁻¹ * (q : GL (Fin 2) ℝ) 0 0

theorem borelScaleRate_ne_zero (q : upperTriangularSubgroup) :
    borelScaleRate q ≠ 0 :=
  mul_ne_zero (inv_ne_zero (borel_entries_ne_zero q).2) (borel_entries_ne_zero q).1

/-- Continuous linear equivalence on $H_s$ given by rescaling the argument by $r \neq 0$. -/
def borelScaleCLE (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    weightedL2H s ≃L[ℂ] weightedL2H s :=
  Lp.compEquivOfMapLeSmul ℂ
    (measurable_const_smul r) ENNReal.ofReal_ne_top (map_smul_measureH_loc_le s hr)
    (measurable_const_smul r⁻¹) ENNReal.ofReal_ne_top
    (map_smul_measureH_loc_le s (inv_ne_zero hr))
    (fun x ↦ inv_smul_smul₀ hr x) (fun x ↦ smul_inv_smul₀ hr x)

private lemma coeFn_borelScaleCLE (s : ℝ) {r : ℝ} (hr : r ≠ 0) (f : weightedL2H s) :
    ⇑(borelScaleCLE s hr f) =ᵐ[measureH s] fun x : ℝ ↦ f (r * x) := by
  rw [borelScaleCLE, Lp.compEquivOfMapLeSmul_apply]
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul r)
    ENNReal.ofReal_ne_top (map_smul_measureH_loc_le s hr) f] with x hx
  simpa [Function.comp_apply, smul_eq_mul] using hx

private lemma norm_borelScaleCLE (s : ℝ) {r : ℝ} (hr : r ≠ 0) (f : weightedL2H s) :
    ‖borelScaleCLE s hr f‖ = |r| ^ ((s - 1) / 2) * ‖f‖ := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hemb : MeasurableEmbedding (r • · : ℝ → ℝ) := measurableEmbedding_const_smul₀ hr
  have hae : ⇑(borelScaleCLE s hr f) =ᵐ[measureH s] (f ∘ (r • ·)) := by
    filter_upwards [coeFn_borelScaleCLE s hr f] with x hx
    simpa [Function.comp_apply, smul_eq_mul] using hx
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae, ← hemb.eLpNorm_map_measure,
    map_smul_measureH_loc s hr,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos _)).ne',
    smul_eq_mul, ENNReal.toReal_mul, hhalf, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul hr_pos.le]
  ring_nf

/-- Phase-and-modulus multiplier $\exp(i q_{0,1} q_{1,1}^{-1} x) |q_{0,0}|^{(1-s)/2}
|q_{1,1}|^{(s-1)/2}$ for $q \in Q$. -/
def borelMult (s : ℝ) (q : upperTriangularSubgroup) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((q : GL (Fin 2) ℝ) 0 1 : ℝ) : ℂ) *
      (((q : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
    ((|(q : GL (Fin 2) ℝ) 0 0| ^ ((1 - s) / 2) : ℝ) : ℂ) *
    ((|(q : GL (Fin 2) ℝ) 1 1| ^ ((s - 1) / 2) : ℝ) : ℂ)

private lemma norm_borelMult (s : ℝ) (q : upperTriangularSubgroup) (x : ℝ) :
    ‖borelMult s q x‖ = |borelScaleRate q| ^ ((1 - s) / 2) := by
  obtain ⟨ha, hd⟩ := borel_entries_ne_zero q
  have ha_pos : 0 < |(q : GL (Fin 2) ℝ) 0 0| := abs_pos.mpr ha
  have hd_pos : 0 < |(q : GL (Fin 2) ℝ) 1 1| := abs_pos.mpr hd
  unfold borelMult borelScaleRate
  have hexp : Complex.I * (((q : GL (Fin 2) ℝ) 0 1 : ℝ) : ℂ) *
      (((q : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ)⁻¹ * (x : ℂ) =
      (((q : GL (Fin 2) ℝ) 0 1 * ((q : GL (Fin 2) ℝ) 1 1)⁻¹ * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _),
    abs_mul, abs_inv, Real.mul_rpow (inv_nonneg.mpr hd_pos.le) ha_pos.le,
    Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
  have hexp_s : -((1 - s) / 2) = (s - 1) / 2 := by ring
  rw [hexp_s, mul_comm]

theorem memLp_borelMult_mul {s : ℝ} (q : upperTriangularSubgroup) (f : weightedL2H s) :
    MemLp (fun x : ℝ ↦ borelMult s q x * borelScaleCLE s (borelScaleRate_ne_zero q) f x)
      2 (measureH s) := by
  let g := borelScaleCLE s (borelScaleRate_ne_zero q) f
  have hg_meas : AEStronglyMeasurable (g : ℝ → ℂ) (measureH s) := Lp.aestronglyMeasurable g
  have hmult_meas : Measurable (borelMult s q) := by unfold borelMult; fun_prop
  change MemLp (borelMult s q * (g : ℝ → ℂ)) 2 (measureH s)
  rw [memLp_two_iff_integrable_sq_norm (hmult_meas.aestronglyMeasurable.mul hg_meas)]
  have hg_sq : Integrable (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ ^ 2) (measureH s) :=
    (memLp_two_iff_integrable_sq_norm hg_meas).mp (Lp.memLp g)
  refine (hg_sq.const_mul (|borelScaleRate q| ^ (1 - s))).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [g]
  rw [Pi.mul_apply, norm_mul, mul_pow, norm_borelMult,
    ← Real.rpow_natCast (|borelScaleRate q| ^ _) 2, ← Real.rpow_mul (abs_nonneg _)]
  have hexp : (1 - s) / 2 * (2 : ℕ) = 1 - s := by push_cast; ring
  rw [hexp]

/-- Underlying map $U_Q(q) : H_s \to H_s$ for $q \in Q$. -/
def borelActionFun {s : ℝ} (q : upperTriangularSubgroup) (f : weightedL2H s) :
    weightedL2H s :=
  (memLp_borelMult_mul q f).toLp
    (fun x : ℝ ↦ borelMult s q x * borelScaleCLE s (borelScaleRate_ne_zero q) f x)

private lemma coeFn_borelActionFun {s : ℝ} (q : upperTriangularSubgroup) (f : weightedL2H s) :
    ⇑(borelActionFun q f) =ᵐ[volume] fun x : ℝ ↦
      Complex.exp (Complex.I * (((q : GL (Fin 2) ℝ) 0 1 : ℝ) : ℂ) *
          (((q : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
        ((|(q : GL (Fin 2) ℝ) 0 0| ^ ((1 - s) / 2) : ℝ) : ℂ) *
        ((|(q : GL (Fin 2) ℝ) 1 1| ^ ((s - 1) / 2) : ℝ) : ℂ) *
        f (((q : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (q : GL (Fin 2) ℝ) 0 0) := by
  rw [← ae_eq_measureH_iff]
  filter_upwards [(memLp_borelMult_mul q f).coeFn_toLp,
    coeFn_borelScaleCLE s (borelScaleRate_ne_zero q) f] with x hx1 hx2
  dsimp only [borelActionFun]
  rw [hx1, hx2]
  unfold borelMult borelScaleRate
  have harg : (((q : GL (Fin 2) ℝ) 1 1)⁻¹ * (q : GL (Fin 2) ℝ) 0 0) * x =
      ((q : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (q : GL (Fin 2) ℝ) 0 0 := by ring
  rw [harg]

theorem norm_borelActionFun {s : ℝ} (q : upperTriangularSubgroup) (f : weightedL2H s) :
    ‖borelActionFun q f‖ = ‖f‖ := by
  have hr_pos : 0 < |borelScaleRate q| := abs_pos.mpr (borelScaleRate_ne_zero q)
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hm_prod : AEStronglyMeasurable
      (fun x : ℝ ↦ borelMult s q x * borelScaleCLE s (borelScaleRate_ne_zero q) f x)
      (measureH s) :=
    (memLp_borelMult_mul q f).aestronglyMeasurable
  dsimp only [borelActionFun]
  rw [Lp.norm_def,
    eLpNorm_congr_ae (memLp_borelMult_mul q f).coeFn_toLp,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm_prod,
    eLpNorm', htwo]
  have hlint : (∫⁻ x : ℝ, (‖borelMult s q x *
        borelScaleCLE s (borelScaleRate_ne_zero q) f x‖ₑ) ^ (2 : ℝ) ∂measureH s) =
      ENNReal.ofReal (|borelScaleRate q| ^ (1 - s)) *
        ∫⁻ x : ℝ, (‖borelScaleCLE s (borelScaleRate_ne_zero q) f x‖ₑ) ^ (2 : ℝ) ∂measureH s := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm, norm_borelMult]
    congr 1
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _), ← Real.rpow_mul hr_pos.le]
    congr 2; ring
  rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le _),
    ← Real.rpow_mul hr_pos.le,
    ← htwo, ← eLpNorm', ← eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), ← Lp.norm_def,
    norm_borelScaleCLE s (borelScaleRate_ne_zero q) f,
    ← mul_assoc, ← Real.rpow_add hr_pos, htwo]
  have hexp0 : (1 - s) * (1 / 2) + (s - 1) / 2 = 0 := by ring
  rw [hexp0, Real.rpow_zero, one_mul]

private lemma borelActionFun_one {s : ℝ} (f : weightedL2H s) :
    borelActionFun (1 : upperTriangularSubgroup) f = f := by
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  filter_upwards [coeFn_borelActionFun (1 : upperTriangularSubgroup) f] with x hx
  have h00 : (((1 : upperTriangularSubgroup) : GL (Fin 2) ℝ) 0 0) = 1 := rfl
  have h01 : (((1 : upperTriangularSubgroup) : GL (Fin 2) ℝ) 0 1) = 0 := rfl
  have h11 : (((1 : upperTriangularSubgroup) : GL (Fin 2) ℝ) 1 1) = 1 := rfl
  rw [hx, h00, h01, h11]; simp

private lemma borelActionFun_mul {s : ℝ} (q₁ q₂ : upperTriangularSubgroup)
    (f : weightedL2H s) :
    borelActionFun (q₁ * q₂) f = borelActionFun q₁ (borelActionFun q₂ f) := by
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  obtain ⟨a₁, d₁, c₁, hq₁⟩ := forall_mem_upperTriangularSubgroup q₁.2
  obtain ⟨a₂, d₂, c₂, hq₂⟩ := forall_mem_upperTriangularSubgroup q₂.2
  have hmul : ((q₁ * q₂ : upperTriangularSubgroup) : GL (Fin 2) ℝ) =
      qMatrix (a₁ * a₂) (d₁ * d₂) ((a₁ : ℝ) * c₂ + c₁ * (d₂ : ℝ)) := by
    change (q₁ : GL (Fin 2) ℝ) * (q₂ : GL (Fin 2) ℝ) = _
    rw [hq₁, hq₂]
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  let r₁ := (d₁ : ℝ)⁻¹ * (a₁ : ℝ)
  have hr₁ : r₁ ≠ 0 := mul_ne_zero (inv_ne_zero d₁.ne_zero) a₁.ne_zero
  have hqr₁ := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr₁
  filter_upwards [coeFn_borelActionFun (q₁ * q₂) f,
    coeFn_borelActionFun q₁ (borelActionFun q₂ f),
    hqr₁.ae_eq_comp (coeFn_borelActionFun q₂ f)] with x hx12 hx1 hx2
  simp only [Function.comp_apply, smul_eq_mul] at hx2
  have hr₁x : r₁ * x = ((q₁ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (q₁ : GL (Fin 2) ℝ) 0 0 := by
    dsimp only [r₁]; rw [hq₁]; simp; ring
  rw [hr₁x] at hx2
  rw [hx12, hx1, hx2, hmul, hq₁, hq₂]
  simp only [qMatrix_apply_zero_zero, qMatrix_apply_zero_one, qMatrix_apply_one_one,
    Units.val_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Complex.ofReal_mul]
  have harg : (d₂ : ℝ)⁻¹ * ((d₁ : ℝ)⁻¹ * x * (a₁ : ℝ)) * (a₂ : ℝ) =
      ((d₁ : ℝ) * (d₂ : ℝ))⁻¹ * x * ((a₁ : ℝ) * (a₂ : ℝ)) := by
    rw [mul_inv]; ring
  have hexp : Complex.I * (((a₁ : ℝ) * c₂ + c₁ * (d₂ : ℝ) : ℝ) : ℂ) *
      (((d₁ : ℝ) : ℂ) * ((d₂ : ℝ) : ℂ))⁻¹ * (x : ℂ) =
      Complex.I * (c₁ : ℂ) * ((d₁ : ℝ) : ℂ)⁻¹ * (x : ℂ) +
        Complex.I * (c₂ : ℂ) * ((d₂ : ℝ) : ℂ)⁻¹ * (((d₁ : ℝ)⁻¹ * x * (a₁ : ℝ) : ℝ) : ℂ) := by
    have hd1 : ((d₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d₁.ne_zero
    have hd2 : ((d₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d₂.ne_zero
    push_cast; field_simp [hd1, hd2]; ring
  rw [harg, hexp, Complex.exp_add]
  push_cast
  ring

end BorelAuxiliary

/-- The explicit unitary representation $U_Q$ of the upper-triangular Borel subgroup
$Q \le \mathrm{GL}(2, \mathbb{R})$ on $H_s = L^2(\mathbb{R}, |x|^{-s}\,dx)$:
$$(U_Q(q) f)(x) = \exp(i q_{0,1} q_{1,1}^{-1} x)\,|q_{0,0}|^{(1-s)/2} |q_{1,1}|^{(s-1)/2}
  f(q_{1,1}^{-1} x q_{0,0}).$$ -/
def borelActionH {s : ℝ} (q : upperTriangularSubgroup) :
    weightedL2H s ≃ₗᵢ[ℂ] weightedL2H s where
  toLinearEquiv :=
    { toFun := borelActionFun q
      map_add' := fun f g ↦ by
        apply Lp.ext
        rw [ae_eq_measureH_iff]
        have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
          (borelScaleRate_ne_zero q)
        have hadd := hqr.ae_eq_comp (ae_eq_measureH_iff.mp (Lp.coeFn_add f g))
        filter_upwards [coeFn_borelActionFun q (f + g),
          ae_eq_measureH_iff.mp (Lp.coeFn_add (borelActionFun q f) (borelActionFun q g)),
          coeFn_borelActionFun q f, coeFn_borelActionFun q g, hadd] with x hx1 hx2 hx3 hx4 hx5
        simp only [Function.comp_apply, smul_eq_mul, borelScaleRate] at hx5
        have harg : (((q : GL (Fin 2) ℝ) 1 1)⁻¹ * (q : GL (Fin 2) ℝ) 0 0) * x =
            ((q : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (q : GL (Fin 2) ℝ) 0 0 := by ring
        rw [harg] at hx5
        rw [hx1, hx2, Pi.add_apply, hx3, hx4, hx5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        rw [ae_eq_measureH_iff]
        have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
          (borelScaleRate_ne_zero q)
        have hsmul := hqr.ae_eq_comp (ae_eq_measureH_iff.mp (Lp.coeFn_smul c f))
        filter_upwards [coeFn_borelActionFun q (c • f),
          ae_eq_measureH_iff.mp (Lp.coeFn_smul c (borelActionFun q f)),
          coeFn_borelActionFun q f, hsmul] with x hx1 hx2 hx3 hx4
        simp only [Function.comp_apply, smul_eq_mul, borelScaleRate] at hx4
        have harg : (((q : GL (Fin 2) ℝ) 1 1)⁻¹ * (q : GL (Fin 2) ℝ) 0 0) * x =
            ((q : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (q : GL (Fin 2) ℝ) 0 0 := by ring
        rw [harg] at hx4
        rw [RingHom.id_apply, hx1, hx2, Pi.smul_apply, hx3, hx4, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]; ring
      invFun := borelActionFun q⁻¹
      left_inv := fun f ↦ by
        rw [← borelActionFun_mul, inv_mul_cancel, borelActionFun_one]
      right_inv := fun f ↦ by
        rw [← borelActionFun_mul, mul_inv_cancel, borelActionFun_one] }
  norm_map' := norm_borelActionFun q

theorem coeFn_borelActionH_apply {s : ℝ} (q : upperTriangularSubgroup) (f : weightedL2H s) :
    ⇑(borelActionH q f) =ᵐ[volume] fun x : ℝ ↦
      Complex.exp (Complex.I * (((q : GL (Fin 2) ℝ) 0 1 : ℝ) : ℂ) *
          (((q : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
        ((|(q : GL (Fin 2) ℝ) 0 0| ^ ((1 - s) / 2) : ℝ) : ℂ) *
        ((|(q : GL (Fin 2) ℝ) 1 1| ^ ((s - 1) / 2) : ℝ) : ℂ) *
        f (((q : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (q : GL (Fin 2) ℝ) 0 0) :=
  coeFn_borelActionFun q f

/-- Explicit Lebesgue almost-everywhere action of $q(a, c, d) \in Q$ under `borelActionH`:
$$(U_Q(q(a, c, d)) f)(x) = \exp(i c d^{-1} x)\,|a|^{(1-s)/2} |d|^{(s-1)/2} f(d^{-1} x a).$$ -/
theorem coeFn_borelActionH_qMatrix {s : ℝ} (a d : ℝˣ) (c : ℝ) (f : weightedL2H s) :
    ⇑(borelActionH (s := s) ⟨qMatrix a d c, qMatrix_mem_upperTriangularSubgroup a d c⟩ f) =ᵐ[volume]
      fun x : ℝ ↦
        Complex.exp (Complex.I * (c : ℂ) * ((d : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
          ((|(a : ℝ)| ^ ((1 - s) / 2) : ℝ) : ℂ) *
          ((|(d : ℝ)| ^ ((s - 1) / 2) : ℝ) : ℂ) *
          f ((d : ℝ)⁻¹ * x * (a : ℝ)) := by
  refine (coeFn_borelActionH_apply _ f).trans (Filter.Eventually.of_forall fun x ↦ ?_)
  simp

theorem borelActionH_one_apply {s : ℝ} (f : weightedL2H s) :
    borelActionH (s := s) 1 f = f :=
  borelActionFun_one f

@[simp, grind =]
theorem borelActionH_one {s : ℝ} :
    borelActionH (s := s) 1 = LinearIsometryEquiv.refl ℂ (weightedL2H s) :=
  LinearIsometryEquiv.ext borelActionH_one_apply

theorem borelActionH_mul_apply {s : ℝ} (q₁ q₂ : upperTriangularSubgroup) (f : weightedL2H s) :
    borelActionH (s := s) (q₁ * q₂) f = borelActionH q₁ (borelActionH q₂ f) :=
  borelActionFun_mul q₁ q₂ f

theorem borelActionH_mul {s : ℝ} (q₁ q₂ : upperTriangularSubgroup) :
    borelActionH (s := s) (q₁ * q₂) = (borelActionH q₂).trans (borelActionH q₁) :=
  LinearIsometryEquiv.ext (borelActionH_mul_apply q₁ q₂)

private lemma angularFourierIntegral_affine_action (s : ℝ) (a d : ℝˣ) (c : ℝ) (φ : ℝ → ℂ)
    (x : ℝ) :
    angularFourierIntegral (fun y : ℝ ↦
        ((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) *
          ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ) *
          φ ((a : ℝ)⁻¹ * (c + y * (d : ℝ)))) x =
      Complex.exp (Complex.I * (c : ℂ) * ((d : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
        ((|(a : ℝ)| ^ ((1 - s) / 2) : ℝ) : ℂ) *
        ((|(d : ℝ)| ^ ((s - 1) / 2) : ℝ) : ℂ) *
        angularFourierIntegral φ ((d : ℝ)⁻¹ * x * (a : ℝ)) := by
  rw [angularFourierIntegral_def, angularFourierIntegral_def]
  let m : ℝ := (a : ℝ)⁻¹ * (d : ℝ)
  have hm : m ≠ 0 := mul_ne_zero (inv_ne_zero a.ne_zero) d.ne_zero
  let b : ℝ := (a : ℝ)⁻¹ * c
  let ψ : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * (c : ℂ) * ((d : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
      (Complex.exp (-Complex.I * (((d : ℝ)⁻¹ * x * (a : ℝ) : ℝ) : ℂ) * (u : ℂ)) * φ u)
  have hcongr : (fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
      (((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) * ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ) *
        φ ((a : ℝ)⁻¹ * (c + y * (d : ℝ))))) =
      fun y : ℝ ↦ (((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) *
        ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ)) * ψ (m * (y + m⁻¹ * b)) := by
    ext y; dsimp only [ψ, m, b]
    have harg : (a : ℝ)⁻¹ * (c + y * (d : ℝ)) =
        (a : ℝ)⁻¹ * (d : ℝ) * (y + ((a : ℝ)⁻¹ * (d : ℝ))⁻¹ * ((a : ℝ)⁻¹ * c)) := by
      field_simp [hm]; ring
    have hexp : -Complex.I * (x : ℂ) * (y : ℂ) =
        Complex.I * (c : ℂ) * ((d : ℝ) : ℂ)⁻¹ * (x : ℂ) +
          -Complex.I * (((d : ℝ)⁻¹ * x * (a : ℝ) : ℝ) : ℂ) *
            (((a : ℝ)⁻¹ * (d : ℝ) * (y + ((a : ℝ)⁻¹ * (d : ℝ))⁻¹ * ((a : ℝ)⁻¹ * c)) : ℝ) : ℂ) := by
      have ha_c : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne_zero
      have hd_c : ((d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.ne_zero
      push_cast; field_simp [ha_c, hd_c]; ring
    rw [harg, hexp, Complex.exp_add]; ring
  rw [hcongr, integral_const_mul,
    integral_add_right_eq_self (fun y : ℝ ↦ ψ (m * y)) (m⁻¹ * b),
    Measure.integral_comp_mul_left ψ m, Complex.real_smul]
  dsimp only [ψ]
  rw [integral_const_mul]
  have ha_pos : 0 < |(a : ℝ)| := abs_pos.mpr a.ne_zero
  have hd_pos : 0 < |(d : ℝ)| := abs_pos.mpr d.ne_zero
  have hm_abs : |m⁻¹| = |(a : ℝ)| * |(d : ℝ)|⁻¹ := by
    dsimp only [m]; rw [abs_inv, abs_mul, abs_inv, mul_inv, inv_inv]
  have hpow_a : |(a : ℝ)| ^ (-(s + 1) / 2) * |(a : ℝ)| = |(a : ℝ)| ^ ((1 - s) / 2) := by
    nth_rw 2 [← Real.rpow_one |(a : ℝ)|]
    rw [← Real.rpow_add ha_pos]; congr 1; ring
  have hpow_d : |(d : ℝ)| ^ ((s + 1) / 2) * |(d : ℝ)|⁻¹ = |(d : ℝ)| ^ ((s - 1) / 2) := by
    rw [← Real.rpow_neg_one |(d : ℝ)|, ← Real.rpow_add hd_pos]; congr 1; ring
  have hscal : (((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) *
      ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ)) * ((|m⁻¹| : ℝ) : ℂ) =
      ((|(a : ℝ)| ^ ((1 - s) / 2) : ℝ) : ℂ) * ((|(d : ℝ)| ^ ((s - 1) / 2) : ℝ) : ℂ) := by
    rw [hm_abs, Complex.ofReal_mul]
    calc
      (((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) * ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ)) *
          (((|(a : ℝ)| : ℝ) : ℂ) * ((|(d : ℝ)|⁻¹ : ℝ) : ℂ))
        = (((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) * ((|(a : ℝ)| : ℝ) : ℂ)) *
            (((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ) * ((|(d : ℝ)|⁻¹ : ℝ) : ℂ)) := by ring
      _ = _ := by rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hpow_a, hpow_d]
  calc
    (((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) * ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ)) *
        (((|m⁻¹| : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (c : ℂ) * ((d : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
            ∫ u : ℝ, Complex.exp (-Complex.I * (((d : ℝ)⁻¹ * x * (a : ℝ) : ℝ) : ℂ) * (u : ℂ)) *
              φ u))
      = ((((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) * ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ)) *
          ((|m⁻¹| : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (c : ℂ) * ((d : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
          ∫ u : ℝ, Complex.exp (-Complex.I * (((d : ℝ)⁻¹ * x * (a : ℝ) : ℝ) : ℂ) * (u : ℂ)) *
            φ u := by ring
    _ = _ := by rw [hscal]; ring

private lemma borelActionH_comp_fourierVToH_of_integrable {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (q : upperTriangularSubgroup) {φ : ℝ → ℂ} (hφ₁ : Integrable φ volume) (hφ₂ : MemLp φ 2 volume)
    (f : weightedL2V s) (hf : (f : ℝ → ℂ) =ᵐ[volume] φ) :
    borelActionH q (fourierVToH hs0 hs1 f) = fourierVToH hs0 hs1 (piCompRep s q f) := by
  obtain ⟨a, d, c, hq⟩ := forall_mem_upperTriangularSubgroup q.2
  have hq_sub : q = ⟨qMatrix a d c, qMatrix_mem_upperTriangularSubgroup a d c⟩ := Subtype.ext hq
  rw [hq_sub]
  let ψ : ℝ → ℂ := fun y : ℝ ↦
    ((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) * ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ) *
      φ ((a : ℝ)⁻¹ * (c + y * (d : ℝ)))
  let m : ℝ := (a : ℝ)⁻¹ * (d : ℝ)
  have hm : m ≠ 0 := mul_ne_zero (inv_ne_zero a.ne_zero) d.ne_zero
  let b : ℝ := (a : ℝ)⁻¹ * c
  have hψ_eq : ψ = fun y : ℝ ↦
      (((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) * ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ)) *
        φ (m * y + b) := by
    ext y; dsimp only [ψ, m, b]; congr 2; ring
  have hψ₁ : Integrable ψ volume := by
    rw [hψ_eq]
    exact ((hφ₁.comp_add_right b).comp_mul_left' hm).const_mul _
  have hψ₂ : MemLp ψ 2 volume := by
    rw [hψ_eq]
    refine MemLp.const_mul ?_ _
    have hsq := (memLp_two_iff_integrable_sq_norm hφ₂.aestronglyMeasurable).mp hφ₂
    have hmeas_aff : AEStronglyMeasurable (fun y : ℝ ↦ φ (m * y + b)) volume :=
      (hφ₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume b).quasiMeasurePreserving).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hm)
    rw [memLp_two_iff_integrable_sq_norm hmeas_aff]
    exact (hsq.comp_add_right b).comp_mul_left' hm
  have hf_toL2 : toL2OfWeightedL2V hs0 f = hφ₂.toLp φ :=
    Lp.ext ((coeFn_toL2OfWeightedL2V hs0 f).trans (hf.trans hφ₂.coeFn_toLp.symm))
  have hpif_ae : (piCompRep s (qMatrix a d c) f : ℝ → ℂ) =ᵐ[volume] ψ := by
    have hqm := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hm
    have hqb := (measurePreserving_add_right (volume : Measure ℝ) b).quasiMeasurePreserving
    have hcomp_ae : (fun y : ℝ ↦ f ((a : ℝ)⁻¹ * (c + y * (d : ℝ)))) =ᵐ[volume]
        fun y : ℝ ↦ φ ((a : ℝ)⁻¹ * (c + y * (d : ℝ))) := by
      filter_upwards [hqm.ae_eq_comp (hqb.ae_eq_comp hf)] with y hy
      simp only [Function.comp_apply, smul_eq_mul, m, b] at hy
      have harg : (a : ℝ)⁻¹ * (c + y * (d : ℝ)) = (a : ℝ)⁻¹ * (d : ℝ) * y + (a : ℝ)⁻¹ * c := by
        ring
      rwa [harg]
    filter_upwards [(ae_eq_measureV_iff s).mp (coeFn_piCompRep_qMatrix s a d c f),
      hcomp_ae] with y hy1 hy2
    dsimp only [ψ]; rw [hy1, hy2]
  have hpif_toL2 : toL2OfWeightedL2V hs0 (piCompRep s (qMatrix a d c) f) = hψ₂.toLp ψ :=
    Lp.ext ((coeFn_toL2OfWeightedL2V hs0 _).trans (hpif_ae.trans hψ₂.coeFn_toLp.symm))
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  let r := (d : ℝ)⁻¹ * (a : ℝ)
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero d.ne_zero) a.ne_zero
  have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr
  have hF_φ : ⇑(fourierVToH hs0 hs1 f) =ᵐ[volume] angularFourierIntegral φ := by
    refine (coeFn_fourierVToH hs0 hs1 f).trans ?_
    rw [hf_toL2]
    exact coeFn_angularFourierEquiv_of_integrable hφ₁ hφ₂
  have hF_ψ : ⇑(fourierVToH hs0 hs1 (piCompRep s (qMatrix a d c) f)) =ᵐ[volume]
      angularFourierIntegral ψ := by
    refine (coeFn_fourierVToH hs0 hs1 _).trans ?_
    rw [hpif_toL2]
    exact coeFn_angularFourierEquiv_of_integrable hψ₁ hψ₂
  filter_upwards [coeFn_borelActionH_qMatrix a d c (fourierVToH hs0 hs1 f),
    hqr.ae_eq_comp hF_φ, hF_ψ] with x hx1 hx2 hx3
  simp only [Function.comp_apply, smul_eq_mul] at hx2
  have hrx : r * x = (d : ℝ)⁻¹ * x * (a : ℝ) := by dsimp only [r]; ring
  rw [hrx] at hx2
  rw [hx1, hx2, hx3]
  exact (angularFourierIntegral_affine_action s a d c φ x).symm

/-- **Lemma 5.2 (Borel intertwining and unitarity on $H_s$)**: for $0 < s < 1$ and every
$q \in Q$, the unitary operator `borelActionH q` coincides with
$\mathcal{F}_{V \to H} \circ \pi_s(q) \circ \mathcal{F}_{V \to H}^{-1}$ on the range of
$\mathcal{F}_{V \to H}$. -/
theorem borelActionH_comp_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (q : upperTriangularSubgroup) (f : weightedL2V s) :
    borelActionH q (fourierVToH hs0 hs1 f) = fourierVToH hs0 hs1 (piCompRep s q f) := by
  have hcl : IsClosed {g : weightedL2V s |
      borelActionH q (fourierVToH hs0 hs1 g) = fourierVToH hs0 hs1 (piCompRep s q g)} :=
    isClosed_eq
      ((borelActionH q).continuous.comp (fourierVToH hs0 hs1).continuous)
      ((fourierVToH hs0 hs1).continuous.comp (piCompRep s q).continuous)
  refine (hcl.closure_subset_iff.mpr fun g hg ↦ ?_)
    (dense_span_dilation_gaussian_hermite_weightedL2V hs0 hs1 f)
  change borelActionH q (fourierVToH hs0 hs1 g) = fourierVToH hs0 hs1 (piCompRep s q g)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro u (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact borelActionH_comp_fourierVToH_of_integrable hs0 hs1 q
        (integrable_gaussianFun_dilated a) (memLp_gaussianFun_dilated_volume a) u ha
    · exact borelActionH_comp_fourierVToH_of_integrable hs0 hs1 q
        (integrable_hermiteOneFun_dilated a) (memLp_hermiteOneFun_dilated_volume a) u ha
  · simp
  · intro u v _ _ hu hv
    rw [map_add, map_add, hu, hv, map_add, map_add]
  · intro c u _ hu
    rw [map_smul, map_smul, hu, map_smul, map_smul]

/-- Restriction of the unitary Borel action `borelActionH` to the diagonal subgroup $D \le Q$
coincides with the diagonal unitary representation `diagRep`. -/
theorem borelActionH_diagonalSubgroup_eq_diagRep {s : ℝ} (γ : diagonalSubgroup) :
    (borelActionH (s := s)
      ⟨γ.1, diagonalSubgroup_le_upperTriangularSubgroup
        γ.2⟩).toContinuousLinearEquiv.toContinuousLinearMap =
      (diagRep (s : ℂ)).toMonoidHom γ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  have h01 : (γ : GL (Fin 2) ℝ) 0 1 = 0 := (mem_diagonalSubgroup.mp γ.2).1
  filter_upwards [coeFn_borelActionH_apply (s := s)
      ⟨γ.1, diagonalSubgroup_le_upperTriangularSubgroup γ.2⟩ f,
    coeFn_diagRep_apply (s : ℂ) γ f] with x hx1 hx2
  change (borelActionH (s := s)
    ⟨γ.1, diagonalSubgroup_le_upperTriangularSubgroup γ.2⟩ f : ℝ → ℂ) x =
      (diagRep (s : ℂ) γ f : ℝ → ℂ) x
  rw [hx1, hx2, h01]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [Complex.ofReal_cpow (abs_nonneg _), Complex.ofReal_cpow (abs_nonneg _)]
  push_cast; rfl

end Papers.arxiv_1901_06004
