module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev
public import Papers.arxiv_1907_09299.Spaces
public import TauCeti.Analysis.Distribution.Sobolev

/-!
# Paper Sobolev Spaces $H^p(\mathbb{R}^n)$ and Normed Banach Structure

Formalization of the paper's Sobolev spaces $H^p(\mathbb{R}^n)$ on `EuclideanSpace ℝ (Fin n)`
with norm $\|f\|_{H^p} = (\int_{\mathbb{R}^n} (1 + \|\xi\|^{2p}) |\widehat{f}(\xi)|^2\,d\xi)^{1/2}$
from Section 2 (Notation, item 6) of `main.tex`
(`arXiv:1907.09299`).

## Main declarations

* `Papers.arxiv_1907_09299.MemSobolevPaper`, `Papers.arxiv_1907_09299.sobolevNorm`:
  paper Sobolev membership and norm, identified with `MeasureTheory.Lp.MemHomSobolev` and
  `TemperedDistribution.realSobolevSubmodule`, with monotonicity (`sobolevNorm_mono`) and
  $L^2$ domination (`norm_toLp_le_sobolevNorm`).
* `Papers.arxiv_1907_09299.RealSobolevSpace`: bundled real Banach space $H^p(\mathbb{R}^n)$
  (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`) with continuous embeddings `toLpCLM`
  and `monoCLM`.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`), Section 2, Item 6.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Topology
open scoped ENNReal Real

namespace Papers.arxiv_1907_09299

section SobolevPaper

variable {n : ℕ} {p : ℝ} {f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}

private lemma norm_ofRealCLM_compLp {E : Type*} [MeasurableSpace E]
    {q : ℝ≥0∞} {μ : Measure E} (u : Lp ℝ q μ) : ‖Complex.ofRealCLM.compLp u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  have hm : AEStronglyMeasurable (fun x ↦ Complex.ofRealCLM (u x)) μ :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  exact (eLpNorm_congr_ae (Complex.ofRealCLM.coeFn_compLp u)).trans
    (eLpNorm_congr_norm_ae hm (Lp.aestronglyMeasurable u)
      (.of_forall fun x ↦ by simp [Complex.ofRealCLM_apply]))

private lemma norm_sq_eq_integral_norm_sq {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {μ : Measure E}
    (u : Lp F 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (.of_forall fun x ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

/-- Membership in $H^p(\mathbb{R}^n)$:
$\xi \mapsto (1 + \|\xi\|^{2p}) |\widehat{f}(\xi)|^2$ is integrable on $\mathbb{R}^n$. -/
def MemSobolevPaper (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  Integrable
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2)
    volume

/-- The paper's $H^p(\mathbb{R}^n)$ Sobolev norm:
$\|f\|_{H^p} = (\int_{\mathbb{R}^n} (1 + \|\xi\|^{2p}) |\widehat{f}(\xi)|^2 \, d\xi)^{1/2}$. -/
def sobolevNorm (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  Real.sqrt
    (∫ ξ : EuclideanSpace ℝ (Fin n),
      (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2)

/-- Definitional unfolding of `MemSobolevPaper`. -/
theorem memSobolevPaper_def (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemSobolevPaper n p f ↔
      Integrable
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2)
        volume := by rfl

/-- Definitional unfolding of `sobolevNorm`. -/
theorem sobolevNorm_def (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    sobolevNorm n p f =
      Real.sqrt
        (∫ ξ : EuclideanSpace ℝ (Fin n),
          (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2) := by rfl

private abbrev sobolevWeighted (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ) : ℂ) • (bochnerPlancherelReal n f) ξ

private lemma aestronglyMeasurable_sobolevWeighted (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (sobolevWeighted n p f) volume :=
  ((by fun_prop : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
    ((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ) : ℂ)).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable (bochnerPlancherelReal n f))

private lemma norm_sobolevWeighted_sq (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖sobolevWeighted n p f ξ‖ ^ 2 =
      (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2 := by
  have hnonneg : 0 ≤ 1 + ‖ξ‖ ^ (2 * p) := by positivity
  rw [sobolevWeighted, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hnonneg]

private lemma memSobolevPaper_iff_memLp_sobolevWeighted (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemSobolevPaper n p f ↔ MemLp (sobolevWeighted n p f) 2 volume := by
  rw [memSobolevPaper_def,
    memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_sobolevWeighted n p f)]
  exact integrable_congr (.of_forall fun ξ ↦ (norm_sobolevWeighted_sq n p f ξ).symm)

private lemma sobolevNorm_eq_eLpNorm_toReal (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    sobolevNorm n p f = (eLpNorm (sobolevWeighted n p f) 2 volume).toReal := by
  by_cases hf : MemSobolevPaper n p f
  · have hmem : MemLp (sobolevWeighted n p f) 2 volume :=
      (memSobolevPaper_iff_memLp_sobolevWeighted n p f).1 hf
    have hsq : ‖hmem.toLp (sobolevWeighted n p f)‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with ξ hξ; rw [hξ, norm_sobolevWeighted_sq]
    rw [sobolevNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp _ hmem]
  · have hnotLp : ¬ MemLp (sobolevWeighted n p f) 2 volume := by
      rwa [← memSobolevPaper_iff_memLp_sobolevWeighted]
    have htop : eLpNorm (sobolevWeighted n p f) 2 volume = ⊤ := by
      by_contra hne; exact hnotLp (memLp_iff.2 (lt_top_iff_ne_top.2 hne))
    rw [sobolevNorm_def, integral_undef hf, Real.sqrt_zero, htop, ENNReal.toReal_top]

/-- Nonnegativity of `sobolevNorm`. -/
theorem sobolevNorm_nonneg (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : 0 ≤ sobolevNorm n p f :=
  Real.sqrt_nonneg _

private lemma memSobolevPaper_integrand_ae_eq_rescaled (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi) ^ (-(n : ℝ)) *
        ((1 + (2 * Real.pi * ‖(2 * Real.pi)⁻¹ • ξ‖) ^ (2 * p)) *
          ‖(𝓕 (Complex.ofRealCLM.compLp f) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
            ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp f
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_ne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero h2pi_pos.ne'
  refine (Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc_ne (𝓕 g)).mono fun ξ hξ ↦ ?_
  have hnorm_ξ : 2 * Real.pi * ‖(2 * Real.pi)⁻¹ • ξ‖ = ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h2pi_pos).le, ← mul_assoc,
      mul_inv_cancel₀ h2pi_pos.ne', one_mul]
  have hpow_sc : (((2 * Real.pi)⁻¹ ^ ((n : ℝ) / 2)) ^ 2 : ℝ) = (2 * Real.pi) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_pos.2 h2pi_pos).le,
      Real.inv_rpow h2pi_pos.le, ← Real.rpow_neg h2pi_pos.le]
    congr 1; ring
  rw [bochnerPlancherelReal_def, Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  change (1 + ‖ξ‖ ^ (2 * p)) *
      ‖(Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ _ (𝓕 g)) ξ‖ ^ 2 = _
  dsimp only
  rw [hξ, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 h2pi_pos), norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (inv_pos.2 h2pi_pos).le _), mul_pow, hpow_sc, hnorm_ξ]
  ring

/-- Exact change-of-variables cancellation linking `MemSobolevPaper` to
`MeasureTheory.Lp.MemHomSobolev`: $(2\pi \|(2\pi)^{-1} \xi\|)^{2p} = \|\xi\|^{2p}$. -/
theorem memSobolevPaper_iff_memHomSobolev (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemSobolevPaper n p f ↔ Lp.MemHomSobolev p (Complex.ofRealCLM.compLp f) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp f
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hscale : MemSobolevPaper n p f ↔
      Integrable (fun η : E ↦
        (1 + (2 * Real.pi * ‖η‖) ^ (2 * p)) *
          ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) volume := by
    rw [memSobolevPaper_def, integrable_congr (memSobolevPaper_integrand_ae_eq_rescaled n p f),
      integrable_const_mul_iff (isUnit_iff_ne_zero.2 (Real.rpow_pos_of_pos h2pi_pos _).ne')]
    exact integrable_comp_smul_iff volume
      (fun η : E ↦ (1 + (2 * Real.pi * ‖η‖) ^ (2 * p)) *
        ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2)
      (inv_ne_zero h2pi_pos.ne')
  rw [hscale, Lp.memHomSobolev_iff]
  have hFg : Integrable (fun η : E ↦ ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) volume :=
    (Lp.memLp (𝓕 g)).integrable_norm_pow two_ne_zero
  constructor
  · intro hsum
    have hmeas : AEStronglyMeasurable (fun η : E ↦
        (2 * Real.pi * ‖η‖) ^ (2 * p) * ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) volume :=
      ((continuous_const.mul continuous_norm).measurable.pow_const (2 * p)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 g)).norm.pow 2)
    refine hsum.mono' hmeas (.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  · intro hhom
    refine (hFg.add hhom).congr (.of_forall fun η ↦ ?_)
    dsimp only; rw [Pi.add_apply, add_mul, one_mul]

/-- Squared paper Sobolev norm decomposition in terms of the $L^2$ norm and the homogeneous
Sobolev norm: $\|f\|_{H^p}^2 = \|f\|_{L^2}^2 + \|f\|_{\dot{H}^p}^2$. -/
theorem sobolevNorm_sq_eq_norm_sq_add_homSobolevNorm_sq (hf : MemSobolevPaper n p f) :
    sobolevNorm n p f ^ 2 =
      ‖f‖ ^ 2 + Lp.homSobolevNorm p (Complex.ofRealCLM.compLp f) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp f
  have hhom : Lp.MemHomSobolev p g := (memSobolevPaper_iff_memHomSobolev n p f).1 hf
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_eq : (∫ ξ : E, (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2) =
      (∫ η : E, ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) +
        (∫ η : E, (2 * Real.pi * ‖η‖) ^ (2 * p) *
          ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) := by
    rw [integral_congr_ae (memSobolevPaper_integrand_ae_eq_rescaled n p f), integral_const_mul,
      Measure.integral_comp_smul volume (fun η : E ↦
        (1 + (2 * Real.pi * ‖η‖) ^ (2 * p)) *
          ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) (2 * Real.pi)⁻¹,
      finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity), inv_pow, inv_inv,
      ← Real.rpow_natCast (2 * Real.pi) n, ← mul_assoc, ← Real.rpow_add h2pi_pos, neg_add_cancel,
      Real.rpow_zero, one_mul,
      ← integral_add ((Lp.memLp (𝓕 g)).integrable_norm_pow two_ne_zero)
        (Lp.memHomSobolev_iff.1 hhom)]
    exact integral_congr_ae (.of_forall fun η ↦ by dsimp only; ring)
  have hint_nn : 0 ≤ ∫ ξ : E, (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2 :=
    integral_nonneg fun ξ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  rw [sobolevNorm_def, Real.sq_sqrt hint_nn, hint_eq, Lp.homSobolevNorm_sq_eq_integral hhom]
  congr 1; rw [← norm_ofRealCLM_compLp f, ← Lp.norm_fourier_eq g, norm_sq_eq_integral_norm_sq]

/-- Exact equivalence for $p \ge 0$ between `MemSobolevPaper` and
`TemperedDistribution.realSobolevSubmodule`. -/
theorem memSobolevPaper_iff_mem_realSobolevSubmodule (hp : 0 ≤ p) :
    MemSobolevPaper n p f ↔
      f ∈ TemperedDistribution.realSobolevSubmodule (EuclideanSpace ℝ (Fin n)) p 2 := by
  rw [memSobolevPaper_iff_memHomSobolev, TemperedDistribution.mem_realSobolevSubmodule,
    Lp.memHomSobolev_iff_memSobolev hp]

/-- Every $f \in L^2(\mathbb{R}^n)$ belongs to $H^0(\mathbb{R}^n)$. -/
@[simp] theorem memSobolevPaper_zero_iff (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemSobolevPaper n 0 f ↔ True := by
  rw [memSobolevPaper_iff_memHomSobolev]; exact iff_true_intro (Lp.memHomSobolev_zero_order _)

/-- At order $p = 0$, the paper Sobolev norm satisfies $\|f\|_{H^0} = \sqrt{2}\, \|f\|_{L^2}$. -/
@[simp] theorem sobolevNorm_zero_order (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    sobolevNorm n 0 f = Real.sqrt 2 * ‖f‖ := by
  have hmem : MemSobolevPaper n 0 f := (memSobolevPaper_zero_iff n f).2 trivial
  have hsq : sobolevNorm n 0 f ^ 2 = (Real.sqrt 2 * ‖f‖) ^ 2 := by
    rw [sobolevNorm_sq_eq_norm_sq_add_homSobolevNorm_sq hmem, Lp.homSobolevNorm_zero_order,
      norm_ofRealCLM_compLp, mul_pow, Real.sq_sqrt zero_le_two]; ring
  exact (sq_eq_sq₀ (sobolevNorm_nonneg n 0 f) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg f))).1
    hsq

/-- The zero $L^2$ function belongs to $H^p(\mathbb{R}^n)$ for every $p \in \mathbb{R}$. -/
@[simp] theorem memSobolevPaper_zero (n : ℕ) (p : ℝ) :
    MemSobolevPaper n p (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  rw [memSobolevPaper_iff_memHomSobolev, ← Complex.ofRealCLM.compLpₗ_apply 2 volume, map_zero]
  exact Lp.memHomSobolev_zero p

/-- Closure of `MemSobolevPaper` under addition. -/
theorem MemSobolevPaper.add (hf : MemSobolevPaper n p f) (hg : MemSobolevPaper n p g) :
    MemSobolevPaper n p (f + g) := by
  rw [memSobolevPaper_iff_memHomSobolev] at hf hg ⊢
  rw [← Complex.ofRealCLM.compLpₗ_apply 2 volume, map_add,
    Complex.ofRealCLM.compLpₗ_apply, Complex.ofRealCLM.compLpₗ_apply]
  exact hf.add hg

/-- Closure of `MemSobolevPaper` under negation. -/
theorem MemSobolevPaper.neg (hf : MemSobolevPaper n p f) : MemSobolevPaper n p (-f) := by
  rw [memSobolevPaper_iff_memHomSobolev] at hf ⊢
  rw [← Complex.ofRealCLM.compLpₗ_apply 2 volume, map_neg, Complex.ofRealCLM.compLpₗ_apply]
  exact hf.neg

/-- Closure of `MemSobolevPaper` under subtraction. -/
theorem MemSobolevPaper.sub (hf : MemSobolevPaper n p f) (hg : MemSobolevPaper n p g) :
    MemSobolevPaper n p (f - g) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `MemSobolevPaper` under scalar multiplication by $\mathbb{R}$. -/
theorem MemSobolevPaper.smul (c : ℝ) (hf : MemSobolevPaper n p f) :
    MemSobolevPaper n p (c • f) := by
  rw [memSobolevPaper_iff_memHomSobolev] at hf ⊢
  have heq : Complex.ofRealCLM.compLp (c • f) = (c : ℂ) • Complex.ofRealCLM.compLp f := by
    rw [← Complex.ofRealCLM.compLpₗ_apply 2 volume, map_smul, Complex.ofRealCLM.compLpₗ_apply]
    ext1
    filter_upwards [Lp.coeFn_smul c (Complex.ofRealCLM.compLp f),
      Lp.coeFn_smul (c : ℂ) (Complex.ofRealCLM.compLp f)] with x h1 h2; rw [h1, h2]; rfl
  rw [heq]; exact hf.smul (c : ℂ)

/-- The paper Sobolev norm of $0$ is $0$. -/
@[simp] theorem sobolevNorm_zero (n : ℕ) (p : ℝ) :
    sobolevNorm n p (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) = 0 := by
  have hae : sobolevWeighted n p (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ
    rw [sobolevWeighted, map_zero, hξ, Pi.zero_apply, smul_zero]
  rw [sobolevNorm_eq_eLpNorm_toReal, eLpNorm_congr_ae hae, eLpNorm_zero, ENNReal.toReal_zero]

/-- Negation invariance of `sobolevNorm`. -/
@[simp] theorem sobolevNorm_neg (n : ℕ) (p : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    sobolevNorm n p (-f) = sobolevNorm n p f := by
  rw [sobolevNorm_def, sobolevNorm_def]; congr 1; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (bochnerPlancherelReal n f)] with ξ hξ
  rw [map_neg, hξ, Pi.neg_apply, norm_neg]

/-- Absolute homogeneity of `sobolevNorm` under real scalar multiplication. -/
@[simp] theorem sobolevNorm_smul (n : ℕ) (p c : ℝ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    sobolevNorm n p (c • f) = |c| * sobolevNorm n p f := by
  rw [sobolevNorm_def, sobolevNorm_def]
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n (c • f)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin n) ↦
        |c| ^ 2 * ((1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2) := by
    filter_upwards [Lp.coeFn_smul c (bochnerPlancherelReal n f)] with ξ hξ
    rw [map_smul, hξ, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow]; ring
  rw [integral_congr_ae heq, integral_const_mul,
    Real.sqrt_mul (sq_nonneg |c|) _, Real.sqrt_sq (abs_nonneg c)]

/-- Triangle inequality for `sobolevNorm` on `MemSobolevPaper`. -/
theorem sobolevNorm_add_le (hf : MemSobolevPaper n p f) (hg : MemSobolevPaper n p g) :
    sobolevNorm n p (f + g) ≤ sobolevNorm n p f + sobolevNorm n p g := by
  have hf' := (memSobolevPaper_iff_memLp_sobolevWeighted n p f).1 hf
  have hg' := (memSobolevPaper_iff_memLp_sobolevWeighted n p g).1 hg
  rw [sobolevNorm_eq_eLpNorm_toReal, sobolevNorm_eq_eLpNorm_toReal, sobolevNorm_eq_eLpNorm_toReal]
  have hae : sobolevWeighted n p (f + g) =ᵐ[volume]
      sobolevWeighted n p f + sobolevWeighted n p g := by
    filter_upwards [Lp.coeFn_add (bochnerPlancherelReal n f)
      (bochnerPlancherelReal n g)] with ξ hξ
    simp only [sobolevWeighted, Pi.add_apply, map_add, hξ, smul_add]
  rw [eLpNorm_congr_ae hae, ← ENNReal.toReal_add hf'.eLpNorm_ne_top hg'.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf'.eLpNorm_ne_top, hg'.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

/-- Every $f \in H^p(\mathbb{R}^n)$ satisfies $\|f\|_{L^2} \le \|f\|_{H^p}$. -/
theorem norm_toLp_le_sobolevNorm (hf : MemSobolevPaper n p f) : ‖f‖ ≤ sobolevNorm n p f := by
  have hsq : ‖f‖ ^ 2 ≤ sobolevNorm n p f ^ 2 := by
    rw [sobolevNorm_sq_eq_norm_sq_add_homSobolevNorm_sq hf]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg f) (sobolevNorm_nonneg n p f)).1 hsq

/-- Definiteness of `sobolevNorm` on `MemSobolevPaper`. -/
theorem sobolevNorm_eq_zero_iff (hf : MemSobolevPaper n p f) :
    sobolevNorm n p f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, sobolevNorm_zero]⟩
  have hle := norm_toLp_le_sobolevNorm hf; rw [h0] at hle; exact norm_le_zero_iff.1 hle

private lemma one_add_rpow_mono_le {q p r : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hr : 0 ≤ r) :
    1 + r ^ (2 * q) ≤ 2 * (1 + r ^ (2 * p)) := by
  have hrp : 0 ≤ r ^ (2 * p) := Real.rpow_nonneg hr (2 * p)
  rcases le_or_gt r 1 with hr1 | hr1
  · have hrq : r ^ (2 * q) ≤ 1 := Real.rpow_le_one hr hr1 (by positivity); linarith
  · have hrqp : r ^ (2 * q) ≤ r ^ (2 * p) :=
      Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
    linarith

/-- Order monotonicity for the paper Sobolev spaces ($0 \le q \le p$):
$H^p(\mathbb{R}^n) \subseteq H^q(\mathbb{R}^n)$ with
$\|f\|_{H^q} \le \sqrt{2}\, \|f\|_{H^p}$, via $1 + r^{2q} \le 2(1 + r^{2p})$. -/
theorem sobolevNorm_mono {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hf : MemSobolevPaper n p f) :
    MemSobolevPaper n q f ∧ sobolevNorm n q f ≤ Real.sqrt 2 * sobolevNorm n p f := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖ξ‖ ^ (2 * q)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2) volume :=
    ((aestronglyMeasurable_sobolevWeighted n q f).norm.pow 2).congr
      (.of_forall fun ξ ↦ norm_sobolevWeighted_sq n q f ξ)
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 + ‖ξ‖ ^ (2 * q)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2 ≤
        2 * ((1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2) := fun ξ ↦ by
    calc (1 + ‖ξ‖ ^ (2 * q)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2
        ≤ (2 * (1 + ‖ξ‖ ^ (2 * p))) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (one_add_rpow_mono_le hq hqp (norm_nonneg ξ)) (sq_nonneg _)
      _ = 2 * ((1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n f) ξ‖ ^ 2) := by ring
  have hmem : MemSobolevPaper n q f := by
    rw [memSobolevPaper_def]
    refine (hf.const_mul 2).mono' hmeas (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]; exact hpt ξ
  refine ⟨hmem, ?_⟩
  rw [sobolevNorm_def, sobolevNorm_def, ← Real.sqrt_mul zero_le_two]
  refine Real.sqrt_le_sqrt ?_
  rw [← integral_const_mul]; exact integral_mono hmem (hf.const_mul 2) hpt

/-- Bundled genuine normed space $H^p(\mathbb{R}^n)$ (`RealSobolevSpace n p`), consisting of
real $L^2(\mathbb{R}^n)$ functions satisfying `MemSobolevPaper n p`. -/
@[ext]
structure RealSobolevSpace (n : ℕ) (p : ℝ) where
  /-- The underlying real $L^2(\mathbb{R}^n)$ function. -/
  toLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
  /-- Membership proof in `MemSobolevPaper n p`. -/
  mem : MemSobolevPaper n p toLp

namespace RealSobolevSpace

/-- Injectivity of coercion from `RealSobolevSpace n p` to `Lp ℝ 2 volume`. -/
theorem toLp_injective (n : ℕ) (p : ℝ) :
    Function.Injective (RealSobolevSpace.toLp (n := n) (p := p)) :=
  fun _ _ h ↦ RealSobolevSpace.ext h

/-- Zero element of `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : Zero (RealSobolevSpace n p) := ⟨⟨0, memSobolevPaper_zero n p⟩⟩
/-- Addition on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : Add (RealSobolevSpace n p) :=
  ⟨fun u v ↦ ⟨u.toLp + v.toLp, u.mem.add v.mem⟩⟩
/-- Negation on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : Neg (RealSobolevSpace n p) := ⟨fun u ↦ ⟨-u.toLp, u.mem.neg⟩⟩
/-- Subtraction on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : Sub (RealSobolevSpace n p) :=
  ⟨fun u v ↦ ⟨u.toLp - v.toLp, u.mem.sub v.mem⟩⟩
/-- Real scalar multiplication on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : SMul ℝ (RealSobolevSpace n p) := ⟨fun c u ↦ ⟨c • u.toLp, u.mem.smul c⟩⟩
/-- Natural scalar multiplication on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : SMul ℕ (RealSobolevSpace n p) := ⟨fun k u ↦ (k : ℝ) • u⟩
/-- Integer scalar multiplication on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : SMul ℤ (RealSobolevSpace n p) := ⟨fun k u ↦ (k : ℝ) • u⟩

/-- The underlying `Lp` function of `0 : RealSobolevSpace n p` is `0`. -/
@[simp] theorem toLp_zero (n : ℕ) (p : ℝ) : (0 : RealSobolevSpace n p).toLp = 0 := by rfl
/-- Addition in `RealSobolevSpace` is addition in `Lp`. -/
@[simp] theorem toLp_add (u v : RealSobolevSpace n p) : (u + v).toLp = u.toLp + v.toLp := by rfl
/-- Negation in `RealSobolevSpace` is negation in `Lp`. -/
@[simp] theorem toLp_neg (u : RealSobolevSpace n p) : (-u).toLp = -u.toLp := by rfl
/-- Subtraction in `RealSobolevSpace` is subtraction in `Lp`. -/
@[simp] theorem toLp_sub (u v : RealSobolevSpace n p) : (u - v).toLp = u.toLp - v.toLp := by rfl
/-- Scalar multiplication in `RealSobolevSpace` is scalar multiplication in `Lp`. -/
@[simp] theorem toLp_smul (c : ℝ) (u : RealSobolevSpace n p) : (c • u).toLp = c • u.toLp := by rfl

/-- Additive commutative group structure on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : AddCommGroup (RealSobolevSpace n p) :=
  fast_instance% (toLp_injective n p).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.cast_smul_eq_nsmul ℝ _ _)
    fun _ _ ↦ Int.cast_smul_eq_zsmul ℝ _ _

/-- Real vector space structure on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : Module ℝ (RealSobolevSpace n p) :=
  fast_instance% (toLp_injective n p).module ℝ ⟨⟨RealSobolevSpace.toLp, rfl⟩, fun _ _ ↦ rfl⟩
    fun _ _ ↦ rfl

/-- Linear inclusion `RealSobolevSpace n p →ₗ[ℝ] Lp ℝ 2 volume`. -/
def toLpLM (n : ℕ) (p : ℝ) :
    RealSobolevSpace n p →ₗ[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toFun := RealSobolevSpace.toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `RealSobolevSpace.toLpLM`. -/
@[simp] theorem toLpLM_apply (u : RealSobolevSpace n p) : toLpLM n p u = u.toLp := by rfl

/-- Weighted Fourier representative in `Lp ℂ 2 volume` sending `u` to
`ξ ↦ √(1 + ‖ξ‖^{2p}) • (bochnerPlancherelReal n u.toLp) ξ`. -/
def toWeightedLp (u : RealSobolevSpace n p) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((memSobolevPaper_iff_memLp_sobolevWeighted n p u.toLp).1 u.mem).toLp
    (sobolevWeighted n p u.toLp)

private lemma coeFn_toWeightedLp (u : RealSobolevSpace n p) :
    (⇑(toWeightedLp u) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] sobolevWeighted n p u.toLp :=
  MemLp.coeFn_toLp _

/-- Injective $\mathbb{R}$-linear embedding `RealSobolevSpace n p →ₗ[ℝ] Lp ℂ 2 volume`
whose $L^2$ norm induces `sobolevNorm`. -/
def toWeightedLpLM (n : ℕ) (p : ℝ) :
    RealSobolevSpace n p →ₗ[ℝ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toFun := toWeightedLp
  map_add' u v := by
    ext1
    filter_upwards [coeFn_toWeightedLp (u + v), coeFn_toWeightedLp u, coeFn_toWeightedLp v,
      Lp.coeFn_add (toWeightedLp u) (toWeightedLp v),
      Lp.coeFn_add (bochnerPlancherelReal n u.toLp) (bochnerPlancherelReal n v.toLp)] with
      ξ h1 h2 h3 h4 h5
    simp only [sobolevWeighted, toLp_add, map_add] at h1
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]
  map_smul' c u := by
    ext1
    filter_upwards [coeFn_toWeightedLp (c • u), coeFn_toWeightedLp u,
      Lp.coeFn_smul c (toWeightedLp u),
      Lp.coeFn_smul c (bochnerPlancherelReal n u.toLp)] with ξ h1 h2 h3 h4
    simp only [sobolevWeighted, toLp_smul, map_smul] at h1
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_comm]

/-- Injectivity of `RealSobolevSpace.toWeightedLpLM`. -/
theorem toWeightedLpLM_injective (n : ℕ) (p : ℝ) :
    Function.Injective (toWeightedLpLM n p) := by
  intro u v huv
  have hfourier : bochnerPlancherelReal n u.toLp = bochnerPlancherelReal n v.toLp := by
    ext1
    have hcoe : (⇑(toWeightedLp u) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        (⇑(toWeightedLp v) : EuclideanSpace ℝ (Fin n) → ℂ) :=
      .of_forall (congrFun (congrArg (fun x : Lp ℂ 2 volume ↦ ⇑x) huv))
    filter_upwards [coeFn_toWeightedLp u, coeFn_toWeightedLp v, hcoe] with ξ hu hv huvξ
    have hpos : (0 : ℝ) < Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) := by positivity
    exact smul_right_injective ℂ (Complex.ofReal_ne_zero.2 hpos.ne')
      (hu.symm.trans (huvξ.trans hv))
  exact RealSobolevSpace.ext ((bochnerPlancherelReal n).injective hfourier)

/-- Normed additive commutative group structure on `RealSobolevSpace n p` induced from
`Lp ℂ 2 volume`. -/
instance (n : ℕ) (p : ℝ) : NormedAddCommGroup (RealSobolevSpace n p) :=
  fast_instance% NormedAddCommGroup.induced (RealSobolevSpace n p)
    (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (toWeightedLpLM n p) (toWeightedLpLM_injective n p)

/-- The induced norm of `toWeightedLp u` equals `‖u‖`. -/
@[simp] theorem norm_toWeightedLp_eq (u : RealSobolevSpace n p) : ‖toWeightedLp u‖ = ‖u‖ := by rfl

/-- Real normed space structure on `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : NormedSpace ℝ (RealSobolevSpace n p) where
  norm_smul_le c u := by
    rw [← norm_toWeightedLp_eq (c • u), ← norm_toWeightedLp_eq u]
    change ‖toWeightedLpLM n p (c • u)‖ ≤ ‖c‖ * ‖toWeightedLpLM n p u‖
    rw [map_smul, norm_smul]

/-- The norm on `RealSobolevSpace n p` coincides with `sobolevNorm`. -/
@[simp]
theorem norm_def (u : RealSobolevSpace n p) : ‖u‖ = sobolevNorm n p u.toLp := by
  rw [← norm_toWeightedLp_eq u, sobolevNorm_eq_eLpNorm_toReal]
  exact Lp.norm_toLp _ _

private lemma memLp_invWeightMul (n : ℕ) (p : ℝ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ)⁻¹ : ℂ) • h ξ) 2 volume := by
  have hm : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ)⁻¹ : ℂ)) := by fun_prop
  have hasm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ)⁻¹ : ℂ) • h ξ) volume :=
    hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable h)
  refine (Lp.memLp h).norm.mono' hasm (.of_forall fun ξ ↦ ?_)
  have hge1 : 1 ≤ Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg ξ) (2 * p)))
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge1)

private def invWeightMul (n : ℕ) (p : ℝ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_invWeightMul n p h).toLp _

private lemma coeFn_invWeightMul (n : ℕ) (p : ℝ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(invWeightMul n p h) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ)⁻¹ : ℂ) • h ξ :=
  (memLp_invWeightMul n p h).coeFn_toLp

private lemma norm_invWeightMul_sub_le (n : ℕ) (p : ℝ)
    (h₁ h₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖invWeightMul n p h₁ - invWeightMul n p h₂‖ ≤ ‖h₁ - h₂‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [Lp.coeFn_sub (invWeightMul n p h₁) (invWeightMul n p h₂),
    coeFn_invWeightMul n p h₁, coeFn_invWeightMul n p h₂, Lp.coeFn_sub h₁ h₂] with
    ξ hsub1 h1ξ h2ξ hsub2
  rw [hsub1, Pi.sub_apply, h1ξ, h2ξ, ← smul_sub, hsub2, Pi.sub_apply]
  have hge1 : 1 ≤ Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg ξ) (2 * p)))
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge1)

private lemma invWeightMul_toWeightedLp (u : RealSobolevSpace n p) :
    invWeightMul n p (toWeightedLp u) = bochnerPlancherelReal n u.toLp := by
  ext1
  filter_upwards [coeFn_invWeightMul n p (toWeightedLp u), coeFn_toWeightedLp u] with ξ h1 h2
  rw [h1, h2]; simp only [sobolevWeighted, smul_smul]
  have hpos : Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) ≠ 0 := by positivity
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos, Complex.ofReal_one,
    one_smul]

/-- Continuous embedding `RealSobolevSpace n p →L[ℝ] Lp ℝ 2 volume` with operator norm ≤ 1. -/
def toLpCLM (n : ℕ) (p : ℝ) :
    RealSobolevSpace n p →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous (toLpLM n p) 1 fun u ↦ by
    rw [one_mul, toLpLM_apply, norm_def]; exact norm_toLp_le_sobolevNorm u.mem

/-- Pointwise evaluation of `RealSobolevSpace.toLpCLM`. -/
@[simp] theorem toLpCLM_apply (u : RealSobolevSpace n p) : toLpCLM n p u = u.toLp := by rfl

/-- The continuous embedding `RealSobolevSpace.toLpCLM` has operator norm at most `1`. -/
theorem norm_toLpCLM_le (n : ℕ) (p : ℝ) : ‖toLpCLM n p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Order-monotonicity continuous embedding `RealSobolevSpace n p →L[ℝ] RealSobolevSpace n q`
for $0 \le q \le p$, with operator norm at most $\sqrt{2}$. -/
def monoCLM (n : ℕ) {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    RealSobolevSpace n p →L[ℝ] RealSobolevSpace n q :=
  LinearMap.mkContinuous
    { toFun u := ⟨u.toLp, (sobolevNorm_mono hq hqp u.mem).1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (Real.sqrt 2)
    fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, norm_def]
      exact (sobolevNorm_mono hq hqp u.mem).2

/-- Underlying `Lp` function of `RealSobolevSpace.monoCLM`. -/
@[simp]
theorem monoCLM_apply {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (u : RealSobolevSpace n p) :
    (monoCLM n hq hqp u).toLp = u.toLp := by rfl

/-- Operator norm bound for `RealSobolevSpace.monoCLM`: $\|i_{p,q}\| \le \sqrt{2}$. -/
theorem norm_monoCLM_le (n : ℕ) {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    ‖monoCLM n hq hqp‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _

/-- Completeness (`CompleteSpace`, i.e., Banach space structure) of `RealSobolevSpace n p`. -/
instance (n : ℕ) (p : ℝ) : CompleteSpace (RealSobolevSpace n p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_lp : CauchySeq (fun k ↦ (u k).toLp) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm, ← toLp_sub]
    refine (norm_toLp_le_sobolevNorm (u j - u k).mem).trans_lt ?_
    simpa only [dist_eq_norm, norm_def] using hN j hj k hk
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hu_lp
  have hu_w : CauchySeq (fun k ↦ toWeightedLp (u k)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hsub : toWeightedLp (u j) - toWeightedLp (u k) = toWeightedLp (u j - u k) :=
      (map_sub (toWeightedLpLM n p) (u j) (u k)).symm
    rw [dist_eq_norm, hsub, norm_toWeightedLp_eq, ← dist_eq_norm]
    exact hN j hj k hk
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu_w
  have hinv_1 : Tendsto (fun k ↦ invWeightMul n p (toWeightedLp (u k))) atTop
      (𝓝 (invWeightMul n p g)) := by
    rw [Metric.tendsto_atTop] at hg ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hg ε hε
    exact ⟨N, fun k hk ↦ by
      rw [dist_eq_norm]
      exact (norm_invWeightMul_sub_le n p _ _).trans_lt (by simpa [dist_eq_norm] using hN k hk)⟩
  have hinv_2 : Tendsto (fun k ↦ invWeightMul n p (toWeightedLp (u k))) atTop
      (𝓝 (bochnerPlancherelReal n f)) := by
    simp_rw [invWeightMul_toWeightedLp]
    exact ((bochnerPlancherelReal n).continuous.tendsto f).comp hf
  have hinv_eq : invWeightMul n p g = bochnerPlancherelReal n f :=
    tendsto_nhds_unique hinv_1 hinv_2
  have hg_ae : (⇑g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] sobolevWeighted n p f := by
    have hcoe : (⇑(invWeightMul n p g) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        (⇑(bochnerPlancherelReal n f) : EuclideanSpace ℝ (Fin n) → ℂ) :=
      .of_forall (congrFun (congrArg (fun x : Lp ℂ 2 volume ↦ ⇑x) hinv_eq))
    filter_upwards [coeFn_invWeightMul n p g, hcoe] with ξ h1 h2
    have h3 : ((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ)⁻¹ : ℂ) • g ξ =
        (bochnerPlancherelReal n f) ξ := h1.symm.trans h2
    have hpos : Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) ≠ 0 := by positivity
    calc g ξ = ((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ) : ℂ) •
            (((Real.sqrt (1 + ‖ξ‖ ^ (2 * p)) : ℝ)⁻¹ : ℂ) • g ξ) := by
          rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos,
            Complex.ofReal_one, one_smul]
      _ = sobolevWeighted n p f ξ := by rw [h3]
  let uLim : RealSobolevSpace n p :=
    ⟨f, (memSobolevPaper_iff_memLp_sobolevWeighted n p f).2 ((Lp.memLp g).ae_eq hg_ae)⟩
  refine ⟨uLim, ?_⟩
  have huLim_w : toWeightedLp uLim = g := by ext1; exact (coeFn_toWeightedLp uLim).trans hg_ae.symm
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hg ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsub : toWeightedLp (u k - uLim) = toWeightedLp (u k) - g := by
    rw [← huLim_w]; exact map_sub (toWeightedLpLM n p) (u k) uLim
  rw [dist_eq_norm, ← norm_toWeightedLp_eq (u k - uLim), hsub]
  simpa [dist_eq_norm] using hN k hk

end RealSobolevSpace

end SobolevPaper

end Papers.arxiv_1907_09299
