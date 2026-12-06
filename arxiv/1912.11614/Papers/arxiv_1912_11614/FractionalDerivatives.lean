module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "Generalized Fourier
   transform applied to fractional derivatives and Quantum Statistics Distributions",
   arXiv:1912.11614 (v1), https://arxiv.org/abs/1912.11614. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_11614.Basic
public import PaperLib.Analysis.Distribution.Lizorkin

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Fractional Derivatives via Fourier Transforms on Lizorkin Spaces

* Section IV, Eqs. (30)–(39) of Cyril Belardinelli, *Generalized Fourier transform applied to
  fractional derivatives and Quantum Statistics Distributions* (`arXiv:1912.11614v1`), constructing
  fractional derivative operators $\partial^\alpha$ ($\alpha > 0$) on the one-dimensional Lizorkin
  test space $\mathcal{Z}(\mathbb{R})$ and dual space $\mathcal{Z}'(\mathbb{R}, \mathbb{C})$ via
  the Fourier multiplier $m_\alpha(k) = (ik)^\alpha = \exp(\alpha \log(ik))$ on the Fourier-flat
  space $\Psi(\mathbb{R})$, together with plane-wave applications.

## Main declarations

* `Papers.arxiv_1912_11614.fracDerivMultiplier`,
  `Papers.arxiv_1912_11614.fracDerivMulCLM`,
  `Papers.arxiv_1912_11614.lizorkinFracDerivCLM`,
  `Papers.arxiv_1912_11614.lizorkinDistFracDeriv`: fractional derivative multiplier
  $(ik)^\alpha$, continuous operator on $\mathcal{Z}(\mathbb{R})$, dual operator on
  $\mathcal{Z}'(\mathbb{R}, \mathbb{C})$, semigroup laws, and integer-order consistency.
* `Papers.arxiv_1912_11614.expPlaneWave`, `Papers.arxiv_1912_11614.cosPlaneWave`,
  `Papers.arxiv_1912_11614.sinPlaneWave`: tempered plane waves $e^{iax}$, $\cos(ax)$, $\sin(ax)$,
  fractional derivatives $\partial^\alpha e^{iax} = (ia)^\alpha e^{iax}$, and half-derivatives
  $\partial^{1/2}\cos(ax)$, $\partial^{1/2}\sin(ax)$ with their second iterates.

## Source correspondence

* `Generalized_Fourier_Fresnel.tex` (`arXiv:1912.11614v1`), Section IV (first part):
  * Eqs. (30)–(32): `lizorkinFracDerivCLM`, `lizorkinDistFracDeriv`,
    `fourierPhysCLM_lizorkinFracDerivCLM`, `lizorkinDistFracDeriv_natCast`,
    `lizorkinDistFracDeriv_one_toLizorkin`.
  * Eqs. (33)–(34): `lizorkinFracDerivCLM_comp`, `lizorkinDistFracDeriv_comp`.
  * Eqs. (35)–(37): `fourierPhysCLM_expPlaneWave`, `lizorkinDistFracDeriv_expPlaneWave`,
    `lizorkinDistFracDeriv_half_expPlaneWave`.
  * Eqs. (38)–(39): `lizorkinDistFracDeriv_half_cosPlaneWave`,
    `lizorkinDistFracDeriv_half_sinPlaneWave`, `lizorkinDistFracDeriv_half_half_cosPlaneWave`,
    `lizorkinDistFracDeriv_half_half_sinPlaneWave`.
  * Eqs. (40)–(45), (47): see `Papers.arxiv_1912_11614.FractionalExamples`.
  * Eqs. (48)–(53): see `Papers.arxiv_1912_11614.FractionalFourierSeries`.

## Formalization notes

* In Eq. (31), the distributional pairing is written
  $\partial^\alpha u(\phi) = (-1)^{|\alpha|} u(\partial^\alpha \phi)$ on Schwartz functions.
  Because $(ik)^\alpha$ is non-smooth at $k = 0$ for non-integer $\alpha$, the Fourier-multiplier
  operator does not preserve $\mathcal{S}(\mathbb{R})$ and is formalized on the Lizorkin space
  $\mathcal{Z}(\mathbb{R})$ and dual $\mathcal{Z}'(\mathbb{R}, \mathbb{C})$, where Fourier
  duality $\mathcal{F}(\partial^\alpha u)(k) = (ik)^\alpha \mathcal{F}(u)(k)$ pairs $u$ with the
  adjoint multiplier $(-ik)^\alpha$ (matching $(-1)^m \partial^m \phi$ for integer $m \ge 1$).
* In Eq. (39), the paper omits the factor $a$ on the right-hand sides, writing
  $\partial^{1/2}\partial^{1/2}\cos(ax) = -\sin(ax)$ and
  $\partial^{1/2}\partial^{1/2}\sin(ax) = +\cos(ax)$;
  `lizorkinDistFracDeriv_half_half_cosPlaneWave` and
  `lizorkinDistFracDeriv_half_half_sinPlaneWave` formalize the exact identities $-a\sin(ax)$ and
  $a\cos(ax)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff NNReal Real RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_1912_11614

/-! ### Fractional derivative multiplier `(ik)^α` and Lizorkin operators -/

/-- Principal-branch fractional derivative Fourier multiplier `m_α(k) = (ik)^α` on `ℝ`,
defined as `exp(α * log(ik))` for `k ≠ 0` and `0` at `k = 0`. -/
def fracDerivMultiplier (α : ℝ) (k : ℝ) : ℂ :=
  if k = 0 then 0 else Complex.exp ((α : ℂ) * Complex.log (Complex.I * (k : ℂ)))

/-- Definitional unfolding of `fracDerivMultiplier`. -/
theorem fracDerivMultiplier_def (α : ℝ) (k : ℝ) :
    fracDerivMultiplier α k =
      if k = 0 then 0 else Complex.exp ((α : ℂ) * Complex.log (Complex.I * (k : ℂ))) := by rfl

@[simp]
theorem fracDerivMultiplier_zero (α : ℝ) : fracDerivMultiplier α 0 = 0 := by
  simp [fracDerivMultiplier]

theorem fracDerivMultiplier_of_ne_zero (α : ℝ) {k : ℝ} (hk : k ≠ 0) :
    fracDerivMultiplier α k = Complex.exp ((α : ℂ) * Complex.log (Complex.I * (k : ℂ))) := by
  simp [fracDerivMultiplier, hk]

private lemma log_I_mul_ofReal_pos {a : ℝ} (ha : 0 < a) :
    Complex.log (Complex.I * (a : ℂ)) = (Real.log a : ℂ) + (Real.pi / 2 : ℝ) * Complex.I := by
  have hz : Complex.I * (a : ℂ) =
      Complex.exp ((Real.log a : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_add, Complex.ofReal_log ha.le,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.exp_mul_I,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [hz, Complex.log_exp] <;>
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add] <;>
    linarith [Real.pi_pos]

private lemma log_I_mul_ofReal_neg {a : ℝ} (ha : 0 < a) :
    Complex.log (Complex.I * ((-a : ℝ) : ℂ)) =
      (Real.log a : ℂ) - (Real.pi / 2 : ℝ) * Complex.I := by
  have hz : Complex.I * -(a : ℂ) =
      Complex.exp ((Real.log a : ℂ) - (Real.pi / 2 : ℝ) * Complex.I) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.ofReal_log ha.le,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr ha.ne'), ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [Complex.ofReal_neg, hz, Complex.log_exp] <;>
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_sub] <;>
    linarith [Real.pi_pos]

/-- Explicit polar evaluation of `fracDerivMultiplier α a` for `a > 0`. -/
theorem fracDerivMultiplier_of_pos (α : ℝ) {a : ℝ} (ha : 0 < a) :
    fracDerivMultiplier α a =
      ((Real.rpow a α : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (Real.pi : ℂ) / 2) := by
  rw [fracDerivMultiplier_of_ne_zero α ha.ne', log_I_mul_ofReal_pos ha,
    show Real.rpow a α = Real.exp (Real.log a * α) from Real.rpow_def_of_pos ha α,
    Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Explicit polar evaluation of `fracDerivMultiplier α (-a)` for `a > 0`. -/
theorem fracDerivMultiplier_of_neg (α : ℝ) {a : ℝ} (ha : 0 < a) :
    fracDerivMultiplier α (-a) =
      ((Real.rpow a α : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (Real.pi : ℂ) / 2) := by
  rw [fracDerivMultiplier_of_ne_zero α (neg_ne_zero.mpr ha.ne'), log_I_mul_ofReal_neg ha,
    show Real.rpow a α = Real.exp (Real.log a * α) from Real.rpow_def_of_pos ha α,
    Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma sqrt_two_div_two_eq_inv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [hne]; linarith

/-- Half-derivative multiplier at `a > 0`: `(ia)^{1/2} = √(a/2) (1 + i)`. -/
theorem fracDerivMultiplier_half_of_pos {a : ℝ} (ha : 0 < a) :
    fracDerivMultiplier (1 / 2) a = ((Real.sqrt (a / 2) : ℝ) : ℂ) * (1 + Complex.I) := by
  rw [fracDerivMultiplier_of_pos (1 / 2) ha, show Real.rpow a (1 / 2) = Real.sqrt a from
    (Real.sqrt_eq_rpow a).symm]
  have hexp : Complex.exp (Complex.I * ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) / 2) =
      ((Real.sqrt 2)⁻¹ : ℝ) * (1 + Complex.I) := by
    have harg : Complex.I * ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) / 2 =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv]
    push_cast; ring
  rw [hexp, Real.sqrt_div ha.le, div_eq_mul_inv]; push_cast; ring

/-- Half-derivative multiplier at `-a` (`a > 0`): `(-ia)^{1/2} = √(a/2) (1 - i)`. -/
theorem fracDerivMultiplier_half_of_neg {a : ℝ} (ha : 0 < a) :
    fracDerivMultiplier (1 / 2) (-a) = ((Real.sqrt (a / 2) : ℝ) : ℂ) * (1 - Complex.I) := by
  rw [fracDerivMultiplier_of_neg (1 / 2) ha, show Real.rpow a (1 / 2) = Real.sqrt a from
    (Real.sqrt_eq_rpow a).symm]
  have hexp : Complex.exp (-Complex.I * ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) / 2) =
      ((Real.sqrt 2)⁻¹ : ℝ) * (1 - Complex.I) := by
    have harg : -Complex.I * ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) / 2 =
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
      sqrt_two_div_two_eq_inv]
    push_cast; ring
  rw [hexp, Real.sqrt_div ha.le, div_eq_mul_inv]; push_cast; ring

/-- Multiplicative semigroup law `m_α(k) * m_β(k) = m_{α + β}(k)` for all `α, β, k : ℝ`. -/
theorem fracDerivMultiplier_mul (α β k : ℝ) :
    fracDerivMultiplier α k * fracDerivMultiplier β k = fracDerivMultiplier (α + β) k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [fracDerivMultiplier_of_ne_zero α hk, fracDerivMultiplier_of_ne_zero β hk,
      fracDerivMultiplier_of_ne_zero (α + β) hk, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- Integer-order consistency: for `m ≥ 1`, `fracDerivMultiplier m k = (i k)^m`. -/
theorem fracDerivMultiplier_natCast {m : ℕ} (hm : 1 ≤ m) (k : ℝ) :
    fracDerivMultiplier (m : ℝ) k = (Complex.I * (k : ℂ)) ^ m := by
  by_cases hk : k = 0
  · subst hk
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  · rw [fracDerivMultiplier_of_ne_zero (m : ℝ) hk, Complex.ofReal_natCast,
      Complex.exp_nat_mul, Complex.exp_log (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr hk))]

/-- Pointwise multiplication by `fracDerivMultiplier α`. -/
def fracDerivMulFun (α : ℝ) (ψ : ℝ → ℂ) (k : ℝ) : ℂ :=
  fracDerivMultiplier α k * ψ k

/-- Definitional unfolding of `fracDerivMulFun`. -/
theorem fracDerivMulFun_def (α : ℝ) (ψ : ℝ → ℂ) (k : ℝ) :
    fracDerivMulFun α ψ k = fracDerivMultiplier α k * ψ k := by rfl

private lemma contDiffAt_fracDerivMultiplier (α : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (fracDerivMultiplier α) k := by
  have hslit : Complex.I * (k : ℂ) ∈ Complex.slitPlane := Or.inr (by simp [hk])
  have hlog : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Complex.log (Complex.I * (t : ℂ))) k :=
    ((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp k
      (((contDiff_const (c := Complex.I)).mul Complex.ofRealCLM.contDiff).contDiffAt)
  have hexp : ContDiffAt ℝ ∞
      (fun t : ℝ ↦ Complex.exp ((α : ℂ) * Complex.log (Complex.I * (t : ℂ)))) k :=
    (Complex.contDiff_exp.contDiffAt).comp k ((contDiffAt_const (c := (α : ℂ))).mul hlog)
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hk] with t ht
  exact fracDerivMultiplier_of_ne_zero α ht

private lemma contDiffOn_fracDerivMultiplier (α : ℝ) :
    ContDiffOn ℝ ∞ (fracDerivMultiplier α) ({0} : Set ℝ)ᶜ := fun _ hk ↦
  (contDiffAt_fracDerivMultiplier α hk).contDiffWithinAt

private lemma fracDerivMultiplier_pos_mul (α : ℝ) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    fracDerivMultiplier α (r * y) = ((Real.rpow r α : ℝ) : ℂ) * fracDerivMultiplier α y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hry : r * y ≠ 0 := mul_ne_zero hr.ne' hy
    have hlog : Complex.log (Complex.I * ((r * y : ℝ) : ℂ)) =
        (Real.log r : ℂ) + Complex.log (Complex.I * (y : ℂ)) := by
      have hz : Complex.I * ((r * y : ℝ) : ℂ) = (r : ℂ) * (Complex.I * (y : ℂ)) := by
        push_cast; ring
      rw [hz, Complex.log_ofReal_mul hr
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy)), add_comm]
    rw [fracDerivMultiplier_of_ne_zero α hry, fracDerivMultiplier_of_ne_zero α hy, hlog,
      show Real.rpow r α = Real.exp (Real.log r * α) from Real.rpow_def_of_pos hr α,
      Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]
    congr 1; ring

private lemma iteratedFDeriv_comp_const_mul_apply {f : ℝ → ℂ} {r u : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f (r * u)) (v : Fin n → ℝ) :
    iteratedFDeriv ℝ n (fun y : ℝ ↦ f (r * y)) u v =
      (r : ℂ) ^ n • iteratedFDeriv ℝ n f (r * u) v := by
  induction n generalizing u with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hcd := (hf.eventually (by simp)).mono fun z hz ↦ hz.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hev : (fun y : ℝ ↦ iteratedFDeriv ℝ n (fun z : ℝ ↦ f (r * z)) y) =ᶠ[𝓝 u]
        fun y : ℝ ↦ (r : ℂ) ^ n • iteratedFDeriv ℝ n f (r * y) := by
      filter_upwards [(continuous_const_mul r).continuousAt.eventually hcd] with y hy
      exact ContinuousMultilinearMap.ext fun w ↦ ih hy w
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℂ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℂ :=
      ((r : ℂ) ^ n) • ContinuousLinearMap.id ℝ _
    have hfd := (((L.hasFDerivAt.comp (r * u) (hf.differentiableAt_iteratedFDeriv
      (Nat.cast_lt.mpr (Nat.lt_succ_self n))).hasFDerivAt).comp u
      ((hasFDerivAt_id u).const_mul r)).congr_of_eventuallyEq hev).fderiv
    rw [iteratedFDeriv_succ_apply_left, hfd]
    simp only [L, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    rw [show r * v 0 = r • v 0 from (smul_eq_mul r (v 0)).symm,
      (fderiv ℝ (iteratedFDeriv ℝ n f) (r * u)).map_smul,
      smul_apply, ← iteratedFDeriv_succ_apply_left, Complex.real_smul, pow_succ']
    ring

private lemma exists_bound_iteratedFDeriv_fracDerivMultiplier (α : ℝ) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, k ≠ 0 →
      ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) k‖ ≤ C * |k| ^ (α - (i : ℝ)) := by
  let M : ℝ := max ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) 1‖
    ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) (-1)‖
  refine ⟨M, le_trans (norm_nonneg _) (le_max_left _ _), fun k hk ↦ ?_⟩
  have hr : 0 < |k| := abs_pos.mpr hk
  let u : ℝ := if 0 < k then 1 else -1
  have hu_ne : u ≠ 0 := by dsimp only [u]; split_ifs <;> norm_num
  have hru : |k| * u = k := by
    dsimp only [u]; split_ifs with h
    · rw [abs_of_pos h, mul_one]
    · rw [abs_of_nonpos (le_of_not_gt h)]; ring
  have hMu : ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) u‖ ≤ M := by
    dsimp only [M, u]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hnorm_le : ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) k‖ ≤
      M * |k| ^ α * (|k| ^ i)⁻¹ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    have hcomp := iteratedFDeriv_comp_const_mul_apply (f := fracDerivMultiplier α) i
      ((contDiffAt_fracDerivMultiplier α (hru ▸ hk)).of_le (mod_cast le_top)) v
    have hfun : (fun y : ℝ ↦ fracDerivMultiplier α (|k| * y)) =
        ((Real.rpow |k| α : ℝ) : ℂ) • fracDerivMultiplier α :=
      funext fun y ↦ by simpa [smul_eq_mul] using fracDerivMultiplier_pos_mul α hr y
    rw [hru, hfun, iteratedFDeriv_const_smul_apply
      ((contDiffAt_fracDerivMultiplier α hu_ne).of_le (mod_cast le_top))] at hcomp
    have hpos_pow : (0 : ℝ) < |k| ^ i := pow_pos hr i
    have hval : ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) k v‖ =
        |k| ^ α * ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) u v‖ * (|k| ^ i)⁻¹ := by
      have h1 := congrArg norm hcomp
      simp only [smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_abs] at h1
      have hrp : |Real.rpow |k| α| = |k| ^ α := abs_of_nonneg (Real.rpow_nonneg hr.le α)
      rw [hrp] at h1
      rw [eq_mul_inv_iff_mul_eq₀ hpos_pow.ne', mul_comm, ← h1]
    rw [hval]
    calc |k| ^ α * ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) u v‖ * (|k| ^ i)⁻¹
        ≤ |k| ^ α * (M * ∏ j, ‖v j‖) * (|k| ^ i)⁻¹ := by
          gcongr
          exact (ContinuousMultilinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hMu (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      _ = M * |k| ^ α * (|k| ^ i)⁻¹ * ∏ j, ‖v j‖ := by ring
  refine hnorm_le.trans_eq ?_
  rw [mul_assoc, ← div_eq_mul_inv, ← Real.rpow_natCast |k| i, ← Real.rpow_sub hr]

private lemma norm_iteratedFDeriv_psi_le_seminorm_mul_pow {ψ : 𝓢(ℝ, ℂ)}
    (hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ) (j r : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j ψ x‖ ≤ SchwartzMap.seminorm ℂ 0 (j + r) ψ * |x| ^ r := by
  induction r generalizing j x with
  | zero => simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ ψ j x
  | succ r ih =>
    have hmvt := (convex_closedBall (0 : ℝ) |x|).norm_image_sub_le_of_norm_fderiv_le
      (x := (0 : ℝ)) (y := x)
      (C := SchwartzMap.seminorm ℂ 0 (j + (r + 1)) ψ * |x| ^ r)
      (fun z _ ↦ (ψ.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) z)
      (fun z hz ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        have hzy : |z| ≤ |x| := by simpa [Real.dist_eq] using mem_closedBall.mp hz
        have hidx : j + 1 + r = j + (r + 1) := by omega
        have hih := ih (j + 1) z
        rw [hidx] at hih
        exact hih.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg z) hzy r)
          (apply_nonneg (SchwartzMap.seminorm ℂ 0 (j + (r + 1))) ψ)))
      (mem_closedBall_self (abs_nonneg x)) (mem_closedBall.mpr (by simp))
    rw [SchwartzMap.mem_psiSubmodule_iff.mp hψ j, sub_zero, sub_zero, Real.norm_eq_abs,
      mul_assoc, ← pow_succ] at hmvt
    exact hmvt

/-- Derivative order offset `⌈max 0 (-α)⌉₊ + 2` ensuring `|k|^α |k|^{offset} ≤ |k|^2` near `0`. -/
def smallDecayOffset (α : ℝ) : ℕ := Nat.ceil (max 0 (-α)) + 2

private lemma norm_iteratedFDeriv_fracDerivMulFun_small (α : ℝ)
    {Cmul : ℕ → ℝ} (hCmul_nonneg : ∀ i, 0 ≤ Cmul i)
    (hCmul : ∀ i (k : ℝ), k ≠ 0 →
      ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) k‖ ≤ Cmul i * |k| ^ (α - (i : ℝ)))
    (n : ℕ) {ψ : 𝓢(ℝ, ℂ)} (hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ) {k : ℝ} (hk : k ≠ 0)
    (hk1 : |k| ≤ 1) :
    ‖iteratedFDeriv ℝ n (fracDerivMulFun α ψ) k‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cmul i) *
        SchwartzMap.seminorm ℂ 0 (n + smallDecayOffset α) ψ * |k| ^ 2 := by
  have hU : IsOpen ({0} : Set ℝ)ᶜ := isClosed_singleton.isOpen_compl
  have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := n)
    (contDiffOn_fracDerivMultiplier α) (ψ.smooth ⊤).contDiffOn hU.uniqueDiffOn hk
    (mod_cast le_top)
  change ‖iteratedFDerivWithin ℝ n (fracDerivMulFun α ψ) ({0} : Set ℝ)ᶜ k‖ ≤ _ at hle
  rw [iteratedFDerivWithin_of_isOpen n hU hk] at hle
  refine hle.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hr_pos : 0 < |k| := abs_pos.mpr hk
  rw [iteratedFDerivWithin_of_isOpen i hU hk, iteratedFDerivWithin_of_isOpen (n - i) hU hk]
  have hψ_i :=
    (norm_iteratedFDeriv_psi_le_seminorm_mul_pow hψ (n - i) (i + smallDecayOffset α) k).trans_eq
      (by rw [show n - i + (i + smallDecayOffset α) = n + smallDecayOffset α by omega])
  have hpow : |k| ^ (α - (i : ℝ)) * |k| ^ (i + smallDecayOffset α) ≤ |k| ^ 2 := by
    rw [← Real.rpow_natCast |k| (i + smallDecayOffset α), ← Real.rpow_add hr_pos]
    have hnonneg_exp : 0 ≤ α + (Nat.ceil (max 0 (-α)) : ℝ) := by
      linarith [Nat.le_ceil (max 0 (-α)), le_max_right (0 : ℝ) (-α)]
    have hexp : α - (i : ℝ) + ((i + smallDecayOffset α : ℕ) : ℝ) =
        (α + (Nat.ceil (max 0 (-α)) : ℝ)) + (2 : ℕ) := by
      dsimp only [smallDecayOffset]; push_cast; ring
    rw [hexp, Real.rpow_add hr_pos, Real.rpow_natCast]
    exact mul_le_of_le_one_left (sq_nonneg |k|) (Real.rpow_le_one (abs_nonneg k) hk1 hnonneg_exp)
  have h1 : (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) k‖ *
      ‖iteratedFDeriv ℝ (n - i) ψ k‖ ≤
      (n.choose i : ℝ) * (Cmul i * |k| ^ (α - (i : ℝ))) *
        (SchwartzMap.seminorm ℂ 0 (n + smallDecayOffset α) ψ * |k| ^ (i + smallDecayOffset α)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hCmul i k hk) (Nat.cast_nonneg _)) hψ_i
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCmul_nonneg i) (by positivity)))
  exact (h1.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCmul_nonneg i)) (apply_nonneg _ _))).trans_eq
    (by ring))

private lemma hasFDerivAt_zero_of_isBigO_sq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} (hf0 : f 0 = 0) (C : ℝ) (hbig : ∀ k : ℝ, |k| ≤ 1 → ‖f k‖ ≤ C * |k| ^ 2) :
    HasFDerivAt f (0 : ℝ →L[ℝ] G) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hC0 : 0 < max 0 C + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hc hC0))] with y hy
  have hy_lt : |y| < min 1 (c / (max 0 C + 1)) := by simpa [Real.dist_eq] using hy
  rw [hf0, sub_zero, zero_apply, sub_zero, sub_zero, Real.norm_eq_abs]
  calc ‖f y‖ ≤ C * |y| ^ 2 := hbig y (hy_lt.le.trans (min_le_left _ _))
    _ ≤ (max 0 C + 1) * (|y| * |y|) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 C]) (by positivity)
    _ ≤ (max 0 C + 1) * (c / (max 0 C + 1) * |y|) := by
        gcongr; exact hy_lt.le.trans (min_le_right _ _)
    _ = c * |y| := by field_simp [hC0.ne']

private lemma fracDerivMulFun_smooth_and_flat (α : ℝ)
    {Cmul : ℕ → ℝ} (hCmul_nonneg : ∀ i, 0 ≤ Cmul i)
    (hCmul : ∀ i (k : ℝ), k ≠ 0 →
      ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) k‖ ≤ Cmul i * |k| ^ (α - (i : ℝ)))
    {ψ : 𝓢(ℝ, ℂ)} (hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ) (n : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ n (fracDerivMulFun α ψ)) ∧
      iteratedFDeriv ℝ n (fracDerivMulFun α ψ) 0 = 0 := by
  classical
  have hdiff_ne (m : ℕ) {k : ℝ} (hk : k ≠ 0) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ m (fracDerivMulFun α ψ)) k :=
    ((contDiffAt_fracDerivMultiplier α hk).mul
      (ψ.smooth ⊤).contDiffAt).differentiableAt_iteratedFDeriv (mod_cast ENat.natCast_lt_top m)
  have hhas_zero (m : ℕ) (hm0 : iteratedFDeriv ℝ m (fracDerivMulFun α ψ) 0 = 0) :
      HasFDerivAt (iteratedFDeriv ℝ m (fracDerivMulFun α ψ)) 0 0 :=
    hasFDerivAt_zero_of_isBigO_sq hm0
      ((∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Cmul i) *
        SchwartzMap.seminorm ℂ 0 (m + smallDecayOffset α) ψ) fun y hy1 ↦
      if hy0 : y = 0 then by subst hy0; simp [hm0]
      else norm_iteratedFDeriv_fracDerivMulFun_small α hCmul_nonneg hCmul m hψ hy0 hy1
  induction n with
  | zero =>
    have h0 : iteratedFDeriv ℝ 0 (fracDerivMulFun α ψ) 0 = 0 := by
      ext; simp [iteratedFDeriv_zero_apply, fracDerivMulFun,
        SchwartzMap.apply_zero_of_mem_psiSubmodule hψ]
    exact ⟨fun k ↦ if hk : k = 0 then hk ▸ (hhas_zero 0 h0).differentiableAt else hdiff_ne 0 hk, h0⟩
  | succ n ih =>
    have h0 : iteratedFDeriv ℝ (n + 1) (fracDerivMulFun α ψ) 0 = 0 := by
      ext; rw [iteratedFDeriv_succ_apply_left, (hhas_zero n ih.2).fderiv]; simp
    exact ⟨fun k ↦ if hk : k = 0 then hk ▸ (hhas_zero (n + 1) h0).differentiableAt
      else hdiff_ne (n + 1) hk, h0⟩

/-- Uniform Schwartz seminorm bound for `fracDerivMulFun α` on `Ψ(ℝ)` for any `α : ℝ`. -/
theorem fracDerivMulFun_uniform_bound (α : ℝ) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : 𝓢(ℝ, ℂ), ψ ∈ SchwartzMap.psiSubmodule ℝ → ∀ x : ℝ,
      |x| ^ k * ‖iteratedFDeriv ℝ n (fracDerivMulFun α ψ) x‖ ≤
        C * (Finset.Iic (k + Nat.ceil (max 0 α), n + smallDecayOffset α)).sup
          (schwartzSeminormFamily ℂ ℝ ℂ) ψ := by
  choose Cmul hCmul_nonneg hCmul using exists_bound_iteratedFDeriv_fracDerivMultiplier α
  let Nα : ℕ := Nat.ceil (max 0 α)
  let C_small : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cmul i
  let C_large : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cmul i * 2 ^ (k + Nα)
  have hCs : 0 ≤ C_small := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hCmul_nonneg i)
  have hCl : 0 ≤ C_large := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCmul_nonneg i)) (by positivity)
  refine ⟨C_small + C_large, add_nonneg hCs hCl, fun ψ hψ x ↦ ?_⟩
  let S := (Finset.Iic (k + Nα, n + smallDecayOffset α)).sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ
  have hS : 0 ≤ S := apply_nonneg _ _
  by_cases hx1 : |x| ≤ 1
  · by_cases hx0 : x = 0
    · subst hx0; rw [(fracDerivMulFun_smooth_and_flat α hCmul_nonneg hCmul hψ n).2]
      simp only [abs_zero, norm_zero, mul_zero]; exact mul_nonneg (add_nonneg hCs hCl) hS
    · have hloc := norm_iteratedFDeriv_fracDerivMulFun_small α hCmul_nonneg hCmul n hψ hx0 hx1
      have hsem : SchwartzMap.seminorm ℂ 0 (n + smallDecayOffset α) ψ ≤ S := Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
          (by simp : (0, n + smallDecayOffset α) ∈ _)) ψ
      exact ((mul_le_mul (pow_le_one₀ (abs_nonneg _) hx1)
        (hloc.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hx1)
          (mul_nonneg hCs (apply_nonneg _ _)))) (norm_nonneg _) zero_le_one).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_left hsem hCs).trans
        (mul_le_mul_of_nonneg_right (by linarith) hS))
  · have hxgt : 1 < |x| := lt_of_not_ge hx1
    have hx0 : x ≠ 0 := abs_pos.mp (by linarith)
    have hU : IsOpen ({0} : Set ℝ)ᶜ := isClosed_singleton.isOpen_compl
    have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := n)
      (contDiffOn_fracDerivMultiplier α) (ψ.smooth ⊤).contDiffOn hU.uniqueDiffOn hx0
      (mod_cast le_top)
    change ‖iteratedFDerivWithin ℝ n (fracDerivMulFun α ψ) ({0} : Set ℝ)ᶜ x‖ ≤ _ at hle
    rw [iteratedFDerivWithin_of_isOpen n hU hx0] at hle
    have hmul_le : |x| ^ k * ‖iteratedFDeriv ℝ n (fracDerivMulFun α ψ) x‖ ≤
        |x| ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fracDerivMultiplier α) ({0} : Set ℝ)ᶜ x‖ *
            ‖iteratedFDerivWithin ℝ (n - i) ψ ({0} : Set ℝ)ᶜ x‖ :=
      mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg x) k)
    calc |x| ^ k * ‖iteratedFDeriv ℝ n (fracDerivMulFun α ψ) x‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) x‖ *
              (|x| ^ k * ‖iteratedFDeriv ℝ (n - i) ψ x‖) := by
          refine hmul_le.trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedFDerivWithin_of_isOpen i hU hx0,
            iteratedFDerivWithin_of_isOpen (n - i) hU hx0]; ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cmul i * (2 ^ (k + Nα) * S) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hpow_le : |x| ^ (α - (i : ℝ)) ≤ (1 + |x|) ^ Nα := by
            calc |x| ^ (α - (i : ℝ))
                ≤ |x| ^ (Nα : ℝ) := Real.rpow_le_rpow_of_exponent_le hxgt.le
                    (by linarith [Nat.le_ceil (max 0 α), le_max_right (0 : ℝ) α,
                      (Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
              _ = |x| ^ Nα := Real.rpow_natCast |x| Nα
              _ ≤ (1 + |x|) ^ Nα := pow_le_pow_left₀ (abs_nonneg x) (by linarith) Nα
          have hi := (hCmul i x hx0).trans (mul_le_mul_of_nonneg_left hpow_le (hCmul_nonneg i))
          have h1x : (1 + |x|) ^ Nα * |x| ^ k ≤ (1 + |x|) ^ (k + Nα) := by
            rw [add_comm k Nα, pow_add]; gcongr; linarith
          have hsup : (1 + |x|) ^ Nα * (|x| ^ k * ‖iteratedFDeriv ℝ (n - i) ψ x‖) ≤
              2 ^ (k + Nα) * S := by
            rw [← mul_assoc]
            refine (mul_le_mul_of_nonneg_right h1x
              (norm_nonneg (iteratedFDeriv ℝ (n - i) ψ x))).trans ?_
            have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
              (m := (k + Nα, n + smallDecayOffset α)) le_rfl
              (by omega : n - i ≤ n + smallDecayOffset α) ψ x
            rw [Real.norm_eq_abs] at hsem; exact hsem
          have hprod : (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) x‖ *
              (|x| ^ k * ‖iteratedFDeriv ℝ (n - i) ψ x‖) ≤
              (n.choose i : ℝ) * Cmul i *
                ((1 + |x|) ^ Nα * (|x| ^ k * ‖iteratedFDeriv ℝ (n - i) ψ x‖)) := by
            calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fracDerivMultiplier α) x‖ *
                  (|x| ^ k * ‖iteratedFDeriv ℝ (n - i) ψ x‖)
                ≤ (n.choose i : ℝ) * (Cmul i * (1 + |x|) ^ Nα) *
                  (|x| ^ k * ‖iteratedFDeriv ℝ (n - i) ψ x‖) := by gcongr
              _ = _ := by ring
          exact hprod.trans (mul_le_mul_of_nonneg_left hsup
            (mul_nonneg (Nat.cast_nonneg _) (hCmul_nonneg i)))
      _ = C_large * S := by
          simp only [C_large, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (C_small + C_large) * S := mul_le_mul_of_nonneg_right (by linarith) hS

/-- For any `α : ℝ` and `ψ ∈ Ψ(ℝ)`, `k ↦ (ik)^α ψ(k)` defines a Schwartz function in `Ψ(ℝ)`. -/
theorem fracDerivMulFun_mem_psiSubmodule (α : ℝ) {ψ : 𝓢(ℝ, ℂ)}
    (hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ) :
    ∃ φ ∈ SchwartzMap.psiSubmodule ℝ, (φ : ℝ → ℂ) = fracDerivMulFun α ψ := by
  choose Cmul hCmul_nonneg hCmul using exists_bound_iteratedFDeriv_fracDerivMultiplier α
  refine ⟨⟨fracDerivMulFun α ψ,
      contDiff_of_differentiable_iteratedFDeriv fun m _ ↦
        (fracDerivMulFun_smooth_and_flat α hCmul_nonneg hCmul hψ m).1,
      fun k n ↦ by
        obtain ⟨C, _, hC⟩ := fracDerivMulFun_uniform_bound α k n
        refine ⟨C * (Finset.Iic (k + Nat.ceil (max 0 α), n + smallDecayOffset α)).sup
            (schwartzSeminormFamily ℂ ℝ ℂ) ψ, fun x ↦ ?_⟩
        rw [Real.norm_eq_abs]; exact hC ψ hψ x⟩,
    SchwartzMap.mem_psiSubmodule_iff.mpr fun n ↦
      (fracDerivMulFun_smooth_and_flat α hCmul_nonneg hCmul hψ n).2,
    rfl⟩

/-- Multiplication by `(ik)^α` (`α : ℝ`) as a continuous `ℂ`-linear operator `Ψ(ℝ) →L[ℂ] Ψ(ℝ)`. -/
def fracDerivMulCLM (α : ℝ) :
    SchwartzMap.psiSubmodule ℝ →L[ℂ] SchwartzMap.psiSubmodule ℝ := by
  have hspec (ψ : SchwartzMap.psiSubmodule ℝ) :
      ((fracDerivMulFun_mem_psiSubmodule α ψ.2).choose : ℝ → ℂ) = fracDerivMulFun α ψ.1 :=
    (fracDerivMulFun_mem_psiSubmodule α ψ.2).choose_spec.2
  let L : SchwartzMap.psiSubmodule ℝ →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun := fun ψ ↦ (fracDerivMulFun_mem_psiSubmodule α ψ.2).choose
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext k
        change ((fracDerivMulFun_mem_psiSubmodule α (ψ₁ + ψ₂).2).choose : ℝ → ℂ) k =
          ((fracDerivMulFun_mem_psiSubmodule α ψ₁.2).choose : ℝ → ℂ) k +
            ((fracDerivMulFun_mem_psiSubmodule α ψ₂.2).choose : ℝ → ℂ) k
        rw [hspec (ψ₁ + ψ₂), hspec ψ₁, hspec ψ₂]; simp [fracDerivMulFun, mul_add]
      map_smul' := fun c ψ ↦ by
        ext k
        change ((fracDerivMulFun_mem_psiSubmodule α (c • ψ).2).choose : ℝ → ℂ) k =
          c * ((fracDerivMulFun_mem_psiSubmodule α ψ.2).choose : ℝ → ℂ) k
        rw [hspec (c • ψ), hspec ψ]; simp [fracDerivMulFun, mul_left_comm] }
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded
      (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ ℝ ℂ)
        (f := (SchwartzMap.psiSubmodule ℝ).subtype) .subtypeVal)
      (schwartz_withSeminorms ℂ ℝ ℂ) L fun ⟨k, n⟩ ↦ ?_
    obtain ⟨C, hC0, hC⟩ := fracDerivMulFun_uniform_bound α k n
    refine ⟨Finset.Iic (k + Nat.ceil (max 0 α), n + smallDecayOffset α), (⟨C, hC0⟩ : ℝ≥0),
      fun ψ ↦ ?_⟩
    simp only [Seminorm.comp_apply, SchwartzMap.schwartzSeminormFamily_apply,
      ← SeminormFamily.finset_sup_comp]
    refine SchwartzMap.seminorm_le_bound ℂ k n (L ψ) (mul_nonneg hC0 (apply_nonneg _ _)) fun x ↦ ?_
    change ‖x‖ ^ k *
      ‖iteratedFDeriv ℝ n ((fracDerivMulFun_mem_psiSubmodule α ψ.2).choose : ℝ → ℂ) x‖ ≤ _
    rw [Real.norm_eq_abs, hspec ψ]; exact hC (ψ : 𝓢(ℝ, ℂ)) ψ.2 x
  exact
    { toFun := fun ψ ↦ ⟨L ψ, (fracDerivMulFun_mem_psiSubmodule α ψ.2).choose_spec.1⟩
      map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (L.map_add ψ₁ ψ₂)
      map_smul' := fun c ψ ↦ Subtype.ext (L.map_smul c ψ)
      cont := hcont.subtype_mk _ }

@[simp, grind =]
theorem fracDerivMulCLM_apply_coe (α : ℝ) (ψ : SchwartzMap.psiSubmodule ℝ) (k : ℝ) :
    ((fracDerivMulCLM α ψ : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) k =
      fracDerivMultiplier α k * (ψ : 𝓢(ℝ, ℂ)) k := by
  change (fracDerivMulFun_mem_psiSubmodule α ψ.2).choose k = fracDerivMulFun α (ψ : 𝓢(ℝ, ℂ)) k
  rw [(fracDerivMulFun_mem_psiSubmodule α ψ.2).choose_spec.2, fracDerivMulFun_def]

/-- Multiplicative semigroup property of `fracDerivMulCLM` on `Ψ(ℝ)`. -/
theorem fracDerivMulCLM_comp (α β : ℝ) (ψ : SchwartzMap.psiSubmodule ℝ) :
    fracDerivMulCLM α (fracDerivMulCLM β ψ) = fracDerivMulCLM (α + β) ψ := by
  apply Subtype.ext; ext k; simp [← mul_assoc, fracDerivMultiplier_mul]

/-- The fractional derivative operator `∂^α : 𝒵(ℝ) →L[ℂ] 𝒵(ℝ)` (`α > 0`) defined via Fourier
conjugation `𝓕_phys⁻¹ ∘ (ik)^α ∘ 𝓕_phys`. -/
def lizorkinFracDerivCLM (α : ℝ) :
    SchwartzMap.lizorkinSubmodule ℝ →L[ℂ] SchwartzMap.lizorkinSubmodule ℝ :=
  (SchwartzMap.lizorkinFourierPhysCLE ℝ).symm.toContinuousLinearMap ∘L
    fracDerivMulCLM α ∘L (SchwartzMap.lizorkinFourierPhysCLE ℝ).toContinuousLinearMap

/-- Fourier characterization of `lizorkinFracDerivCLM` (Eq. (32)):
`𝓕_phys (∂^α φ) k = (ik)^α 𝓕_phys φ k`. -/
theorem fourierPhysCLM_lizorkinFracDerivCLM (α : ℝ)
    (φ : SchwartzMap.lizorkinSubmodule ℝ) (k : ℝ) :
    SchwartzMap.fourierPhysCLM ℝ ℂ
        ((lizorkinFracDerivCLM α φ : SchwartzMap.lizorkinSubmodule ℝ) : 𝓢(ℝ, ℂ)) k =
      fracDerivMultiplier α k * SchwartzMap.fourierPhysCLM ℝ ℂ (φ : 𝓢(ℝ, ℂ)) k := by
  change SchwartzMap.fourierPhysCLM ℝ ℂ
    (SchwartzMap.fourierPhysInvCLM ℝ ℂ
      ((fracDerivMulCLM α (SchwartzMap.lizorkinFourierPhysCLE ℝ φ) :
        SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ))) k = _
  rw [SchwartzMap.fourierPhysCLM_fourierPhysInvCLM, fracDerivMulCLM_apply_coe,
    SchwartzMap.lizorkinFourierPhysCLE_apply_coe]

/-- Semigroup property `∂^α (∂^β φ) = ∂^{α + β} φ` on `𝒵(ℝ)` (Eqs. (33)–(34)). -/
theorem lizorkinFracDerivCLM_comp (α β : ℝ) (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    lizorkinFracDerivCLM α (lizorkinFracDerivCLM β φ) = lizorkinFracDerivCLM (α + β) φ := by
  apply Subtype.ext; apply (SchwartzMap.fourierPhysCLE ℝ ℂ).injective; ext k
  simp only [SchwartzMap.fourierPhysCLE_apply, fourierPhysCLM_lizorkinFracDerivCLM, ← mul_assoc,
    fracDerivMultiplier_mul]

/-- Integer-order consistency on `𝒵(ℝ)`: for `m ≥ 1`, `∂^m φ` agrees with `(d/dx)^m φ`. -/
theorem lizorkinFracDerivCLM_natCast {m : ℕ} (hm : 1 ≤ m)
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    ((lizorkinFracDerivCLM (m : ℝ) φ : SchwartzMap.lizorkinSubmodule ℝ) : 𝓢(ℝ, ℂ)) =
      (SchwartzMap.derivCLM ℂ ℂ)^[m] (φ : 𝓢(ℝ, ℂ)) := by
  have htg : (fun k : ℝ ↦ Complex.I * (k : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Complex.I).mul hasTemperateGrowth_coord_complex
  apply (SchwartzMap.fourierPhysCLE ℝ ℂ).injective; ext k
  simp only [SchwartzMap.fourierPhysCLE_apply]
  rw [fourierPhysCLM_lizorkinFracDerivCLM, fracDerivMultiplier_natCast hm]
  induction m generalizing φ with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Function.iterate_one, schwartz_fourierPhysCLM_derivCLM,
        SchwartzMap.smulLeftCLM_apply_apply htg, pow_one, smul_eq_mul]
    · rw [Function.iterate_succ_apply', schwartz_fourierPhysCLM_derivCLM,
        SchwartzMap.smulLeftCLM_apply_apply htg, pow_succ', smul_eq_mul, mul_assoc, ih hn φ]

/-- Reflection `x ↦ ψ(-x)` preserves the Fourier-flat space `Ψ(ℝ)`. -/
theorem reflectSchwartzCLM_mem_psiSubmodule {ψ : 𝓢(ℝ, ℂ)}
    (hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ) :
    reflectSchwartzCLM ψ ∈ SchwartzMap.psiSubmodule ℝ := by
  rw [SchwartzMap.mem_psiSubmodule_iff]
  intro n
  have hstep : ∀ (m : ℕ) (x : ℝ),
      iteratedDeriv m (reflectSchwartzCLM ψ) x = (-1 : ℂ) ^ m * iteratedDeriv m ψ (-x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ihm =>
      intro x
      have hfn : iteratedDeriv m (reflectSchwartzCLM ψ) =
          fun t : ℝ ↦ (-1 : ℂ) ^ m * iteratedDeriv m ψ (-t) := funext ihm
      rw [iteratedDeriv_succ, hfn]
      have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ iteratedDeriv m ψ (-t)) x :=
        ((ψ.smooth ⊤).differentiable_iteratedDeriv m
          (mod_cast ENat.natCast_lt_top m) (-x)).comp x differentiableAt_id.neg
      rw [deriv_const_mul _ hdiff]
      have hd := (((ψ.smooth ⊤).differentiable_iteratedDeriv m
        (mod_cast ENat.natCast_lt_top m) (-x)).hasDerivAt.scomp x (hasDerivAt_neg x))
      have hd' : deriv (fun t : ℝ ↦ iteratedDeriv m ψ (-t)) x =
          (-1 : ℝ) • deriv (iteratedDeriv m ψ) (-x) := hd.deriv
      rw [hd', iteratedDeriv_succ]
      simp only [Complex.real_smul, pow_succ, Complex.ofReal_neg, Complex.ofReal_one]; ring
  have hn0 : iteratedDeriv n ψ 0 = 0 := by
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      SchwartzMap.mem_psiSubmodule_iff.mp hψ n, norm_zero]
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hstep n 0, neg_zero, hn0,
    mul_zero, norm_zero]

/-- Reflection equivalence `ψ ↦ (k ↦ ψ(-k))` on the Fourier-flat space `Ψ(ℝ)`. -/
def reflectPsiCLE : SchwartzMap.psiSubmodule ℝ ≃L[ℂ] SchwartzMap.psiSubmodule ℝ where
  toFun ψ := ⟨reflectSchwartzCLM (ψ : 𝓢(ℝ, ℂ)), reflectSchwartzCLM_mem_psiSubmodule ψ.2⟩
  invFun ψ := ⟨reflectSchwartzCLM (ψ : 𝓢(ℝ, ℂ)), reflectSchwartzCLM_mem_psiSubmodule ψ.2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  continuous_toFun := (reflectSchwartzCLM.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (reflectSchwartzCLM.continuous.comp continuous_subtype_val).subtype_mk _

/-- Adjoint Fourier multiplier `k ↦ (-ik)^α` on `Ψ(ℝ)`. -/
def fracDerivAdjMulCLM (α : ℝ) :
    SchwartzMap.psiSubmodule ℝ →L[ℂ] SchwartzMap.psiSubmodule ℝ :=
  reflectPsiCLE.toContinuousLinearMap ∘L fracDerivMulCLM α ∘L reflectPsiCLE.toContinuousLinearMap

private lemma fracDerivAdjMulCLM_apply_coe (α : ℝ)
    (ψ : SchwartzMap.psiSubmodule ℝ) (k : ℝ) :
    ((fracDerivAdjMulCLM α ψ : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) k =
      fracDerivMultiplier α (-k) * (ψ : 𝓢(ℝ, ℂ)) k := by
  have h1 : ((fracDerivAdjMulCLM α ψ : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) k =
      reflectSchwartzCLM
        ((fracDerivMulCLM α (reflectPsiCLE ψ) : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) k := rfl
  have href : ((reflectPsiCLE ψ : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) (-k) =
      (ψ : 𝓢(ℝ, ℂ)) (- -k) := reflectSchwartzCLM_apply (ψ : 𝓢(ℝ, ℂ)) (-k)
  rw [h1, reflectSchwartzCLM_apply, fracDerivMulCLM_apply_coe, href, neg_neg]

/-- Fourier-dual operator on `𝒵(ℝ)` with multiplier `(-ik)^α`. -/
def lizorkinFracDerivAdjCLM (α : ℝ) :
    SchwartzMap.lizorkinSubmodule ℝ →L[ℂ] SchwartzMap.lizorkinSubmodule ℝ :=
  (SchwartzMap.lizorkinFourierPhysCLE ℝ).symm.toContinuousLinearMap ∘L
    fracDerivAdjMulCLM α ∘L (SchwartzMap.lizorkinFourierPhysCLE ℝ).toContinuousLinearMap

/-- Multiplication by `(ik)^α` on `Ψ'(ℝ, ℂ)` defined by duality. -/
def fracDerivMulPsi (α : ℝ) :
    TemperedDistribution.PsiDistribution ℝ ℂ →ₗ[ℂ] TemperedDistribution.PsiDistribution ℝ ℂ where
  toFun v := v.comp (fracDerivMulCLM α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem fracDerivMulPsi_apply (α : ℝ)
    (v : TemperedDistribution.PsiDistribution ℝ ℂ) (ψ : SchwartzMap.psiSubmodule ℝ) :
    fracDerivMulPsi α v ψ = v (fracDerivMulCLM α ψ) := by rfl

/-- The fractional derivative operator `∂^α` on Lizorkin distributions
`𝒵'(ℝ, ℂ)` (Eq. (31), using the Fourier-dual multiplier `(-ik)^α`). -/
def lizorkinDistFracDeriv (α : ℝ) :
    TemperedDistribution.LizorkinDistribution ℝ ℂ →ₗ[ℂ]
      TemperedDistribution.LizorkinDistribution ℝ ℂ where
  toFun u := u.comp (lizorkinFracDerivAdjCLM α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem lizorkinDistFracDeriv_apply (α : ℝ)
    (u : TemperedDistribution.LizorkinDistribution ℝ ℂ)
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    lizorkinDistFracDeriv α u φ = u (lizorkinFracDerivAdjCLM α φ) := by rfl

/-- Fourier intertwining `𝓕_phys (∂^α u) = (ik)^α 𝓕_phys u` on Lizorkin distributions. -/
theorem fourierPhysLizorkinEquiv_lizorkinDistFracDeriv (α : ℝ)
    (u : TemperedDistribution.LizorkinDistribution ℝ ℂ) :
    TemperedDistribution.fourierPhysLizorkinEquiv (lizorkinDistFracDeriv α u) =
      fracDerivMulPsi α (TemperedDistribution.fourierPhysLizorkinEquiv u) := by
  ext ψ
  rw [TemperedDistribution.fourierPhysLizorkinEquiv_apply, lizorkinDistFracDeriv_apply,
    fracDerivMulPsi_apply, TemperedDistribution.fourierPhysLizorkinEquiv_apply]
  congr 1
  apply Subtype.ext; apply (SchwartzMap.fourierPhysCLE ℝ ℂ).injective; ext k
  simp only [SchwartzMap.fourierPhysCLE_apply]
  change SchwartzMap.fourierPhysCLM ℝ ℂ
    (SchwartzMap.fourierPhysInvCLM ℝ ℂ
      ((fracDerivAdjMulCLM α
        (SchwartzMap.lizorkinFourierPhysCLE ℝ (SchwartzMap.psiToLizorkinPhysCLE ℝ ψ)) :
          SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ))) k =
    SchwartzMap.fourierPhysCLM ℝ ℂ
      (SchwartzMap.fourierPhysCLM ℝ ℂ
        ((fracDerivMulCLM α ψ : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ))) k
  rw [SchwartzMap.fourierPhysCLM_fourierPhysInvCLM, fracDerivAdjMulCLM_apply_coe,
    SchwartzMap.lizorkinFourierPhysCLE_apply_coe, SchwartzMap.psiToLizorkinPhysCLE_apply_coe,
    SchwartzMap.fourierPhysCLM_fourierPhysCLM_apply,
    SchwartzMap.fourierPhysCLM_fourierPhysCLM_apply, fracDerivMulCLM_apply_coe,
    Module.finrank_self, pow_one, Complex.real_smul, Complex.real_smul]
  ring

/-- Semigroup property `∂^α (∂^β u) = ∂^{α + β} u` on `𝒵'(ℝ, ℂ)` (Eq. (34)). -/
theorem lizorkinDistFracDeriv_comp (α β : ℝ)
    (u : TemperedDistribution.LizorkinDistribution ℝ ℂ) :
    lizorkinDistFracDeriv α (lizorkinDistFracDeriv β u) = lizorkinDistFracDeriv (α + β) u := by
  apply TemperedDistribution.fourierPhysLizorkinEquiv.injective; ext ψ
  rw [fourierPhysLizorkinEquiv_lizorkinDistFracDeriv,
    fourierPhysLizorkinEquiv_lizorkinDistFracDeriv,
    fourierPhysLizorkinEquiv_lizorkinDistFracDeriv, fracDerivMulPsi_apply,
    fracDerivMulPsi_apply, fracDerivMulPsi_apply, fracDerivMulCLM_comp, add_comm β α]

/-- Integer-order consistency on `𝒵'(ℝ, ℂ)` (Eq. (30)):
`∂^m u (φ) = (-1)^m u (∂^m φ)` for `m ≥ 1`. -/
theorem lizorkinDistFracDeriv_natCast {m : ℕ} (hm : 1 ≤ m)
    (u : TemperedDistribution.LizorkinDistribution ℝ ℂ)
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    lizorkinDistFracDeriv (m : ℝ) u φ =
      (-1 : ℂ) ^ m * u (lizorkinFracDerivCLM (m : ℝ) φ) := by
  have hadj : lizorkinFracDerivAdjCLM (m : ℝ) φ =
      (-1 : ℂ) ^ m • lizorkinFracDerivCLM (m : ℝ) φ := by
    apply Subtype.ext; apply (SchwartzMap.fourierPhysCLE ℝ ℂ).injective; ext k
    simp only [SchwartzMap.fourierPhysCLE_apply, Submodule.coe_smul, map_smul, smul_apply,
      smul_eq_mul, fourierPhysCLM_lizorkinFracDerivCLM]
    change SchwartzMap.fourierPhysCLM ℝ ℂ
      (SchwartzMap.fourierPhysInvCLM ℝ ℂ
        ((fracDerivAdjMulCLM (m : ℝ)
          (SchwartzMap.lizorkinFourierPhysCLE ℝ φ) : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ))) k = _
    rw [SchwartzMap.fourierPhysCLM_fourierPhysInvCLM, fracDerivAdjMulCLM_apply_coe,
      SchwartzMap.lizorkinFourierPhysCLE_apply_coe, fracDerivMultiplier_natCast hm (-k),
      fracDerivMultiplier_natCast hm k]
    push_cast
    have hneg : Complex.I * -(k : ℂ) = (-1 : ℂ) * (Complex.I * (k : ℂ)) := by ring
    rw [hneg, mul_pow]; ring
  rw [lizorkinDistFracDeriv_apply, hadj, map_smul, smul_eq_mul]

/-- Consistency of order-1 fractional differentiation with `TemperedDistribution.derivCLM` on
`𝒵'(ℝ, ℂ)` (Eq. (30) at `n = 1`). -/
theorem lizorkinDistFracDeriv_one_toLizorkin (u : 𝓢'(ℝ, ℂ)) :
    lizorkinDistFracDeriv 1 (TemperedDistribution.toLizorkin u) =
      TemperedDistribution.toLizorkin (TemperedDistribution.derivCLM ℂ u) := by
  ext φ
  have h1 := lizorkinDistFracDeriv_natCast (m := 1) le_rfl (TemperedDistribution.toLizorkin u) φ
  have h2 := lizorkinFracDerivCLM_natCast (m := 1) le_rfl φ
  simp only [Nat.cast_one, pow_one, Function.iterate_one] at h1 h2
  rw [h1, TemperedDistribution.toLizorkin_apply, TemperedDistribution.toLizorkin_apply,
    TemperedDistribution.derivCLM_apply_apply, h2, map_neg]
  ring

/-! ### Fractional derivatives of `e^{iax}`, `cos(ax)`, and `sin(ax)` -/

/-- The complex plane wave `x ↦ exp(i a x)` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_exp_I_mul (a : ℝ) :
    (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))).HasTemperateGrowth := by
  refine ⟨?_, ?_⟩
  · exact Complex.contDiff_exp.comp
      ((contDiff_const (c := Complex.I * (a : ℂ))).mul
        (Complex.ofRealCLM.contDiff : ContDiff ℝ ∞ Complex.ofRealCLM))
  · intro n
    refine ⟨0, |a| ^ n, fun x ↦ ?_⟩
    rw [pow_zero, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hderiv : ∀ m : ℕ, ∀ y : ℝ,
        iteratedDeriv m (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) y =
          (Complex.I * (a : ℂ)) ^ m * Complex.exp (Complex.I * (a : ℂ) * (y : ℂ)) := by
      intro m; induction m with
      | zero => intro y; simp
      | succ m ihm =>
        intro y
        have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)))
            (Complex.exp (Complex.I * (a : ℂ) * (y : ℂ)) * (Complex.I * (a : ℂ))) y := by
          have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (a : ℂ) * (t : ℂ))
              (Complex.I * (a : ℂ)) y := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * (a : ℂ))
          exact (Complex.hasDerivAt_exp _).comp y hlin
        rw [iteratedDeriv_succ, funext ihm, (hd.const_mul ((Complex.I * (a : ℂ)) ^ m)).deriv,
          pow_succ]; ring
    rw [hderiv n x, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hunit : ‖Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))‖ = 1 := by
      have hexp : Complex.I * (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, mul_one]

/-- The tempered plane wave distribution `x ↦ e^{iax}` in `𝓢'(ℝ, ℂ)`. -/
def expPlaneWave (a : ℝ) : 𝓢'(ℝ, ℂ) :=
  (hasTemperateGrowth_exp_I_mul a).toTemperedDistribution volume

@[simp, grind =]
theorem expPlaneWave_apply (a : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    expPlaneWave a φ = ∫ x : ℝ, Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) * φ x := by
  dsimp only [expPlaneWave]
  rw [Function.HasTemperateGrowth.toTemperedDistribution_apply
    volume (hasTemperateGrowth_exp_I_mul a) φ]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

/-- Physics-normalized Fourier transform of `e^{iax}` (Eq. (35)):
`𝓕_phys [e^{iax}] = 2π δ(k - a)`. -/
theorem fourierPhysCLM_expPlaneWave (a : ℝ) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (expPlaneWave a) =
      (2 * Real.pi : ℂ) • TemperedDistribution.delta a := by
  have h : TemperedDistribution.fourierPhysInvCLM ℝ ℂ
      ((2 * Real.pi : ℂ) • TemperedDistribution.delta a) = expPlaneWave a := by
    ext φ
    rw [map_smul, smul_apply, fourierPhysInvCLM_delta_apply, expPlaneWave_apply, smul_eq_mul]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    field_simp [hpi]
  simpa using (congrArg (TemperedDistribution.fourierPhysCLM ℝ ℂ) h).symm

/-- Fractional derivative of `e^{iax}` in `𝒵'(ℝ, ℂ)` (Eq. (36)):
`∂^α e^{iax} = (ia)^α e^{iax}`. -/
theorem lizorkinDistFracDeriv_expPlaneWave (a α : ℝ) :
    lizorkinDistFracDeriv α (TemperedDistribution.toLizorkin (expPlaneWave a)) =
      fracDerivMultiplier α a • TemperedDistribution.toLizorkin (expPlaneWave a) := by
  apply TemperedDistribution.fourierPhysLizorkinEquiv.injective; ext ψ
  rw [fourierPhysLizorkinEquiv_lizorkinDistFracDeriv, fracDerivMulPsi_apply,
    TemperedDistribution.fourierPhysLizorkinEquiv_toLizorkin, TemperedDistribution.toPsi_apply,
    fourierPhysCLM_expPlaneWave, smul_apply, TemperedDistribution.delta_apply,
    fracDerivMulCLM_apply_coe, map_smul, smul_apply,
    TemperedDistribution.fourierPhysLizorkinEquiv_toLizorkin, TemperedDistribution.toPsi_apply,
    fourierPhysCLM_expPlaneWave, smul_apply, TemperedDistribution.delta_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Half-derivative of `e^{iax}` in `𝒵'(ℝ, ℂ)` (Eq. (37)):
`∂^{1/2} e^{iax} = √(a/2) (1 + i) e^{iax}` for `a > 0`. -/
theorem lizorkinDistFracDeriv_half_expPlaneWave {a : ℝ} (ha : 0 < a) :
    lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin (expPlaneWave a)) =
      (((Real.sqrt (a / 2) : ℝ) : ℂ) * (1 + Complex.I)) •
        TemperedDistribution.toLizorkin (expPlaneWave a) := by
  rw [lizorkinDistFracDeriv_expPlaneWave a (1 / 2), fracDerivMultiplier_half_of_pos ha]

/-- The tempered cosine wave `x ↦ cos(ax) = (e^{iax} + e^{-iax})/2` in `𝓢'(ℝ, ℂ)`. -/
def cosPlaneWave (a : ℝ) : 𝓢'(ℝ, ℂ) :=
  ((1 / 2 : ℂ)) • (expPlaneWave a + expPlaneWave (-a))
@[simp] theorem cosPlaneWave_def (a : ℝ) :
    cosPlaneWave a = ((1 / 2 : ℂ)) • (expPlaneWave a + expPlaneWave (-a)) := by rfl
/-- The tempered sine wave `x ↦ sin(ax) = (e^{iax} - e^{-iax})/(2i)` in `𝓢'(ℝ, ℂ)`. -/
def sinPlaneWave (a : ℝ) : 𝓢'(ℝ, ℂ) :=
  ((1 / (2 * Complex.I) : ℂ)) • (expPlaneWave a - expPlaneWave (-a))
@[simp] theorem sinPlaneWave_def (a : ℝ) :
    sinPlaneWave a = ((1 / (2 * Complex.I) : ℂ)) • (expPlaneWave a - expPlaneWave (-a)) := by rfl
/-- Half-derivative of `cos(ax)` in `𝒵'(ℝ, ℂ)` (Eq. (38)):
`∂^{1/2} cos(ax) = √(a/2) (cos(ax) - sin(ax))` for `a > 0`. -/
theorem lizorkinDistFracDeriv_half_cosPlaneWave {a : ℝ} (ha : 0 < a) :
    lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin (cosPlaneWave a)) =
      ((Real.sqrt (a / 2) : ℝ) : ℂ) •
        (TemperedDistribution.toLizorkin (cosPlaneWave a) -
          TemperedDistribution.toLizorkin (sinPlaneWave a)) := by
  simp only [cosPlaneWave, sinPlaneWave, map_smul, map_add, map_sub,
    lizorkinDistFracDeriv_half_expPlaneWave ha,
    lizorkinDistFracDeriv_expPlaneWave (-a) (1 / 2), fracDerivMultiplier_half_of_neg ha]
  ext φ; simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]; ring_nf; simp only [Complex.I_sq]; ring

/-- Half-derivative of `sin(ax)` in `𝒵'(ℝ, ℂ)` (Eq. (38)):
`∂^{1/2} sin(ax) = √(a/2) (cos(ax) + sin(ax))` for `a > 0`. -/
theorem lizorkinDistFracDeriv_half_sinPlaneWave {a : ℝ} (ha : 0 < a) :
    lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin (sinPlaneWave a)) =
      ((Real.sqrt (a / 2) : ℝ) : ℂ) •
        (TemperedDistribution.toLizorkin (cosPlaneWave a) +
          TemperedDistribution.toLizorkin (sinPlaneWave a)) := by
  simp only [cosPlaneWave, sinPlaneWave, map_smul, map_add, map_sub,
    lizorkinDistFracDeriv_half_expPlaneWave ha,
    lizorkinDistFracDeriv_expPlaneWave (-a) (1 / 2), fracDerivMultiplier_half_of_neg ha]
  ext φ; simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  field_simp [Complex.I_ne_zero]; ring

/-- Second iterate of the half-derivative on `cos(ax)` (repaired Eq. (39)):
`∂^{1/2} (∂^{1/2} cos(ax)) = -a sin(ax)` for `a > 0`. -/
theorem lizorkinDistFracDeriv_half_half_cosPlaneWave {a : ℝ} (ha : 0 < a) :
    lizorkinDistFracDeriv (1 / 2)
        (lizorkinDistFracDeriv (1 / 2)
          (TemperedDistribution.toLizorkin (cosPlaneWave a))) =
      (-(a : ℂ)) • TemperedDistribution.toLizorkin (sinPlaneWave a) := by
  rw [lizorkinDistFracDeriv_half_cosPlaneWave ha, map_smul, map_sub,
    lizorkinDistFracDeriv_half_cosPlaneWave ha, lizorkinDistFracDeriv_half_sinPlaneWave ha]
  ext φ; simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  have hsq : ((Real.sqrt (a / 2) : ℝ) : ℂ) ^ 2 = (a : ℂ) / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  linear_combination (-(2 : ℂ) * (TemperedDistribution.toLizorkin (sinPlaneWave a)) φ) * hsq

/-- Second iterate of the half-derivative on `sin(ax)` (repaired Eq. (39)):
`∂^{1/2} (∂^{1/2} sin(ax)) = a cos(ax)` for `a > 0`. -/
theorem lizorkinDistFracDeriv_half_half_sinPlaneWave {a : ℝ} (ha : 0 < a) :
    lizorkinDistFracDeriv (1 / 2)
        (lizorkinDistFracDeriv (1 / 2)
          (TemperedDistribution.toLizorkin (sinPlaneWave a))) =
      (a : ℂ) • TemperedDistribution.toLizorkin (cosPlaneWave a) := by
  rw [lizorkinDistFracDeriv_half_sinPlaneWave ha, map_smul, map_add,
    lizorkinDistFracDeriv_half_cosPlaneWave ha, lizorkinDistFracDeriv_half_sinPlaneWave ha]
  ext φ; simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  have hsq : ((Real.sqrt (a / 2) : ℝ) : ℂ) ^ 2 = (a : ℂ) / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  linear_combination ((2 : ℂ) * (TemperedDistribution.toLizorkin (cosPlaneWave a)) φ) * hsq

end Papers.arxiv_1912_11614
