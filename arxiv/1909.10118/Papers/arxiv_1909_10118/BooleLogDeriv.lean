module

public import Papers.arxiv_1909_10118.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Logarithmic-Derivative Superlevel Measure Bounds

Weak-`L¹` superlevel measure estimates on `ℝ` and on `[-1, 1]` for logarithmic derivatives of
complex polynomials of bounded degree, together with the linear-polynomial sharpness benchmark, for
Tamás Erdélyi, *Turán-type reverse Markov inequalities for polynomials with restricted zeros*
(`arXiv:1909.10118v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_1909_10118`:

1. **Logarithmic-derivative superlevel sets** (`logDerivSuperlevelReal`, `logDerivSuperlevelIcc`)
   on `ℝ` and `[-1, 1]`, guarding roots explicitly against division by zero, with Borel
   measurability, threshold antitonicity, exact equality with the unguarded quotient superlevel set
   for positive thresholds, and Lebesgue measure equivalence to the cleared-denominator formulation
   when `R ≠ 0`.
2. **Boole-type weak-`L¹` measure bounds** (`volume_logDerivSuperlevelReal_le_eight`,
   `volumeReal_logDerivSuperlevelReal_le_eight`, `volume_logDerivSuperlevelReal_le`,
   `volumeReal_logDerivSuperlevelReal_le`, `volume_logDerivSuperlevelReal_div_le`,
   `volumeReal_logDerivSuperlevelReal_div_le`, `volume_logDerivSuperlevelIcc_div_le`,
   `volumeReal_logDerivSuperlevelIcc_div_le`), proved complex-analytically via Cauchy-Goursat
   contour integration on lower-half-plane rectangles and vertical-shift Fatou approximation.
3. **Linear-polynomial sharpness benchmark** (`logDerivSuperlevelReal_X`,
   `volumeReal_logDerivSuperlevelReal_X`), showing that `(X : ℂ[X])` attains superlevel measure
   `2 / α` for every `0 < α`.

## Main declarations

* `logDerivSuperlevelReal`, `logDerivSuperlevelReal_def`, `mem_logDerivSuperlevelReal_iff`,
  `logDerivSuperlevelReal_zero`, `logDerivSuperlevelReal_C_of_pos`, `logDerivSuperlevelReal_anti`,
  `measurableSet_logDerivSuperlevelReal`, `logDerivSuperlevelReal_eq_of_pos`,
  `volume_logDerivSuperlevelReal_eq_mul`.
* `logDerivSuperlevelIcc`, `logDerivSuperlevelIcc_def`, `mem_logDerivSuperlevelIcc_iff`,
  `logDerivSuperlevelIcc_zero`, `logDerivSuperlevelIcc_subset_Icc`,
  `logDerivSuperlevelIcc_subset_real`, `logDerivSuperlevelIcc_anti`,
  `measurableSet_logDerivSuperlevelIcc`.
* `volume_logDerivSuperlevelReal_le_eight`, `volumeReal_logDerivSuperlevelReal_le_eight`,
  `volume_logDerivSuperlevelReal_le`, `volumeReal_logDerivSuperlevelReal_le`,
  `volume_logDerivSuperlevelReal_div_le`, `volumeReal_logDerivSuperlevelReal_div_le`,
  `volume_logDerivSuperlevelIcc_div_le`, `volumeReal_logDerivSuperlevelIcc_div_le`.
* `logDerivSuperlevelReal_X`, `volumeReal_logDerivSuperlevelReal_X`.

## Source correspondence

* `arXiv:1909.10118v1`, Section 3, Lemma 3.2 (`F_α`, `m(F_α) ≤ B k / α`, `B = 8√2`):
  `logDerivSuperlevelReal`, `volume_logDerivSuperlevelReal_le_eight`,
  `volumeReal_logDerivSuperlevelReal_le_eight`, `volume_logDerivSuperlevelReal_le`,
  `volumeReal_logDerivSuperlevelReal_le`, `volume_logDerivSuperlevelReal_div_le`,
  `volumeReal_logDerivSuperlevelReal_div_le`.
* `arXiv:1909.10118v1`, Section 4, `(4.4)`–`(4.5)` (`F_δ`, `m(F_δ) ≤ B δ`):
  `logDerivSuperlevelIcc`, `volume_logDerivSuperlevelIcc_div_le`,
  `volumeReal_logDerivSuperlevelIcc_div_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_10118

open scoped ENNReal NNReal Polynomial Topology
open MeasureTheory

open Polynomial

/-! ### Logarithmic-Derivative Superlevel Set on `ℝ` -/

section SuperlevelReal

/-- The superlevel set $F_\alpha = \{x \in \mathbb{R} : R(x) \ne 0 \text{ and }
\alpha \le \|R'(x) / R(x)\|\}$ of the logarithmic derivative of `R : ℂ[X]` on `ℝ`. -/
@[expose]
def logDerivSuperlevelReal (R : ℂ[X]) (α : ℝ) : Set ℝ :=
  {x : ℝ | R.eval (x : ℂ) ≠ 0 ∧ α ≤ ‖R.derivative.eval (x : ℂ) / R.eval (x : ℂ)‖}

/-- Unfolding equation for `Polynomial.logDerivSuperlevelReal`. -/
theorem logDerivSuperlevelReal_def (R : ℂ[X]) (α : ℝ) :
    logDerivSuperlevelReal R α =
      {x : ℝ | R.eval (x : ℂ) ≠ 0 ∧ α ≤ ‖R.derivative.eval (x : ℂ) / R.eval (x : ℂ)‖} := rfl

@[simp, grind =] theorem mem_logDerivSuperlevelReal_iff {R : ℂ[X]} {α x : ℝ} :
    x ∈ logDerivSuperlevelReal R α ↔
      R.eval (x : ℂ) ≠ 0 ∧ α ≤ ‖R.derivative.eval (x : ℂ) / R.eval (x : ℂ)‖ := Iff.rfl

@[simp, grind =] theorem logDerivSuperlevelReal_zero (α : ℝ) :
    logDerivSuperlevelReal (0 : ℂ[X]) α = ∅ := by ext x; simp

/-- For `0 < α`, the logarithmic-derivative superlevel set of any constant polynomial `C c` is
empty. -/
theorem logDerivSuperlevelReal_C_of_pos {c : ℂ} {α : ℝ} (hα : 0 < α) :
    logDerivSuperlevelReal (C c) α = ∅ := by
  ext x
  simp [hα.not_ge]

/-- Antitonicity of `R.logDerivSuperlevelReal α` in the threshold parameter `α`. -/
theorem logDerivSuperlevelReal_anti {R : ℂ[X]} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    logDerivSuperlevelReal R α₂ ⊆ logDerivSuperlevelReal R α₁ :=
  fun _ hx ↦ ⟨hx.1, hα.trans hx.2⟩

/-- Borel measurability of `R.logDerivSuperlevelReal α`. -/
theorem measurableSet_logDerivSuperlevelReal (R : ℂ[X]) (α : ℝ) :
    MeasurableSet (logDerivSuperlevelReal R α) := by
  have hcont_ev : Continuous (fun x : ℝ ↦ R.eval (x : ℂ)) :=
    R.continuous.comp Complex.continuous_ofReal
  have hcont_dev : Continuous (fun x : ℝ ↦ R.derivative.eval (x : ℂ)) :=
    R.derivative.continuous.comp Complex.continuous_ofReal
  have hmeas_ge :
      MeasurableSet {x : ℝ | α ≤ ‖R.derivative.eval (x : ℂ) / R.eval (x : ℂ)‖} := by
    simp_rw [norm_div]
    exact measurableSet_le measurable_const (hcont_dev.norm.measurable.div hcont_ev.norm.measurable)
  exact (isOpen_ne.preimage hcont_ev).measurableSet.inter hmeas_ge

/-- For `0 < α`, `R.logDerivSuperlevelReal α` coincides as a set with the unguarded quotient
superlevel set `{x : ℝ | α ≤ ‖R'(x) / R(x)‖}`, since division by zero produces norm `0 < α`. -/
theorem logDerivSuperlevelReal_eq_of_pos (R : ℂ[X]) {α : ℝ} (hα : 0 < α) :
    logDerivSuperlevelReal R α = {x : ℝ | α ≤ ‖R.derivative.eval (x : ℂ) / R.eval (x : ℂ)‖} := by
  ext x
  refine ⟨fun hx ↦ hx.2, fun hx ↦ ⟨?_, hx⟩⟩
  intro h0
  simp only [Set.mem_ofPred_eq, h0, div_zero, norm_zero] at hx
  exact hα.not_ge hx

private lemma ae_eval_ofReal_ne_zero {R : ℂ[X]} (hR : R ≠ 0) :
    ∀ᵐ (x : ℝ) ∂volume, R.eval (x : ℂ) ≠ 0 := by
  have hfin : {x : ℝ | R.eval (x : ℂ) = 0}.Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet R.roots.toFinset).subset <| by
      rintro _ ⟨x, hx, rfl⟩; simpa [mem_roots hR] using hx) Complex.ofReal_injective.injOn
  rw [ae_iff]
  simpa only [Classical.not_not] using hfin.countable.measure_zero volume

/-- For a nonzero polynomial `R : ℂ[X]`, the Lebesgue measure of `R.logDerivSuperlevelReal α`
agrees with that of `{x : ℝ | α * ‖R(x)‖ ≤ ‖R'(x)‖}`, since `R` has finitely many real roots. -/
theorem volume_logDerivSuperlevelReal_eq_mul {R : ℂ[X]} (hR : R ≠ 0) (α : ℝ) :
    volume (logDerivSuperlevelReal R α) =
      volume {x : ℝ | α * ‖R.eval (x : ℂ)‖ ≤ ‖R.derivative.eval (x : ℂ)‖} := by
  refine measure_congr ?_
  filter_upwards [ae_eval_ofReal_ne_zero hR] with x hx
  simp [hx, le_div_iff₀ (norm_pos_iff.mpr hx)]

end SuperlevelReal

/-! ### Logarithmic-Derivative Superlevel Set on `[-1, 1]` -/

section SuperlevelIcc

/-- The superlevel set $F_\alpha \cap [-1, 1] = \{x \in [-1, 1] : R(x) \ne 0 \text{ and }
\alpha \le \|R'(x) / R(x)\|\}$ of the logarithmic derivative of `R : ℂ[X]` on `[-1, 1]`. -/
@[expose]
def logDerivSuperlevelIcc (R : ℂ[X]) (α : ℝ) : Set ℝ :=
  Set.Icc (-1 : ℝ) 1 ∩ logDerivSuperlevelReal R α

/-- Unfolding equation for `Polynomial.logDerivSuperlevelIcc`. -/
theorem logDerivSuperlevelIcc_def (R : ℂ[X]) (α : ℝ) :
    logDerivSuperlevelIcc R α = Set.Icc (-1 : ℝ) 1 ∩ logDerivSuperlevelReal R α := rfl

@[simp, grind =] theorem mem_logDerivSuperlevelIcc_iff {R : ℂ[X]} {α x : ℝ} :
    x ∈ logDerivSuperlevelIcc R α ↔
      x ∈ Set.Icc (-1 : ℝ) 1 ∧ R.eval (x : ℂ) ≠ 0 ∧
        α ≤ ‖R.derivative.eval (x : ℂ) / R.eval (x : ℂ)‖ := Iff.rfl

@[simp, grind =] theorem logDerivSuperlevelIcc_zero (α : ℝ) :
    logDerivSuperlevelIcc (0 : ℂ[X]) α = ∅ := by ext x; simp

/-- Inclusion of `R.logDerivSuperlevelIcc α` into `Set.Icc (-1 : ℝ) 1`. -/
theorem logDerivSuperlevelIcc_subset_Icc (R : ℂ[X]) (α : ℝ) :
    logDerivSuperlevelIcc R α ⊆ Set.Icc (-1 : ℝ) 1 := Set.inter_subset_left

/-- Inclusion of `R.logDerivSuperlevelIcc α` into `R.logDerivSuperlevelReal α`. -/
theorem logDerivSuperlevelIcc_subset_real (R : ℂ[X]) (α : ℝ) :
    logDerivSuperlevelIcc R α ⊆ logDerivSuperlevelReal R α := Set.inter_subset_right

/-- Antitonicity of `R.logDerivSuperlevelIcc α` in the threshold parameter `α`. -/
theorem logDerivSuperlevelIcc_anti {R : ℂ[X]} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    logDerivSuperlevelIcc R α₂ ⊆ logDerivSuperlevelIcc R α₁ :=
  Set.inter_subset_inter_right _ (logDerivSuperlevelReal_anti hα)

/-- Borel measurability of `R.logDerivSuperlevelIcc α`. -/
theorem measurableSet_logDerivSuperlevelIcc (R : ℂ[X]) (α : ℝ) :
    MeasurableSet (logDerivSuperlevelIcc R α) :=
  measurableSet_Icc.inter (measurableSet_logDerivSuperlevelReal R α)

end SuperlevelIcc

/-! ### Complex-Analytic Superlevel Bound for Upper-Half-Plane Multisets -/

section UpperHalfPlaneBound

private def cayleyUpper (β : ℝ) (ζ : ℂ) : ℂ :=
  ((β : ℂ) + ζ) / ((β : ℂ) - ζ)

private def booleAux (β : ℝ) (ζ : ℂ) : ℂ :=
  (((-(2 / Real.pi) : ℝ) : ℂ) * Complex.I) * Complex.log (cayleyUpper β ζ)

private lemma sub_ne_zero_of_im_pos (β : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    (β : ℂ) - ζ ≠ 0 := fun h ↦ by
  have him : ((β : ℂ) - ζ).im = 0 := by rw [h, Complex.zero_im]
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
  exact hζ.ne' him

private lemma cayleyUpper_re (β : ℝ) (ζ : ℂ) :
    (cayleyUpper β ζ).re = (β ^ 2 - Complex.normSq ζ) / Complex.normSq ((β : ℂ) - ζ) := by
  simp only [cayleyUpper, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, zero_sub,
    Complex.normSq_apply, sq]
  ring

private lemma cayleyUpper_im (β : ℝ) (ζ : ℂ) :
    (cayleyUpper β ζ).im = 2 * β * ζ.im / Complex.normSq ((β : ℂ) - ζ) := by
  simp only [cayleyUpper, Complex.div_im, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, zero_sub,
    Complex.normSq_apply]
  ring

private lemma cayleyUpper_im_pos {β : ℝ} (hβ : 0 < β) {ζ : ℂ} (hζ : 0 < ζ.im) :
    0 < (cayleyUpper β ζ).im := by
  rw [cayleyUpper_im]
  exact div_pos (by positivity) (Complex.normSq_pos.mpr (sub_ne_zero_of_im_pos β hζ))

private lemma cayleyUpper_mem_slitPlane {β : ℝ} (hβ : 0 < β) {ζ : ℂ} (hζ : 0 < ζ.im) :
    cayleyUpper β ζ ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (cayleyUpper_im_pos hβ hζ).ne')

private lemma differentiableAt_booleAux {β : ℝ} (hβ : 0 < β) {ζ : ℂ} (hζ : 0 < ζ.im) :
    DifferentiableAt ℂ (booleAux β) ζ := by
  have hcay : DifferentiableAt ℂ (cayleyUpper β) ζ :=
    ((differentiableAt_const (β : ℂ)).add differentiableAt_id).div
      ((differentiableAt_const (β : ℂ)).sub differentiableAt_id) (sub_ne_zero_of_im_pos β hζ)
  exact (differentiableAt_const _).mul (hcay.clog (cayleyUpper_mem_slitPlane hβ hζ))

private lemma booleAux_re (β : ℝ) (ζ : ℂ) :
    (booleAux β ζ).re = (2 / Real.pi) * (cayleyUpper β ζ).arg := by
  simp only [booleAux, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, Complex.log_im]
  ring

private lemma booleAux_re_nonneg {β : ℝ} (hβ : 0 < β) {ζ : ℂ} (hζ : 0 < ζ.im) :
    0 ≤ (booleAux β ζ).re := by
  rw [booleAux_re]
  exact mul_nonneg (by positivity) (Complex.arg_nonneg_iff.mpr (cayleyUpper_im_pos hβ hζ).le)

private lemma one_le_booleAux_re {β : ℝ} (hβ : 0 < β) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hnorm : β ≤ ‖ζ‖) : 1 ≤ (booleAux β ζ).re := by
  set w : ℂ := cayleyUpper β ζ
  have hw_im : 0 < w.im := cayleyUpper_im_pos hβ hζ
  have hnsq : β ^ 2 ≤ Complex.normSq ζ := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ hβ.le hnorm 2
  have hw_re : w.re ≤ 0 := by
    rw [cayleyUpper_re]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hdiv_le : w.re / ‖w‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw_re (norm_nonneg w)
  have harg : Real.pi / 2 ≤ w.arg := by
    rw [Complex.arg_of_im_pos hw_im]
    exact Real.pi_div_two_le_arccos.mpr hdiv_le
  rw [booleAux_re]
  have hpi : 0 < Real.pi := Real.pi_pos
  calc
    (1 : ℝ) = (2 / Real.pi) * (Real.pi / 2) := by field_simp [hpi.ne']
    _ ≤ (2 / Real.pi) * w.arg := mul_le_mul_of_nonneg_left harg (by positivity)

private lemma booleAux_zero {β : ℝ} (hβ : 0 < β) : booleAux β 0 = 0 := by
  have hne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  simp [booleAux, cayleyUpper, div_self hne]

private lemma hasDerivAt_booleAux_zero {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (booleAux β) (((-(4 / (Real.pi * β)) : ℝ) : ℂ) * Complex.I) 0 := by
  have hne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hcay0 : cayleyUpper β 0 = 1 := by simp [cayleyUpper, div_self hne]
  have hcay : HasDerivAt (cayleyUpper β) (2 / (β : ℂ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).const_add (β : ℂ)).div
      ((hasDerivAt_id (0 : ℂ)).const_sub (β : ℂ)) (by simpa using hne)
    refine h1.congr_deriv ?_
    dsimp only [id]
    field_simp [hne]
    ring
  have hlog : HasDerivAt (fun ζ ↦ Complex.log (cayleyUpper β ζ)) (2 / (β : ℂ)) 0 := by
    have h2 := hcay.clog (by rw [hcay0]; exact Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))
    simpa [hcay0] using h2
  have hmul : HasDerivAt (booleAux β)
      ((((-(2 / Real.pi) : ℝ) : ℂ) * Complex.I) * (2 / (β : ℂ))) 0 :=
    hlog.const_mul (((-(2 / Real.pi) : ℝ) : ℂ) * Complex.I)
  refine hmul.congr_deriv ?_
  push_cast
  field_simp [hne, hpi]
  ring

private def booleSlope (β : ℝ) (ζ : ℂ) : ℂ :=
  if ζ = 0 then ((-(4 / (Real.pi * β)) : ℝ) : ℂ) * Complex.I else booleAux β ζ / ζ

private lemma booleAux_eq_mul_booleSlope {β : ℝ} (hβ : 0 < β) (ζ : ℂ) :
    booleAux β ζ = ζ * booleSlope β ζ := by
  by_cases hζ : ζ = 0
  · subst hζ; simp [booleAux_zero hβ]
  · simp [booleSlope, hζ, mul_div_cancel₀ _ hζ]

private lemma continuousAt_booleSlope_zero {β : ℝ} (hβ : 0 < β) :
    ContinuousAt (booleSlope β) 0 := by
  have hslope := (hasDerivAt_booleAux_zero hβ).tendsto_slope_zero
  have hslope' : Filter.Tendsto (booleSlope β) (nhdsWithin 0 {0}ᶜ) (nhds (booleSlope β 0)) := by
    simp only [booleSlope, ↓reduceIte]
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have hζ0 : ζ ≠ 0 := hζ
    simp only [booleSlope, hζ0, ↓reduceIte, zero_add, booleAux_zero hβ, sub_zero, smul_eq_mul,
      div_eq_mul_inv]
    ring
  rw [ContinuousAt]
  intro A hA
  have hmem := hslope' hA
  rw [Filter.mem_map, mem_nhdsWithin] at hmem
  obtain ⟨U, hU_open, h0U, hU_sub⟩ := hmem
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hU_open.mem_nhds h0U) fun ζ hζU ↦ ?_
  by_cases hζ0 : ζ = 0
  · subst hζ0; exact Set.mem_preimage.mpr (mem_of_mem_nhds hA)
  · exact hU_sub ⟨hζU, hζ0⟩

private def multisetLogDeriv (s : Multiset ℂ) (z : ℂ) : ℂ :=
  (s.map fun w ↦ (z - w)⁻¹).sum

private lemma multisetLogDeriv_zero (z : ℂ) : multisetLogDeriv 0 z = 0 := by
  simp [multisetLogDeriv]

private lemma multisetLogDeriv_cons (w : ℂ) (s : Multiset ℂ) (z : ℂ) :
    multisetLogDeriv (w ::ₘ s) z = (z - w)⁻¹ + multisetLogDeriv s z := by
  simp [multisetLogDeriv]

private lemma multisetLogDeriv_add (s t : Multiset ℂ) (z : ℂ) :
    multisetLogDeriv (s + t) z = multisetLogDeriv s z + multisetLogDeriv t z := by
  simp [multisetLogDeriv]

private lemma inv_sub_im_pos_of_lt {w z : ℂ} (h : z.im < w.im) : 0 < ((z - w)⁻¹).im := by
  have hne : z - w ≠ 0 := fun h0 ↦ h.ne (by simp [sub_eq_zero.mp h0])
  rw [Complex.inv_im, Complex.sub_im, neg_sub]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr hne)

private lemma multisetLogDeriv_im_nonneg {s : Multiset ℂ} {z : ℂ} (hs : ∀ w ∈ s, z.im < w.im) :
    0 ≤ (multisetLogDeriv s z).im := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetLogDeriv_zero]
  | cons a t ih =>
    rw [multisetLogDeriv_cons, Complex.add_im]
    exact add_nonneg (inv_sub_im_pos_of_lt (hs a (Multiset.mem_cons_self a t))).le
      (ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))

private lemma multisetLogDeriv_im_pos {s : Multiset ℂ} (hs0 : s ≠ 0) {z : ℂ}
    (hs : ∀ w ∈ s, z.im < w.im) : 0 < (multisetLogDeriv s z).im := by
  obtain ⟨w₀, hw₀⟩ := Multiset.exists_mem_of_ne_zero hs0
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hw₀
  rw [multisetLogDeriv_cons, Complex.add_im]
  exact add_pos_of_pos_of_nonneg
    (inv_sub_im_pos_of_lt (hs w₀ (Multiset.mem_cons_self w₀ t)))
    (multisetLogDeriv_im_nonneg fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))

private lemma differentiableAt_multisetLogDeriv {s : Multiset ℂ} {z : ℂ}
    (hs : ∀ w ∈ s, z ≠ w) : DifferentiableAt ℂ (multisetLogDeriv s) z := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : multisetLogDeriv 0 = fun _ ↦ (0 : ℂ) := by ext; exact multisetLogDeriv_zero _
    rw [h0]
    exact differentiableAt_const 0
  | cons a t ih =>
    have hc : multisetLogDeriv (a ::ₘ t) = fun u ↦ (u - a)⁻¹ + multisetLogDeriv t u := by
      ext u; exact multisetLogDeriv_cons a t u
    rw [hc]
    have hne : z - a ≠ 0 := sub_ne_zero.mpr (hs a (Multiset.mem_cons_self a t))
    exact ((differentiableAt_id.sub (differentiableAt_const a)).inv hne).add
      (ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))

private lemma continuousAt_multisetLogDeriv {s : Multiset ℂ} {z : ℂ}
    (hs : ∀ w ∈ s, z ≠ w) : ContinuousAt (multisetLogDeriv s) z :=
  (differentiableAt_multisetLogDeriv hs).continuousAt

private lemma measurable_multisetLogDeriv_ofReal (s : Multiset ℂ) :
    Measurable (fun x : ℝ ↦ multisetLogDeriv s (x : ℂ)) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp_rw [multisetLogDeriv_zero]
    exact measurable_const
  | cons a t ih =>
    simp_rw [multisetLogDeriv_cons]
    exact ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).add ih

private lemma tendsto_inv_sub_cobounded (w : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ (z - w)⁻¹) (Filter.comap norm Filter.atTop) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Filter.Tendsto (fun z : ℂ ↦ 2 * ‖z‖⁻¹) (Filter.comap norm Filter.atTop)
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ 2 * r⁻¹) Filter.atTop (nhds (2 * 0)) :=
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
    rw [mul_zero] at h1
    exact h1.comp (Filter.tendsto_comap (f := (norm : ℂ → ℝ)))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (2 * ‖w‖ + 1)] with r hr z hz
  subst hz
  have hdiff : ‖z‖ / 2 ≤ ‖z - w‖ := by
    have htri := norm_sub_norm_le z w
    linarith [norm_nonneg w]
  have hz_pos : 0 < ‖z‖ / 2 := by linarith [norm_nonneg w]
  rw [norm_inv]
  exact (inv_anti₀ hz_pos hdiff).trans_eq (by ring)

private lemma tendsto_mul_inv_sub_cobounded (w : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ z * (z - w)⁻¹) (Filter.comap norm Filter.atTop) (nhds 1) := by
  have hlim : Filter.Tendsto (fun z : ℂ ↦ 1 + w * (z - w)⁻¹)
      (Filter.comap norm Filter.atTop) (nhds (1 + w * 0)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).add
      ((tendsto_const_nhds (x := w)).mul (tendsto_inv_sub_cobounded w))
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (‖w‖ + 1)] with r hr z hz
  subst hz
  have hne : z - w ≠ 0 := fun h0 ↦ by
    have heq : z = w := sub_eq_zero.mp h0
    subst heq; linarith
  calc
    1 + w * (z - w)⁻¹ = ((z - w) + w) * (z - w)⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hne]
    _ = z * (z - w)⁻¹ := by ring

private lemma tendsto_multisetLogDeriv_cobounded (s : Multiset ℂ) :
    Filter.Tendsto (multisetLogDeriv s) (Filter.comap norm Filter.atTop) (nhds 0) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : multisetLogDeriv 0 = fun _ ↦ 0 := by
      ext z; exact multisetLogDeriv_zero z
    rw [h0]
    exact tendsto_const_nhds
  | cons a t ih =>
    have h := (tendsto_inv_sub_cobounded a).add ih
    rw [add_zero] at h
    exact h.congr fun z ↦ (multisetLogDeriv_cons a t z).symm

private lemma tendsto_mul_multisetLogDeriv_cobounded (s : Multiset ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ z * multisetLogDeriv s z)
      (Filter.comap norm Filter.atTop) (nhds (s.card : ℂ)) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : (fun z : ℂ ↦ z * multisetLogDeriv 0 z) = fun _ ↦ 0 := by
      ext z; rw [multisetLogDeriv_zero, mul_zero]
    rw [h0, Multiset.card_zero, Nat.cast_zero]
    exact tendsto_const_nhds
  | cons a t ih =>
    have h := (tendsto_mul_inv_sub_cobounded a).add ih
    have hcast : ((a ::ₘ t).card : ℂ) = 1 + (t.card : ℂ) := by
      rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]
    rw [hcast]
    exact h.congr fun z ↦ by rw [multisetLogDeriv_cons, mul_add]

private lemma tendsto_mul_booleAux_multisetLogDeriv_cobounded (s : Multiset ℂ) {β : ℝ}
    (hβ : 0 < β) :
    Filter.Tendsto (fun z : ℂ ↦ z * booleAux β (multisetLogDeriv s z))
      (Filter.comap norm Filter.atTop)
      (nhds (((-(4 * (s.card : ℝ) / (Real.pi * β)) : ℝ) : ℂ) * Complex.I)) := by
  have h1 := tendsto_mul_multisetLogDeriv_cobounded s
  have h2 := (continuousAt_booleSlope_zero hβ).tendsto.comp
    (tendsto_multisetLogDeriv_cobounded s)
  have hprod := h1.mul h2
  have htarget : (s.card : ℂ) * booleSlope β 0 =
      ((-(4 * (s.card : ℝ) / (Real.pi * β)) : ℝ) : ℂ) * Complex.I := by
    simp only [booleSlope, ↓reduceIte]
    push_cast
    ring
  rw [htarget] at hprod
  exact hprod.congr fun z ↦ by
    dsimp [Function.comp]
    rw [booleAux_eq_mul_booleSlope hβ (multisetLogDeriv s z)]
    ring

private lemma integral_div_sq_add_sq {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    ∫ t in a..b, R / (R ^ 2 + t ^ 2) = Real.arctan (b / R) - Real.arctan (a / R) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ Real.arctan (u / R)) (R / (R ^ 2 + t ^ 2)) t := fun t _ ↦ by
    have hd := (Real.hasDerivAt_arctan (t / R)).comp t ((hasDerivAt_id t).div_const R)
    refine hd.congr_deriv ?_
    field_simp [hR.ne']
  have hcont : Continuous (fun t : ℝ ↦ R / (R ^ 2 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun t ↦ by positivity
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)

private lemma model_bottom_re (K R x : ℝ) :
    ((((-K : ℝ) : ℂ) * Complex.I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)).re =
      K * (R / (R ^ 2 + x ^ 2)) := by
  simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.normSq_apply, mul_zero, sub_zero, add_zero, zero_add, mul_one, sq]
  ring

private lemma model_right_re (K R y : ℝ) :
    (Complex.I * ((((-K : ℝ) : ℂ) * Complex.I) / ((R : ℂ) + (y : ℂ) * Complex.I))).re =
      K * (R / (R ^ 2 + y ^ 2)) := by
  have hI : Complex.I * ((((-K : ℝ) : ℂ) * Complex.I) / ((R : ℂ) + (y : ℂ) * Complex.I)) =
      (K : ℂ) / ((R : ℂ) + (y : ℂ) * Complex.I) := by
    rw [← mul_div_assoc]
    congr 1
    calc
      Complex.I * (((-K : ℝ) : ℂ) * Complex.I)
          = -((K : ℂ) * (Complex.I * Complex.I)) := by push_cast; ring
      _ = (K : ℂ) := by simp
  rw [hI]
  simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.normSq_apply, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, sq]
  ring

private lemma model_left_re (K R y : ℝ) :
    -(Complex.I * ((((-K : ℝ) : ℂ) * Complex.I) / (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))).re =
      K * (R / (R ^ 2 + y ^ 2)) := by
  have h := model_right_re K (-R) y
  have hsq : (-R) ^ 2 = R ^ 2 := by ring
  rw [hsq] at h
  linarith [show K * (-R / (R ^ 2 + y ^ 2)) = -(K * (R / (R ^ 2 + y ^ 2))) by ring]

private lemma integral_model_horiz (K : ℝ) {R : ℝ} (hR : 0 < R) (η : ℝ) :
    ∫ x : ℝ in (-R)..R, (K * (R / (R ^ 2 + x ^ 2)) + η / R) =
      K * (Real.pi / 2) + 2 * η := by
  have hcont1 : Continuous (fun x : ℝ ↦ K * (R / (R ^ 2 + x ^ 2))) :=
    continuous_const.mul (Continuous.div continuous_const
      (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity)
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable (-R) R)
      (continuous_const.intervalIntegrable (-R) R),
    intervalIntegral.integral_const_mul, integral_div_sq_add_sq hR (-R) R,
    intervalIntegral.integral_const, smul_eq_mul, div_self hR.ne', neg_div, div_self hR.ne',
    Real.arctan_neg, Real.arctan_one]
  field_simp [hR.ne']
  ring

private lemma integral_model_vert (K : ℝ) {R : ℝ} (hR : 0 < R) (η : ℝ) :
    ∫ y : ℝ in (-R)..0, (K * (R / (R ^ 2 + y ^ 2)) + η / R) =
      K * (Real.pi / 4) + η := by
  have hcont1 : Continuous (fun y : ℝ ↦ K * (R / (R ^ 2 + y ^ 2))) :=
    continuous_const.mul (Continuous.div continuous_const
      (continuous_const.add (continuous_pow 2)) fun y ↦ by positivity)
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable (-R) 0)
      (continuous_const.intervalIntegrable (-R) 0),
    intervalIntegral.integral_const_mul, integral_div_sq_add_sq hR (-R) 0,
    intervalIntegral.integral_const, smul_eq_mul, zero_div, Real.arctan_zero, neg_div,
    div_self hR.ne', Real.arctan_neg, Real.arctan_one]
  field_simp [hR.ne']
  ring

private lemma differentiableAt_booleAux_multisetLogDeriv {s : Multiset ℂ} (hs0 : s ≠ 0)
    (hs : ∀ w ∈ s, 0 < w.im) {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : z.im ≤ 0) :
    DifferentiableAt ℂ (fun u ↦ booleAux β (multisetLogDeriv s u)) z := by
  have hw_lt : ∀ w ∈ s, z.im < w.im := fun w hw ↦ lt_of_le_of_lt hz (hs w hw)
  have hw_ne : ∀ w ∈ s, z ≠ w := fun w hw hzw ↦ (hw_lt w hw).ne (by rw [hzw])
  exact (differentiableAt_booleAux hβ (multisetLogDeriv_im_pos hs0 hw_lt)).comp z
    (differentiableAt_multisetLogDeriv hw_ne)

private lemma continuous_booleAux_multisetLogDeriv_ofReal {s : Multiset ℂ} (hs0 : s ≠ 0)
    (hs : ∀ w ∈ s, 0 < w.im) {β : ℝ} (hβ : 0 < β) :
    Continuous (fun x : ℝ ↦ booleAux β (multisetLogDeriv s (x : ℂ))) :=
  continuous_iff_continuousAt.mpr fun x : ℝ ↦
    (differentiableAt_booleAux_multisetLogDeriv hs0 hs hβ
      (Complex.ofReal_im x).le).continuousAt.comp
      (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt

private lemma integral_booleAux_rect_le {s : Multiset ℂ} (hs0 : s ≠ 0)
    (hs : ∀ w ∈ s, 0 < w.im) {β R η : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (happrox : ∀ z : ℂ, R ≤ ‖z‖ →
      ‖booleAux β (multisetLogDeriv s z) -
        (((-(4 * (s.card : ℝ) / (Real.pi * β)) : ℝ) : ℂ) * Complex.I) / z‖ ≤ η / R) :
    ∫ x in (-R)..R, (booleAux β (multisetLogDeriv s (x : ℂ))).re ≤
      4 * (s.card : ℝ) / β + 4 * η := by
  set H : ℂ → ℂ := fun z ↦ booleAux β (multisetLogDeriv s z)
  set K : ℝ := 4 * (s.card : ℝ) / (Real.pi * β)
  let H₀ : ℂ → ℂ := fun z ↦ (((-K : ℝ) : ℂ) * Complex.I) / z
  let z₁ : ℂ := ⟨-R, -R⟩
  let z₂ : ℂ := ⟨R, 0⟩
  have hrect_diff : DifferentiableOn ℂ H
      (Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im) := by
    intro z hz
    have him_mem : z.im ∈ Set.uIcc (-R) (0 : ℝ) := hz.2
    rw [Set.uIcc_of_le (by linarith)] at him_mem
    exact (differentiableAt_booleAux_multisetLogDeriv hs0 hs hβ him_mem.2).differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z₁ z₂ hrect_diff
  simp only [z₁, z₂] at hcauchy
  have htop_c : ∫ x : ℝ in (-R)..R, H (x : ℂ) =
      (∫ x : ℝ in (-R)..R, H ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) +
        (∫ y : ℝ in (-R)..0, Complex.I * H ((R : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ in (-R)..0, Complex.I * H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcauchy
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hsmul1 : Complex.I • ∫ y : ℝ in (-R)..0, H ((R : ℂ) + (y : ℂ) * Complex.I) =
        Complex.I * ∫ y : ℝ in (-R)..0, H ((R : ℂ) + (y : ℂ) * Complex.I) := smul_eq_mul _ _
    have hsmul2 : Complex.I • ∫ y : ℝ in (-R)..0, H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        Complex.I * ∫ y : ℝ in (-R)..0, H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      smul_eq_mul _ _
    rw [hsmul1, hsmul2] at hcauchy
    linear_combination -hcauchy
  have hcont_top : Continuous (fun x : ℝ ↦ H (x : ℂ)) :=
    continuous_booleAux_multisetLogDeriv_ofReal hs0 hs hβ
  have hcont_bot : Continuous (fun x : ℝ ↦ H ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun x : ℝ ↦ by
      have him : ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I).im ≤ 0 := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, zero_add, Complex.ofReal_re]
        linarith
      exact (differentiableAt_booleAux_multisetLogDeriv hs0 hs hβ him).continuousAt.comp
        (f := fun t : ℝ ↦ (t : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
        (Complex.continuous_ofReal.add continuous_const).continuousAt
  have hcont_vert : ∀ c : ℝ, ContinuousOn
      (fun y : ℝ ↦ Complex.I * H ((c : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-R) 0) := fun c ↦ by
    rw [Set.uIcc_of_le (by linarith)]
    intro y hy
    have hy_im : ((c : ℂ) + (y : ℂ) * Complex.I).im ≤ 0 := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, Complex.ofReal_re, add_zero]
      exact hy.2
    have hcont_at : ContinuousAt (fun t : ℝ ↦ Complex.I * H ((c : ℂ) + (t : ℂ) * Complex.I)) y :=
      continuousAt_const.mul <|
        (differentiableAt_booleAux_multisetLogDeriv hs0 hs hβ hy_im).continuousAt.comp
          (f := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    exact hcont_at.continuousWithinAt
  have htop_re : ∫ x : ℝ in (-R)..R, (H (x : ℂ)).re =
      (∫ x : ℝ in (-R)..R, (H ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)).re) +
        (∫ y : ℝ in (-R)..0, (Complex.I * H ((R : ℂ) + (y : ℂ) * Complex.I)).re) +
        (∫ y : ℝ in (-R)..0, -(Complex.I * H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re) := by
    have hre := congrArg Complex.re htop_c
    simp only [Complex.sub_re, Complex.add_re] at hre
    have hr1 : (∫ x : ℝ in (-R)..R, H (x : ℂ)).re = ∫ x : ℝ in (-R)..R, (H (x : ℂ)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hcont_top.intervalIntegrable (-R) R)).symm
    have hr2 : (∫ x : ℝ in (-R)..R, H ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)).re =
        ∫ x : ℝ in (-R)..R, (H ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hcont_bot.intervalIntegrable (-R) R)).symm
    have hr3 : (∫ y : ℝ in (-R)..0, Complex.I * H ((R : ℂ) + (y : ℂ) * Complex.I)).re =
        ∫ y : ℝ in (-R)..0, (Complex.I * H ((R : ℂ) + (y : ℂ) * Complex.I)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hcont_vert R).intervalIntegrable).symm
    have hr4 : (∫ y : ℝ in (-R)..0, Complex.I * H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re =
        ∫ y : ℝ in (-R)..0, (Complex.I * H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hcont_vert (-R)).intervalIntegrable).symm
    rw [hr1, hr2, hr3, hr4] at hre
    rw [intervalIntegral.integral_neg]
    linarith
  have hmodel_cont : Continuous (fun t : ℝ ↦ K * (R / (R ^ 2 + t ^ 2)) + η / R) :=
    (continuous_const.mul (Continuous.div (f := fun _ : ℝ ↦ R) (g := fun t : ℝ ↦ R ^ 2 + t ^ 2)
      continuous_const (continuous_const.add (continuous_pow 2))
      fun t ↦ by positivity)).add continuous_const
  have hbot_le : ∫ x : ℝ in (-R)..R, (H ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)).re ≤
      K * (Real.pi / 2) + 2 * η :=
    (intervalIntegral.integral_mono_on (by linarith)
      ((Complex.continuous_re.comp hcont_bot).intervalIntegrable (-R) R)
      (hmodel_cont.intervalIntegrable (-R) R) fun x _ ↦ by
        dsimp only [Function.comp_apply]
        set z : ℂ := (x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
        have hz_norm : R ≤ ‖z‖ := by
          have him : z.im = -R := by simp [z]
          exact (by rw [him, abs_neg, abs_of_pos hR] : R = |z.im|).trans_le
            (Complex.abs_im_le_norm z)
        have herr : (H z - H₀ z).re ≤ η / R :=
          (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (happrox z hz_norm))
        have hmod : (H₀ z).re = K * (R / (R ^ 2 + x ^ 2)) := model_bottom_re K R x
        linarith [show (H z - H₀ z).re = (H z).re - (H₀ z).re from Complex.sub_re _ _]).trans_eq
      (integral_model_horiz K hR η)
  have hright_le : ∫ y : ℝ in (-R)..0, (Complex.I * H ((R : ℂ) + (y : ℂ) * Complex.I)).re ≤
      K * (Real.pi / 4) + η :=
    (intervalIntegral.integral_mono_on (by linarith)
      (Complex.continuous_re.comp_continuousOn (hcont_vert R)).intervalIntegrable
      (hmodel_cont.intervalIntegrable (-R) 0) fun y _ ↦ by
        dsimp only [Function.comp_apply]
        set z : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
        have hz_norm : R ≤ ‖z‖ := by
          have hre : z.re = R := by simp [z]
          exact (by rw [hre, abs_of_pos hR] : R = |z.re|).trans_le (Complex.abs_re_le_norm z)
        have herr : (Complex.I * (H z - H₀ z)).re ≤ η / R :=
          (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
            (by rw [norm_mul, Complex.norm_I, one_mul]; exact happrox z hz_norm))
        have hmod : (Complex.I * H₀ z).re = K * (R / (R ^ 2 + y ^ 2)) := model_right_re K R y
        have hsub : (Complex.I * (H z - H₀ z)).re =
            (Complex.I * H z).re - (Complex.I * H₀ z).re := by rw [mul_sub, Complex.sub_re]
        linarith).trans_eq (integral_model_vert K hR η)
  have hleft_le : ∫ y : ℝ in (-R)..0, -(Complex.I * H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re ≤
      K * (Real.pi / 4) + η :=
    (intervalIntegral.integral_mono_on (by linarith)
      (Complex.continuous_re.comp_continuousOn (hcont_vert (-R))).neg.intervalIntegrable
      (hmodel_cont.intervalIntegrable (-R) 0) fun y _ ↦ by
        dsimp only [Function.comp_apply, Pi.neg_apply]
        set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hz_norm : R ≤ ‖z‖ := by
          have hre : z.re = -R := by simp [z]
          exact (by rw [hre, abs_neg, abs_of_pos hR] : R = |z.re|).trans_le
            (Complex.abs_re_le_norm z)
        have herr : (-(Complex.I * (H z - H₀ z))).re ≤ η / R :=
          (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
            (by rw [norm_neg, norm_mul, Complex.norm_I, one_mul]; exact happrox z hz_norm))
        have hmod : -(Complex.I * H₀ z).re = K * (R / (R ^ 2 + y ^ 2)) := model_left_re K R y
        have hsub : (-(Complex.I * (H z - H₀ z))).re =
            -(Complex.I * H z).re - (-(Complex.I * H₀ z).re) := by
          rw [mul_sub, Complex.neg_re, Complex.sub_re]; ring
        linarith).trans_eq (integral_model_vert K hR η)
  have hKpi : K * (Real.pi / 2) + K * (Real.pi / 4) + K * (Real.pi / 4) =
      4 * (s.card : ℝ) / β := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp [K]
    field_simp [hpi, hβ.ne']
    ring
  rw [htop_re]
  linarith

private lemma integral_booleAux_multisetLogDeriv_le {s : Multiset ℂ} (hs0 : s ≠ 0)
    (hs : ∀ w ∈ s, 0 < w.im) {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) :
    ∫ x in (-M)..M, (booleAux β (multisetLogDeriv s (x : ℂ))).re ≤
      4 * (s.card : ℝ) / β := by
  by_contra! hlt
  set η : ℝ := ((∫ x in (-M)..M, (booleAux β (multisetLogDeriv s (x : ℂ))).re) -
    4 * (s.card : ℝ) / β) / 8
  have hη : 0 < η := by dsimp [η]; linarith
  set c₀ : ℂ := (((-(4 * (s.card : ℝ) / (Real.pi * β)) : ℝ) : ℂ) * Complex.I)
  have htend := (Metric.tendsto_nhds.mp
    (tendsto_mul_booleAux_multisetLogDeriv_cobounded s hβ)) η hη
  rw [Filter.eventually_comap] at htend
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp htend
  set R : ℝ := max (max M 1) R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans (le_max_left _ R₀))
  have hMR : M ≤ R := (le_max_left M 1).trans (le_max_left _ R₀)
  have hR₀R : R₀ ≤ R := le_max_right _ R₀
  have happrox : ∀ z : ℂ, R ≤ ‖z‖ →
      ‖booleAux β (multisetLogDeriv s z) - c₀ / z‖ ≤ η / R := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR_pos hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hdist : ‖z * booleAux β (multisetLogDeriv s z) - c₀‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (hR₀ ‖z‖ (hR₀R.trans hz) z rfl).le
    have hdiv : booleAux β (multisetLogDeriv s z) - c₀ / z =
        (z * booleAux β (multisetLogDeriv s z) - c₀) / z := by field_simp [hz0]
    rw [hdiv, norm_div]
    exact (div_le_div_of_nonneg_right hdist hz_pos.le).trans
      (div_le_div_of_nonneg_left hη.le hR_pos hz)
  have hcont_re : Continuous (fun x : ℝ ↦ (booleAux β (multisetLogDeriv s (x : ℂ))).re) :=
    Complex.continuous_re.comp (continuous_booleAux_multisetLogDeriv_ofReal hs0 hs hβ)
  have hnonneg : ∀ x : ℝ, 0 ≤ (booleAux β (multisetLogDeriv s (x : ℂ))).re := fun x ↦
    booleAux_re_nonneg hβ (multisetLogDeriv_im_pos hs0 fun w hw ↦ by simpa using hs w hw)
  have hmono : ∫ x in (-M)..M, (booleAux β (multisetLogDeriv s (x : ℂ))).re ≤
      ∫ x in (-R)..R, (booleAux β (multisetLogDeriv s (x : ℂ))).re :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hMR
      (Filter.Eventually.of_forall hnonneg) (hcont_re.intervalIntegrable (-R) R)
  have hrect := integral_booleAux_rect_le hs0 hs hβ hR_pos happrox
  have hη_def : η = ((∫ x in (-M)..M, (booleAux β (multisetLogDeriv s (x : ℂ))).re) -
      4 * (s.card : ℝ) / β) / 8 := rfl
  linarith

private lemma volume_superlevel_multisetLogDeriv_pos_im_le {s : Multiset ℂ}
    (hs : ∀ w ∈ s, 0 < w.im) {β : ℝ} (hβ : 0 < β) :
    volume {x : ℝ | β ≤ ‖multisetLogDeriv s (x : ℂ)‖} ≤
      ENNReal.ofReal (4 * (s.card : ℝ) / β) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have hemp : {x : ℝ | β ≤ ‖multisetLogDeriv 0 (x : ℂ)‖} = ∅ := by
      ext x; simp [multisetLogDeriv_zero, hβ.not_ge]
    simp [hemp]
  set S : Set ℝ := {x : ℝ | β ≤ ‖multisetLogDeriv s (x : ℂ)‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_multisetLogDeriv_ofReal s).norm
  have hcont_re : Continuous (fun x : ℝ ↦ (booleAux β (multisetLogDeriv s (x : ℂ))).re) :=
    Complex.continuous_re.comp (continuous_booleAux_multisetLogDeriv_ofReal hs0 hs hβ)
  have hnonneg : ∀ x : ℝ, 0 ≤ (booleAux β (multisetLogDeriv s (x : ℂ))).re := fun x ↦
    booleAux_re_nonneg hβ (multisetLogDeriv_im_pos hs0 fun w hw ↦ by simpa using hs w hw)
  let A : ℕ → Set ℝ := fun M ↦ Set.Icc (-(M : ℝ)) (M : ℝ) ∩ S
  have hA_le : ∀ M : ℕ, volume (A M) ≤ ENNReal.ofReal (4 * (s.card : ℝ) / β) := fun M ↦ by
    have hAM_meas : MeasurableSet (A M) := measurableSet_Icc.inter hS_meas
    have hAM_fin : volume (A M) < ⊤ :=
      (measure_mono Set.inter_subset_left).trans_lt (by simp [Real.volume_Icc])
    have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (A M) volume := by
      have : Fact (volume (A M) < ⊤) := ⟨hAM_fin⟩
      exact integrable_const (1 : ℝ)
    have hH_int_Icc : IntegrableOn
        (fun x : ℝ ↦ (booleAux β (multisetLogDeriv s (x : ℂ))).re)
        (Set.Icc (-(M : ℝ)) (M : ℝ)) volume := hcont_re.integrableOn_Icc
    have hpt : ∀ x ∈ A M, 1 ≤ (booleAux β (multisetLogDeriv s (x : ℂ))).re := fun x hx ↦
      one_le_booleAux_re hβ
        (multisetLogDeriv_im_pos hs0 fun w hw ↦ by simpa using hs w hw) hx.2
    have hvol_real : volume.real (A M) ≤ 4 * (s.card : ℝ) / β := by
      calc
        volume.real (A M) = ∫ _ in A M, (1 : ℝ) := by simp
        _ ≤ ∫ x in A M, (booleAux β (multisetLogDeriv s (x : ℂ))).re :=
              setIntegral_mono_on hc_int (hH_int_Icc.mono_set Set.inter_subset_left) hAM_meas hpt
        _ ≤ ∫ x in Set.Icc (-(M : ℝ)) (M : ℝ), (booleAux β (multisetLogDeriv s (x : ℂ))).re :=
              setIntegral_mono_set hH_int_Icc (Filter.Eventually.of_forall hnonneg)
                (Filter.Eventually.of_forall Set.inter_subset_left)
        _ = ∫ x in (-(M : ℝ))..(M : ℝ), (booleAux β (multisetLogDeriv s (x : ℂ))).re := by
              rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) M]),
                integral_Icc_eq_integral_Ioc]
        _ ≤ 4 * (s.card : ℝ) / β :=
              integral_booleAux_multisetLogDeriv_le hs0 hs hβ (Nat.cast_nonneg M)
    rw [← ENNReal.ofReal_toReal hAM_fin.ne]
    exact ENNReal.ofReal_le_ofReal hvol_real
  have hA_mono : Monotone A := fun M₁ M₂ h12 ↦
    Set.inter_subset_inter_left S
      (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h12)) (Nat.cast_le.mpr h12))
  have hA_union : (⋃ M : ℕ, A M) = S := by
    ext x
    simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_ge |x|
    exact ⟨M, abs_le.mp hM, hx⟩
  rw [← hA_union]
  exact le_of_tendsto (tendsto_measure_iUnion_atTop hA_mono) (Filter.Eventually.of_forall hA_le)

private lemma volume_superlevel_multisetLogDeriv_nonneg_im_le {s : Multiset ℂ}
    (hs : ∀ w ∈ s, 0 ≤ w.im) {α : ℝ} (hα : 0 < α) :
    volume {x : ℝ | α ≤ ‖multisetLogDeriv s (x : ℂ)‖} ≤
      ENNReal.ofReal (4 * (s.card : ℝ) / α) := by
  have hfin : {x : ℝ | (x : ℂ) ∈ s}.Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet s.toFinset).subset <| by
      rintro _ ⟨x, hx, rfl⟩; simpa using hx) Complex.ofReal_injective.injOn
  set E : Set ℝ := {x : ℝ | (x : ℂ) ∉ s ∧ α ≤ ‖multisetLogDeriv s (x : ℂ)‖}
  have hE_meas : MeasurableSet E :=
    hfin.measurableSet.compl.inter
      (measurableSet_le measurable_const (measurable_multisetLogDeriv_ofReal s).norm)
  have hE_beta : ∀ β : ℝ, 0 < β → β < α →
      volume E ≤ ENNReal.ofReal (4 * (s.card : ℝ) / β) := fun β hβ hβα ↦ by
    let εSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let sSeq : ℕ → Multiset ℂ := fun n ↦ s.map (fun w ↦ w + Complex.I * (εSeq n : ℂ))
    let ESeq : ℕ → Set ℝ := fun n ↦ {x : ℝ | β ≤ ‖multisetLogDeriv (sSeq n) (x : ℂ)‖}
    have hsSeq_im : ∀ n : ℕ, ∀ w' ∈ sSeq n, 0 < w'.im := fun n w' hw' ↦ by
      rcases Multiset.mem_map.mp hw' with ⟨w, hw, rfl⟩
      have hε : 0 < εSeq n := by dsimp [εSeq]; positivity
      have hw0 := hs w hw
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      linarith
    have hESeq_meas : ∀ n : ℕ, MeasurableSet (ESeq n) := fun n ↦
      measurableSet_le measurable_const (measurable_multisetLogDeriv_ofReal (sSeq n)).norm
    have hshift_eq : ∀ (n : ℕ) (x : ℝ),
        multisetLogDeriv (sSeq n) (x : ℂ) =
          multisetLogDeriv s ((x : ℂ) - Complex.I * (εSeq n : ℂ)) := fun n x ↦ by
      simp only [sSeq, multisetLogDeriv, Multiset.map_map, Function.comp_def]
      congr 2
      ext w
      congr 1
      ring
    have hε_lim : Filter.Tendsto (fun n : ℕ ↦ (εSeq n : ℂ)) Filter.atTop (nhds 0) := by
      have hr : Filter.Tendsto εSeq Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).comp hr
    have hpt : ∀ x : ℝ, E.indicator (1 : ℝ → ℝ≥0∞) x ≤
        Filter.liminf (fun n ↦ (ESeq n).indicator (1 : ℝ → ℝ≥0∞) x) Filter.atTop := fun x ↦ by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        have hw_ne : ∀ w ∈ s, (x : ℂ) ≠ w := fun w hw hxeq ↦ hx.1 (hxeq ▸ hw)
        have hz_lim : Filter.Tendsto (fun n : ℕ ↦ (x : ℂ) - Complex.I * (εSeq n : ℂ))
            Filter.atTop (nhds (x : ℂ)) := by
          rw [show nhds (x : ℂ) = nhds ((x : ℂ) - Complex.I * 0) by simp]
          exact (tendsto_const_nhds (x := (x : ℂ))).sub
            ((tendsto_const_nhds (x := Complex.I)).mul hε_lim)
        have hnorm_lim : Filter.Tendsto (fun n : ℕ ↦ ‖multisetLogDeriv (sSeq n) (x : ℂ)‖)
            Filter.atTop (nhds ‖multisetLogDeriv s (x : ℂ)‖) := by
          simp_rw [hshift_eq]
          exact ((continuousAt_multisetLogDeriv hw_ne).norm.tendsto).comp hz_lim
        have hev : ∀ᶠ n in Filter.atTop, β < ‖multisetLogDeriv (sSeq n) (x : ℂ)‖ :=
          hnorm_lim.eventually (lt_mem_nhds (hβα.trans_le hx.2))
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hev] with n hn
        have hxn : x ∈ ESeq n := hn.le
        rw [Set.indicator_of_mem hxn, Pi.one_apply]
      · simp [hx]
    have hmeas_ind : ∀ n : ℕ, Measurable ((ESeq n).indicator (1 : ℝ → ℝ≥0∞)) := fun n ↦
      measurable_const.indicator (hESeq_meas n)
    calc
      volume E = ∫⁻ x, E.indicator (1 : ℝ → ℝ≥0∞) x ∂volume :=
            (lintegral_indicator_one hE_meas).symm
      _ ≤ ∫⁻ x, Filter.liminf (fun n ↦ (ESeq n).indicator (1 : ℝ → ℝ≥0∞) x) Filter.atTop ∂volume :=
            lintegral_mono hpt
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ x, (ESeq n).indicator (1 : ℝ → ℝ≥0∞) x ∂volume) Filter.atTop :=
            lintegral_liminf_le hmeas_ind
      _ = Filter.liminf (fun n ↦ volume (ESeq n)) Filter.atTop := by
            congr 1; ext n; exact lintegral_indicator_one (hESeq_meas n)
      _ ≤ ENNReal.ofReal (4 * (s.card : ℝ) / β) := by
            refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
            have hcard : (sSeq n).card = s.card := Multiset.card_map _ s
            simpa [hcard] using volume_superlevel_multisetLogDeriv_pos_im_le (hsSeq_im n) hβ
  let βSeq : ℕ → ℝ := fun m ↦ α * (1 - ((m : ℝ) + 2)⁻¹)
  have hβ_pos : ∀ m : ℕ, 0 < βSeq m := fun m ↦ by
    have hinv : ((m : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact mul_pos hα (by linarith)
  have hβ_lt : ∀ m : ℕ, βSeq m < α := fun m ↦ by
    have hinv : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
    dsimp [βSeq]
    nlinarith
  have hβ_lim : Filter.Tendsto βSeq Filter.atTop (nhds α) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have h1 := (tendsto_const_nhds (x := α)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    simpa [βSeq] using h1
  have hrhs_lim : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (4 * (s.card : ℝ) / βSeq m))
      Filter.atTop (nhds (ENNReal.ofReal (4 * (s.card : ℝ) / α))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := 4 * (s.card : ℝ))).div hβ_lim hα.ne')
  have hE_le : volume E ≤ ENNReal.ofReal (4 * (s.card : ℝ) / α) :=
    ge_of_tendsto hrhs_lim
      (Filter.Eventually.of_forall fun m ↦ hE_beta (βSeq m) (hβ_pos m) (hβ_lt m))
  have hsub : {x : ℝ | α ≤ ‖multisetLogDeriv s (x : ℂ)‖} ⊆ E ∪ {x : ℝ | (x : ℂ) ∈ s} :=
    fun x hx ↦ by
      by_cases hxs : (x : ℂ) ∈ s
      · exact Or.inr hxs
      · exact Or.inl ⟨hxs, hx⟩
  calc
    volume {x : ℝ | α ≤ ‖multisetLogDeriv s (x : ℂ)‖}
        ≤ volume (E ∪ {x : ℝ | (x : ℂ) ∈ s}) := measure_mono hsub
    _ ≤ volume E + volume {x : ℝ | (x : ℂ) ∈ s} := measure_union_le _ _
    _ = volume E := by rw [hfin.countable.measure_zero volume, add_zero]
    _ ≤ ENNReal.ofReal (4 * (s.card : ℝ) / α) := hE_le

end UpperHalfPlaneBound

/-! ### Weak-`L¹` Measure Bounds for Bounded-Degree Polynomials -/

section WeakL1Bounds

/-- **Boole-type weak-`L¹` superlevel measure bound with constant `8`**: for every polynomial
`R ∈ degreeLE ℂ k` and every `0 < α`,
`volume (R.logDerivSuperlevelReal α) ≤ ENNReal.ofReal (8 * (k : ℝ) / α)`. -/
theorem volume_logDerivSuperlevelReal_le_eight {k : ℕ} {R : ℂ[X]} (hR : R ∈ degreeLE ℂ k)
    {α : ℝ} (hα : 0 < α) :
    volume (logDerivSuperlevelReal R α) ≤ ENNReal.ofReal (8 * (k : ℝ) / α) := by
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  let sPos : Multiset ℂ := R.roots.filter (fun w : ℂ ↦ 0 ≤ w.im)
  let sNeg : Multiset ℂ := R.roots.filter (fun w : ℂ ↦ ¬ 0 ≤ w.im)
  let sNegConj : Multiset ℂ := sNeg.map star
  have hsplit_roots : sPos + sNeg = R.roots := Multiset.filter_add_not _ R.roots
  have hsPos_im : ∀ w ∈ sPos, 0 ≤ w.im := fun w hw ↦ (Multiset.mem_filter.mp hw).2
  have hsNegConj_im : ∀ w' ∈ sNegConj, 0 ≤ w'.im := fun w' hw' ↦ by
    rcases Multiset.mem_map.mp hw' with ⟨w, hw, rfl⟩
    have hw_neg : w.im < 0 := not_le.mp (Multiset.mem_filter.mp hw).2
    simp only [Complex.star_def, Complex.conj_im]
    linarith
  have hconj_norm : ∀ x : ℝ,
      ‖multisetLogDeriv sNeg (x : ℂ)‖ = ‖multisetLogDeriv sNegConj (x : ℂ)‖ := fun x ↦ by
    have hconj_sum : ∀ t : Multiset ℂ,
        multisetLogDeriv (t.map star) (x : ℂ) = star (multisetLogDeriv t (x : ℂ)) := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp [multisetLogDeriv_zero]
      | cons w u ih =>
        rw [Multiset.map_cons, multisetLogDeriv_cons, multisetLogDeriv_cons, star_add, ih,
          star_inv₀, star_sub]
        have hx_star : star (x : ℂ) = (x : ℂ) := by simp
        rw [hx_star]
    rw [show sNegConj = sNeg.map star from rfl, hconj_sum sNeg, norm_star]
  have hsub : logDerivSuperlevelReal R α ⊆
      {x : ℝ | α / 2 ≤ ‖multisetLogDeriv sPos (x : ℂ)‖} ∪
        {x : ℝ | α / 2 ≤ ‖multisetLogDeriv sNegConj (x : ℂ)‖} := fun x hx ↦ by
    have heq : R.derivative.eval (x : ℂ) / R.eval (x : ℂ) =
        multisetLogDeriv sPos (x : ℂ) + multisetLogDeriv sNeg (x : ℂ) := by
      rw [(IsAlgClosed.splits R).eval_derivative_div_eval_of_ne_zero hx.1]
      simp_rw [one_div]
      rw [← multisetLogDeriv_add, hsplit_roots]
      rfl
    have htri : α ≤ ‖multisetLogDeriv sPos (x : ℂ)‖ + ‖multisetLogDeriv sNegConj (x : ℂ)‖ := by
      have h1 := hx.2
      rw [heq] at h1
      exact h1.trans ((norm_add_le _ _).trans_eq (by rw [hconj_norm]))
    by_cases hleft : α / 2 ≤ ‖multisetLogDeriv sPos (x : ℂ)‖
    · exact Or.inl hleft
    · refine Or.inr ?_
      change α / 2 ≤ ‖multisetLogDeriv sNegConj (x : ℂ)‖
      linarith
  have hhalf : 0 < α / 2 := half_pos hα
  have hcard_roots : R.roots.card ≤ k :=
    (card_roots' R).trans (mem_degreeLE_nat_iff_natDegree_le.mp hR)
  have hcard_sum : (sPos.card : ℝ) + (sNegConj.card : ℝ) ≤ (k : ℝ) := by
    have h1 : sPos.card + sNegConj.card = R.roots.card := by
      rw [Multiset.card_map, ← Multiset.card_add, hsplit_roots]
    exact_mod_cast h1.trans_le hcard_roots
  calc
    volume (logDerivSuperlevelReal R α)
        ≤ volume ({x : ℝ | α / 2 ≤ ‖multisetLogDeriv sPos (x : ℂ)‖} ∪
            {x : ℝ | α / 2 ≤ ‖multisetLogDeriv sNegConj (x : ℂ)‖}) := measure_mono hsub
    _ ≤ volume {x : ℝ | α / 2 ≤ ‖multisetLogDeriv sPos (x : ℂ)‖} +
          volume {x : ℝ | α / 2 ≤ ‖multisetLogDeriv sNegConj (x : ℂ)‖} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (4 * (sPos.card : ℝ) / (α / 2)) +
          ENNReal.ofReal (4 * (sNegConj.card : ℝ) / (α / 2)) :=
          add_le_add (volume_superlevel_multisetLogDeriv_nonneg_im_le hsPos_im hhalf)
            (volume_superlevel_multisetLogDeriv_nonneg_im_le hsNegConj_im hhalf)
    _ = ENNReal.ofReal (8 * ((sPos.card : ℝ) + (sNegConj.card : ℝ)) / α) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp [hα.ne']
          ring
    _ ≤ ENNReal.ofReal (8 * (k : ℝ) / α) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_sum (by norm_num)) hα.le

/-- Real-valued Lebesgue measure bound `volume.real (R.logDerivSuperlevelReal α) ≤ 8 * k / α`
for every polynomial `R ∈ degreeLE ℂ k` and `0 < α`. -/
theorem volumeReal_logDerivSuperlevelReal_le_eight {k : ℕ} {R : ℂ[X]} (hR : R ∈ degreeLE ℂ k)
    {α : ℝ} (hα : 0 < α) :
    volume.real (logDerivSuperlevelReal R α) ≤ 8 * (k : ℝ) / α := by
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (volume_logDerivSuperlevelReal_le_eight hR hα)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Boole-type weak-`L¹` superlevel measure bound**: for every polynomial `R ∈ degreeLE ℂ k`
and `0 < α`,
`volume (R.logDerivSuperlevelReal α) ≤ ENNReal.ofReal (8 * Real.sqrt 2 * (k : ℝ) / α)`. -/
theorem volume_logDerivSuperlevelReal_le {k : ℕ} {R : ℂ[X]} (hR : R ∈ degreeLE ℂ k)
    {α : ℝ} (hα : 0 < α) :
    volume (logDerivSuperlevelReal R α) ≤
      ENNReal.ofReal (8 * Real.sqrt 2 * (k : ℝ) / α) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact (volume_logDerivSuperlevelReal_le_eight hR hα).trans <|
    ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_right
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hα.le

/-- **Real Boole-type weak-`L¹` superlevel measure bound**: for every polynomial `R ∈ degreeLE ℂ k`
and `0 < α`, `volume.real (R.logDerivSuperlevelReal α) ≤ 8 * Real.sqrt 2 * (k : ℝ) / α`. -/
theorem volumeReal_logDerivSuperlevelReal_le {k : ℕ} {R : ℂ[X]} (hR : R ∈ degreeLE ℂ k)
    {α : ℝ} (hα : 0 < α) :
    volume.real (logDerivSuperlevelReal R α) ≤ 8 * Real.sqrt 2 * (k : ℝ) / α := by
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (volume_logDerivSuperlevelReal_le hR hα)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Unguarded quotient superlevel measure bound on `ℝ` for `R ∈ degreeLE ℂ k` and `0 < α`. -/
theorem volume_logDerivSuperlevelReal_div_le {k : ℕ} {R : ℂ[X]} (hR : R ∈ degreeLE ℂ k)
    {α : ℝ} (hα : 0 < α) :
    volume {x : ℝ | α ≤ ‖R.derivative.eval (x : ℂ) / R.eval (x : ℂ)‖} ≤
      ENNReal.ofReal (8 * Real.sqrt 2 * (k : ℝ) / α) := by
  rw [← logDerivSuperlevelReal_eq_of_pos R hα]
  exact volume_logDerivSuperlevelReal_le hR hα

/-- Real-valued unguarded quotient superlevel measure bound on `ℝ` for `R ∈ degreeLE ℂ k` and
`0 < α`. -/
theorem volumeReal_logDerivSuperlevelReal_div_le {k : ℕ} {R : ℂ[X]} (hR : R ∈ degreeLE ℂ k)
    {α : ℝ} (hα : 0 < α) :
    volume.real {x : ℝ | α ≤ ‖R.derivative.eval (x : ℂ) / R.eval (x : ℂ)‖} ≤
      8 * Real.sqrt 2 * (k : ℝ) / α := by
  rw [← logDerivSuperlevelReal_eq_of_pos R hα]
  exact volumeReal_logDerivSuperlevelReal_le hR hα

/-- **Interval logarithmic-derivative superlevel bound**: for `1 ≤ k`, `R ∈ degreeLE ℂ k`, and
`0 < δ`, `volume (R.logDerivSuperlevelIcc ((k : ℝ) / δ)) ≤ ENNReal.ofReal (8 * Real.sqrt 2 * δ)`. -/
theorem volume_logDerivSuperlevelIcc_div_le {k : ℕ} (hk : 1 ≤ k) {R : ℂ[X]}
    (hR : R ∈ degreeLE ℂ k) {δ : ℝ} (hδ : 0 < δ) :
    volume (logDerivSuperlevelIcc R ((k : ℝ) / δ)) ≤
      ENNReal.ofReal (8 * Real.sqrt 2 * δ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hα : 0 < (k : ℝ) / δ := div_pos hk_pos hδ
  calc
    volume (logDerivSuperlevelIcc R ((k : ℝ) / δ))
        ≤ volume (logDerivSuperlevelReal R ((k : ℝ) / δ)) :=
          measure_mono (logDerivSuperlevelIcc_subset_real R _)
    _ ≤ ENNReal.ofReal (8 * Real.sqrt 2 * (k : ℝ) / ((k : ℝ) / δ)) :=
          volume_logDerivSuperlevelReal_le hR hα
    _ = ENNReal.ofReal (8 * Real.sqrt 2 * δ) := by
          congr 1
          field_simp [hk_pos.ne', hδ.ne']

/-- **Real interval logarithmic-derivative superlevel bound**: for `1 ≤ k`, `R ∈ degreeLE ℂ k`,
and `0 < δ`, `volume.real (R.logDerivSuperlevelIcc ((k : ℝ) / δ)) ≤ 8 * Real.sqrt 2 * δ`. -/
theorem volumeReal_logDerivSuperlevelIcc_div_le {k : ℕ} (hk : 1 ≤ k) {R : ℂ[X]}
    (hR : R ∈ degreeLE ℂ k) {δ : ℝ} (hδ : 0 < δ) :
    volume.real (logDerivSuperlevelIcc R ((k : ℝ) / δ)) ≤ 8 * Real.sqrt 2 * δ := by
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (volume_logDerivSuperlevelIcc_div_le hk hR hδ)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end WeakL1Bounds

/-! ### Linear-Polynomial Sharpness Benchmark -/

section Benchmark

/-- For `0 < α`, the logarithmic-derivative superlevel set of `(X : ℂ[X])` on `ℝ` is the punctured
symmetric interval `Set.Icc (-α⁻¹) α⁻¹ \ {0}`. -/
theorem logDerivSuperlevelReal_X {α : ℝ} (hα : 0 < α) :
    logDerivSuperlevelReal (X : ℂ[X]) α = Set.Icc (-α⁻¹) α⁻¹ \ {0} := by
  ext x
  simp only [mem_logDerivSuperlevelReal_iff, eval_X, derivative_X, eval_one, one_div, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, ne_eq, Complex.ofReal_eq_zero, Set.mem_sdiff,
    Set.mem_Icc, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx0, hle⟩ ↦ ⟨abs_le.mp ((le_inv_comm₀ hα (abs_pos.mpr hx0)).mp hle), hx0⟩,
    fun ⟨hxIcc, hx0⟩ ↦ ⟨hx0, (le_inv_comm₀ hα (abs_pos.mpr hx0)).mpr (abs_le.mpr hxIcc)⟩⟩

/-- **Linear-polynomial sharpness benchmark**: for every `0 < α`, `(X : ℂ[X]) ∈ degreeLE ℂ 1` has
exact real superlevel measure `2 / α`, demonstrating sharpness of the `1 / α` weak-`L¹` scaling up
to an absolute constant factor. -/
theorem volumeReal_logDerivSuperlevelReal_X {α : ℝ} (hα : 0 < α) :
    volume.real (logDerivSuperlevelReal (X : ℂ[X]) α) = 2 / α := by
  have hnonneg : 0 ≤ α⁻¹ - -α⁻¹ := by linarith [inv_pos.mpr hα]
  rw [logDerivSuperlevelReal_X hα, Measure.real_def, measure_sdiff_null (by simp),
    Real.volume_Icc, ENNReal.toReal_ofReal hnonneg]
  ring

end Benchmark

end Papers.arxiv_1909_10118
