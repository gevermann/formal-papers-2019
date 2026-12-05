module

public import Papers.arxiv_1909_09838.StrongStability

/-!
# Coupled Wave System with Localized Kelvin–Voigt Damping: High-Frequency Resolvent Multipliers

Develops the subinterval weighted integration-by-parts identities and the damped-side (`(0, 1)`)
and interface (`x = 0⁺`) multiplier estimates for Proposition 5.1 (Eq. `(5.1)`) of Fathi
Hassine and Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt
damping* (`arXiv:1909.09838v1`, `main.tex`, Section 5):

* `seqRes_right_bounds`: if `‖Y_n‖ = 1` and `β_n^{12} (i β_n I - A) Y_n → 0` with `1 ≤ β_n`, then
  eventually `2 ≤ β_n`, and all damped-region norms and `x = 0⁺` interface traces decay at the
  rates in Eqs. `(5.7)`–`(5.29)` (`main.tex:1070–1201`).

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`):
  - Section 5, Proposition 5.1 (Eq. `(5.1)`, `main.tex:1048–1201`):
    `seqRes_right_bounds`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter _root_.MeasureTheory Set TopologicalSpace intervalIntegral
open TauCeti TauCeti.Semigroups Sobolev
open scoped ENNReal NNReal InnerProductSpace Topology

section SubintervalCalculus

/-- Continuous trace at `x = 0⁺` for `W^{1,2}(0, 1; ℂ)`. -/
def trR0 (w : W12Complex volume omegaRight) : ℂ :=
  W12Complex.intervalRepresentative zero_lt_one w ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- Continuous trace at `x = 0⁻` for `W^{1,2}(-1, 0; ℂ)`. -/
def trL0 (w : W12Complex volume omegaLeft) : ℂ :=
  W12Complex.intervalRepresentative (a := -1) (b := 0) (by norm_num) w
    ⟨0, right_mem_Icc.2 (by norm_num)⟩

/-- Defining equation for `trL0`. -/
theorem trL0_def (w : W12Complex volume omegaLeft) :
    trL0 w = W12Complex.intervalRepresentative (a := -1) (b := 0) (by norm_num) w
      ⟨0, right_mem_Icc.2 (by norm_num)⟩ := rfl
private lemma lpRestrictLeftL_value (u : W12Complex volume omegaFull) :
    lpRestrictLeftL (W12Complex.value u) = W12Complex.value (W12Complex.restrictIntervalL
      (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num) u) := by
  apply Lp.ext; filter_upwards [lpRestrictLeftL_apply_ae _, W12Complex.value_restrictIntervalL_ae
    (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num) u] with x h1 h2; rw [h1, h2]
private lemma lpRestrictRightL_value (u : W12Complex volume omegaFull) :
    lpRestrictRightL (W12Complex.value u) = W12Complex.value (W12Complex.restrictIntervalL
      (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl u) := by
  apply Lp.ext; filter_upwards [lpRestrictRightL_apply_ae _, W12Complex.value_restrictIntervalL_ae
    (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl u] with x h1 h2; rw [h1, h2]
/-- Restriction to `(-1, 0)` commutes with `W12Complex.grad`. -/
lemma lpRestrictLeftL_grad (u : W12Complex volume omegaFull) :
    lpRestrictLeftL (W12Complex.grad u) = W12Complex.grad (W12Complex.restrictIntervalL
      (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num) u) := by
  apply Lp.ext; filter_upwards [lpRestrictLeftL_apply_ae _, W12Complex.grad_restrictIntervalL_ae
    (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num) u] with x h1 h2; rw [h1, h2]
/-- Restriction to `(0, 1)` commutes with `W12Complex.grad`. -/
lemma lpRestrictRightL_grad (u : W12Complex volume omegaFull) :
    lpRestrictRightL (W12Complex.grad u) = W12Complex.grad (W12Complex.restrictIntervalL
      (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl u) := by
  apply Lp.ext; filter_upwards [lpRestrictRightL_apply_ae _, W12Complex.grad_restrictIntervalL_ae
    (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl u] with x h1 h2; rw [h1, h2]
/-- Continuity across `x = 0` for `W^{1,2}(-1, 1; ℂ)`. -/
lemma trace_zero_left_eq_right (u : W12Complex volume omegaFull) :
    trL0 (W12Complex.restrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0)
      le_rfl (by norm_num) u) =
    trR0 (W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
      (by norm_num) le_rfl u) := by
  dsimp only [trL0, trR0]
  rw [W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0)
      (by norm_num) le_rfl (by norm_num) (by norm_num) u _,
    W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
      (by norm_num) (by norm_num) zero_lt_one le_rfl u _]
private lemma trace_right_unit_eq_zero_of_mem_w12Zero {u : W12Complex volume omegaFull}
    (hu : u ∈ w12ZeroSubmodule volume omegaFull) :
    W12Complex.intervalRepresentative zero_lt_one (W12Complex.restrictIntervalL
      (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl u)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
  rw [W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
    (by norm_num) (by norm_num) zero_lt_one le_rfl u _]
  simpa [W12Complex.intervalTraceL_apply] using congrArg Prod.snd
    ((W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL (a := -1) (b := 1) (by norm_num) u).1 hu)
private lemma inner_grad_value_unit_of_right_zero (u v : W12Complex volume omegaRight)
    (hv1 : W12Complex.intervalRepresentative zero_lt_one v ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0) :
    ⟪W12Complex.grad u, W12Complex.value v⟫_ℂ =
      -⟪W12Complex.value u, W12Complex.grad v⟫_ℂ - star (trR0 u) * trR0 v := by
  have hsum := inner_grad_value_add_value_grad zero_lt_one u v
  rw [hv1, mul_zero, zero_sub] at hsum; dsimp only [trR0]; linear_combination hsum
private lemma isInH1Interval_sub {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    {f : ℝ → ℂ} (hf : IsInH1Interval a b f) : IsInH1Interval c d f := by
  rw [isInH1Interval_iff]
  exact ⟨hf.continuousOn.mono (Icc_subset_Icc hac hdb), deriv f,
    hf.hasWeakLineDerivOn_deriv.mono (Ioo_subset_Ioo hac hdb),
    hf.memLp_deriv.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)⟩
private lemma exists_mul_poly_w12 {a b : ℝ} (hab : a < b)
    (φ φ' : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t) (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    ∃ w : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩,
      (W12Complex.value w : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
        (fun t ↦ ((φ t : ℝ) : ℂ) * W12Complex.value u t) ∧
      (W12Complex.grad w : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
        (fun t ↦ ((φ' t : ℝ) : ℂ) * W12Complex.value u t +
          ((φ t : ℝ) : ℂ) * W12Complex.grad u t) ∧
      ∀ t : Icc a b, W12Complex.intervalRepresentative hab w t =
        ((φ t.val : ℝ) : ℂ) * W12Complex.intervalRepresentative hab u t := by
  let uf : ℝ → ℂ := fun t ↦ W12Complex.intervalRepresentative hab u (projIcc a b hab.le t)
  have huf : IsInH1Interval a b uf := W12Complex.isInH1Interval_intervalRepresentative hab u
  let gf : ℝ → ℂ := fun t ↦ ((φ t : ℝ) : ℂ) * uf t
  let dgf : ℝ → ℂ := fun t ↦ ((φ' t : ℝ) : ℂ) * uf t + ((φ t : ℝ) : ℂ) * deriv uf t
  have hψ_deriv : ∀ t, HasDerivAt (fun s : ℝ ↦ ((φ s : ℝ) : ℂ)) ((φ' t : ℝ) : ℂ) t := fun t ↦ by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
  have hψ_h1 : IsInH1Interval a b (fun s : ℝ ↦ ((φ s : ℝ) : ℂ)) :=
    isInH1Interval_of_hasDerivAt_off_countable
      (Complex.continuous_ofReal.comp hφ_cont).continuousOn countable_empty
      (fun t _ ↦ hψ_deriv t) (isInL2Interval_iff.mp (isInL2Interval_of_continuousOn
        (Complex.continuous_ofReal.comp hφ'_cont).continuousOn))
  have hgf_cont : ContinuousOn gf (Icc a b) := ((Complex.continuous_ofReal.comp hφ_cont).mul
    ((W12Complex.intervalRepresentative hab u).continuous.comp continuous_projIcc)).continuousOn
  have hmul_mem (g : ℝ → ℝ) (hg : Continuous g) {f : ℝ → ℂ}
      (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
      MemLp (fun t ↦ ((g t : ℝ) : ℂ) * f t) 2 (volume.restrict (Ioo a b)) := by
    have hmf : AEStronglyMeasurable (fun t ↦ ((g t : ℝ) : ℂ) * f t)
        (volume.restrict (Ioo a b)) :=
      (Complex.continuous_ofReal.comp hg).aestronglyMeasurable.mul hf.aestronglyMeasurable
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
      (Complex.continuous_ofReal.comp hg).continuousOn
    rw [memLp_two_iff_integrable_sq_norm hmf]
    exact (hf.norm.integrable_sq.bdd_mul (c := M ^ 2)
      ((Complex.continuous_ofReal.comp hg).norm.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
        simp only [Pi.pow_apply, Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM t (Ioo_subset_Icc_self ht)) 2))).congr
      (Eventually.of_forall fun t ↦ by
        simp only [Pi.pow_apply, Function.comp_apply, norm_mul, mul_pow])
  have hdgf_memLp : MemLp dgf 2 (volume.restrict (Ioo a b)) :=
    (hmul_mem φ' hφ'_cont (isInL2Interval_iff.mp huf.isInL2Interval)).add
      (hmul_mem φ hφ_cont huf.memLp_deriv)
  have hftc : ∀ t ∈ Ioo a b, ∫ s in a..t, dgf s = gf t - gf a := fun t ht ↦ by
    have hibp := integral_deriv_mul_star_add_mul_deriv_star ht.1.le
      (isInH1Interval_sub le_rfl ht.2.le huf) (isInH1Interval_sub le_rfl ht.2.le hψ_h1)
    have hi1 : IntervalIntegrable (fun s ↦ ((φ' s : ℝ) : ℂ) * uf s) volume a t :=
      ((isInH1Interval_sub le_rfl ht.2.le huf).isInL2Interval.intervalIntegrable
        ht.1.le).continuousOn_mul (Complex.continuous_ofReal.comp hφ'_cont).continuousOn
    have hi2 : IntervalIntegrable (fun s ↦ ((φ s : ℝ) : ℂ) * deriv uf s) volume a t :=
      ((isInH1Interval_sub le_rfl ht.2.le huf).intervalIntegrable_deriv
        ht.1.le).continuousOn_mul (Complex.continuous_ofReal.comp hφ_cont).continuousOn
    have hsum : ∫ s in a..t, dgf s = (∫ s in a..t, deriv uf s * star ((φ s : ℝ) : ℂ)) +
        ∫ s in a..t, uf s * star (deriv (fun r : ℝ ↦ ((φ r : ℝ) : ℂ)) s) := by
      dsimp only [dgf]; rw [intervalIntegral.integral_add hi1 hi2, add_comm]; congr 1
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp; ring
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [(hψ_deriv s).deriv, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hsum, hibp]; simp only [gf, Complex.star_def, Complex.conj_ofReal]; ring
  have hgf_weak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ gf dgf 1 := by
    refine (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1)
      (gf a)).add (hasWeakLineDerivOn_intervalIntegral_left
        (IsInL2Interval.integrableOn (isInL2Interval_iff.mpr hdgf_memLp)))).congr_ae ?_)
      |>.congr_ae_deriv (EventuallyEq.of_eq (zero_add dgf))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [Pi.add_apply, hftc t ht, add_sub_cancel]
  obtain ⟨w, hwv, hwg⟩ := W12Complex.exists_of_hasWeakLineDerivOn
    (isInL2Interval_iff.mp (isInL2Interval_of_continuousOn hgf_cont)) hdgf_memLp hgf_weak
  refine ⟨w, hwv.trans ?_, hwg.trans ?_, ?_⟩
  · filter_upwards [W12Complex.value_ae_eq_intervalRepresentative hab u] with t h2; rw [h2]
  · filter_upwards [W12Complex.value_ae_eq_intervalRepresentative hab u,
      W12Complex.grad_ae_eq_deriv_intervalRepresentative hab u] with t h3 h4
    dsimp only [dgf]; rw [h3, h4]
  · have hwc :=
      (W12Complex.intervalRepresentative hab w).continuous.comp (continuous_projIcc (h := hab.le))
    have heq : EqOn (fun t ↦ W12Complex.intervalRepresentative hab w (projIcc a b hab.le t))
        gf (Icc a b) := (Measure.eqOn_open_of_ae_eq
      ((W12Complex.value_ae_eq_intervalRepresentative hab w).symm.trans hwv) isOpen_Ioo
      (hwc.continuousOn.mono Ioo_subset_Icc_self)
      (hgf_cont.mono Ioo_subset_Icc_self)).of_subset_closure
      hwc.continuousOn hgf_cont Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
    intro t; have ht := heq t.property; simp only [projIcc_of_mem hab.le t.property] at ht
    rw [ht]; dsimp only [gf, uf]; rw [projIcc_of_mem hab.le t.property]
private lemma lp_integral_norm_sq_eq' {S : Set ℝ} (f : Lp ℂ 2 (volume.restrict S)) :
    ∫ x in S, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Complex.reCLM_apply]; rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
/-- Integrability of real-weighted `L²` products on `(a, b)`. -/
lemma integrableOn_real_mul_inner {a b : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (f g : Lp ℂ 2 (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ))) :
    IntegrableOn (fun t ↦ ((φ t : ℝ) : ℂ) * (f t * star (g t))) (Ioo a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (Complex.continuous_ofReal.comp hφ).continuousOn
  exact ((L2.integrable_inner g f).bdd_mul (c := M)
    (Complex.continuous_ofReal.comp hφ).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ hM t (Ioo_subset_Icc_self ht)))).congr
    (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_apply, RCLike.inner_apply, Complex.star_def])
private lemma re_integral_real_mul_self_conj {a b : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (f : Lp ℂ 2 (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ))) :
    (∫ t in Ioo a b, ((φ t : ℝ) : ℂ) * (f t * star (f t))).re =
      ∫ t in Ioo a b, φ t * ‖f t‖ ^ 2 := by
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrableOn_real_mul_inner hφ f f)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma weighted_ibp_w12 {a b : ℝ} (hab : a < b)
    (φ φ' : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t) (u v : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    (∫ t in Ioo a b, ((φ' t : ℝ) : ℂ) * (W12Complex.value v t * star (W12Complex.value u t))) +
      (∫ t in Ioo a b, ((φ t : ℝ) : ℂ) * (W12Complex.value v t * star (W12Complex.grad u t) +
        W12Complex.grad v t * star (W12Complex.value u t))) =
      ((φ b : ℝ) : ℂ) * (W12Complex.intervalRepresentative hab v ⟨b, right_mem_Icc.2 hab.le⟩ *
        star (W12Complex.intervalRepresentative hab u ⟨b, right_mem_Icc.2 hab.le⟩)) -
      ((φ a : ℝ) : ℂ) * (W12Complex.intervalRepresentative hab v ⟨a, left_mem_Icc.2 hab.le⟩ *
        star (W12Complex.intervalRepresentative hab u ⟨a, left_mem_Icc.2 hab.le⟩)) := by
  obtain ⟨w, hwv, hwg, hwr⟩ := exists_mul_poly_w12 hab φ φ' hφ_cont hφ'_cont hφ_deriv u
  have hibp := inner_grad_value_add_value_grad hab w v; rw [hwr _, hwr _] at hibp
  have hlhs :
      ⟪W12Complex.grad w, W12Complex.value v⟫_ℂ + ⟪W12Complex.value w, W12Complex.grad v⟫_ℂ =
      (∫ t in Ioo a b, ((φ' t : ℝ) : ℂ) * (W12Complex.value v t * star (W12Complex.value u t))) +
      (∫ t in Ioo a b, ((φ t : ℝ) : ℂ) * (W12Complex.value v t * star (W12Complex.grad u t) +
        W12Complex.grad v t * star (W12Complex.value u t))) := by
    have hi1 := integrableOn_real_mul_inner hφ'_cont (W12Complex.value v) (W12Complex.value u)
    have hi2 : IntegrableOn (fun t ↦ ((φ t : ℝ) : ℂ) * (W12Complex.value v t *
        star (W12Complex.grad u t) + W12Complex.grad v t * star (W12Complex.value u t)))
        (Ioo a b) volume := ((integrableOn_real_mul_inner hφ_cont (W12Complex.value v)
          (W12Complex.grad u)).add (integrableOn_real_mul_inner hφ_cont (W12Complex.grad v)
            (W12Complex.value u))).congr (Eventually.of_forall fun t ↦ by
              dsimp only [Pi.add_apply]; ring)
    symm; rw [← integral_add hi1 hi2, L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner (W12Complex.grad w) (W12Complex.value v))
        (L2.integrable_inner (W12Complex.value w) (W12Complex.grad v))]
    refine integral_congr_ae ?_; filter_upwards [hwv, hwg] with t h1 h2
    simp only [RCLike.inner_apply, Complex.star_def, h1, h2, map_add, map_mul,
      Complex.conj_ofReal]; ring
  dsimp only [Opens.coe_mk] at hlhs; rw [← hlhs, hibp]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
private lemma re_weighted_ibp_self {a b : ℝ} (hab : a < b)
    (φ φ' : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t) (w : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    (∫ t in Ioo a b, φ' t * ‖W12Complex.value w t‖ ^ 2) + 2 * (∫ t in Ioo a b,
        ((φ t : ℝ) : ℂ) * (W12Complex.grad w t * star (W12Complex.value w t))).re =
      φ b * ‖W12Complex.intervalRepresentative hab w ⟨b, right_mem_Icc.2 hab.le⟩‖ ^ 2 -
        φ a * ‖W12Complex.intervalRepresentative hab w ⟨a, left_mem_Icc.2 hab.le⟩‖ ^ 2 := by
  have h := congrArg Complex.re <| weighted_ibp_w12 hab φ φ' hφ_cont hφ'_cont hφ_deriv w w
  have hi2 := integrableOn_real_mul_inner hφ_cont (W12Complex.grad w) (W12Complex.value w)
  have hisum : IntegrableOn (fun t ↦ ((φ t : ℝ) : ℂ) * (W12Complex.value w t *
      star (W12Complex.grad w t) + W12Complex.grad w t * star (W12Complex.value w t)))
      (Ioo a b) volume := ((integrableOn_real_mul_inner hφ_cont (W12Complex.value w)
        (W12Complex.grad w)).add hi2).congr
    (Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; ring)
  have h2re : (∫ t in Ioo a b, ((φ t : ℝ) : ℂ) * (W12Complex.value w t *
      star (W12Complex.grad w t) + W12Complex.grad w t * star (W12Complex.value w t))).re =
      2 * (∫ t in Ioo a b, ((φ t : ℝ) : ℂ) *
        (W12Complex.grad w t * star (W12Complex.value w t))).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hisum,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi2,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hconj : star (W12Complex.grad w t * star (W12Complex.value w t)) =
        W12Complex.value w t * star (W12Complex.grad w t) := by simp [mul_comm]
    simp only [Complex.reCLM_apply]; rw [← hconj, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  rw [Complex.add_re, re_integral_real_mul_self_conj hφ'_cont, h2re, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, Complex.ofReal_re] at h; exact h
private lemma ibp_right_linear_weight {a b : ℝ} (hab : a < b)
    (w : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    (b - a) * ‖W12Complex.intervalRepresentative hab w ⟨a, left_mem_Icc.2 hab.le⟩‖ ^ 2 =
      ‖W12Complex.value w‖ ^ 2 - 2 * (∫ t in Ioo a b,
        ((b - t : ℝ) : ℂ) * (W12Complex.grad w t * star (W12Complex.value w t))).re := by
  have h := re_weighted_ibp_self hab (fun t ↦ b - t) (fun _ ↦ -1)
    (by fun_prop) continuous_const (fun t ↦ (hasDerivAt_id t).const_sub b) w
  simp only [neg_one_mul, MeasureTheory.integral_neg, lp_integral_norm_sq_eq', sub_self,
    zero_mul, zero_sub] at h; linarith

/-- Weighted integration by parts on `(a, b)` with weight `t - a`. -/
lemma ibp_left_linear_weight {a b : ℝ} (hab : a < b)
    (w : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    (b - a) * ‖W12Complex.intervalRepresentative hab w ⟨b, right_mem_Icc.2 hab.le⟩‖ ^ 2 =
      ‖W12Complex.value w‖ ^ 2 + 2 * (∫ t in Ioo a b,
        ((t - a : ℝ) : ℂ) * (W12Complex.grad w t * star (W12Complex.value w t))).re := by
  have h := re_weighted_ibp_self hab (fun t ↦ t - a) (fun _ ↦ 1)
    (by fun_prop) continuous_const (fun t ↦ (hasDerivAt_id t).sub_const a) w
  simp only [one_mul, lp_integral_norm_sq_eq', sub_self, zero_mul, sub_zero] at h; linarith
private lemma norm_sq_eq_two_mul_x_sub_ibp (w : W12Complex volume omegaRight) :
    ‖W12Complex.value w‖ ^ 2 =
      2 * (∫ t in Ioo (0 : ℝ) 1, t * ‖W12Complex.value w t‖ ^ 2) - 2 * (∫ t in Ioo (0 : ℝ) 1,
        ((t * (1 - t) : ℝ) : ℂ) * (W12Complex.grad w t * star (W12Complex.value w t))).re := by
  have h := re_weighted_ibp_self zero_lt_one (fun t ↦ t * (1 - t)) (fun t ↦ 1 - 2 * t)
    (by fun_prop) (by fun_prop) (fun t ↦ ((hasDerivAt_id t).mul
      ((hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv (by simp only [id_eq]; ring)) w
  simp only [sub_self, mul_zero, zero_mul, sub_zero] at h
  have hi_norm : IntegrableOn (fun t ↦ ‖W12Complex.value w t‖ ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (W12Complex.value w)).norm.integrable_sq
  have hi_x : IntegrableOn (fun t ↦ t * ‖W12Complex.value w t‖ ^ 2) (Ioo (0 : ℝ) 1) volume :=
    hi_norm.bdd_mul (c := 1) continuous_id.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2.le))
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, (1 - 2 * t) * ‖W12Complex.value w t‖ ^ 2 =
      ‖W12Complex.value w‖ ^ 2 - 2 * ∫ t in Ioo (0 : ℝ) 1, t * ‖W12Complex.value w t‖ ^ 2 := by
    have hset : (∫ x in (omegaRight : Set ℝ), ‖W12Complex.value w x‖ ^ 2) =
        ∫ x in Ioo (0 : ℝ) 1, ‖W12Complex.value w x‖ ^ 2 := rfl
    rw [← lp_integral_norm_sq_eq' (W12Complex.value w), hset,
      ← MeasureTheory.integral_const_mul, ← integral_sub hi_norm (hi_x.const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [hsplit] at h; linarith
/-- Cross integration by parts on `(-1, 0)` with weight `t + 1`. -/
lemma ibp_left_cross_zero_zero (u v : W12Complex volume omegaLeft) :
    ⟪W12Complex.value u, W12Complex.value v⟫_ℂ +
      (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
        (W12Complex.value v t * star (W12Complex.grad u t) +
          W12Complex.grad v t * star (W12Complex.value u t))) = trL0 v * star (trL0 u) := by
  have h := weighted_ibp_w12 (a := -1) (b := 0) (by norm_num) (fun t ↦ t + 1) (fun _ ↦ 1)
    (by fun_prop) continuous_const (fun t ↦ (hasDerivAt_id t).add_const 1) u v
  simp only [neg_add_cancel, zero_add, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
    sub_zero] at h
  have h1 : ⟪W12Complex.value u, W12Complex.value v⟫_ℂ =
      ∫ t in Ioo (-1 : ℝ) 0, W12Complex.value v t * star (W12Complex.value u t) := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply])
  dsimp only [trL0]; rwa [h1]
private lemma abs_re_integral_mul_inner_le_one {S : Set ℝ} (hS : MeasurableSet S)
    {ψ : ℝ → ℂ} (hψm : AEStronglyMeasurable ψ (volume.restrict S))
    (hψ : ∀ t ∈ S, ‖ψ t‖ ≤ 1) (f g : Lp ℂ 2 (volume.restrict S)) :
    |(∫ t in S, ψ t * (f t * star (g t))).re| ≤ ‖f‖ * ‖g‖ := by
  have hint : IntegrableOn (fun t ↦ ψ t * (f t * star (g t))) S volume :=
    ((L2.integrable_inner g f).bdd_mul (c := 1) hψm ((ae_restrict_iff' hS).2
      (Eventually.of_forall hψ))).congr (Eventually.of_forall fun _ ↦ by
        simp only [RCLike.inner_apply, Complex.star_def])
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    ⟨by norm_num, by norm_num, by norm_num⟩
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by simpa using (Lp.memLp f).norm) (by simpa using (Lp.memLp g).norm)
  simp only [Real.rpow_two, lp_integral_norm_sq_eq', ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)] at hh
  calc |(∫ t in S, ψ t * (f t * star (g t))).re|
      ≤ ‖∫ t in S, ψ t * (f t * star (g t))‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t in S, ‖ψ t * (f t * star (g t))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in S, ‖f t‖ * ‖g t‖ := setIntegral_mono_ae_restrict hint.norm
        ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm) ((ae_restrict_iff' hS).2
          (Eventually.of_forall fun t ht ↦ by
            dsimp only; rw [norm_mul, norm_mul, norm_star]
            exact (mul_le_mul_of_nonneg_right (hψ t ht) (by positivity)).trans_eq (one_mul _)))
    _ ≤ ‖f‖ * ‖g‖ := hh
private lemma abs_re_one_sub_inner_le (f g : Lp ℂ 2 (volume.restrict (omegaRight : Set ℝ))) :
    |(∫ t in Ioo (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * (f t * star (g t))).re| ≤ ‖f‖ * ‖g‖ := by
  simpa only [Function.comp_apply] using abs_re_integral_mul_inner_le_one measurableSet_Ioo
    (Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - t)).aestronglyMeasurable
    (fun t ht ↦ by dsimp only [Function.comp_apply]; rw [Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]; linarith [ht.1]) f g
/-- Cauchy–Schwarz bound for `(t + 1)`-weighted integrals on `(-1, 0)`. -/
lemma abs_re_add_one_inner_le (f g : Lp ℂ 2 (volume.restrict (omegaLeft : Set ℝ))) :
    |(∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) * (f t * star (g t))).re| ≤ ‖f‖ * ‖g‖ := by
  simpa only [Function.comp_apply] using abs_re_integral_mul_inner_le_one measurableSet_Ioo
    (Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun t : ℝ ↦ t + 1)).aestronglyMeasurable
    (fun t ht ↦ by dsimp only [Function.comp_apply]; rw [Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]) f g
private lemma norm_trR0_sq_le (w : W12Complex volume omegaRight) :
    ‖trR0 w‖ ^ 2 ≤ ‖W12Complex.value w‖ ^ 2 + 2 * ‖W12Complex.value w‖ * ‖W12Complex.grad w‖ := by
  have h := ibp_right_linear_weight zero_lt_one w; simp only [sub_zero, one_mul] at h
  have hbd := abs_re_one_sub_inner_le (W12Complex.grad w) (W12Complex.value w)
  rw [abs_le] at hbd; dsimp only [trR0]
  nlinarith [hbd.1, norm_nonneg (W12Complex.value w), norm_nonneg (W12Complex.grad w)]
private lemma norm_trR0_le_of_right_zero (w : W12Complex volume omegaRight)
    (hw1 : W12Complex.intervalRepresentative zero_lt_one w
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0) : ‖trR0 w‖ ≤ ‖W12Complex.grad w‖ := by
  simpa [trR0] using
    W12Complex.norm_intervalRepresentative_apply_le_of_right_eq_zero zero_lt_one hw1
      ⟨0, left_mem_Icc.2 zero_le_one⟩
end SubintervalCalculus

/-! ### 2. Contradiction sequence and multiplier estimates (Proposition 5.1, Eq. `(5.1)`) -/

section ContradictionSequence
/-- Rescaled imaginary-axis resolvent residual `β^12 (i β I - A) U`. -/
def scaledRes {c : ℝ} {hc : 0 < c} {d : ℝ} (β : ℝ)
    (U : (coupledWaveOp c hc d).domain) : CoupledWaveSpace c hc :=
  ((β : ℂ) ^ (12 : ℕ)) •
    (((β : ℂ) * Complex.I) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U)

/-- Defining equation for `scaledRes`. -/
theorem scaledRes_def {c : ℝ} {hc : 0 < c} {d : ℝ} (β : ℝ)
    (U : (coupledWaveOp c hc d).domain) :
    scaledRes β U = ((β : ℂ) ^ (12 : ℕ)) •
      (((β : ℂ) * Complex.I) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U) := rfl

/-- Right-hand restriction of `U.u1` to `(0, 1)`. -/
def u1R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaRight := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl (U : CoupledWaveSpace c hc).u1.1
/-- Right-hand restriction of `U.v1` to `(0, 1)`. -/
def v1R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaRight := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl (U : CoupledWaveSpace c hc).v1.1
/-- Right-hand restriction of `U.u2` to `(0, 1)`. -/
def u2R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaRight := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl
    (domU2W12 (U : coupledWaveDomain c hc d)).1
/-- Right-hand restriction of `U.v2` to `(0, 1)`. -/
def v2R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaRight := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl
    (domV2W12 (U : coupledWaveDomain c hc d)).1
/-- Right-hand restriction of the total stress `T` to `(0, 1)`. -/
def TR {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaRight := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl
    (domStressSum (U : coupledWaveDomain c hc d))
/-- Right-hand restriction of `v¹_x` to `(0, 1)`. -/
def dv1R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaRight := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl
    (W22Complex.derivW12L (-1) 1 (domV1W22 (U : coupledWaveDomain c hc d)))

/-- Left-hand restriction of `U.u1` to `(-1, 0)`. -/
def u1L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaLeft := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num) (U : CoupledWaveSpace c hc).u1.1

/-- Defining equation for `u1L`. -/
theorem u1L_def {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    u1L U = W12Complex.restrictIntervalL
      (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
      (U : CoupledWaveSpace c hc).u1.1 := rfl

/-- Left-hand restriction of `U.v1` to `(-1, 0)`. -/
def v1L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaLeft := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num) (U : CoupledWaveSpace c hc).v1.1

/-- Defining equation for `v1L`. -/
theorem v1L_def {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    v1L U = W12Complex.restrictIntervalL
      (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
      (U : CoupledWaveSpace c hc).v1.1 := rfl

/-- Left-hand restriction of `U.u2` to `(-1, 0)`. -/
def u2L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaLeft := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
    (domU2W12 (U : coupledWaveDomain c hc d)).1
/-- Left-hand restriction of `U.v2` to `(-1, 0)`. -/
def v2L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaLeft := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
    (domV2W12 (U : coupledWaveDomain c hc d)).1
/-- Left-hand restriction of the total stress `T` to `(-1, 0)`. -/
def TL {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaLeft := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
    (domStressSum (U : coupledWaveDomain c hc d))
/-- Left-hand restriction of `v¹_x` to `(-1, 0)`. -/
def dv1L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex volume omegaLeft := W12Complex.restrictIntervalL
  (a := -1) (b := 1) (c := -1) (d := 0) le_rfl (by norm_num)
    (W22Complex.derivW12L (-1) 1 (domV1W22 (U : coupledWaveDomain c hc d)))

/-- Value of `u2R U` equals right-hand restriction of `U.u2`. -/
lemma value_u2R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.value (u2R U) = lpRestrictRightL (U : CoupledWaveSpace c hc).u2 := by
  unfold u2R; rw [← lpRestrictRightL_value, value_domU2W12 (U : coupledWaveDomain c hc d)]
/-- Value of `v2R U` equals right-hand restriction of `U.v2`. -/
lemma value_v2R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.value (v2R U) = lpRestrictRightL (U : CoupledWaveSpace c hc).v2 := by
  unfold v2R; rw [← lpRestrictRightL_value, value_domV2W12 (U : coupledWaveDomain c hc d)]
private lemma value_TR {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.value (TR U) = W12Complex.grad (u1R U) + (d : ℂ) • W12Complex.grad (u2R U) := by
  unfold TR u1R
  rw [← lpRestrictRightL_value, value_domStressSum (U : coupledWaveDomain c hc d), map_add,
    lpRestrictRightL_grad]
  congr 1; apply Lp.ext
  filter_upwards [lpRestrictRightL_apply_ae _, dampingMulL_apply_ae_right d _,
    Lp.coeFn_smul (d : ℂ) (W12Complex.grad (u2R U)),
    lpRestrictRightL_apply_ae (W12Complex.grad (domU2W12 (U : coupledWaveDomain c hc d)).1)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul]; congr 1
  dsimp only [u2R]; rw [← lpRestrictRightL_grad, h4]
private lemma value_dv1R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.value (dv1R U) = W12Complex.grad (v1R U) := by
  unfold dv1R v1R; rw [← lpRestrictRightL_value, W22Complex.value_derivW12L,
    lowerOrder_domV1W22 (U : coupledWaveDomain c hc d), lpRestrictRightL_grad]
private lemma grad_dv1R {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.grad (dv1R U) =
      lpRestrictRightL (W22Complex.secondDeriv (domV1W22 (U : coupledWaveDomain c hc d))) := by
  unfold dv1R; rw [← lpRestrictRightL_grad, W22Complex.grad_derivW12L]
/-- Value of `u2L U` equals left-hand restriction of `U.u2`. -/
lemma value_u2L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.value (u2L U) = lpRestrictLeftL (U : CoupledWaveSpace c hc).u2 := by
  unfold u2L; rw [← lpRestrictLeftL_value, value_domU2W12 (U : coupledWaveDomain c hc d)]
/-- Value of `v2L U` equals left-hand restriction of `U.v2`. -/
lemma value_v2L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.value (v2L U) = lpRestrictLeftL (U : CoupledWaveSpace c hc).v2 := by
  unfold v2L; rw [← lpRestrictLeftL_value, value_domV2W12 (U : coupledWaveDomain c hc d)]
/-- Value of `TL U` equals `W12Complex.grad (u1L U)` on `(-1, 0)`. -/
lemma value_TL {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.value (TL U) = W12Complex.grad (u1L U) := by
  unfold TL u1L
  rw [← lpRestrictLeftL_value, value_domStressSum (U : coupledWaveDomain c hc d), map_add,
    lpRestrictLeftL_grad]
  have hz : lpRestrictLeftL
      (dampingMulL d (W12Complex.grad (domU2W12 (U : coupledWaveDomain c hc d)).1)) = 0 := by
    apply Lp.ext; filter_upwards [lpRestrictLeftL_apply_ae _, dampingMulL_apply_ae_left d _,
      Lp.coeFn_zero ℂ 2 (volume.restrict (omegaLeft : Set ℝ))] with x h1 h2 h3; rw [h1, h2, h3]
  rw [hz, add_zero]
/-- Value of `dv1L U` equals `W12Complex.grad (v1L U)` on `(-1, 0)`. -/
lemma value_dv1L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.value (dv1L U) = W12Complex.grad (v1L U) := by
  unfold dv1L v1L; rw [← lpRestrictLeftL_value, W22Complex.value_derivW12L,
    lowerOrder_domV1W22 (U : coupledWaveDomain c hc d), lpRestrictLeftL_grad]
private lemma grad_dv1L {c : ℝ} {hc : 0 < c} {d : ℝ} (U : (coupledWaveOp c hc d).domain) :
    W12Complex.grad (dv1L U) =
      lpRestrictLeftL (W22Complex.secondDeriv (domV1W22 (U : coupledWaveDomain c hc d))) := by
  unfold dv1L; rw [← lpRestrictLeftL_grad, W22Complex.grad_derivW12L]
/-- Convergence to `0` of a nonnegative sequence from its square. -/
lemma tendsto_zero_of_sq {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hsq : Tendsto (fun n ↦ f n ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_sq (hf _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq
/-- Squeeze convergence to `0` for nonnegative sequences. -/
lemma tendsto_zero_of_ev_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg (Eventually.of_forall hf) hle
private lemma inner_smul_imag_self {S : Set ℝ} (β : ℝ) (f : Lp ℂ 2 (volume.restrict S)) :
    ⟪((β : ℂ) * Complex.I) • f, f⟫_ℂ = -Complex.I * (β : ℂ) * ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  apply Complex.ext <;> simp
/-- Bound `β⁻¹ ^ k ≤ 1` for `1 ≤ β`. -/
lemma inv_pow_le_one {β : ℝ} (hβ : 1 ≤ β) (k : ℕ) : β⁻¹ ^ k ≤ 1 :=
  pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hβ)) (inv_le_one_of_one_le₀ hβ)
/-- Bound `β ^ a * β⁻¹ ^ b ≤ 1` for `1 ≤ β` and `a ≤ b`. -/
lemma pow_mul_inv_pow_le_one {β : ℝ} (hβ : 1 ≤ β) {a b : ℕ} (hab : a ≤ b) :
    β ^ a * β⁻¹ ^ b ≤ 1 := by
  rw [show b = a + (b - a) by omega, pow_add, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (zero_lt_one.trans_le hβ).ne', one_pow, one_mul]
  exact inv_pow_le_one hβ (b - a)
private lemma norm_imag_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {β : ℝ} (hβ : 0 ≤ β) (f : E) : ‖((β : ℂ) * Complex.I) • f‖ = β * ‖f‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hβ]
private lemma norm_inv_pow_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (f : E) : ‖(((β : ℂ)⁻¹) ^ k) • f‖ = β⁻¹ ^ k * ‖f‖ := by
  rw [norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβ]

/-- Bound `‖((β : ℂ)⁻¹ ^ 12) • f‖ ≤ ‖f‖` for `1 ≤ β`. -/
lemma norm_inv12_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {β : ℝ} (hβ : 1 ≤ β) (f : E) : ‖(((β : ℂ)⁻¹) ^ (12 : ℕ)) • f‖ ≤ ‖f‖ := by
  rw [norm_inv_pow_smul (zero_le_one.trans hβ)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_pow_le_one hβ 12)

/-- Subinterval Poincaré bounds on `(-1, 0)` and `(0, 1)`. -/
lemma norm_restrict_val_le_of_w12Zero {u : W12Complex volume omegaFull}
    (hu : u ∈ w12ZeroSubmodule volume omegaFull) :
    ‖lpRestrictLeftL (W12Complex.value u)‖ ≤ 2 * ‖W12Complex.grad u‖ ∧
    ‖lpRestrictRightL (W12Complex.value u)‖ ≤ 2 * ‖W12Complex.grad u‖ := by
  have h := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
    (a := -1) (b := 1) (by norm_num) hu
  rw [show (1 : ℝ) - (-1) = 2 by norm_num] at h
  exact ⟨(norm_lpRestrictLeftL_le _).trans h, (norm_lpRestrictRightL_le _).trans h⟩

private lemma scaledRes_eq1R {c : ℝ} {hc : 0 < c} {d : ℝ} {β : ℝ} (hβ : β ≠ 0)
    (U : (coupledWaveOp c hc d).domain) :
    ((β : ℂ) * Complex.I) • W12Complex.grad (u1R U) - W12Complex.grad (u2R U) =
      (((β : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (W12Complex.grad (scaledRes β U).u1.1) := by
  unfold u1R u2R; dsimp only [scaledRes]
  simp only [u1_smul, u1_sub, coupledWaveOp_apply_u1, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, ← W12Complex.gradL_apply, map_sub, map_smul]
  simp only [W12Complex.gradL_apply, lpRestrictRightL_grad]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ), one_pow, one_smul]

/-- First component identity of `scaledRes β U` on `(-1, 0)`. -/
lemma scaledRes_eq1L {c : ℝ} {hc : 0 < c} {d : ℝ} {β : ℝ} (hβ : β ≠ 0)
    (U : (coupledWaveOp c hc d).domain) :
    ((β : ℂ) * Complex.I) • W12Complex.value (u1L U) - W12Complex.value (u2L U) =
      (((β : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictLeftL (W12Complex.value (scaledRes β U).u1.1) := by
  unfold u1L u2L; dsimp only [scaledRes]
  simp only [u1_smul, u1_sub, coupledWaveOp_apply_u1, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply, map_sub, map_smul]
  simp only [W12Complex.valueL_apply, lpRestrictLeftL_value]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ), one_pow, one_smul]
private lemma scaledRes_eq2R {c : ℝ} {hc : 0 < c} {d : ℝ} {β : ℝ} (hβ : β ≠ 0)
    (U : (coupledWaveOp c hc d).domain) :
    ((β : ℂ) * Complex.I) • W12Complex.value (v1R U) - W12Complex.value (v2R U) =
      (((β : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (W12Complex.value (scaledRes β U).v1.1) := by
  unfold v1R v2R; dsimp only [scaledRes]
  simp only [v1_smul, v1_sub, coupledWaveOp_apply_v1, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply, map_sub, map_smul]
  simp only [W12Complex.valueL_apply, lpRestrictRightL_value]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ), one_pow, one_smul]

/-- Second component identity of `scaledRes β U` on `(-1, 0)`. -/
lemma scaledRes_eq2L {c : ℝ} {hc : 0 < c} {d : ℝ} {β : ℝ} (hβ : β ≠ 0)
    (U : (coupledWaveOp c hc d).domain) :
    ((β : ℂ) * Complex.I) • W12Complex.value (v1L U) - W12Complex.value (v2L U) =
      (((β : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictLeftL (W12Complex.value (scaledRes β U).v1.1) := by
  unfold v1L v2L; dsimp only [scaledRes]
  simp only [v1_smul, v1_sub, coupledWaveOp_apply_v1, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply, map_sub, map_smul]
  simp only [W12Complex.valueL_apply, lpRestrictLeftL_value]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ), one_pow, one_smul]
private lemma scaledRes_eq3R {c : ℝ} {hc : 0 < c} {d : ℝ} {β : ℝ} (hβ : β ≠ 0)
    (U : (coupledWaveOp c hc d).domain) :
    ((β : ℂ) * Complex.I) • W12Complex.value (u2R U) - W12Complex.grad (TR U) +
      W12Complex.value (v2R U) =
        (((β : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes β U).u2 := by
  unfold TR; dsimp only [scaledRes]
  simp only [u2_smul, u2_sub, coupledWaveOp_apply_u2, map_sub, map_smul,
    value_u2R, lpRestrictRightL_grad, value_v2R]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ), one_pow, one_smul]
  abel

/-- Third component identity of `scaledRes β U` on `(-1, 0)`. -/
lemma scaledRes_eq3L {c : ℝ} {hc : 0 < c} {d : ℝ} {β : ℝ} (hβ : β ≠ 0)
    (U : (coupledWaveOp c hc d).domain) :
    ((β : ℂ) * Complex.I) • W12Complex.value (u2L U) - W12Complex.grad (TL U) +
      W12Complex.value (v2L U) =
        (((β : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictLeftL (scaledRes β U).u2 := by
  unfold TL; dsimp only [scaledRes]
  simp only [u2_smul, u2_sub, coupledWaveOp_apply_u2, map_sub, map_smul,
    value_u2L, lpRestrictLeftL_grad, value_v2L]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ), one_pow, one_smul]
  abel
private lemma scaledRes_eq4R {c : ℝ} {hc : 0 < c} {d : ℝ} {β : ℝ} (hβ : β ≠ 0)
    (U : (coupledWaveOp c hc d).domain) :
    ((β : ℂ) * Complex.I) • W12Complex.value (v2R U) - (c : ℂ) • W12Complex.grad (dv1R U) -
      W12Complex.value (u2R U) =
        (((β : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes β U).v2 := by
  dsimp only [scaledRes]; simp only [v2_smul, v2_sub, coupledWaveOp_apply_v2, map_sub,
    map_add, map_smul, value_v2R, value_u2R, grad_dv1R]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ), one_pow, one_smul]
  abel

/-- Fourth component identity of `scaledRes β U` on `(-1, 0)`. -/
lemma scaledRes_eq4L {c : ℝ} {hc : 0 < c} {d : ℝ} {β : ℝ} (hβ : β ≠ 0)
    (U : (coupledWaveOp c hc d).domain) :
    ((β : ℂ) * Complex.I) • W12Complex.value (v2L U) - (c : ℂ) • W12Complex.grad (dv1L U) -
      W12Complex.value (u2L U) =
        (((β : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictLeftL (scaledRes β U).v2 := by
  dsimp only [scaledRes]; simp only [v2_smul, v2_sub, coupledWaveOp_apply_v2, map_sub,
    map_add, map_smul, value_v2L, value_u2L, grad_dv1L]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ), one_pow, one_smul]
  abel
private lemma arith_step3_tr {b vT t0 : ℝ} (hb1 : 1 ≤ b) (_hvT : 0 ≤ vT) (_ht0 : 0 ≤ t0)
    (htr : t0 ^ 2 ≤ vT ^ 2 + 2 * vT * (3 * b)) :
    (b ^ 2 * t0) ^ 2 ≤ (b ^ 6 * vT) ^ 2 + 6 * (b ^ 6 * vT) := by
  have hb45 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (show 4 ≤ 5 by norm_num)) (sq_nonneg t0)
  have hb512 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (show 5 ≤ 12 by norm_num)) (sq_nonneg vT)
  calc (b ^ 2 * t0) ^ 2 = b ^ 4 * t0 ^ 2 := by ring
    _ ≤ b ^ 5 * t0 ^ 2 := hb45
    _ ≤ b ^ 5 * (vT ^ 2 + 2 * vT * (3 * b)) := mul_le_mul_of_nonneg_left htr (by positivity)
    _ = b ^ 5 * vT ^ 2 + 6 * (b ^ 6 * vT) := by ring
    _ ≤ (b ^ 6 * vT) ^ 2 + 6 * (b ^ 6 * vT) := by
        linarith [show b ^ 12 * vT ^ 2 = (b ^ 6 * vT) ^ 2 by ring]
private lemma arith_step3_im {b c Cv vu gu vT t0 wN : ℝ}
    (hb1 : 1 ≤ b) (hc : 0 ≤ c) (_hCv : 0 ≤ Cv) (hgu : 0 ≤ gu) (hvT : 0 ≤ vT) (ht0 : 0 ≤ t0)
    (hwN : 0 ≤ wN) (him : b * vu ^ 2 ≤ b⁻¹ ^ 12 * wN + (vT * gu + t0 * gu) +
      b⁻¹ * c * ((1 / Real.sqrt c) * gu + (Real.sqrt Cv * b) * gu) + b⁻¹ ^ 13 * wN) :
    (b ^ 3 * vu) ^ 2 ≤ wN + (b ^ 6 * vT) * (b ^ 6 * gu) + (b ^ 2 * t0) * (b ^ 6 * gu) +
      (c / Real.sqrt c) * (b ^ 6 * gu) + (c * Real.sqrt Cv) * (b ^ 6 * gu) + wN := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hb5_12 :=
    mul_le_mul_of_nonneg_right (pow_mul_inv_pow_le_one hb1 (show 5 ≤ 12 by norm_num)) hwN
  have hb5_13 :=
    mul_le_mul_of_nonneg_right (pow_mul_inv_pow_le_one hb1 (show 5 ≤ 13 by norm_num)) hwN
  have hb5_12' : b ^ 5 ≤ b ^ 6 * b ^ 6 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hb1 (by norm_num)
  have hb5_8' : b ^ 5 ≤ b ^ 2 * b ^ 6 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hb1 (by norm_num)
  have hb5_inv : b ^ 5 * b⁻¹ ≤ b ^ 6 := by
    calc b ^ 5 * b⁻¹ = b ^ 4 * (b * b⁻¹) := by ring
      _ = b ^ 4 := by rw [mul_inv_cancel₀ hb_pos.ne', mul_one]
      _ ≤ b ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hb5_1 : b ^ 5 * (b⁻¹ * b) ≤ b ^ 6 := by
    rw [inv_mul_cancel₀ hb_pos.ne', mul_one]; exact pow_le_pow_right₀ hb1 (by norm_num)
  calc (b ^ 3 * vu) ^ 2 = b ^ 5 * (b * vu ^ 2) := by ring
    _ ≤ b ^ 5 * (b⁻¹ ^ 12 * wN + (vT * gu + t0 * gu) +
          b⁻¹ * c * ((1 / Real.sqrt c) * gu + (Real.sqrt Cv * b) * gu) + b⁻¹ ^ 13 * wN) :=
        mul_le_mul_of_nonneg_left him (by positivity)
    _ = (b ^ 5 * b⁻¹ ^ 12) * wN + b ^ 5 * (vT * gu) + b ^ 5 * (t0 * gu) +
          (b ^ 5 * b⁻¹) * (c / Real.sqrt c * gu) + (b ^ 5 * (b⁻¹ * b)) * (c * Real.sqrt Cv * gu) +
          (b ^ 5 * b⁻¹ ^ 13) * wN := by ring
    _ ≤ wN + (b ^ 6 * vT) * (b ^ 6 * gu) + (b ^ 2 * t0) * (b ^ 6 * gu) +
          (c / Real.sqrt c) * (b ^ 6 * gu) + (c * Real.sqrt Cv) * (b ^ 6 * gu) + wN := by
        have h1 : b ^ 5 * (vT * gu) ≤ (b ^ 6 * vT) * (b ^ 6 * gu) := by
          nlinarith [mul_nonneg hvT hgu]
        have h2 : b ^ 5 * (t0 * gu) ≤ (b ^ 2 * t0) * (b ^ 6 * gu) := by
          nlinarith [mul_nonneg ht0 hgu]
        have h3 := mul_le_mul_of_nonneg_right hb5_inv (show 0 ≤ c / Real.sqrt c * gu by positivity)
        have h4 := mul_le_mul_of_nonneg_right hb5_1 (show 0 ≤ c * Real.sqrt Cv * gu by positivity)
        linarith
private lemma arith_step4_tr {b vT t0 vu wN : ℝ}
    (hb1 : 1 ≤ b) (hvT : 0 ≤ vT) (hvu : 0 ≤ vu) (_hwN : 0 ≤ wN)
    (hibp : t0 ^ 2 ≤ vT ^ 2 + 2 * ((b * vu + 1 + wN) * vT)) :
    (b ^ 3 * t0) ^ 2 ≤ (b ^ 6 * vT) ^ 2 +
      2 * ((b ^ 3 * vu) * (b ^ 6 * vT) + b ^ 6 * vT + wN * (b ^ 6 * vT)) := by
  have hb6_12 : b ^ 6 ≤ (b ^ 6) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hb1 (by norm_num)
  have hb7_9 : b ^ 7 ≤ b ^ 9 := pow_le_pow_right₀ hb1 (by norm_num)
  calc (b ^ 3 * t0) ^ 2 = b ^ 6 * t0 ^ 2 := by ring
    _ ≤ b ^ 6 * (vT ^ 2 + 2 * ((b * vu + 1 + wN) * vT)) :=
        mul_le_mul_of_nonneg_left hibp (by positivity)
    _ = b ^ 6 * vT ^ 2 + 2 * (b ^ 7 * (vu * vT) + b ^ 6 * vT + wN * (b ^ 6 * vT)) := by ring
    _ ≤ (b ^ 6 * vT) ^ 2 + 2 * ((b ^ 3 * vu) * (b ^ 6 * vT) + b ^ 6 * vT + wN * (b ^ 6 * vT)) := by
        have h1 : b ^ 6 * vT ^ 2 ≤ (b ^ 6 * vT) ^ 2 := by nlinarith [sq_nonneg vT]
        have h2 : b ^ 7 * (vu * vT) ≤ (b ^ 3 * vu) * (b ^ 6 * vT) := by
          nlinarith [mul_nonneg hvu hvT]
        linarith
private lemma arith_step5_im {b c K vv vu vT t0 wN : ℝ}
    (hb1 : 1 ≤ b) (_hc : 0 ≤ c) (hK : 0 ≤ K) (_hvv : 0 ≤ vv) (_hvu : 0 ≤ vu)
    (hvT : 0 ≤ vT) (_ht0 : 0 ≤ t0) (hwN : 0 ≤ wN)
    (hle : b * vv ^ 2 ≤ b * vu * vv + (1 / Real.sqrt c) * (vT + t0) +
      b⁻¹ ^ 12 * K * wN) :
    (b ^ 2 * vv) ^ 2 ≤ (b ^ 3 * vu) ^ 2 + (2 / Real.sqrt c) * (b ^ 6 * vT + b ^ 3 * t0) +
      2 * K * wN := by
  have hb3_12 := pow_mul_inv_pow_le_one hb1 (show 3 ≤ 12 by norm_num)
  have hb3_6 : b ^ 3 ≤ b ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hamgm := two_mul_le_add_sq (b ^ 2 * vu) (b ^ 2 * vv)
  have hb23 : (b ^ 2 * vu) ^ 2 ≤ (b ^ 3 * vu) ^ 2 := by
    calc (b ^ 2 * vu) ^ 2 = b ^ 4 * vu ^ 2 := by ring
      _ ≤ b ^ 6 * vu ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by norm_num)) (sq_nonneg vu)
      _ = (b ^ 3 * vu) ^ 2 := by ring
  have h1 : b ^ 3 * (b * vv ^ 2) ≤
      (1 / 2 : ℝ) * (b ^ 3 * vu) ^ 2 + (1 / 2 : ℝ) * (b ^ 2 * vv) ^ 2 +
        (1 / Real.sqrt c) * (b ^ 6 * vT + b ^ 3 * t0) + K * wN := by
    calc b ^ 3 * (b * vv ^ 2)
        ≤ b ^ 3 * (b * vu * vv + (1 / Real.sqrt c) * (vT + t0) +
            b⁻¹ ^ 12 * K * wN) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (b ^ 2 * vu) * (b ^ 2 * vv) + (1 / Real.sqrt c) * (b ^ 3 * vT + b ^ 3 * t0) +
            (b ^ 3 * b⁻¹ ^ 12) * (K * wN) := by ring
      _ ≤ (1 / 2 : ℝ) * (b ^ 3 * vu) ^ 2 + (1 / 2 : ℝ) * (b ^ 2 * vv) ^ 2 +
            (1 / Real.sqrt c) * (b ^ 6 * vT + b ^ 3 * t0) + K * wN := by
          have ha := mul_le_mul_of_nonneg_right hb3_6 hvT
          have hb := mul_le_mul_of_nonneg_right hb3_12 (show 0 ≤ K * wN by positivity)
          have hc' : (1 / Real.sqrt c) * (b ^ 3 * vT + b ^ 3 * t0) ≤
              (1 / Real.sqrt c) * (b ^ 6 * vT + b ^ 3 * t0) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  have hsq : b ^ 3 * (b * vv ^ 2) = (b ^ 2 * vv) ^ 2 := by ring
  have h2 : 2 * ((1 / Real.sqrt c) * (b ^ 6 * vT + b ^ 3 * t0) + K * wN) =
      (2 / Real.sqrt c) * (b ^ 6 * vT + b ^ 3 * t0) + 2 * K * wN := by ring
  linarith [sq_nonneg (b ^ 3 * vu)]

/-- Weighted AM–GM estimate for the left-hand coupling term. -/
lemma arith_step7_amgm {b vu vv : ℝ} (hb2 : 2 ≤ b) :
    2 * ((b * vu) * vv) ≤ (1 / 2 : ℝ) * (b ^ 2 * vu ^ 2) + (1 / 2 : ℝ) * (b ^ 2 * vv ^ 2) := by
  have h2 := two_mul_le_add_sq ((1 / Real.sqrt 2) * (b * vu)) (Real.sqrt 2 * vv)
  have hsq1 : ((1 / Real.sqrt 2) * (b * vu)) ^ 2 = (1 / 2 : ℝ) * (b ^ 2 * vu ^ 2) := by
    rw [mul_pow, one_div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hsq2 : (Real.sqrt 2 * vv) ^ 2 ≤ (1 / 2 : ℝ) * (b ^ 2 * vv ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; have h4 : (4 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [sq_nonneg vv]
  have hprod : 2 * (((1 / Real.sqrt 2) * (b * vu)) * (Real.sqrt 2 * vv)) =
      2 * ((b * vu) * vv) := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hne]
  linarith

/-- Continuity of `ω ↦ ‖R(i ω, A)‖` on `ℝ`. -/
lemma continuous_norm_resolvent_imag {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    Continuous (fun ω : ℝ ↦
      ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((ω : ℂ) * Complex.I)‖) :=
  continuous_norm.comp <| continuous_iff_continuousAt.mpr fun ω ↦
    ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * Complex.I)
      (LinearPMap.analyticOnNhd_resolvent (coupledWaveOp c hc d) _
        (mul_comm (ω : ℂ) Complex.I ▸ imag_mem_resolventSet_coupledWaveOp hc hd ω)).continuousAt
      ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * Complex.I).continuousAt)
private lemma seqRes_eventually_ge_two {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d)
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0)) : ∀ᶠ n in atTop, 2 ≤ β n := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2 : ℝ) 2)
    (continuous_norm_resolvent_imag hc hd).continuousOn
  set M₂ : ℝ := max 1 M₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hW0.const_mul M₂) 1 zero_lt_one
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra! hlt
  have hβ_pos : 0 < β n := zero_lt_one.trans_le (hβ1 n)
  have hres_le : ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((β n : ℂ) * Complex.I)‖ ≤ M₂ := by
    have hb := hM₀ (β n) ⟨by linarith [hβ1 n], hlt.le⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb; exact hb.trans (le_max_right 1 M₀)
  have hmem := mul_comm (β n : ℂ) Complex.I ▸ imag_mem_resolventSet_coupledWaveOp hc hd (β n)
  have hsub :
      ((β n : ℂ) * Complex.I) • (Y n : CoupledWaveSpace c hc) - coupledWaveOp c hc d (Y n) =
        (((β n : ℂ) ^ (12 : ℕ))⁻¹) • scaledRes (β n) (Y n) := by
    dsimp only [scaledRes]
    rw [inv_smul_smul₀ (pow_ne_zero 12 (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))]
  have hinv12 : ((β n) ^ (12 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hβ1 n))
  have h1le : (1 : ℝ) ≤ M₂ * ‖scaledRes (β n) (Y n)‖ := by
    calc (1 : ℝ) = ‖(Y n : CoupledWaveSpace c hc)‖ := (hY1 n).symm
      _ = ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((β n : ℂ) * Complex.I)
            (((β n : ℂ) * Complex.I) • (Y n : CoupledWaveSpace c hc) -
              coupledWaveOp c hc d (Y n))‖ := by rw [LinearPMap.resolvent_smul_sub_apply hmem]
      _ ≤ ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((β n : ℂ) * Complex.I)‖ *
            ‖((β n : ℂ) * Complex.I) • (Y n : CoupledWaveSpace c hc) -
              coupledWaveOp c hc d (Y n)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₂ * (1 * ‖scaledRes (β n) (Y n)‖) := by
          rw [hsub, norm_smul, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hβ_pos.le]
          exact mul_le_mul hres_le (mul_le_mul_of_nonneg_right hinv12 (norm_nonneg _))
            (by positivity) (by positivity)
      _ = M₂ * ‖scaledRes (β n) (Y n)‖ := by ring
  have hlt1 := hN n hn
  rw [mul_zero, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1; linarith
private lemma seqRes_right_u_bounds {c : ℝ} {hc : 0 < c} {d : ℝ} (hd : 0 < d)
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.grad (u2R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (β n) ^ (7 : ℕ) * ‖W12Complex.grad (u1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖) atTop (𝓝 0) := by
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ zero_lt_one.trans_le (hβ1 n)
  have h1 : Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.grad (u2R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun n ↦ mul_nonneg (pow_nonneg (hβ_pos n).le _) (norm_nonneg _)) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) (by simpa using hW0.div_const d)
    have hre : (⟪scaledRes (β n) (Y n), (Y n : CoupledWaveSpace c hc)⟫_ℂ).re =
        d * ((β n) ^ (6 : ℕ) * ‖W12Complex.grad (u2R (Y n))‖) ^ 2 := by
      dsimp only [scaledRes, u2R]
      rw [inner_smul_left, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
        map_pow, Complex.conj_ofReal, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
        Complex.sub_re, re_inner_coupledWaveOp_self, lpRestrictRightL_grad]
      have hre0 : ((starRingEnd ℂ) ((β n : ℂ) * Complex.I) *
          (RCLike.ofReal ‖(Y n : CoupledWaveSpace c hc)‖ ^ 2)).re = 0 := by
        simp [← Complex.ofReal_pow]
      rw [hre0]; ring
    calc ((β n) ^ (6 : ℕ) * ‖W12Complex.grad (u2R (Y n))‖) ^ 2
        = (⟪scaledRes (β n) (Y n), (Y n : CoupledWaveSpace c hc)⟫_ℂ).re / d := by
            rw [hre, mul_div_cancel_left₀ _ hd.ne']
      _ ≤ ‖⟪scaledRes (β n) (Y n), (Y n : CoupledWaveSpace c hc)⟫_ℂ‖ / d :=
            div_le_div_of_nonneg_right (Complex.re_le_norm _) hd.le
      _ ≤ (‖scaledRes (β n) (Y n)‖ * ‖(Y n : CoupledWaveSpace c hc)‖) / d :=
            div_le_div_of_nonneg_right (norm_inner_le_norm _ _) hd.le
      _ = ‖scaledRes (β n) (Y n)‖ / d := by rw [hY1 n, mul_one]
  have h2 : Tendsto (fun n ↦ (β n) ^ (7 : ℕ) * ‖W12Complex.grad (u1R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_ev_le (fun n ↦ mul_nonneg (pow_nonneg (hβ_pos n).le _) (norm_nonneg _))
      (Eventually.of_forall fun n ↦ ?_) (by simpa using h1.add hW0)
    have hsp : (β n) ^ (7 : ℕ) * ‖W12Complex.grad (u1R (Y n))‖ =
        ‖((β n : ℂ) ^ (6 : ℕ)) • (((β n : ℂ) * Complex.I) • W12Complex.grad (u1R (Y n)))‖ := by
      rw [norm_smul, norm_imag_smul (hβ_pos n).le, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hβ_pos n).le]; ring
    have hpow6 : ((β n : ℂ) ^ (6 : ℕ)) * (((β n : ℂ)⁻¹) ^ (12 : ℕ)) = ((β n : ℂ)⁻¹) ^ (6 : ℕ) := by
      rw [show (12 : ℕ) = 6 + 6 by norm_num, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hβ_pos n).ne'), one_pow, one_mul]
    rw [hsp, eq_add_of_sub_eq (scaledRes_eq1R (hβ_pos n).ne' (Y n)), add_comm, smul_add,
      smul_smul, hpow6]
    calc ‖((β n : ℂ) ^ (6 : ℕ)) • W12Complex.grad (u2R (Y n)) + (((β n : ℂ)⁻¹) ^ (6 : ℕ)) •
            lpRestrictRightL (W12Complex.grad (scaledRes (β n) (Y n)).u1.1)‖
        ≤ ‖((β n : ℂ) ^ (6 : ℕ)) • W12Complex.grad (u2R (Y n))‖ + ‖(((β n : ℂ)⁻¹) ^ (6 : ℕ)) •
            lpRestrictRightL (W12Complex.grad (scaledRes (β n) (Y n)).u1.1)‖ := norm_add_le _ _
      _ ≤ (β n) ^ (6 : ℕ) * ‖W12Complex.grad (u2R (Y n))‖ + ‖scaledRes (β n) (Y n)‖ := by
          rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hβ_pos n).le,
            norm_inv_pow_smul (hβ_pos n).le]
          have hWu := (norm_lpRestrictRightL_le _).trans (norm_grad_u1_le (scaledRes (β n) (Y n)))
          have :=
            mul_le_mul_of_nonneg_right (inv_pow_le_one (hβ1 n) 6)
              (norm_nonneg (scaledRes (β n) (Y n)))
          have := mul_le_mul_of_nonneg_left hWu (pow_nonneg (inv_nonneg.mpr (hβ_pos n).le) 6)
          linarith
  have h3 : Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_ev_le (fun n ↦ mul_nonneg (pow_nonneg (hβ_pos n).le _) (norm_nonneg _))
      (Eventually.of_forall fun n ↦ ?_) (by simpa using h2.add (h1.const_mul |d|))
    rw [value_TR]
    have htri : ‖W12Complex.grad (u1R (Y n)) + (d : ℂ) • W12Complex.grad (u2R (Y n))‖ ≤
        ‖W12Complex.grad (u1R (Y n))‖ + |d| * ‖W12Complex.grad (u2R (Y n))‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])
    have hb67 : (β n) ^ (6 : ℕ) * ‖W12Complex.grad (u1R (Y n))‖ ≤
        (β n) ^ (7 : ℕ) * ‖W12Complex.grad (u1R (Y n))‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hβ1 n) (by norm_num)) (norm_nonneg _)
    calc (β n) ^ (6 : ℕ) *
            ‖W12Complex.grad (u1R (Y n)) + (d : ℂ) • W12Complex.grad (u2R (Y n))‖
        ≤ (β n) ^ (6 : ℕ) *
            (‖W12Complex.grad (u1R (Y n))‖ + |d| * ‖W12Complex.grad (u2R (Y n))‖) :=
          mul_le_mul_of_nonneg_left htri (pow_nonneg (hβ_pos n).le _)
      _ ≤ (β n) ^ (7 : ℕ) * ‖W12Complex.grad (u1R (Y n))‖ +
            |d| * ((β n) ^ (6 : ℕ) * ‖W12Complex.grad (u2R (Y n))‖) := by
          have hring : (β n) ^ (6 : ℕ) * (|d| * ‖W12Complex.grad (u2R (Y n))‖) =
              |d| * ((β n) ^ (6 : ℕ) * ‖W12Complex.grad (u2R (Y n))‖) := by ring
          linarith
  exact ⟨h1, h2, h3⟩
private lemma seqRes_step3_aux {c : ℝ} (hc : 0 < c) {d : ℝ}
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0))
    (h_b6_vTR : Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (β n) ^ (2 : ℕ) * ‖trR0 (TR (Y n))‖) atTop (𝓝 0) ∧
    ∃ Cv : ℝ, 0 < Cv ∧ ∀ᶠ n in atTop, ‖trR0 (dv1R (Y n))‖ ≤ Real.sqrt Cv * β n := by
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ zero_lt_one.trans_le (hβ1 n)
  have hu2R_le1 : ∀ n, ‖W12Complex.value (u2R (Y n))‖ ≤ 1 := fun n ↦ by
    rw [value_u2R]; exact (norm_lpRestrictRightL_le _).trans ((norm_u2_le _).trans_eq (hY1 n))
  have hv2R_le1 : ∀ n, ‖W12Complex.value (v2R (Y n))‖ ≤ 1 := fun n ↦ by
    rw [value_v2R]; exact (norm_lpRestrictRightL_le _).trans ((norm_v2_le _).trans_eq (hY1 n))
  have hTR_grad_le : ∀ᶠ n in atTop, ‖W12Complex.grad (TR (Y n))‖ ≤ 3 * β n := by
    filter_upwards [(tendsto_order.mp hW0).2 1 zero_lt_one] with n hnW
    have h3 := scaledRes_eq3R (hβ_pos n).ne' (Y n)
    have hgT : W12Complex.grad (TR (Y n)) =
        ((β n : ℂ) * Complex.I) • W12Complex.value (u2R (Y n)) + W12Complex.value (v2R (Y n)) -
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes (β n) (Y n)).u2 := by
      rw [← h3]; abel
    have htri : ‖W12Complex.grad (TR (Y n))‖ ≤ β n * ‖W12Complex.value (u2R (Y n))‖ +
        ‖W12Complex.value (v2R (Y n))‖ + ‖lpRestrictRightL (scaledRes (β n) (Y n)).u2‖ := by
      rw [hgT]; refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_inv12_smul_le (hβ1 n) _))
      rw [← norm_imag_smul (hβ_pos n).le]; exact norm_add_le _ _
    have hWu2 :=
      ((norm_lpRestrictRightL_le _).trans (norm_u2_le (scaledRes (β n) (Y n)))).trans hnW.le
    have := hu2R_le1 n; have := hv2R_le1 n; have := hβ1 n
    nlinarith [norm_nonneg (W12Complex.value (u2R (Y n)))]
  have h_b2_TR0 : Tendsto (fun n ↦ (β n) ^ (2 : ℕ) * ‖trR0 (TR (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun n ↦ mul_nonneg (pow_nonneg (hβ_pos n).le _) (norm_nonneg _)) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _) ?_
      (by simpa using (h_b6_vTR.pow 2).add (h_b6_vTR.const_mul 6))
    filter_upwards [hTR_grad_le] with n hgTR
    refine arith_step3_tr (hβ1 n) (norm_nonneg _) (norm_nonneg _)
      ((norm_trR0_sq_le (TR (Y n))).trans (by gcongr))
  set Cv : ℝ := (1 / Real.sqrt c) ^ 2 + 2 * (1 / Real.sqrt c) * (3 / c)
  have hvd_le : ∀ n, ‖W12Complex.value (dv1R (Y n))‖ ≤ 1 / Real.sqrt c := fun n ↦ by
    rw [value_dv1R]; unfold v1R; rw [← lpRestrictRightL_grad]
    exact (norm_lpRestrictRightL_le _).trans
      ((norm_grad_v1_le _).trans_eq (by rw [hY1 n, mul_one]))
  have h_dv1R0 : ∀ᶠ n in atTop, ‖trR0 (dv1R (Y n))‖ ≤ Real.sqrt Cv * β n := by
    filter_upwards [(tendsto_order.mp hW0).2 1 zero_lt_one] with n hnW
    have h4 := scaledRes_eq4R (hβ_pos n).ne' (Y n)
    have hge : (c : ℂ) • W12Complex.grad (dv1R (Y n)) =
        ((β n : ℂ) * Complex.I) • W12Complex.value (v2R (Y n)) - W12Complex.value (u2R (Y n)) -
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes (β n) (Y n)).v2 := by
      rw [← h4]; abel
    have hnrm := congrArg norm hge
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hnrm
    have htri : c * ‖W12Complex.grad (dv1R (Y n))‖ ≤ β n * ‖W12Complex.value (v2R (Y n))‖ +
        ‖W12Complex.value (u2R (Y n))‖ + ‖lpRestrictRightL (scaledRes (β n) (Y n)).v2‖ := by
      rw [hnrm]; refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_inv12_smul_le (hβ1 n) _))
      rw [← norm_imag_smul (hβ_pos n).le]; exact norm_sub_le _ _
    have hWv2 :=
      ((norm_lpRestrictRightL_le _).trans (norm_v2_le (scaledRes (β n) (Y n)))).trans hnW.le
    have := hu2R_le1 n; have := hv2R_le1 n; have := hβ1 n
    have hgd_le : ‖W12Complex.grad (dv1R (Y n))‖ ≤ (3 / c) * β n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith [norm_nonneg (W12Complex.value (v2R (Y n)))]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by dsimp only [Cv]; positivity)]
    have htr := norm_trR0_sq_le (dv1R (Y n)); have hvd := hvd_le n
    have hb2 : (1 : ℝ) ≤ (β n) ^ 2 := one_le_pow₀ (hβ1 n)
    have hb_le_b2 : β n ≤ (β n) ^ 2 := by nlinarith [hβ1 n]
    have hvd_sq : ‖W12Complex.value (dv1R (Y n))‖ ^ 2 ≤ (1 / Real.sqrt c) ^ 2 * (β n) ^ 2 := by
      nlinarith [norm_nonneg (W12Complex.value (dv1R (Y n))),
        show 0 ≤ 1 / Real.sqrt c by positivity]
    have hcross : 2 * ‖W12Complex.value (dv1R (Y n))‖ * ‖W12Complex.grad (dv1R (Y n))‖ ≤
        2 * (1 / Real.sqrt c) * (3 / c) * (β n) ^ 2 := by
      calc 2 * ‖W12Complex.value (dv1R (Y n))‖ * ‖W12Complex.grad (dv1R (Y n))‖
          ≤ 2 * (1 / Real.sqrt c) * ((3 / c) * β n) := by gcongr
        _ ≤ 2 * (1 / Real.sqrt c) * ((3 / c) * (β n) ^ 2) := by gcongr
        _ = 2 * (1 / Real.sqrt c) * (3 / c) * (β n) ^ 2 := by ring
    dsimp only [Cv]; linarith
  exact ⟨h_b2_TR0, Cv, by dsimp only [Cv]; positivity, h_dv1R0⟩
private lemma seqRes_step3_u2R {c : ℝ} (hc : 0 < c) {d : ℝ}
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hβ2 : ∀ᶠ n in atTop, 2 ≤ β n)
    (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0))
    (h_b6_gu2R : Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.grad (u2R (Y n))‖) atTop (𝓝 0))
    (h_b6_vTR : Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖W12Complex.value (u2R (Y n))‖) atTop (𝓝 0) := by
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ zero_lt_one.trans_le (hβ1 n)
  obtain ⟨h_b2_TR0, Cv, hCv, h_dv1R0⟩ := seqRes_step3_aux hc β Y hβ1 hY1 hW0 h_b6_vTR
  have hu2R_le1 : ∀ n, ‖W12Complex.value (u2R (Y n))‖ ≤ 1 := fun n ↦ by
    rw [value_u2R]; exact (norm_lpRestrictRightL_le _).trans ((norm_u2_le _).trans_eq (hY1 n))
  have hu2R_0 : ∀ n, ‖trR0 (u2R (Y n))‖ ≤ ‖W12Complex.grad (u2R (Y n))‖ := fun n ↦
    norm_trR0_le_of_right_zero _
      (trace_right_unit_eq_zero_of_mem_w12Zero
        (domU2W12_mem_w12ZeroSubmodule (Y n : coupledWaveDomain c hc d)))
  have hvd_le : ∀ n, ‖W12Complex.value (dv1R (Y n))‖ ≤ 1 / Real.sqrt c := fun n ↦ by
    rw [value_dv1R]; unfold v1R; rw [← lpRestrictRightL_grad]
    exact (norm_lpRestrictRightL_le _).trans
      ((norm_grad_v1_le _).trans_eq (by rw [hY1 n, mul_one]))
  refine tendsto_zero_of_sq (fun n ↦ mul_nonneg (pow_nonneg (hβ_pos n).le _) (norm_nonneg _)) ?_
  refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _) ?_
    (by simpa using ((((((hW0.add (h_b6_vTR.mul h_b6_gu2R)).add (h_b2_TR0.mul h_b6_gu2R)).add
      (h_b6_gu2R.const_mul (c / Real.sqrt c))).add
      (h_b6_gu2R.const_mul (c * Real.sqrt Cv))).add hW0).const_mul 2))
  filter_upwards [h_dv1R0, hβ2] with n hdv0 hβn2
  have h3 := scaledRes_eq3R (hβ_pos n).ne' (Y n)
  have h4 := scaledRes_eq4R (hβ_pos n).ne' (Y n)
  have hzn_ne : ((β n : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hβ_pos n).ne') Complex.I_ne_zero
  have hv2_sub : W12Complex.value (v2R (Y n)) = -(Complex.I * ((β n : ℂ)⁻¹)) •
      ((c : ℂ) • W12Complex.grad (dv1R (Y n)) + W12Complex.value (u2R (Y n)) +
        (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes (β n) (Y n)).v2) := by
    have hinv_z : ((β n : ℂ) * Complex.I)⁻¹ = -(Complex.I * ((β n : ℂ)⁻¹)) := by
      rw [mul_inv, Complex.inv_I]; ring
    have h4' := congrArg (fun f ↦ ((β n : ℂ) * Complex.I)⁻¹ • f) h4
    rw [smul_sub, smul_sub, inv_smul_smul₀ hzn_ne, hinv_z] at h4'
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h4'
    rw [h4', smul_add, smul_add, neg_smul]; abel
  have hip := congrArg (fun f ↦ ⟪f, W12Complex.value (u2R (Y n))⟫_ℂ) h3
  have h_neg_conj : (starRingEnd ℂ) (-(Complex.I * ((β n : ℂ)⁻¹))) =
      Complex.I * ((β n : ℂ)⁻¹) := by simp
  have hu2_right0 : W12Complex.intervalRepresentative zero_lt_one (u2R (Y n))
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 :=
    trace_right_unit_eq_zero_of_mem_w12Zero
      (domU2W12_mem_w12ZeroSubmodule (Y n : coupledWaveDomain c hc d))
  rw [hv2_sub] at hip
  rw [inner_add_left, inner_sub_left, inner_smul_imag_self,
    inner_smul_left, h_neg_conj, inner_add_left, inner_add_left,
    inner_grad_value_unit_of_right_zero _ _ hu2_right0,
    inner_smul_left,
    inner_grad_value_unit_of_right_zero _ _ hu2_right0,
    inner_smul_left, inner_self_eq_norm_sq_to_K] at hip
  rw [mul_add, mul_add] at hip
  have him1 : (-Complex.I * (β n : ℂ) * ((‖W12Complex.value (u2R (Y n))‖ ^ 2 : ℝ) : ℂ)).im =
      -β n * ‖W12Complex.value (u2R (Y n))‖ ^ 2 := by
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him2 : (Complex.I * ((β n : ℂ)⁻¹) *
      (RCLike.ofReal ‖W12Complex.value (u2R (Y n))‖ ^ 2)).im =
      (β n)⁻¹ * ‖W12Complex.value (u2R (Y n))‖ ^ 2 := by
    rw [← RCLike.ofReal_pow, ← Complex.ofReal_inv]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have him' := congrArg Complex.im hip
  simp only [Complex.add_im, Complex.sub_im, Complex.conj_ofReal] at him'; rw [him1, him2] at him'
  have ht_rhs : |(⟪(((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes (β n) (Y n)).u2,
      W12Complex.value (u2R (Y n))⟫_ℂ).im| ≤ (β n)⁻¹ ^ (12 : ℕ) * ‖scaledRes (β n) (Y n)‖ := by
    refine ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)).trans ?_
    rw [norm_inv_pow_smul (hβ_pos n).le]
    have hinv_nn : 0 ≤ (β n)⁻¹ ^ (12 : ℕ) := pow_nonneg (inv_nonneg.mpr (hβ_pos n).le) 12
    calc (β n)⁻¹ ^ (12 : ℕ) * ‖lpRestrictRightL (scaledRes (β n) (Y n)).u2‖ *
            ‖W12Complex.value (u2R (Y n))‖
        ≤ (β n)⁻¹ ^ (12 : ℕ) * ‖scaledRes (β n) (Y n)‖ * 1 := by
          gcongr
          · exact (norm_lpRestrictRightL_le _).trans (norm_u2_le _)
          · exact hu2R_le1 n
      _ = (β n)⁻¹ ^ (12 : ℕ) * ‖scaledRes (β n) (Y n)‖ := mul_one _
  have ht_tr : |(-(-⟪W12Complex.value (TR (Y n)), W12Complex.grad (u2R (Y n))⟫_ℂ -
      (starRingEnd ℂ) (trR0 (TR (Y n))) * trR0 (u2R (Y n)))).im| ≤
      ‖W12Complex.value (TR (Y n))‖ * ‖W12Complex.grad (u2R (Y n))‖ +
        ‖trR0 (TR (Y n))‖ * ‖W12Complex.grad (u2R (Y n))‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_; rw [norm_neg, neg_sub_left, norm_neg]
    have h1 := norm_inner_le_norm (𝕜 := ℂ)
      (W12Complex.value (TR (Y n))) (W12Complex.grad (u2R (Y n)))
    have h2 : ‖(starRingEnd ℂ) (trR0 (TR (Y n))) * trR0 (u2R (Y n))‖ ≤
        ‖trR0 (TR (Y n))‖ * ‖W12Complex.grad (u2R (Y n))‖ := by
      rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_left (hu2R_0 n) (norm_nonneg _)
    linarith [norm_add_le ((starRingEnd ℂ) (trR0 (TR (Y n))) * trR0 (u2R (Y n)))
      (⟪W12Complex.value (TR (Y n)), W12Complex.grad (u2R (Y n))⟫_ℂ)]
  have ht_dv : |(Complex.I * ((β n : ℂ)⁻¹) * ((c : ℂ) *
      (-⟪W12Complex.value (dv1R (Y n)), W12Complex.grad (u2R (Y n))⟫_ℂ -
        (starRingEnd ℂ) (trR0 (dv1R (Y n))) * trR0 (u2R (Y n))))).im| ≤
      (β n)⁻¹ * c * ((1 / Real.sqrt c) * ‖W12Complex.grad (u2R (Y n))‖ +
        (Real.sqrt Cv * β n) * ‖W12Complex.grad (u2R (Y n))‖) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hβ_pos n).le,
      Real.norm_of_nonneg hc.le, sub_eq_add_neg, ← neg_add, norm_neg, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (show 0 ≤ (β n)⁻¹ * c by positivity)
    · exact (norm_inner_le_norm (𝕜 := ℂ) (W12Complex.value (dv1R (Y n)))
        (W12Complex.grad (u2R (Y n)))).trans
        (mul_le_mul_of_nonneg_right (hvd_le n) (norm_nonneg _))
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hdv0 (hu2R_0 n) (norm_nonneg _) (by positivity)
  have ht_v2 : |(Complex.I * ((β n : ℂ)⁻¹) *
      ((starRingEnd ℂ) (((β n : ℂ)⁻¹) ^ (12 : ℕ)) *
        ⟪lpRestrictRightL (scaledRes (β n) (Y n)).v2, W12Complex.value (u2R (Y n))⟫_ℂ)).im| ≤
      (β n)⁻¹ ^ (13 : ℕ) * ‖scaledRes (β n) (Y n)‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_conj,
      norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hβ_pos n).le]
    have hinv_nn : 0 ≤ (β n)⁻¹ ^ (12 : ℕ) := pow_nonneg (inv_nonneg.mpr (hβ_pos n).le) 12
    calc (β n)⁻¹ * ((β n)⁻¹ ^ (12 : ℕ) *
            ‖⟪lpRestrictRightL (scaledRes (β n) (Y n)).v2, W12Complex.value (u2R (Y n))⟫_ℂ‖)
        ≤ (β n)⁻¹ * ((β n)⁻¹ ^ (12 : ℕ) * (‖scaledRes (β n) (Y n)‖ * 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_) hinv_nn) (show 0 ≤ (β n)⁻¹ by positivity)
          gcongr
          · exact (norm_lpRestrictRightL_le _).trans (norm_v2_le _)
          · exact hu2R_le1 n
      _ = (β n)⁻¹ ^ (13 : ℕ) * ‖scaledRes (β n) (Y n)‖ := by rw [mul_one, ← mul_assoc, ← pow_succ']
  have hinv_le : (β n)⁻¹ ≤ (1 / 2 : ℝ) * β n := by
    have h1 : (β n)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hβn2
    linarith
  have hhalf : (1 / 2 : ℝ) * (β n * ‖W12Complex.value (u2R (Y n))‖ ^ 2) ≤
      (β n - (β n)⁻¹) * ‖W12Complex.value (u2R (Y n))‖ ^ 2 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have htr_im_eq : (-(-⟪W12Complex.value (TR (Y n)), W12Complex.grad (u2R (Y n))⟫_ℂ -
      (starRingEnd ℂ) (trR0 (TR (Y n))) * trR0 (u2R (Y n)))).im =
      (⟪W12Complex.value (TR (Y n)), W12Complex.grad (u2R (Y n))⟫_ℂ).im +
        ((starRingEnd ℂ) (trR0 (TR (Y n))) * trR0 (u2R (Y n))).im := by
    simp only [Complex.neg_im, Complex.sub_im]; ring
  rw [htr_im_eq] at ht_tr; simp only [RCLike.star_def] at him'
  have him'_tr : -((-⟪W12Complex.value (TR (Y n)), W12Complex.grad (u2R (Y n))⟫_ℂ).im -
      ((starRingEnd ℂ) (trR0 (TR (Y n))) * trR0 (u2R (Y n))).im) =
      (⟪W12Complex.value (TR (Y n)), W12Complex.grad (u2R (Y n))⟫_ℂ).im +
        ((starRingEnd ℂ) (trR0 (TR (Y n))) * trR0 (u2R (Y n))).im := by
    simp only [neg_sub, Complex.neg_im]; ring
  rw [sub_eq_add_neg, him'_tr] at him'
  have h_im_le : β n * ((1 / Real.sqrt 2) * ‖W12Complex.value (u2R (Y n))‖) ^ 2 ≤
      (β n)⁻¹ ^ (12 : ℕ) * ‖scaledRes (β n) (Y n)‖ +
        (‖W12Complex.value (TR (Y n))‖ * ‖W12Complex.grad (u2R (Y n))‖ +
          ‖trR0 (TR (Y n))‖ * ‖W12Complex.grad (u2R (Y n))‖) +
        (β n)⁻¹ * c * ((1 / Real.sqrt c) * ‖W12Complex.grad (u2R (Y n))‖ +
          (Real.sqrt Cv * β n) * ‖W12Complex.grad (u2R (Y n))‖) +
        (β n)⁻¹ ^ (13 : ℕ) * ‖scaledRes (β n) (Y n)‖ := by
    have hsq2 : β n * ((1 / Real.sqrt 2) * ‖W12Complex.value (u2R (Y n))‖) ^ 2 =
        (1 / 2 : ℝ) * (β n * ‖W12Complex.value (u2R (Y n))‖ ^ 2) := by
      rw [mul_pow, one_div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hsq2, sub_mul] at *; simp only [neg_mul] at him'
    linarith [him', hhalf, (abs_le.mp ht_rhs).1,
      (abs_le.mp ht_tr).2, (abs_le.mp ht_dv).2, (abs_le.mp ht_v2).2]
  have h_bd := arith_step3_im (hβ1 n) hc.le hCv.le
    (by positivity) (norm_nonneg _) (norm_nonneg _) (by positivity) h_im_le
  have hsq3 : ((β n) ^ (3 : ℕ) * ((1 / Real.sqrt 2) * ‖W12Complex.value (u2R (Y n))‖)) ^ 2 =
      (1 / 2 : ℝ) * ((β n) ^ (3 : ℕ) * ‖W12Complex.value (u2R (Y n))‖) ^ 2 := by
    rw [mul_pow, mul_pow, one_div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hsq3, Real.div_sqrt] at h_bd; linarith [h_bd]
private lemma seqRes_step4_traces {c : ℝ} {hc : 0 < c} {d : ℝ}
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0))
    (h_b7_gu1R : Tendsto (fun n ↦ (β n) ^ (7 : ℕ) * ‖W12Complex.grad (u1R (Y n))‖) atTop (𝓝 0))
    (h_b6_vTR : Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖) atTop (𝓝 0))
    (h_b3_vu2R : Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖W12Complex.value (u2R (Y n))‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖trR0 (TR (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (β n) ^ (7 : ℕ) * ‖trR0 (u1R (Y n))‖) atTop (𝓝 0) := by
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ zero_lt_one.trans_le (hβ1 n)
  have hTR0 : Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖trR0 (TR (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun n ↦ mul_nonneg (pow_nonneg (hβ_pos n).le _) (norm_nonneg _)) ?_
    have hlimTR : Tendsto (fun n ↦ ((β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖) ^ 2 +
        2 * (((β n) ^ (3 : ℕ) * ‖W12Complex.value (u2R (Y n))‖) *
            ((β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖) +
          (β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖ +
          ‖scaledRes (β n) (Y n)‖ * ((β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖)))
        atTop (𝓝 0) := by
      simpa using (h_b6_vTR.pow 2).add
        ((((h_b3_vu2R.mul h_b6_vTR).add h_b6_vTR).add (hW0.mul h_b6_vTR)).const_mul 2)
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _) (Eventually.of_forall fun n ↦ ?_) hlimTR
    have hibp := ibp_right_linear_weight zero_lt_one (TR (Y n))
    simp only [sub_zero, one_mul] at hibp
    have h3 := scaledRes_eq3R (hβ_pos n).ne' (Y n)
    have hgT : W12Complex.grad (TR (Y n)) =
        ((β n : ℂ) * Complex.I) • W12Complex.value (u2R (Y n)) + W12Complex.value (v2R (Y n)) -
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes (β n) (Y n)).u2 := by
      rw [← h3]; abel
    have h_int_bd : |(∫ t in Ioo (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) *
        (W12Complex.grad (TR (Y n)) t * star (W12Complex.value (TR (Y n)) t))).re| ≤
        (β n * ‖W12Complex.value (u2R (Y n))‖ + 1 + ‖scaledRes (β n) (Y n)‖) *
          ‖W12Complex.value (TR (Y n))‖ := by
      refine (abs_re_one_sub_inner_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hgT]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [← norm_imag_smul (hβ_pos n).le]
        have hv2 : ‖W12Complex.value (v2R (Y n))‖ ≤ 1 := by
          rw [value_v2R]
          exact (norm_lpRestrictRightL_le _).trans ((norm_v2_le _).trans_eq (hY1 n))
        exact (norm_add_le _ _).trans (by gcongr)
      · exact (norm_inv12_smul_le (hβ1 n) _).trans
          ((norm_lpRestrictRightL_le _).trans (norm_u2_le _))
    refine arith_step4_tr (hβ1 n) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only [trR0] at *; linarith [hibp, (abs_le.mp h_int_bd).1]
  exact ⟨hTR0, tendsto_zero_of_ev_le
    (fun n ↦ mul_nonneg (pow_nonneg (hβ_pos n).le _) (norm_nonneg _))
    (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (norm_trR0_le_of_right_zero _
        (trace_right_unit_eq_zero_of_mem_w12Zero (Y n : CoupledWaveSpace c hc).u1.2))
      (pow_nonneg (hβ_pos n).le _)) h_b7_gu1R⟩
private lemma seqRes_step5_vR {c : ℝ} (hc : 0 < c) {d : ℝ}
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0))
    (h_b6_vTR : Tendsto (fun n ↦ (β n) ^ (6 : ℕ) * ‖W12Complex.value (TR (Y n))‖) atTop (𝓝 0))
    (h_b3_vu2R : Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖W12Complex.value (u2R (Y n))‖) atTop (𝓝 0))
    (h_b3_TR0 : Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖trR0 (TR (Y n))‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (β n) ^ (2 : ℕ) * ‖W12Complex.value (v1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ β n * ‖W12Complex.value (v2R (Y n))‖) atTop (𝓝 0) := by
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ zero_lt_one.trans_le (hβ1 n)
  have hgv1_le : ∀ n, ‖W12Complex.grad (v1R (Y n))‖ ≤ 1 / Real.sqrt c := fun n ↦ by
    unfold v1R; rw [← lpRestrictRightL_grad]
    exact (norm_lpRestrictRightL_le _).trans
      ((norm_grad_v1_le _).trans_eq (by rw [hY1 n, mul_one]))
  have hvv1_le : ∀ n, ‖W12Complex.value (v1R (Y n))‖ ≤ 2 / Real.sqrt c := fun n ↦ by
    have hv : ‖W12Complex.value (v1R (Y n))‖ ≤ (1 - 0) * ‖W12Complex.grad (v1R (Y n))‖ :=
      W12Complex.norm_value_le_mul_norm_grad_of_right_eq_zero zero_lt_one
        (trace_right_unit_eq_zero_of_mem_w12Zero (Y n : CoupledWaveSpace c hc).v1.2)
    rw [sub_zero, one_mul] at hv
    exact hv.trans
      ((hgv1_le n).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg c)))
  have h_vv1R :
      Tendsto (fun n ↦ (β n) ^ (2 : ℕ) * ‖W12Complex.value (v1R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun n ↦ mul_nonneg (pow_nonneg (hβ_pos n).le _) (norm_nonneg _)) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) (by simpa using (((h_b3_vu2R.pow 2).add
        ((h_b6_vTR.add h_b3_TR0).const_mul (2 / Real.sqrt c))).add
        (hW0.const_mul (2 * ((1 + 2 / Real.sqrt c) * (2 / Real.sqrt c))))))
    have h2 := scaledRes_eq2R (hβ_pos n).ne' (Y n)
    have h3 := scaledRes_eq3R (hβ_pos n).ne' (Y n)
    have hcomb : ((β n : ℂ) * Complex.I) • W12Complex.value (v1R (Y n)) =
        -((β n : ℂ) * Complex.I) • W12Complex.value (u2R (Y n)) + W12Complex.grad (TR (Y n)) +
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • (lpRestrictRightL (scaledRes (β n) (Y n)).u2 +
            lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)) := by
      have h2' := eq_add_of_sub_eq h2
      have h3' : W12Complex.value (v2R (Y n)) =
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes (β n) (Y n)).u2 -
            ((β n : ℂ) * Complex.I) • W12Complex.value (u2R (Y n)) +
            W12Complex.grad (TR (Y n)) := by
        rw [← h3]; abel
      rw [h2', h3', smul_add]; module
    have hip := congrArg (fun f ↦ ⟪f, W12Complex.value (v1R (Y n))⟫_ℂ) hcomb
    rw [inner_smul_imag_self, inner_add_left, inner_add_left,
      inner_grad_value_unit_of_right_zero (TR (Y n)) (v1R (Y n))
        (trace_right_unit_eq_zero_of_mem_w12Zero (Y n : CoupledWaveSpace c hc).v1.2)] at hip
    have him := congrArg Complex.im hip; simp only [Complex.add_im] at him
    have him_lhs : (-Complex.I * (β n : ℂ) * ((‖W12Complex.value (v1R (Y n))‖ ^ 2 : ℝ) : ℂ)).im =
        -β n * ‖W12Complex.value (v1R (Y n))‖ ^ 2 := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [him_lhs] at him
    have hv1_0_le := (norm_trR0_le_of_right_zero _
      (trace_right_unit_eq_zero_of_mem_w12Zero (Y n : CoupledWaveSpace c hc).v1.2)).trans
      (hgv1_le n)
    have ht1 : |(⟪-((β n : ℂ) * Complex.I) • W12Complex.value (u2R (Y n)),
        W12Complex.value (v1R (Y n))⟫_ℂ).im| ≤
        β n * ‖W12Complex.value (u2R (Y n))‖ * ‖W12Complex.value (v1R (Y n))‖ := by
      refine ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)).trans ?_
      rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (hβ_pos n).le]
    have ht2 : |((-⟪W12Complex.value (TR (Y n)), W12Complex.grad (v1R (Y n))⟫_ℂ -
        star (trR0 (TR (Y n))) * trR0 (v1R (Y n)))).im| ≤
        (1 / Real.sqrt c) * (‖W12Complex.value (TR (Y n))‖ + ‖trR0 (TR (Y n))‖) := by
      refine (Complex.abs_im_le_norm _).trans ?_; rw [sub_eq_add_neg, ← neg_add, norm_neg]
      refine (norm_add_le _ _).trans ?_
      have ha := (norm_inner_le_norm (𝕜 := ℂ) (W12Complex.value (TR (Y n)))
        (W12Complex.grad (v1R (Y n)))).trans
        (mul_le_mul_of_nonneg_left (hgv1_le n) (norm_nonneg _))
      have hb : ‖star (trR0 (TR (Y n))) * trR0 (v1R (Y n))‖ ≤
          ‖trR0 (TR (Y n))‖ * (1 / Real.sqrt c) := by
        rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left hv1_0_le (norm_nonneg _)
      linarith
    have ht3 : |(⟪(((β n : ℂ)⁻¹) ^ (12 : ℕ)) • (lpRestrictRightL (scaledRes (β n) (Y n)).u2 +
        lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)),
        W12Complex.value (v1R (Y n))⟫_ℂ).im| ≤
        (β n)⁻¹ ^ (12 : ℕ) * ((1 + 2 / Real.sqrt c) * (2 / Real.sqrt c)) *
          ‖scaledRes (β n) (Y n)‖ := by
      refine ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)).trans ?_
      rw [norm_inv_pow_smul (hβ_pos n).le]
      have hu := (norm_lpRestrictRightL_le _).trans (norm_u2_le (scaledRes (β n) (Y n)))
      have hv := (norm_restrict_val_le_of_w12Zero (scaledRes (β n) (Y n)).v1.2).2.trans
        (mul_le_mul_of_nonneg_left (norm_grad_v1_le (scaledRes (β n) (Y n))) (by norm_num))
      have had : ‖lpRestrictRightL (scaledRes (β n) (Y n)).u2 +
          lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)‖ ≤
          (1 + 2 / Real.sqrt c) * ‖scaledRes (β n) (Y n)‖ :=
        (norm_add_le _ _).trans (by
          have : 2 * (1 / Real.sqrt c * ‖scaledRes (β n) (Y n)‖) =
              2 / Real.sqrt c * ‖scaledRes (β n) (Y n)‖ := by ring
          linarith)
      have hinv_nn : 0 ≤ (β n)⁻¹ ^ (12 : ℕ) := pow_nonneg (inv_nonneg.mpr (hβ_pos n).le) 12
      have hsc_nn : 0 ≤ 1 + 2 / Real.sqrt c := by positivity
      calc (β n)⁻¹ ^ (12 : ℕ) * ‖lpRestrictRightL (scaledRes (β n) (Y n)).u2 +
              lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)‖ *
              ‖W12Complex.value (v1R (Y n))‖
          ≤ (β n)⁻¹ ^ (12 : ℕ) * ((1 + 2 / Real.sqrt c) * ‖scaledRes (β n) (Y n)‖) *
              (2 / Real.sqrt c) := by gcongr; exact hvv1_le n
        _ = (β n)⁻¹ ^ (12 : ℕ) * ((1 + 2 / Real.sqrt c) * (2 / Real.sqrt c)) *
              ‖scaledRes (β n) (Y n)‖ := by ring
    have h_le : β n * ‖W12Complex.value (v1R (Y n))‖ ^ 2 ≤
        β n * ‖W12Complex.value (u2R (Y n))‖ * ‖W12Complex.value (v1R (Y n))‖ +
        (1 / Real.sqrt c) * (‖W12Complex.value (TR (Y n))‖ + ‖trR0 (TR (Y n))‖) +
        (β n)⁻¹ ^ (12 : ℕ) * ((1 + 2 / Real.sqrt c) * (2 / Real.sqrt c)) *
          ‖scaledRes (β n) (Y n)‖ := by
      linarith [him, (abs_le.mp ht1).1, (abs_le.mp ht2).1, (abs_le.mp ht3).1]
    exact arith_step5_im (hβ1 n) hc.le (by positivity) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h_le
  have h_vv2R : Tendsto (fun n ↦ β n * ‖W12Complex.value (v2R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_ev_le (fun n ↦ mul_nonneg (hβ_pos n).le (norm_nonneg _))
      (Eventually.of_forall fun n ↦ ?_)
      (by simpa using h_vv1R.add (hW0.const_mul (2 / Real.sqrt c)))
    have h2 := scaledRes_eq2R (hβ_pos n).ne' (Y n)
    have hv2 : W12Complex.value (v2R (Y n)) =
        ((β n : ℂ) * Complex.I) • W12Complex.value (v1R (Y n)) -
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) •
            lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1) := by
      rw [← h2]; abel
    have hvW' := (norm_restrict_val_le_of_w12Zero (scaledRes (β n) (Y n)).v1.2).2.trans
      (mul_le_mul_of_nonneg_left (norm_grad_v1_le (scaledRes (β n) (Y n))) (by norm_num))
    have hb1_12 : β n * (β n)⁻¹ ^ (12 : ℕ) ≤ 1 := by
      simpa using pow_mul_inv_pow_le_one (hβ1 n) (show 1 ≤ 12 by norm_num)
    have hterm : β n * ((β n)⁻¹ ^ (12 : ℕ) *
        ‖lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)‖) ≤
        2 / Real.sqrt c * ‖scaledRes (β n) (Y n)‖ := by
      calc β n * ((β n)⁻¹ ^ (12 : ℕ) *
              ‖lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)‖)
          = (β n * (β n)⁻¹ ^ (12 : ℕ)) *
              ‖lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)‖ := by ring
        _ ≤ 1 * (2 * (1 / Real.sqrt c * ‖scaledRes (β n) (Y n)‖)) :=
            mul_le_mul hb1_12 hvW' (norm_nonneg _) zero_le_one
        _ = 2 / Real.sqrt c * ‖scaledRes (β n) (Y n)‖ := by ring
    calc β n * ‖W12Complex.value (v2R (Y n))‖
        ≤ β n * (‖((β n : ℂ) * Complex.I) • W12Complex.value (v1R (Y n))‖ +
            ‖(((β n : ℂ)⁻¹) ^ (12 : ℕ)) •
              lpRestrictRightL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)‖) := by
          rw [hv2]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hβ_pos n).le
      _ ≤ (β n) ^ (2 : ℕ) * ‖W12Complex.value (v1R (Y n))‖ +
            2 / Real.sqrt c * ‖scaledRes (β n) (Y n)‖ := by
          rw [norm_imag_smul (hβ_pos n).le, norm_inv_pow_smul (hβ_pos n).le]
          linarith [show β n * (β n * ‖W12Complex.value (v1R (Y n))‖) =
            (β n) ^ (2 : ℕ) * ‖W12Complex.value (v1R (Y n))‖ by ring]
  exact ⟨h_vv1R, h_vv2R⟩
private lemma seqRes_step6_dv1R {c : ℝ} (hc : 0 < c) {d : ℝ}
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0))
    (h_b3_vu2R : Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖W12Complex.value (u2R (Y n))‖) atTop (𝓝 0))
    (h_b2_vv1R : Tendsto (fun n ↦ (β n) ^ (2 : ℕ) * ‖W12Complex.value (v1R (Y n))‖) atTop (𝓝 0))
    (h_b1_vv2R : Tendsto (fun n ↦ β n * ‖W12Complex.value (v2R (Y n))‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖W12Complex.grad (v1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ‖trR0 (dv1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ β n * ‖trR0 (v1R (Y n))‖) atTop (𝓝 0) := by
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ zero_lt_one.trans_le (hβ1 n)
  have hvd_le : ∀ n, ‖W12Complex.value (dv1R (Y n))‖ ≤ 1 / Real.sqrt c := fun n ↦ by
    rw [value_dv1R]; unfold v1R; rw [← lpRestrictRightL_grad]
    exact (norm_lpRestrictRightL_le _).trans
      ((norm_grad_v1_le _).trans_eq (by rw [hY1 n, mul_one]))
  have h_vv1R_0 : Tendsto (fun n ↦ ‖W12Complex.value (v1R (Y n))‖) atTop (𝓝 0) :=
    tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hβ1 n)))
      h_b2_vv1R
  have h_gdv1R : Tendsto (fun n ↦ ‖W12Complex.grad (dv1R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_)
      (by simpa using (((h_b1_vv2R.add h_b3_vu2R).add hW0).div_const c))
    have h4 := scaledRes_eq4R (hβ_pos n).ne' (Y n)
    have hge : (c : ℂ) • W12Complex.grad (dv1R (Y n)) =
        ((β n : ℂ) * Complex.I) • W12Complex.value (v2R (Y n)) - W12Complex.value (u2R (Y n)) -
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictRightL (scaledRes (β n) (Y n)).v2 := by
      rw [← h4]; abel
    have hnrm := congrArg norm hge
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hnrm
    have htri : c * ‖W12Complex.grad (dv1R (Y n))‖ ≤ β n * ‖W12Complex.value (v2R (Y n))‖ +
        ‖W12Complex.value (u2R (Y n))‖ + ‖lpRestrictRightL (scaledRes (β n) (Y n)).v2‖ := by
      rw [hnrm]; refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_inv12_smul_le (hβ1 n) _))
      rw [← norm_imag_smul (hβ_pos n).le]; exact norm_sub_le _ _
    have hb3 : 1 ≤ (β n) ^ (3 : ℕ) := one_le_pow₀ (hβ1 n)
    have hWv2 := (norm_lpRestrictRightL_le _).trans (norm_v2_le (scaledRes (β n) (Y n)))
    rw [le_div_iff₀ hc, mul_comm]; nlinarith [norm_nonneg (W12Complex.value (u2R (Y n)))]
  have h_v1R0 : Tendsto (fun n ↦ ‖trR0 (v1R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun _ ↦ norm_nonneg _) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ ?_)
      (by simpa using (h_vv1R_0.pow 2).add (h_vv1R_0.const_mul (2 * (1 / Real.sqrt c))))
    have htr := norm_trR0_sq_le (v1R (Y n))
    have hgv : ‖W12Complex.grad (v1R (Y n))‖ ≤ (Real.sqrt c)⁻¹ := by
      simpa [value_dv1R] using hvd_le n
    nlinarith [norm_nonneg (W12Complex.value (v1R (Y n)))]
  have h_gv1R : Tendsto (fun n ↦ ‖W12Complex.grad (v1R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun _ ↦ norm_nonneg _) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      (by simpa using (((h_gdv1R.mul h_vv1R_0).const_mul 2).add
        ((h_v1R0.pow 2).add (h_gdv1R.const_mul (2 * (1 / Real.sqrt c))))))
    have hibp := weighted_ibp_w12 zero_lt_one (fun _ ↦ 1) (fun _ ↦ 0) continuous_const
      continuous_const (fun t ↦ hasDerivAt_const t (1 : ℝ)) (v1R (Y n)) (dv1R (Y n))
    have hv1_1 : W12Complex.intervalRepresentative zero_lt_one (v1R (Y n))
        ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 :=
      trace_right_unit_eq_zero_of_mem_w12Zero (Y n : CoupledWaveSpace c hc).v1.2
    rw [hv1_1, value_dv1R] at hibp; simp only [Complex.ofReal_zero, zero_mul,
      MeasureTheory.integral_zero, zero_add, Complex.ofReal_one, one_mul, star_zero, mul_zero,
      zero_sub] at hibp
    have hi_diag := integrableOn_real_mul_inner (a := 0) (b := 1) (φ := fun _ ↦ 1) continuous_const
      (W12Complex.grad (v1R (Y n))) (W12Complex.grad (v1R (Y n)))
    have hi_off := integrableOn_real_mul_inner (a := 0) (b := 1) (φ := fun _ ↦ 1) continuous_const
      (W12Complex.grad (dv1R (Y n))) (W12Complex.value (v1R (Y n)))
    simp only [Complex.ofReal_one, one_mul] at hi_diag hi_off
    rw [integral_add hi_diag hi_off] at hibp
    have hdiag_eq : (∫ a in Ioo (0 : ℝ) 1,
        (W12Complex.grad (v1R (Y n)) a * star (W12Complex.grad (v1R (Y n)) a))).re =
        ‖W12Complex.grad (v1R (Y n))‖ ^ 2 := by
      rw [← lp_integral_norm_sq_eq', ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hi_diag]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [Complex.reCLM_apply]
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hibp; rw [Complex.add_re, hdiag_eq, Complex.neg_re] at hre
    have hbd1 := abs_re_integral_mul_inner_le_one measurableSet_Ioo (ψ := fun _ ↦ 1)
      (Complex.continuous_ofReal.comp continuous_const).aestronglyMeasurable
      (fun _ _ ↦ by simp) (W12Complex.grad (dv1R (Y n))) (W12Complex.value (v1R (Y n)))
    simp only [one_mul] at hbd1
    have hbd2 : (-(W12Complex.intervalRepresentative zero_lt_one (dv1R (Y n))
          ⟨0, left_mem_Icc.2 zero_le_one⟩ * star (W12Complex.intervalRepresentative zero_lt_one
            (v1R (Y n)) ⟨0, left_mem_Icc.2 zero_le_one⟩))).re ≤
        ‖trR0 (dv1R (Y n))‖ * ‖trR0 (v1R (Y n))‖ :=
      (Complex.re_le_norm _).trans (by rw [norm_neg, norm_mul, norm_star]; rfl)
    have hamgm : ‖trR0 (dv1R (Y n))‖ * ‖trR0 (v1R (Y n))‖ ≤
        (1 / 2 : ℝ) * ‖trR0 (dv1R (Y n))‖ ^ 2 + (1 / 2 : ℝ) * ‖trR0 (v1R (Y n))‖ ^ 2 := by
      linarith [two_mul_le_add_sq ‖trR0 (dv1R (Y n))‖ ‖trR0 (v1R (Y n))‖]
    have hdv0_sq := norm_trR0_sq_le (dv1R (Y n))
    have hgv : ‖W12Complex.grad (v1R (Y n))‖ ≤ (Real.sqrt c)⁻¹ := by
      simpa [value_dv1R] using hvd_le n
    simp only [value_dv1R] at hdv0_sq; rw [Complex.neg_re] at hbd2; dsimp only [trR0] at *
    linarith [(abs_le.mp hbd1).1, hre, hbd2, hamgm, hdv0_sq, mul_le_mul_of_nonneg_right hgv
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (W12Complex.grad (dv1R (Y n)))))]
  have h_dv1R0 : Tendsto (fun n ↦ ‖trR0 (dv1R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun _ ↦ norm_nonneg _) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      (by simpa using (h_gv1R.pow 2).add ((h_gdv1R.const_mul (1 / Real.sqrt c)).const_mul 2))
    have hibp := ibp_right_linear_weight zero_lt_one (dv1R (Y n))
    simp only [sub_zero, one_mul, value_dv1R] at hibp
    have hbd :=
      abs_re_one_sub_inner_le (W12Complex.grad (dv1R (Y n))) (W12Complex.grad (v1R (Y n)))
    have hbd' := hbd.trans ((mul_le_mul_of_nonneg_left (by simpa [value_dv1R] using hvd_le n)
      (norm_nonneg _)).trans_eq (mul_comm _ _))
    dsimp only [trR0]; linarith [(abs_le.mp hbd').1]
  have h_b1_v1R0 : Tendsto (fun n ↦ β n * ‖trR0 (v1R (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun n ↦ mul_nonneg (hβ_pos n).le (norm_nonneg _)) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      (by simpa using (h_b2_vv1R.pow 2).add ((h_gv1R.mul h_b2_vv1R).const_mul 2))
    have hibp := ibp_right_linear_weight zero_lt_one (v1R (Y n))
    simp only [sub_zero, one_mul] at hibp
    have hbd :=
      abs_re_one_sub_inner_le (W12Complex.grad (v1R (Y n))) (W12Complex.value (v1R (Y n)))
    dsimp only [trR0] at *; set b := β n
    set v0 := ‖W12Complex.intervalRepresentative zero_lt_one (v1R (Y n))
      ⟨0, left_mem_Icc.2 zero_le_one⟩‖
    set vv := ‖W12Complex.value (v1R (Y n))‖; set gv := ‖W12Complex.grad (v1R (Y n))‖
    have h1 : b ^ 2 * vv ^ 2 ≤ (b ^ 2 * vv) ^ 2 := by
      rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (hβ1 n) (by norm_num)) (sq_nonneg vv)
    rw [show (b * v0) ^ 2 = b ^ 2 * v0 ^ 2 by ring, hibp]
    nlinarith [(abs_le.mp hbd).1, sq_nonneg b]
  exact ⟨h_gv1R, h_dv1R0, h_b1_v1R0⟩
/-- Combined frequency and right-hand multiplier bounds on `(0, 1)` and at `0⁺`
(Proposition 5.1, Eq. `(5.1)`, Eqs. `(5.7)`–`(5.29)`): if `‖Y_n‖ = 1` and
`β_n^12 (i β_n I - A) Y_n → 0` with `1 ≤ β_n`, then eventually `2 ≤ β_n`, and all damped-region
norms and `x = 0⁺` interface traces converge to `0` at the required rates. -/
theorem seqRes_right_bounds {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d)
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 2 ≤ β n) ∧
    Tendsto (fun n ↦ (β n) ^ (7 : ℕ) * ‖W12Complex.grad (u1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖W12Complex.value (u2R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (β n) ^ (2 : ℕ) * ‖W12Complex.value (v1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ β n * ‖W12Complex.value (v2R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ‖W12Complex.grad (v1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖trR0 (TR (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (β n) ^ (7 : ℕ) * ‖trR0 (u1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ‖trR0 (dv1R (Y n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ β n * ‖trR0 (v1R (Y n))‖) atTop (𝓝 0) := by
  have hβ_ge2 := seqRes_eventually_ge_two hc hd β Y hβ1 hY1 hW0
  obtain ⟨_, h_b7_gu1R, h_b6_vTR⟩ := seqRes_right_u_bounds hd β Y hβ1 hY1 hW0
  have h_b3_vu2R := seqRes_step3_u2R hc β Y hβ1 hβ_ge2 hY1 hW0 ‹_› h_b6_vTR
  obtain ⟨h_b3_TR0, h_b7_u1R0⟩ := seqRes_step4_traces β Y hβ1 hY1 hW0 h_b7_gu1R h_b6_vTR h_b3_vu2R
  obtain ⟨h_b2_vv1R, h_b1_vv2R⟩ := seqRes_step5_vR hc β Y hβ1 hY1 hW0 h_b6_vTR h_b3_vu2R h_b3_TR0
  obtain ⟨h_gv1R, h_dv1R0, h_b1_v1R0⟩ :=
    seqRes_step6_dv1R hc β Y hβ1 hY1 hW0 h_b3_vu2R h_b2_vv1R h_b1_vv2R
  exact ⟨hβ_ge2, h_b7_gu1R, h_b3_vu2R, h_b2_vv1R, h_b1_vv2R,
    h_gv1R, h_b3_TR0, h_b7_u1R0, h_dv1R0, h_b1_v1R0⟩
end ContradictionSequence
end Papers.arxiv_1909_09838
end
