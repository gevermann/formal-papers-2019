module

public import Papers.arxiv_1909_09838.StrongStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Coupled Wave System with Localized Kelvin–Voigt Damping: Quasimode Construction

Constructs the high-frequency quasimode family `U_{n, B} ∈ coupledWaveDomain c hc d` at the
dispersion frequencies `ω_n` (Eq. `(4.3)`) and secondary wavenumbers `θ_n` (Eq. `(4.51)`) used in
Section 4 of Fathi Hassine and Nadia Souayeh, *Stability for coupled waves with locally disturbed
Kelvin-Voigt damping* (`arXiv:1909.09838v1`, `main.tex`).

On the undamped interval `(-1, 0)`, the quasimode superposes the two dispersion-relation modes at
wavenumbers `θ_n` and `k_n = 2 (n + 1) π`; on the damped interval `(0, 1)`, it matches `v^1, v^1_x`
to an oscillatory wave packet `qmVSinAmp * sin(κ_n (x - 1)) + oscEnvelope κ_n ...`
(`κ_n = ω_n / √c`) and matches `u^1` and `(1 + i ω_n d) u^1_x` using the sum of the reflected
boundary-layer profile `e^{β_{-,n} x} - e^{β_{-,n} (2 - x)}` (`blReflExp`, with
`d β_{-,n}^2 = i ω_n`) and the fast-wave correction `-(c / (d ω_n^2)) v^1`.

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`):
  - Section 4, Eqs. `(4.3)`–`(4.25)` (`main.tex:573–791`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter _root_.MeasureTheory Set TopologicalSpace intervalIntegral TauCeti Sobolev
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Dispersion frequencies `ω_n` and secondary wavenumbers `θ_n` -/

section DispersionFrequencies

/-- Left-interval resonant wavenumber `k_n = 2 (n + 1) π`. -/
def modeWaveNum (n : ℕ) : ℝ :=
  2 * Real.pi * ((n + 1 : ℕ) : ℝ)

/-- Dispersion frequency sequence `ω_n` (Eq. `(4.3)`) at wavenumber `modeWaveNum n`. -/
def omegaSeq (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (((c + 1) * modeWaveNum n ^ 2 + 1 +
    Real.sqrt (((c - 1) * modeWaveNum n ^ 2) ^ 2 + 2 * (c + 1) * modeWaveNum n ^ 2 + 1)) / 2)

/-- Secondary wavenumber sequence `θ_n` (Eq. `(4.51)`) associated to `ω_n`. -/
def thetaSeq (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (((c + 1) / c) * omegaSeq c n ^ 2 - modeWaveNum n ^ 2)

/-- Fast undamped right-interval wavenumber `κ_n = ω_n / √c`. -/
def fastWaveNum (c : ℝ) (n : ℕ) : ℝ :=
  omegaSeq c n / Real.sqrt c

/-- Definitional unfolding of `modeWaveNum`. -/
theorem modeWaveNum_def (n : ℕ) : modeWaveNum n = 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := rfl

/-- Definitional unfolding of `fastWaveNum`. -/
theorem fastWaveNum_def (c : ℝ) (n : ℕ) : fastWaveNum c n = omegaSeq c n / Real.sqrt c := rfl

lemma modeWaveNum_pos (n : ℕ) : 0 < modeWaveNum n := by
  dsimp only [modeWaveNum]; positivity

lemma modeWaveNum_ge (n : ℕ) : 2 * Real.pi ≤ modeWaveNum n := by
  dsimp only [modeWaveNum]
  have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  nlinarith [Real.pi_pos]

lemma sin_modeWaveNum (n : ℕ) : Real.sin (modeWaveNum n) = 0 := by
  dsimp only [modeWaveNum]
  rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by
    push_cast; ring]
  exact Real.sin_nat_mul_pi _

lemma cos_modeWaveNum (n : ℕ) : Real.cos (modeWaveNum n) = 1 := by
  dsimp only [modeWaveNum]
  rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by ring]
  exact Real.cos_nat_mul_two_pi _

lemma omegaSeq_sq_eq {c : ℝ} (hc : 1 < c) (n : ℕ) :
    omegaSeq c n ^ 2 =
      ((c + 1) * modeWaveNum n ^ 2 + 1 +
        Real.sqrt (((c - 1) * modeWaveNum n ^ 2) ^ 2 + 2 * (c + 1) * modeWaveNum n ^ 2 + 1)) /
        2 := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  dsimp only [omegaSeq]
  exact Real.sq_sqrt (by positivity)

lemma omegaSeq_sq_bounds {c : ℝ} (hc : 1 < c) (n : ℕ) :
    c * modeWaveNum n ^ 2 + 1 / 2 < omegaSeq c n ^ 2 ∧
      omegaSeq c n ^ 2 ≤ c * modeWaveNum n ^ 2 + c / (c - 1) := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hk := modeWaveNum_pos n
  set R : ℝ :=
    Real.sqrt (((c - 1) * modeWaveNum n ^ 2) ^ 2 + 2 * (c + 1) * modeWaveNum n ^ 2 + 1)
  have hR_low : (c - 1) * modeWaveNum n ^ 2 < R := by
    have h1 : ((c - 1) * modeWaveNum n ^ 2) ^ 2 <
        ((c - 1) * modeWaveNum n ^ 2) ^ 2 + 2 * (c + 1) * modeWaveNum n ^ 2 + 1 := by
      nlinarith [sq_pos_of_pos hk]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (c - 1) * modeWaveNum n ^ 2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hR_high : R ≤ (c - 1) * modeWaveNum n ^ 2 + (c + 1) / (c - 1) := by
    have h1 : ((c - 1) * modeWaveNum n ^ 2) ^ 2 + 2 * (c + 1) * modeWaveNum n ^ 2 + 1 ≤
        ((c - 1) * modeWaveNum n ^ 2 + (c + 1) / (c - 1)) ^ 2 := by
      have hid : ((c - 1) * modeWaveNum n ^ 2 + (c + 1) / (c - 1)) ^ 2 -
          (((c - 1) * modeWaveNum n ^ 2) ^ 2 + 2 * (c + 1) * modeWaveNum n ^ 2 + 1) =
          4 * c / (c - 1) ^ 2 := by
        field_simp [hc1.ne']; ring
      have hpos : 0 ≤ 4 * c / (c - 1) ^ 2 := by positivity
      linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (Real.sqrt_sq (by positivity : 0 ≤ (c - 1) * modeWaveNum n ^ 2 + (c + 1) / (c - 1)))
  rw [omegaSeq_sq_eq hc n]
  refine ⟨by linarith, ?_⟩
  have htop : ((c + 1) * modeWaveNum n ^ 2 + 1 +
      ((c - 1) * modeWaveNum n ^ 2 + (c + 1) / (c - 1))) / 2 =
      c * modeWaveNum n ^ 2 + c / (c - 1) := by
    field_simp [hc1.ne']; ring
  linarith

lemma omegaSeq_pos {c : ℝ} (hc : 1 < c) (n : ℕ) : 0 < omegaSeq c n := by
  have h := (omegaSeq_sq_bounds hc n).1
  have hnn : 0 ≤ omegaSeq c n := Real.sqrt_nonneg _
  by_contra hle; push Not at hle
  have hsq : omegaSeq c n ^ 2 ≤ 0 := by nlinarith
  have : 0 < c * modeWaveNum n ^ 2 + 1 / 2 := by positivity
  linarith

lemma fastWaveNum_pos {c : ℝ} (hc : 1 < c) (n : ℕ) : 0 < fastWaveNum c n := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hω := omegaSeq_pos hc n
  dsimp only [fastWaveNum]; positivity

lemma c_mul_fastWaveNum_sq {c : ℝ} (hc : 1 < c) (n : ℕ) :
    (c : ℂ) * (fastWaveNum c n : ℂ) ^ 2 = (omegaSeq c n : ℂ) ^ 2 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hreal : c * fastWaveNum c n ^ 2 = omegaSeq c n ^ 2 := by
    dsimp only [fastWaveNum]
    rw [div_pow, Real.sq_sqrt hc0.le, mul_div_cancel₀ _ hc0.ne']
  exact_mod_cast hreal

lemma omegaSeq_dispersion {c : ℝ} (hc : 1 < c) (n : ℕ) :
    (omegaSeq c n ^ 2 - modeWaveNum n ^ 2) *
      (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) = omegaSeq c n ^ 2 := by
  set k : ℝ := modeWaveNum n
  set D : ℝ := ((c - 1) * k ^ 2) ^ 2 + 2 * (c + 1) * k ^ 2 + 1
  have hR_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by positivity)
  have hw_eq : 2 * omegaSeq c n ^ 2 - ((c + 1) * k ^ 2 + 1) = Real.sqrt D := by
    rw [omegaSeq_sq_eq hc n]; ring
  have hquad : (2 * omegaSeq c n ^ 2 - ((c + 1) * k ^ 2 + 1)) ^ 2 = D := by
    rw [hw_eq, hR_sq]
  linear_combination (1 / 4 : ℝ) * hquad

lemma thetaSeq_sq_eq {c : ℝ} (hc : 1 < c) (n : ℕ) :
    thetaSeq c n ^ 2 = ((c + 1) / c) * omegaSeq c n ^ 2 - modeWaveNum n ^ 2 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlow := (omegaSeq_sq_bounds hc n).1
  have hnn : 0 ≤ ((c + 1) / c) * omegaSeq c n ^ 2 - modeWaveNum n ^ 2 := by
    have : ((c + 1) / c) * (c * modeWaveNum n ^ 2 + 1 / 2) - modeWaveNum n ^ 2 =
        c * modeWaveNum n ^ 2 + (c + 1) / (2 * c) := by field_simp [hc0.ne']; ring
    have : 0 < c * modeWaveNum n ^ 2 + (c + 1) / (2 * c) := by positivity
    nlinarith [show (1 : ℝ) < (c + 1) / c by rw [one_lt_div hc0]; linarith]
  exact Real.sq_sqrt hnn

lemma thetaSeq_sq_bounds {c : ℝ} (hc : 1 < c) (n : ℕ) :
    c * modeWaveNum n ^ 2 + (c + 1) / (2 * c) < thetaSeq c n ^ 2 ∧
      thetaSeq c n ^ 2 ≤ c * modeWaveNum n ^ 2 + (c + 1) / (c - 1) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have ⟨hlow, hhigh⟩ := omegaSeq_sq_bounds hc n
  rw [thetaSeq_sq_eq hc n]
  have hpos_ratio : 0 < (c + 1) / c := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : ((c + 1) / c) * (c * modeWaveNum n ^ 2 + 1 / 2) - modeWaveNum n ^ 2 =
        c * modeWaveNum n ^ 2 + (c + 1) / (2 * c) := by field_simp [hc0.ne']; ring
    nlinarith
  · have h2 : ((c + 1) / c) * (c * modeWaveNum n ^ 2 + c / (c - 1)) - modeWaveNum n ^ 2 =
        c * modeWaveNum n ^ 2 + (c + 1) / (c - 1) := by field_simp [hc0.ne', hc1.ne']; ring
    nlinarith

lemma thetaSeq_pos {c : ℝ} (hc : 1 < c) (n : ℕ) : 0 < thetaSeq c n := by
  have h := (thetaSeq_sq_bounds hc n).1
  have hnn : 0 ≤ thetaSeq c n := Real.sqrt_nonneg _
  by_contra hle; push Not at hle
  have hsq : thetaSeq c n ^ 2 ≤ 0 := by nlinarith
  have : 0 < c * modeWaveNum n ^ 2 + (c + 1) / (2 * c) := by positivity
  linarith

lemma thetaSeq_sub_sqrt_mul_bounds {c : ℝ} (hc : 1 < c) (n : ℕ) :
    0 < thetaSeq c n - Real.sqrt c * modeWaveNum n ∧
      thetaSeq c n - Real.sqrt c * modeWaveNum n ≤
        (c + 1) / (2 * Real.sqrt c * (c - 1) * modeWaveNum n) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hk := modeWaveNum_pos n
  have hth := thetaSeq_pos hc n
  have hsum_pos : 0 < thetaSeq c n + Real.sqrt c * modeWaveNum n := by positivity
  have ⟨hlow, hhigh⟩ := thetaSeq_sq_bounds hc n
  have hdiff_sq : (thetaSeq c n - Real.sqrt c * modeWaveNum n) *
      (thetaSeq c n + Real.sqrt c * modeWaveNum n) =
      thetaSeq c n ^ 2 - c * modeWaveNum n ^ 2 := by
    calc _ = thetaSeq c n ^ 2 - (Real.sqrt c * modeWaveNum n) ^ 2 := by ring
      _ = thetaSeq c n ^ 2 - c * modeWaveNum n ^ 2 := by rw [mul_pow, Real.sq_sqrt hc0.le]
  have hpos1 : 0 < thetaSeq c n ^ 2 - c * modeWaveNum n ^ 2 := by
    have : 0 < (c + 1) / (2 * c) := by positivity
    linarith
  have hsub_pos : 0 < thetaSeq c n - Real.sqrt c * modeWaveNum n := by
    by_contra hle; push Not at hle
    have : (thetaSeq c n - Real.sqrt c * modeWaveNum n) *
        (thetaSeq c n + Real.sqrt c * modeWaveNum n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hsum_pos.le
    linarith
  refine ⟨hsub_pos, ?_⟩
  have hsum_ge : 2 * Real.sqrt c * modeWaveNum n ≤
      thetaSeq c n + Real.sqrt c * modeWaveNum n := by linarith
  have hnum_le : thetaSeq c n ^ 2 - c * modeWaveNum n ^ 2 ≤ (c + 1) / (c - 1) := by linarith
  calc thetaSeq c n - Real.sqrt c * modeWaveNum n
      = (thetaSeq c n ^ 2 - c * modeWaveNum n ^ 2) /
          (thetaSeq c n + Real.sqrt c * modeWaveNum n) := by
        rw [← hdiff_sq, mul_div_cancel_right₀ _ hsum_pos.ne']
    _ ≤ ((c + 1) / (c - 1)) / (2 * Real.sqrt c * modeWaveNum n) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hsum_ge
    _ = (c + 1) / (2 * Real.sqrt c * (c - 1) * modeWaveNum n) := by
        field_simp [hc1.ne', hsc.ne', hk.ne']

lemma omegaSeq_sub_c_thetaSeq_sq {c : ℝ} (hc : 1 < c) (n : ℕ) :
    omegaSeq c n ^ 2 - c * thetaSeq c n ^ 2 =
      -c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  rw [thetaSeq_sq_eq hc n]
  field_simp [hc0.ne']; ring

lemma thetaSeq_dispersion {c : ℝ} (hc : 1 < c) (n : ℕ) :
    (omegaSeq c n ^ 2 - thetaSeq c n ^ 2) *
      (omegaSeq c n ^ 2 - c * thetaSeq c n ^ 2) = omegaSeq c n ^ 2 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have h1 : omegaSeq c n ^ 2 - thetaSeq c n ^ 2 =
      -(omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) / c := by
    rw [thetaSeq_sq_eq hc n]; field_simp [hc0.ne']; ring
  rw [h1, omegaSeq_sub_c_thetaSeq_sq hc n]
  have h2 : -(omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) / c *
      (-c * (omegaSeq c n ^ 2 - modeWaveNum n ^ 2)) =
      (omegaSeq c n ^ 2 - modeWaveNum n ^ 2) *
        (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) := by
    field_simp [hc0.ne']
  rw [h2, omegaSeq_dispersion hc n]

end DispersionFrequencies

/-! ### 2. Boundary-layer exponential and fast-wave envelope on `(0, 1)` -/

section RightProfiles

/-- Leading Kelvin–Voigt boundary-layer exponent `β_{-,n} = -√(ω_n / (2 d)) (1 + i)`
satisfying `d β_{-,n}^2 = i ω_n` (Eq. `(4.16)`). -/
def blRate (c d : ℝ) (n : ℕ) : ℂ :=
  -(Real.sqrt (omegaSeq c n / (2 * d)) : ℂ) * (1 + Complex.I)

/-- Definitional unfolding of `blRate`. -/
theorem blRate_def (c d : ℝ) (n : ℕ) :
    blRate c d n = -(Real.sqrt (omegaSeq c n / (2 * d)) : ℂ) * (1 + Complex.I) := rfl

lemma blRate_sq {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    blRate c d n ^ 2 = Complex.I * (omegaSeq c n : ℂ) / (d : ℂ) := by
  have hω := omegaSeq_pos hc n
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hsq : (Real.sqrt (omegaSeq c n / (2 * d)) : ℂ) ^ 2 =
      (omegaSeq c n : ℂ) / (2 * (d : ℂ)) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  dsimp only [blRate]
  calc (-(Real.sqrt (omegaSeq c n / (2 * d)) : ℂ) * (1 + Complex.I)) ^ 2
      = (Real.sqrt (omegaSeq c n / (2 * d)) : ℂ) ^ 2 * (1 + Complex.I) ^ 2 := by ring
    _ = ((omegaSeq c n : ℂ) / (2 * (d : ℂ))) * (2 * Complex.I) := by
        rw [hsq]; congr 1; linear_combination (1 : ℂ) * Complex.I_sq
    _ = Complex.I * (omegaSeq c n : ℂ) / (d : ℂ) := by field_simp [hd_ne]

lemma blRate_cancel {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) * blRate c d n ^ 2 +
      ((omegaSeq c n : ℂ) ^ 2) = blRate c d n ^ 2 := by
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  rw [blRate_sq hc hd n]
  have hid : (Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
      (Complex.I * (omegaSeq c n : ℂ) / (d : ℂ)) = -(omegaSeq c n : ℂ) ^ 2 := by
    field_simp [hd_ne]
    rw [sq, Complex.I_mul_I]; ring
  calc (1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
        (Complex.I * (omegaSeq c n : ℂ) / (d : ℂ)) + (omegaSeq c n : ℂ) ^ 2
      = Complex.I * (omegaSeq c n : ℂ) / (d : ℂ) +
          ((Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
            (Complex.I * (omegaSeq c n : ℂ) / (d : ℂ)) + (omegaSeq c n : ℂ) ^ 2) := by ring
    _ = Complex.I * (omegaSeq c n : ℂ) / (d : ℂ) := by rw [hid]; ring

lemma norm_blRate_sq {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ‖blRate c d n‖ ^ 2 = omegaSeq c n / d := by
  have hω := omegaSeq_pos hc n
  rw [← norm_pow, blRate_sq hc hd n, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hω.le, Real.norm_of_nonneg hd.le]

lemma norm_blExp_le_one {c : ℝ} (_hc : 1 < c) {d : ℝ} (_hd : 0 < d) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (blRate c d n * (x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (blRate c d n * (x : ℂ)).re = -Real.sqrt (omegaSeq c n / (2 * d)) * x := by
    simp [blRate]
  rw [hre]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.sqrt_nonneg _)) hx)

lemma integral_norm_blExp_sq_le {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, ‖Complex.exp (blRate c d n * (x : ℂ))‖ ^ 2 ≤
      1 / (2 * Real.sqrt (omegaSeq c n / (2 * d))) := by
  have hω := omegaSeq_pos hc n
  set α : ℝ := Real.sqrt (omegaSeq c n / (2 * d))
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hcongr : ∫ x in (0 : ℝ)..1, ‖Complex.exp (blRate c d n * (x : ℂ))‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, Real.exp ((-2 * α) * x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    have hre : (blRate c d n * (x : ℂ)).re = -α * x := by simp [blRate, α]
    rw [hre]; push_cast; ring
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.exp ((-2 * α) * t) / (-2 * α)) (Real.exp ((-2 * α) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ (-2 * α) * t) (-2 * α) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * α)
    exact (((Real.hasDerivAt_exp _).comp x h1).div_const (-2 * α)).congr_deriv (by
      field_simp [show -2 * α ≠ 0 by linarith])
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have h1 : Real.exp (-2 * α) / (-2 * α) - 1 / (-2 * α) =
      (1 - Real.exp (-2 * α)) / (2 * α) := by field_simp [show α ≠ 0 by linarith]; ring
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * α)]) (by positivity)

lemma fastWaveNum_sub_modeWaveNum_bounds {c : ℝ} (hc : 1 < c) (n : ℕ) :
    0 < fastWaveNum c n - modeWaveNum n ∧
      fastWaveNum c n - modeWaveNum n ≤ 1 / (2 * (c - 1) * modeWaveNum n) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hk := modeWaveNum_pos n
  have hκ := fastWaveNum_pos hc n
  have ⟨hlow, hhigh⟩ := omegaSeq_sq_bounds hc n
  have hsq_eq : fastWaveNum c n ^ 2 - modeWaveNum n ^ 2 =
      (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) / c := by
    dsimp only [fastWaveNum]
    rw [div_pow, Real.sq_sqrt hc0.le]; field_simp [hc0.ne']
  have hdiff_sq : (fastWaveNum c n - modeWaveNum n) * (fastWaveNum c n + modeWaveNum n) =
      fastWaveNum c n ^ 2 - modeWaveNum n ^ 2 := by ring
  have hpos_sq : 0 < fastWaveNum c n ^ 2 - modeWaveNum n ^ 2 := by
    rw [hsq_eq]; exact div_pos (by linarith) hc0
  have hsub_pos : 0 < fastWaveNum c n - modeWaveNum n := by
    by_contra hle; push Not at hle
    have : (fastWaveNum c n - modeWaveNum n) * (fastWaveNum c n + modeWaveNum n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
    linarith
  refine ⟨hsub_pos, ?_⟩
  have hnum_le : fastWaveNum c n ^ 2 - modeWaveNum n ^ 2 ≤ 1 / (c - 1) := by
    rw [hsq_eq, div_le_iff₀ hc0]
    have : c / (c - 1) = (1 / (c - 1)) * c := by ring
    linarith
  calc fastWaveNum c n - modeWaveNum n
      = (fastWaveNum c n ^ 2 - modeWaveNum n ^ 2) / (fastWaveNum c n + modeWaveNum n) := by
        rw [← hdiff_sq, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (1 / (c - 1)) / (2 * modeWaveNum n) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) (by linarith)
    _ = 1 / (2 * (c - 1) * modeWaveNum n) := by field_simp [hc1.ne', hk.ne']

lemma cos_fastWaveNum_ge_half_of_le {c : ℝ} (hc : 1 < c) {n : ℕ}
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ Real.cos (fastWaveNum c n) := by
  have ⟨hsub_pos, _⟩ := fastWaveNum_sub_modeWaveNum_bounds hc n
  set δ : ℝ := fastWaveNum c n - modeWaveNum n
  have hcos_eq : Real.cos (fastWaveNum c n) = Real.cos δ := by
    have hsplit : fastWaveNum c n = δ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [δ, modeWaveNum]; ring
    rw [hsplit, Real.cos_add_nat_mul_two_pi]
  have hsin_le : |Real.sin δ| ≤ 1 / 2 := (Real.abs_sin_le_abs).trans
    (by rwa [abs_of_pos hsub_pos])
  have hcos_sq : (3 / 4 : ℝ) ≤ Real.cos δ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq δ
    have h2 : Real.sin δ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    linarith
  have hcos_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  rw [hcos_eq]
  nlinarith

/-- Reflected Kelvin–Voigt boundary-layer profile `e^{β_{-,n} x} - e^{β_{-,n} (2 - x)}` on
`(0, 1)`, vanishing at `x = 1` and satisfying `f'' = β_{-,n}^2 f`. -/
def blReflExp (c d : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (blRate c d n * (x : ℂ)) - Complex.exp (blRate c d n * (2 - (x : ℂ)))

/-- First derivative of `blReflExp c d n`. -/
def dBlReflExp (c d : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  blRate c d n * (Complex.exp (blRate c d n * (x : ℂ)) + Complex.exp (blRate c d n * (2 - (x : ℂ))))

/-- Second derivative `β_{-,n}^2 blReflExp c d n` of `blReflExp c d n`. -/
def ddBlReflExp (c d : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  blRate c d n ^ 2 * blReflExp c d n x

/-- Definitional unfolding of `blReflExp`. -/
theorem blReflExp_def (c d : ℝ) (n : ℕ) :
    blReflExp c d n = fun x : ℝ ↦
      Complex.exp (blRate c d n * (x : ℂ)) - Complex.exp (blRate c d n * (2 - (x : ℂ))) := rfl

/-- Definitional unfolding of `ddBlReflExp`. -/
theorem ddBlReflExp_def (c d : ℝ) (n : ℕ) :
    ddBlReflExp c d n = fun x : ℝ ↦ blRate c d n ^ 2 * blReflExp c d n x := rfl

lemma blReflExp_one (c d : ℝ) (n : ℕ) : blReflExp c d n 1 = 0 := by
  dsimp only [blReflExp]
  have h1 : (2 : ℂ) - ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, sub_self]

lemma blReflExp_zero (c d : ℝ) (n : ℕ) :
    blReflExp c d n 0 = 1 - Complex.exp (2 * blRate c d n) := by
  dsimp only [blReflExp]; simp [mul_comm]

lemma dBlReflExp_zero (c d : ℝ) (n : ℕ) :
    dBlReflExp c d n 0 = blRate c d n * (1 + Complex.exp (2 * blRate c d n)) := by
  dsimp only [dBlReflExp]; simp [mul_comm]

private lemma hasDerivAt_blExp1 (c d : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (blRate c d n * (t : ℂ)))
      (Complex.exp (blRate c d n * (x : ℂ)) * blRate c d n) x :=
  (Complex.hasDerivAt_exp _).comp x
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
      (blRate c d n) |>.congr_deriv (by simp))

private lemma hasDerivAt_blExp2 (c d : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (blRate c d n * (2 - (t : ℂ))))
      (Complex.exp (blRate c d n * (2 - (x : ℂ))) * (-blRate c d n)) x :=
  (Complex.hasDerivAt_exp _).comp x
    (((hasDerivAt_const x (2 : ℂ)).sub
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x))).const_mul
      (blRate c d n) |>.congr_deriv (by simp))

lemma hasDerivAt_blReflExp (c d : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (blReflExp c d n) (dBlReflExp c d n x) x :=
  ((hasDerivAt_blExp1 c d n x).sub (hasDerivAt_blExp2 c d n x)).congr_deriv
    (by dsimp only [dBlReflExp]; ring)

lemma hasDerivAt_dBlReflExp (c d : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (dBlReflExp c d n) (ddBlReflExp c d n x) x :=
  (((hasDerivAt_blExp1 c d n x).add (hasDerivAt_blExp2 c d n x)).const_mul
    (blRate c d n)).congr_deriv (by dsimp only [ddBlReflExp, blReflExp]; ring)

lemma norm_blReflExp_le {c : ℝ} (_hc : 1 < c) {d : ℝ} (_hd : 0 < d) (n : ℕ)
    {x : ℝ} (hx1 : x ≤ 1) :
    ‖blReflExp c d n x‖ ≤ 2 * ‖Complex.exp (blRate c d n * (x : ℂ))‖ := by
  set α : ℝ := Real.sqrt (omegaSeq c n / (2 * d))
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hle2 : ‖Complex.exp (blRate c d n * (2 - (x : ℂ)))‖ ≤
      ‖Complex.exp (blRate c d n * (x : ℂ))‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp]
    have hr1 : (blRate c d n * (2 - (x : ℂ))).re = -α * (2 - x) := by simp [blRate, α]
    have hr2 : (blRate c d n * (x : ℂ)).re = -α * x := by simp [blRate, α]
    rw [hr1, hr2]
    nlinarith
  dsimp only [blReflExp]
  calc ‖Complex.exp (blRate c d n * (x : ℂ)) - Complex.exp (blRate c d n * (2 - (x : ℂ)))‖
      ≤ ‖Complex.exp (blRate c d n * (x : ℂ))‖ +
          ‖Complex.exp (blRate c d n * (2 - (x : ℂ)))‖ := norm_sub_le _ _
    _ ≤ ‖Complex.exp (blRate c d n * (x : ℂ))‖ + ‖Complex.exp (blRate c d n * (x : ℂ))‖ :=
        add_le_add le_rfl hle2
    _ = 2 * ‖Complex.exp (blRate c d n * (x : ℂ))‖ := by ring

lemma norm_blReflExp_zero_ge {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    1 - Real.exp (-2 * Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d))) ≤
      ‖blReflExp c d n 0‖ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hω := omegaSeq_pos hc n
  have hk := modeWaveNum_pos n
  have hlow := (omegaSeq_sq_bounds hc n).1
  have hω_ge : Real.sqrt c * (2 * Real.pi) ≤ omegaSeq c n := by
    have hk_ge := modeWaveNum_ge n
    have h1 : Real.sqrt c * modeWaveNum n ≤ omegaSeq c n := by
      have hsq : (Real.sqrt c * modeWaveNum n) ^ 2 ≤ omegaSeq c n ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc0.le]; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero hω.le hsq
    nlinarith [Real.sqrt_nonneg c]
  have hexp_le : ‖Complex.exp (2 * blRate c d n)‖ ≤
      Real.exp (-2 * Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d))) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (2 * blRate c d n).re = -2 * Real.sqrt (omegaSeq c n / (2 * d)) := by
      simp [blRate]
    rw [hre]
    have hsq : Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d)) ≤
        Real.sqrt (omegaSeq c n / (2 * d)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hω_ge (by positivity))
    linarith
  rw [blReflExp_zero]
  calc 1 - Real.exp (-2 * Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d)))
      ≤ ‖(1 : ℂ)‖ - ‖Complex.exp (2 * blRate c d n)‖ := by
        rw [norm_one]; exact sub_le_sub_left hexp_le 1
    _ ≤ ‖(1 : ℂ) - Complex.exp (2 * blRate c d n)‖ := norm_sub_norm_le _ _

/-- Cubic boundary cutoff `(1 - x)^3 (a cos(κ x) + b sin(κ x))` on `(0, 1)` used to match
Cauchy data at `x = 0` while remaining nearly a solution of `c f'' + ω_n^2 f = 0`. -/
def oscEnvelope (κ : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  ((1 - (x : ℂ)) ^ 3) * (a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ))

/-- First derivative of `oscEnvelope κ a b`. -/
def dOscEnvelope (κ : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  -3 * ((1 - (x : ℂ)) ^ 2) * (a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)) +
    ((1 - (x : ℂ)) ^ 3) * (-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ) +
      b * (κ : ℂ) * (Real.cos (κ * x) : ℂ))

/-- Second derivative of `oscEnvelope κ a b`. -/
def ddOscEnvelope (κ : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  6 * (1 - (x : ℂ)) * (a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)) -
    6 * ((1 - (x : ℂ)) ^ 2) * (-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ) +
      b * (κ : ℂ) * (Real.cos (κ * x) : ℂ)) +
    ((1 - (x : ℂ)) ^ 3) * (-a * ((κ : ℂ) ^ 2) * (Real.cos (κ * x) : ℂ) -
      b * ((κ : ℂ) ^ 2) * (Real.sin (κ * x) : ℂ))

/-- Definitional unfolding of `oscEnvelope`. -/
theorem oscEnvelope_def (κ : ℝ) (a b : ℂ) :
    oscEnvelope κ a b = fun x : ℝ ↦
      ((1 - (x : ℂ)) ^ 3) * (a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)) := rfl

/-- Definitional unfolding of `ddOscEnvelope`. -/
theorem ddOscEnvelope_def (κ : ℝ) (a b : ℂ) :
    ddOscEnvelope κ a b = fun x : ℝ ↦
      6 * (1 - (x : ℂ)) * (a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)) -
        6 * ((1 - (x : ℂ)) ^ 2) * (-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ) +
          b * (κ : ℂ) * (Real.cos (κ * x) : ℂ)) +
        ((1 - (x : ℂ)) ^ 3) * (-a * ((κ : ℂ) ^ 2) * (Real.cos (κ * x) : ℂ) -
          b * ((κ : ℂ) ^ 2) * (Real.sin (κ * x) : ℂ)) := rfl

private lemma hasDerivAt_one_sub_coe (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) (-1) x :=
  ((hasDerivAt_const x (1 : ℂ)).sub
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x))).congr_deriv (by simp)

private lemma hasDerivAt_cos_mul (κ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos (κ * t) : ℂ))
      ((-Real.sin (κ * x) * κ : ℝ) : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((Real.hasDerivAt_cos (κ * x)).comp x (by simpa using (hasDerivAt_id x).const_mul κ))

private lemma hasDerivAt_sin_mul (κ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin (κ * t) : ℂ))
      ((Real.cos (κ * x) * κ : ℝ) : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((Real.hasDerivAt_sin (κ * x)).comp x (by simpa using (hasDerivAt_id x).const_mul κ))

lemma hasDerivAt_oscEnvelope (κ : ℝ) (a b : ℂ) (x : ℝ) :
    HasDerivAt (oscEnvelope κ a b) (dOscEnvelope κ a b x) x :=
  (((hasDerivAt_one_sub_coe x).pow 3).mul
    (((hasDerivAt_cos_mul κ x).const_mul a).add ((hasDerivAt_sin_mul κ x).const_mul b))).congr_deriv
    (by dsimp only [dOscEnvelope]; simp only [Pi.add_apply, Pi.pow_apply, Complex.ofReal_mul,
      Complex.ofReal_neg]; ring)

lemma hasDerivAt_dOscEnvelope (κ : ℝ) (a b : ℂ) (x : ℝ) :
    HasDerivAt (dOscEnvelope κ a b) (ddOscEnvelope κ a b x) x := by
  have hosc := ((hasDerivAt_cos_mul κ x).const_mul a).add ((hasDerivAt_sin_mul κ x).const_mul b)
  have hdosc : HasDerivAt
      (fun t : ℝ ↦ -a * (κ : ℂ) * (Real.sin (κ * t) : ℂ) + b * (κ : ℂ) * (Real.cos (κ * t) : ℂ))
      (-a * ((κ : ℂ) ^ 2) * (Real.cos (κ * x) : ℂ) -
        b * ((κ : ℂ) ^ 2) * (Real.sin (κ * x) : ℂ)) x :=
    (((hasDerivAt_sin_mul κ x).const_mul (-a * (κ : ℂ))).add
      ((hasDerivAt_cos_mul κ x).const_mul (b * (κ : ℂ)))).congr_deriv
      (by simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring)
  exact (((((hasDerivAt_one_sub_coe x).pow 2).const_mul (-3 : ℂ)).mul hosc).add
    (((hasDerivAt_one_sub_coe x).pow 3).mul hdosc)).congr_deriv
    (by dsimp only [ddOscEnvelope]; simp only [Pi.add_apply, Pi.pow_apply, Complex.ofReal_mul,
      Complex.ofReal_neg]; ring)

lemma oscEnvelope_zero (κ : ℝ) (a b : ℂ) : oscEnvelope κ a b 0 = a := by
  simp [oscEnvelope]

lemma dOscEnvelope_zero (κ : ℝ) (a b : ℂ) : dOscEnvelope κ a b 0 = -3 * a + (κ : ℂ) * b := by
  simp [dOscEnvelope]; ring

lemma oscEnvelope_one (κ : ℝ) (a b : ℂ) : oscEnvelope κ a b 1 = 0 := by
  simp [oscEnvelope]

lemma norm_oscEnvelope_le (κ : ℝ) (a b : ℂ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖oscEnvelope κ a b x‖ ≤ ‖a‖ + ‖b‖ := by
  have h1x : ‖(1 : ℂ) - (x : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  dsimp only [oscEnvelope]
  rw [norm_mul, norm_pow]
  calc ‖(1 : ℂ) - (x : ℂ)‖ ^ 3 *
        ‖a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)‖
      ≤ 1 ^ 3 * (‖a‖ * |Real.cos (κ * x)| + ‖b‖ * |Real.sin (κ * x)|) := by
        refine mul_le_mul ((pow_le_one₀ (norm_nonneg _) h1x).trans_eq (one_pow 3).symm)
          ?_ (norm_nonneg _) (by positivity)
        calc ‖a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)‖
            ≤ ‖a * (Real.cos (κ * x) : ℂ)‖ + ‖b * (Real.sin (κ * x) : ℂ)‖ := norm_add_le _ _
          _ = ‖a‖ * |Real.cos (κ * x)| + ‖b‖ * |Real.sin (κ * x)| := by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * (‖a‖ * 1 + ‖b‖ * 1) := by
        rw [one_pow]; gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = ‖a‖ + ‖b‖ := by ring

lemma norm_oscEnvelope_wave_res_le {c : ℝ} (hc : 1 < c) (n : ℕ) (a b : ℂ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(omegaSeq c n : ℂ) ^ 2 * oscEnvelope (fastWaveNum c n) a b x +
        (c : ℂ) * ddOscEnvelope (fastWaveNum c n) a b x‖ ≤
      6 * c * (fastWaveNum c n + 1) * (‖a‖ + ‖b‖) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hκ : 0 ≤ fastWaveNum c n := (fastWaveNum_pos hc n).le
  have h1x : ‖(1 : ℂ) - (x : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  set κ : ℝ := fastWaveNum c n
  have hid : (omegaSeq c n : ℂ) ^ 2 * oscEnvelope κ a b x + (c : ℂ) * ddOscEnvelope κ a b x =
      6 * (c : ℂ) * (1 - (x : ℂ)) *
        (a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)) -
      6 * (c : ℂ) * ((1 - (x : ℂ)) ^ 2) *
        (-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ) + b * (κ : ℂ) * (Real.cos (κ * x) : ℂ)) := by
    have hck : (c : ℂ) * (κ : ℂ) ^ 2 = (omegaSeq c n : ℂ) ^ 2 := c_mul_fastWaveNum_sq hc n
    dsimp only [oscEnvelope, ddOscEnvelope]
    linear_combination -((1 - (x : ℂ)) ^ 3 * (a * (Real.cos (κ * x) : ℂ) +
      b * (Real.sin (κ * x) : ℂ))) * hck
  rw [hid]
  have hosc1 : ‖a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)‖ ≤ ‖a‖ + ‖b‖ := by
    calc ‖a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)‖
        ≤ ‖a * (Real.cos (κ * x) : ℂ)‖ + ‖b * (Real.sin (κ * x) : ℂ)‖ := norm_add_le _ _
      _ = ‖a‖ * |Real.cos (κ * x)| + ‖b‖ * |Real.sin (κ * x)| := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖a‖ * 1 + ‖b‖ * 1 := by gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
      _ = ‖a‖ + ‖b‖ := by ring
  have hosc2 : ‖-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ) +
      b * (κ : ℂ) * (Real.cos (κ * x) : ℂ)‖ ≤ κ * (‖a‖ + ‖b‖) := by
    calc ‖-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ) + b * (κ : ℂ) * (Real.cos (κ * x) : ℂ)‖
        ≤ ‖-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ)‖ +
            ‖b * (κ : ℂ) * (Real.cos (κ * x) : ℂ)‖ := norm_add_le _ _
      _ = ‖a‖ * κ * |Real.sin (κ * x)| + ‖b‖ * κ * |Real.cos (κ * x)| := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg hκ]
      _ ≤ ‖a‖ * κ * 1 + ‖b‖ * κ * 1 := by
          gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
      _ = κ * (‖a‖ + ‖b‖) := by ring
  calc ‖6 * (c : ℂ) * (1 - (x : ℂ)) *
          (a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)) -
        6 * (c : ℂ) * ((1 - (x : ℂ)) ^ 2) *
          (-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ) + b * (κ : ℂ) * (Real.cos (κ * x) : ℂ))‖
      ≤ ‖6 * (c : ℂ) * (1 - (x : ℂ)) *
          (a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ))‖ +
        ‖6 * (c : ℂ) * ((1 - (x : ℂ)) ^ 2) *
          (-a * (κ : ℂ) * (Real.sin (κ * x) : ℂ) + b * (κ : ℂ) * (Real.cos (κ * x) : ℂ))‖ :=
        norm_sub_le _ _
    _ ≤ 6 * c * 1 * (‖a‖ + ‖b‖) + 6 * c * (1 ^ 2) * (κ * (‖a‖ + ‖b‖)) := by
        simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hc0.le]
        gcongr
    _ = 6 * c * (κ + 1) * (‖a‖ + ‖b‖) := by ring

end RightProfiles

/-! ### 3. Piecewise smooth domain assembly and explicit quasimode data -/

section Quasimodes

private lemma lp_integral_norm_sq_eq {S : Set ℝ} (f : Lp ℂ 2 (volume.restrict S)) :
    ∫ x in S, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Complex.reCLM_apply]
  rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma lp_eq_of_ae_left_and_right
    {f g : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))}
    (hL : (f : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] g)
    (hR : (f : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] g) : f = g := by
  rw [← sub_eq_zero]
  have hsq := norm_sq_lp_omegaFull_eq_add (f - g)
  have hL0 : lpRestrictLeftL (f - g) = 0 := by
    apply Lp.ext
    filter_upwards [lpRestrictLeftL_apply_ae (f - g),
      (Lp.coeFn_sub f g).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl)),
      hL, Lp.coeFn_zero ℂ 2 (volume.restrict (omegaLeft : Set ℝ))] with x a1 a2 a3 a4
    rw [a1, a2, Pi.sub_apply, a3, sub_self, a4, Pi.zero_apply]
  have hR0 : lpRestrictRightL (f - g) = 0 := by
    apply Lp.ext
    filter_upwards [lpRestrictRightL_apply_ae (f - g),
      (Lp.coeFn_sub f g).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)),
      hR, Lp.coeFn_zero ℂ 2 (volume.restrict (omegaRight : Set ℝ))] with x a1 a2 a3 a4
    rw [a1, a2, Pi.sub_apply, a3, sub_self, a4, Pi.zero_apply]
  simp only [hL0, hR0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sq_eq_zero_iff] at hsq
  exact norm_eq_zero.mp hsq

lemma isInH1Interval_of_hasDerivAt {a b : ℝ} {f df : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Continuous df) :
    IsInH1Interval a b f ∧ deriv f = df := by
  have hderiv : deriv f = df := funext fun x ↦ (hf x).deriv
  have hcd : ContDiff ℝ 1 f :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf x).differentiableAt, hderiv ▸ hdf⟩
  exact ⟨isInH1Interval_of_contDiff hcd, hderiv⟩

lemma lp_norm_sq_restrict_ge {f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))}
    (g : ℝ → ℂ) (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] g) :
    ∫ x in (-1 : ℝ)..0, ‖g x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hsq : ∫ x in Ioo (-1 : ℝ) 1, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := lp_integral_norm_sq_eq f
  have hsub : ∫ x in Ioo (-1 : ℝ) 0, ‖f x‖ ^ 2 ≤ ∫ x in Ioo (-1 : ℝ) 1, ‖f x‖ ^ 2 :=
    setIntegral_mono_set ((Lp.memLp f).norm.integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans zero_lt_one⟩)
  have hcongr : ∫ x in (-1 : ℝ)..0, ‖g x‖ ^ 2 = ∫ x in Ioo (-1 : ℝ) 0, ‖f x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  linarith

lemma lp_norm_sq_eq_add_intervals (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)))
    (gL gR : ℝ → ℂ)
    (haeL : (f : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] gL)
    (haeR : (f : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] gR) :
    ‖f‖ ^ 2 = (∫ x in (-1 : ℝ)..0, ‖gL x‖ ^ 2) + ∫ x in (0 : ℝ)..1, ‖gR x‖ ^ 2 := by
  rw [norm_sq_lp_omegaFull_eq_add f]
  have hL : ‖lpRestrictLeftL f‖ ^ 2 = ∫ x in (-1 : ℝ)..0, ‖gL x‖ ^ 2 := by
    rw [← lp_integral_norm_sq_eq (lpRestrictLeftL f),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [lpRestrictLeftL_apply_ae f, haeL] with x h1 h2; rw [h1, h2]
  have hR : ‖lpRestrictRightL f‖ ^ 2 = ∫ x in (0 : ℝ)..1, ‖gR x‖ ^ 2 := by
    rw [← lp_integral_norm_sq_eq (lpRestrictRightL f),
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [lpRestrictRightL_apply_ae f, haeR] with x h1 h2; rw [h1, h2]
  rw [hL, hR]

/-- Piecewise `C^2` functions on `(-1, 0)` and `(0, 1)` satisfying Dirichlet boundary conditions
at `±1`, continuity of `u^1, v^1, v^1_x` across `x = 0`, and matching `(1 + λ d) u^1_x(0^+) =
u^1_x(0^-)` (Eqs. `(4.22)`–`(4.23)`). -/
structure SmoothPiecewiseData where
  /-- Left-interval profile `u^1` on `(-1, 0)`. -/
  u1L : ℝ → ℂ
  /-- Left-interval first derivative `u^1_x` on `(-1, 0)`. -/
  du1L : ℝ → ℂ
  /-- Left-interval second derivative `u^1_{xx}` on `(-1, 0)`. -/
  ddu1L : ℝ → ℂ
  /-- Right-interval profile `u^1` on `(0, 1)`. -/
  u1R : ℝ → ℂ
  /-- Right-interval first derivative `u^1_x` on `(0, 1)`. -/
  du1R : ℝ → ℂ
  /-- Right-interval second derivative `u^1_{xx}` on `(0, 1)`. -/
  ddu1R : ℝ → ℂ
  /-- Left-interval profile `v^1` on `(-1, 0)`. -/
  v1L : ℝ → ℂ
  /-- Left-interval first derivative `v^1_x` on `(-1, 0)`. -/
  dv1L : ℝ → ℂ
  /-- Left-interval second derivative `v^1_{xx}` on `(-1, 0)`. -/
  ddv1L : ℝ → ℂ
  /-- Right-interval profile `v^1` on `(0, 1)`. -/
  v1R : ℝ → ℂ
  /-- Right-interval first derivative `v^1_x` on `(0, 1)`. -/
  dv1R : ℝ → ℂ
  /-- Right-interval second derivative `v^1_{xx}` on `(0, 1)`. -/
  ddv1R : ℝ → ℂ
  /-- Differentiability of `u1L`. -/
  hu1L : ∀ x, HasDerivAt u1L (du1L x) x
  /-- Differentiability of `du1L`. -/
  hdu1L : ∀ x, HasDerivAt du1L (ddu1L x) x
  /-- Continuity of `ddu1L`. -/
  hddu1L : Continuous ddu1L
  /-- Differentiability of `u1R`. -/
  hu1R : ∀ x, HasDerivAt u1R (du1R x) x
  /-- Differentiability of `du1R`. -/
  hdu1R : ∀ x, HasDerivAt du1R (ddu1R x) x
  /-- Continuity of `ddu1R`. -/
  hddu1R : Continuous ddu1R
  /-- Differentiability of `v1L`. -/
  hv1L : ∀ x, HasDerivAt v1L (dv1L x) x
  /-- Differentiability of `dv1L`. -/
  hdv1L : ∀ x, HasDerivAt dv1L (ddv1L x) x
  /-- Continuity of `ddv1L`. -/
  hddv1L : Continuous ddv1L
  /-- Differentiability of `v1R`. -/
  hv1R : ∀ x, HasDerivAt v1R (dv1R x) x
  /-- Differentiability of `dv1R`. -/
  hdv1R : ∀ x, HasDerivAt dv1R (ddv1R x) x
  /-- Continuity of `ddv1R`. -/
  hddv1R : Continuous ddv1R
  /-- Left Dirichlet condition `u^1(-1) = 0`. -/
  hu1_left : u1L (-1) = 0
  /-- Right Dirichlet condition `u^1(1) = 0`. -/
  hu1_right : u1R 1 = 0
  /-- Interface continuity `u^1(0^-) = u^1(0^+)`. -/
  hu1_match : u1L 0 = u1R 0
  /-- Left Dirichlet condition `v^1(-1) = 0`. -/
  hv1_left : v1L (-1) = 0
  /-- Right Dirichlet condition `v^1(1) = 0`. -/
  hv1_right : v1R 1 = 0
  /-- Interface continuity `v^1(0^-) = v^1(0^+)`. -/
  hv1_match : v1L 0 = v1R 0
  /-- Interface slope continuity `v^1_x(0^-) = v^1_x(0^+)`. -/
  hdv1_match : dv1L 0 = dv1R 0

lemma glue_h1Zero (fL dfL fR dfR : ℝ → ℂ)
    (hfL : ∀ x, HasDerivAt fL (dfL x) x) (hdfL : Continuous dfL)
    (hfR : ∀ x, HasDerivAt fR (dfR x) x) (hdfR : Continuous dfR)
    (hleft : fL (-1) = 0) (hright : fR 1 = 0) (hmatch : fL 0 = fR 0) :
    ∃ w : w12ZeroSubmodule volume omegaFull,
      (W12Complex.value w.1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] fL ∧
        (W12Complex.value w.1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] fR ∧
        (W12Complex.grad w.1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] dfL ∧
        (W12Complex.grad w.1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] dfR := by
  obtain ⟨h1L, hdL⟩ := isInH1Interval_of_hasDerivAt hfL hdfL
  obtain ⟨h1R, hdR⟩ := isInH1Interval_of_hasDerivAt hfR hdfR
  obtain ⟨uL, huLv, huLg, huLr⟩ :=
    W12Complex.exists_of_isInH1Interval (a := -1) (b := 0) (by norm_num) h1L
  obtain ⟨uR, huRv, huRg, huRr⟩ :=
    W12Complex.exists_of_isInH1Interval (a := 0) (b := 1) zero_lt_one h1R
  have hrep_match :
      W12Complex.intervalRepresentative (a := -1) (b := 0) (by norm_num) uL
        ⟨0, right_mem_Icc.2 (by norm_num)⟩ =
      W12Complex.intervalRepresentative (a := 0) (b := 1) zero_lt_one uR
        ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
    rw [huLr, huRr]; exact hmatch
  obtain ⟨w, hwvL, hwvR, hwgL, hwgR⟩ :=
    W12Complex.exists_of_piecewise (a := -1) (b := 1) (c := 0) (by norm_num) zero_lt_one
      uL uR hrep_match
  have hw_mem : w ∈ w12ZeroSubmodule volume omegaFull := by
    rw [W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL (a := -1) (b := 1) (by norm_num),
      W12Complex.intervalTraceL_apply]
    refine Prod.ext ?_ ?_
    · have h1 := W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1)
        (c := -1) (d := 0) (by norm_num) le_rfl (by norm_num) (by norm_num) w
        ⟨-1, left_mem_Icc.2 (by norm_num)⟩
      have hsub : W12Complex.restrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0)
          le_rfl (by norm_num) w = uL := by
        apply W12Complex.ext_value; apply Lp.ext
        filter_upwards [W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1)
          (c := -1) (d := 0) le_rfl (by norm_num) w, hwvL] with x a1 a2
        rw [a1, a2]
      rw [hsub, huLr] at h1
      exact h1.symm.trans hleft
    · have h1 := W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1)
        (c := 0) (d := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl w
        ⟨1, right_mem_Icc.2 zero_le_one⟩
      have hsub : W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
          (by norm_num) le_rfl w = uR := by
        apply W12Complex.ext_value; apply Lp.ext
        filter_upwards [W12Complex.value_restrictIntervalL_ae (a := -1) (b := 1)
          (c := 0) (d := 1) (by norm_num) le_rfl w, hwvR] with x a1 a2
        rw [a1, a2]
      rw [hsub, huRr] at h1
      exact h1.symm.trans hright
  refine ⟨⟨w, hw_mem⟩, hwvL.trans huLv, hwvR.trans huRv, ?_, ?_⟩
  · filter_upwards [hwgL, huLg] with x a1 a2; rw [a1, a2, hdL]
  · filter_upwards [hwgR, huRg] with x a1 a2; rw [a1, a2, hdR]

private lemma build_v2_w22 (P : SmoothPiecewiseData) (v1W0 : w12ZeroSubmodule volume omegaFull)
    (hv1gL : (W12Complex.grad v1W0.1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] P.dv1L)
    (hv1gR : (W12Complex.grad v1W0.1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] P.dv1R) :
    ∃ v1W2 : W22Complex volume omegaFull,
      W22Complex.lowerOrder v1W2 = v1W0.1 ∧
      (W22Complex.secondDeriv v1W2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] P.ddv1L ∧
      (W22Complex.secondDeriv v1W2 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] P.ddv1R := by
  obtain ⟨h1_dvL, hd_dvL⟩ := isInH1Interval_of_hasDerivAt P.hdv1L P.hddv1L
  obtain ⟨h1_dvR, hd_dvR⟩ := isInH1Interval_of_hasDerivAt P.hdv1R P.hddv1R
  obtain ⟨dvL_w, hdvLv, hdvLg, hdvLr⟩ :=
    W12Complex.exists_of_isInH1Interval (a := -1) (b := 0) (by norm_num) h1_dvL
  obtain ⟨dvR_w, hdvRv, hdvRg, hdvRr⟩ :=
    W12Complex.exists_of_isInH1Interval (a := 0) (b := 1) zero_lt_one h1_dvR
  obtain ⟨dv_full, hdvwL, hdvwR, hdwgL, hdwgR⟩ :=
    W12Complex.exists_of_piecewise (a := -1) (b := 1) (c := 0) (by norm_num) zero_lt_one
      dvL_w dvR_w (by rw [hdvLr, hdvRr]; exact P.hdv1_match)
  have hdv_val_eq : W12Complex.value dv_full = W12Complex.grad v1W0.1 := by
    apply lp_eq_of_ae_left_and_right
    · exact (hdvwL.trans hdvLv).trans hv1gL.symm
    · exact (hdvwR.trans hdvRv).trans hv1gR.symm
  have hweak_v1 : HasWeakLineDerivOn volume omegaFull
      (W12Complex.grad v1W0.1) (W12Complex.grad dv_full) 1 := by
    rw [← hdv_val_eq]; exact W12Complex.hasWeakLineDerivOn dv_full
  obtain ⟨v1W2, hv1_lo, hv1_sec⟩ :=
    W22Complex.exists_of_grad_hasWeakLineDerivOn v1W0.1 (W12Complex.grad dv_full) hweak_v1
  refine ⟨v1W2, hv1_lo, ?_, ?_⟩
  · filter_upwards [hdwgL, hdvLg] with x a1 a2; rw [hv1_sec, a1, a2, hd_dvL]
  · filter_upwards [hdwgR, hdvRg] with x a1 a2; rw [hv1_sec, a1, a2, hd_dvR]

private lemma build_stressSum (d : ℝ) (lam : ℂ) (P : SmoothPiecewiseData)
    (hstress_match : P.du1L 0 = (1 + lam * (d : ℂ)) * P.du1R 0)
    (u1W : w12ZeroSubmodule volume omegaFull)
    (hu1gL : (W12Complex.grad u1W.1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] P.du1L)
    (hu1gR : (W12Complex.grad u1W.1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] P.du1R) :
    ∃ stressSum : W12Complex volume omegaFull,
      W12Complex.value stressSum =
        W12Complex.grad u1W.1 + dampingMulL d (W12Complex.grad (lam • u1W).1) ∧
      (W12Complex.grad stressSum : ℝ → ℂ) =ᵐ[volume.restrict (omegaLeft : Set ℝ)] P.ddu1L ∧
      (W12Complex.grad stressSum : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)]
        fun x ↦ (1 + lam * (d : ℂ)) * P.ddu1R x := by
  obtain ⟨h1_sL, hd_sL⟩ := isInH1Interval_of_hasDerivAt P.hdu1L P.hddu1L
  let sR : ℝ → ℂ := fun x ↦ (1 + lam * (d : ℂ)) * P.du1R x
  let dsR : ℝ → ℂ := fun x ↦ (1 + lam * (d : ℂ)) * P.ddu1R x
  have hsR_deriv : ∀ x, HasDerivAt sR (dsR x) x := fun x ↦
    (P.hdu1R x).const_mul (1 + lam * (d : ℂ))
  obtain ⟨h1_sR, hd_sR⟩ := isInH1Interval_of_hasDerivAt hsR_deriv (continuous_const.mul P.hddu1R)
  obtain ⟨sL_w, hsLv, hsLg, hsLr⟩ :=
    W12Complex.exists_of_isInH1Interval (a := -1) (b := 0) (by norm_num) h1_sL
  obtain ⟨sR_w, hsRv, hsRg, hsRr⟩ :=
    W12Complex.exists_of_isInH1Interval (a := 0) (b := 1) zero_lt_one h1_sR
  obtain ⟨stressSum, hswL, hswR, hsgL, hsgR⟩ :=
    W12Complex.exists_of_piecewise (a := -1) (b := 1) (c := 0) (by norm_num) zero_lt_one
      sL_w sR_w (by rw [hsLr, hsRr]; exact hstress_match)
  refine ⟨stressSum, ?_, ?_, ?_⟩
  · apply lp_eq_of_ae_left_and_right
    · filter_upwards [hswL, hsLv,
        (Lp.coeFn_add (W12Complex.grad u1W.1)
          (dampingMulL d (W12Complex.grad (lam • u1W).1))).filter_mono
          (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl)),
        hu1gL, dampingMulL_apply_ae_left d (W12Complex.grad (lam • u1W).1)] with x a1 a2 a3 a4 a5
      rw [a1, a2, a3, Pi.add_apply, a4, a5, Pi.zero_apply, add_zero]
    · filter_upwards [hswR, hsRv,
        (Lp.coeFn_add (W12Complex.grad u1W.1)
          (dampingMulL d (W12Complex.grad (lam • u1W).1))).filter_mono
          (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)),
        hu1gR, dampingMulL_apply_ae_right d (W12Complex.grad (lam • u1W).1),
        (by
          rw [Submodule.coe_smul_of_tower, ← W12Complex.gradL_apply, map_smul,
            W12Complex.gradL_apply]
          exact (Lp.coeFn_smul lam (W12Complex.grad u1W.1)).filter_mono
            (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)) :
          (W12Complex.grad (lam • u1W).1 : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)]
            fun t ↦ lam * W12Complex.grad u1W.1 t)] with x a1 a2 a3 a4 a5 a6
      rw [a1, a2, a3, Pi.add_apply, a4, a5, a6, a4]; dsimp only [sR]; ring
  · filter_upwards [hsgL, hsLg] with x a1 a2; rw [a1, a2, hd_sL]
  · filter_upwards [hsgR, hsRg] with x a1 a2; rw [a1, a2, hd_sR]

lemma mkQuasimodeDomain {c : ℝ} (hc : 0 < c) {d : ℝ} (lam : ℂ)
    (P : SmoothPiecewiseData)
    (hstress_match : P.du1L 0 = (1 + lam * (d : ℂ)) * P.du1R 0) :
    ∃ U : (coupledWaveOp c hc d).domain,
      (W12Complex.grad (U : CoupledWaveSpace c hc).v1.1 : ℝ → ℂ) =ᵐ[
          volume.restrict (omegaLeft : Set ℝ)] P.dv1L ∧
        ((lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U).u1 = 0) ∧
        ((lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U).v1 = 0) ∧
        (((lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U).u2 : ℝ → ℂ) =ᵐ[
          volume.restrict (omegaLeft : Set ℝ)]
          fun x ↦ lam ^ 2 * P.u1L x - P.ddu1L x + lam * P.v1L x) ∧
        (((lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U).u2 : ℝ → ℂ) =ᵐ[
          volume.restrict (omegaRight : Set ℝ)]
          fun x ↦ lam ^ 2 * P.u1R x - (1 + lam * (d : ℂ)) * P.ddu1R x + lam * P.v1R x) ∧
        (((lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U).v2 : ℝ → ℂ) =ᵐ[
          volume.restrict (omegaLeft : Set ℝ)]
          fun x ↦ lam ^ 2 * P.v1L x - (c : ℂ) * P.ddv1L x - lam * P.u1L x) ∧
        (((lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U).v2 : ℝ → ℂ) =ᵐ[
          volume.restrict (omegaRight : Set ℝ)]
          fun x ↦ lam ^ 2 * P.v1R x - (c : ℂ) * P.ddv1R x - lam * P.u1R x) := by
  obtain ⟨u1W, hu1vL, hu1vR, hu1gL, hu1gR⟩ :=
    glue_h1Zero P.u1L P.du1L P.u1R P.du1R P.hu1L
      (continuous_iff_continuousAt.mpr fun x ↦ (P.hdu1L x).continuousAt) P.hu1R
      (continuous_iff_continuousAt.mpr fun x ↦ (P.hdu1R x).continuousAt)
      P.hu1_left P.hu1_right P.hu1_match
  obtain ⟨v1W0, hv1vL, hv1vR, hv1gL, hv1gR⟩ :=
    glue_h1Zero P.v1L P.dv1L P.v1R P.dv1R P.hv1L
      (continuous_iff_continuousAt.mpr fun x ↦ (P.hdv1L x).continuousAt) P.hv1R
      (continuous_iff_continuousAt.mpr fun x ↦ (P.hdv1R x).continuousAt)
      P.hv1_left P.hv1_right P.hv1_match
  obtain ⟨v1W2, hv1_lo, hdv2gL', hdv2gR'⟩ := build_v2_w22 P v1W0 hv1gL hv1gR
  have hv1_lo_mem : W22Complex.lowerOrder v1W2 ∈ w12ZeroSubmodule volume omegaFull := by
    rw [hv1_lo]; exact v1W0.2
  obtain ⟨stressSum, hstress_eq, hdsgL', hdsgR'⟩ :=
    build_stressSum d lam P hstress_match u1W hu1gL hu1gR
  let U : (coupledWaveOp c hc d).domain :=
    mkMemDomain c hc d u1W v1W2 hv1_lo_mem (lam • u1W) (lam • v1W0) stressSum hstress_eq
  have hUu2 : (U : CoupledWaveSpace c hc).u2 = W12Complex.value (lam • u1W).1 := rfl
  have hUv2 : (U : CoupledWaveSpace c hc).v2 = W12Complex.value (lam • v1W0).1 := rfl
  have hmonoL : ae (volume.restrict (omegaLeft : Set ℝ)) ≤
      ae (volume.restrict (omegaFull : Set ℝ)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl)
  have hmonoR : ae (volume.restrict (omegaRight : Set ℝ)) ≤
      ae (volume.restrict (omegaFull : Set ℝ)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)
  have hlu2 : (W12Complex.value (lam • u1W).1 : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaFull : Set ℝ)] fun t ↦ lam * W12Complex.value u1W.1 t := by
    rw [Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    exact Lp.coeFn_smul lam (W12Complex.value u1W.1)
  have hlv2 : (W12Complex.value (lam • v1W0).1 : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaFull : Set ℝ)] fun t ↦ lam * W12Complex.value v1W0.1 t := by
    rw [Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    exact Lp.coeFn_smul lam (W12Complex.value v1W0.1)
  have hdsgL : (W12Complex.grad (domStressSum U) : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaLeft : Set ℝ)] P.ddu1L := by
    rw [domStressSum_mkMemDomain]; exact hdsgL'
  have hdsgR : (W12Complex.grad (domStressSum U) : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaRight : Set ℝ)] fun x ↦ (1 + lam * (d : ℂ)) * P.ddu1R x := by
    rw [domStressSum_mkMemDomain]; exact hdsgR'
  have hdv2gL : (W22Complex.secondDeriv (domV1W22 U) : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaLeft : Set ℝ)] P.ddv1L := by
    rw [domV1W22_mkMemDomain (c := c) (hc := hc) (d := d)]; exact hdv2gL'
  have hdv2gR : (W22Complex.secondDeriv (domV1W22 U) : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaRight : Set ℝ)] P.ddv1R := by
    rw [domV1W22_mkMemDomain (c := c) (hc := hc) (d := d)]; exact hdv2gR'
  have hb_u2_op : ((lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U).u2 : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaFull : Set ℝ)]
      fun x ↦ lam * (U : CoupledWaveSpace c hc).u2 x -
        (W12Complex.grad (domStressSum U) x - (U : CoupledWaveSpace c hc).v2 x) := by
    rw [u2_sub, u2_smul, coupledWaveOp_apply_u2]
    filter_upwards [Lp.coeFn_sub (lam • (U : CoupledWaveSpace c hc).u2)
        (W12Complex.grad (domStressSum U) - (U : CoupledWaveSpace c hc).v2),
      Lp.coeFn_smul lam (U : CoupledWaveSpace c hc).u2,
      Lp.coeFn_sub (W12Complex.grad (domStressSum U))
        (U : CoupledWaveSpace c hc).v2] with x c1 c2 c3
    rw [c1, Pi.sub_apply, c2, Pi.smul_apply, smul_eq_mul, c3, Pi.sub_apply]
  have hb_v2_op : ((lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U).v2 : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaFull : Set ℝ)]
      fun x ↦ lam * (U : CoupledWaveSpace c hc).v2 x -
        ((c : ℂ) * W22Complex.secondDeriv (domV1W22 U) x +
          (U : CoupledWaveSpace c hc).u2 x) := by
    rw [v2_sub, v2_smul, coupledWaveOp_apply_v2]
    filter_upwards [Lp.coeFn_sub (lam • (U : CoupledWaveSpace c hc).v2)
        ((c : ℂ) • W22Complex.secondDeriv (domV1W22 U) + (U : CoupledWaveSpace c hc).u2),
      Lp.coeFn_smul lam (U : CoupledWaveSpace c hc).v2,
      Lp.coeFn_add ((c : ℂ) • W22Complex.secondDeriv (domV1W22 U))
        (U : CoupledWaveSpace c hc).u2,
      Lp.coeFn_smul (c : ℂ) (W22Complex.secondDeriv (domV1W22 U))] with x c1 c2 c3 c4
    rw [c1, Pi.sub_apply, c2, Pi.smul_apply, smul_eq_mul, c3, Pi.add_apply, c4, Pi.smul_apply,
      smul_eq_mul]
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (W12Complex.grad (W22Complex.lowerOrder v1W2) : ℝ → ℂ) =ᵐ[
      volume.restrict (omegaLeft : Set ℝ)] P.dv1L
    rw [hv1_lo]; exact hv1gL
  · rw [u1_sub, u1_smul, coupledWaveOp_apply_u1]; change lam • u1W - domU2W12 U = 0
    rw [domU2W12_mkMemDomain]; exact sub_self _
  · rw [v1_sub, v1_smul, coupledWaveOp_apply_v1]
    change lam • (⟨W22Complex.lowerOrder v1W2, hv1_lo_mem⟩ : w12ZeroSubmodule volume omegaFull) -
      domV2W12 U = 0
    rw [domV2W12_mkMemDomain, show (⟨W22Complex.lowerOrder v1W2, hv1_lo_mem⟩ :
      w12ZeroSubmodule volume omegaFull) = v1W0 from Subtype.ext hv1_lo]; exact sub_self _
  · filter_upwards [hb_u2_op.filter_mono hmonoL, hlu2.filter_mono hmonoL,
      hlv2.filter_mono hmonoL, hu1vL, hv1vL, hdsgL] with x b1 b2 b3 b4 b5 b6
    rw [b1, hUu2, hUv2, b2, b3, b4, b5, b6]; ring
  · filter_upwards [hb_u2_op.filter_mono hmonoR, hlu2.filter_mono hmonoR,
      hlv2.filter_mono hmonoR, hu1vR, hv1vR, hdsgR] with x b1 b2 b3 b4 b5 b6
    rw [b1, hUu2, hUv2, b2, b3, b4, b5, b6]; ring
  · filter_upwards [hb_v2_op.filter_mono hmonoL, hlu2.filter_mono hmonoL,
      hlv2.filter_mono hmonoL, hu1vL, hv1vL, hdv2gL] with x b1 b2 b3 b4 b5 b6
    rw [b1, hUu2, hUv2, b2, b3, b4, b5, b6]; ring
  · filter_upwards [hb_v2_op.filter_mono hmonoR, hlu2.filter_mono hmonoR,
      hlv2.filter_mono hmonoR, hu1vR, hv1vR, hdv2gR] with x b1 b2 b3 b4 b5 b6
    rw [b1, hUu2, hUv2, b2, b3, b4, b5, b6]; ring

/-- Interface value `u^1(0)` of the quasimode (`sin(modeWaveNum n) = 0`). -/
def qmU0 (c : ℝ) (n : ℕ) : ℂ :=
  (Real.sin (thetaSeq c n) : ℂ)

/-- Coupling coefficient `-i ω_n / (ω_n^2 - c θ_n^2)` for the `θ_n` mode on `(-1, 0)`. -/
def qmGammaTheta (c : ℝ) (n : ℕ) : ℂ :=
  -Complex.I * (omegaSeq c n : ℂ) /
    ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2)

/-- Coupling coefficient `-i ω_n / (ω_n^2 - c k_n^2)` for the `k_n` mode on `(-1, 0)`. -/
def qmGammaK (c : ℝ) (n : ℕ) : ℂ :=
  -Complex.I * (omegaSeq c n : ℂ) /
    ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2)

/-- Interface value `v^1(0)` of the quasimode (`sin(modeWaveNum n) = 0`). -/
def qmV0 (c : ℝ) (n : ℕ) : ℂ :=
  qmGammaTheta c n * (Real.sin (thetaSeq c n) : ℂ)

/-- Fast-wave coupling prefactor `-(c / (d ω_n^2))` subtracted from `u^1` on `(0, 1)`. -/
def qmFastCorr (c d : ℝ) (n : ℕ) : ℂ :=
  -((c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2))

/-- Boundary-layer value `u^1(0) - qmFastCorr * v^1(0)` on `(0, 1)`. -/
def qmU0Bl (c d : ℝ) (n : ℕ) : ℂ :=
  qmU0 c n - qmFastCorr c d n * qmV0 c n

/-- Reflected boundary-layer amplitude `qmU0Bl / (1 - e^{2 β_{-,n}})`. -/
def qmBlCoeff (c d : ℝ) (n : ℕ) : ℂ :=
  qmU0Bl c d n / blReflExp c d n 0

/-- Left-interval `k_n`-mode amplitude chosen so `(1 + i ω_n d) u^1_x(0^+) = u^1_x(0^-)`. -/
def qmModeB (c d : ℝ) (n : ℕ) : ℂ :=
  let lam1d : ℂ := 1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)
  let num : ℂ := lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0) +
    (lam1d * (qmFastCorr c d n * qmGammaTheta c n) - 1) *
      ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))
  let den : ℂ := (modeWaveNum n : ℂ) *
    (1 - lam1d * (qmFastCorr c d n * qmGammaK c n))
  num / den

/-- Interface derivative `u^1_x(0^-)` of the quasimode. -/
def qmDu0 (c d : ℝ) (n : ℕ) : ℂ :=
  (thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ) + qmModeB c d n * (modeWaveNum n : ℂ)

/-- Interface slope `v^1_x(0)` of the quasimode. -/
def qmDv0 (c d : ℝ) (n : ℕ) : ℂ :=
  qmGammaTheta c n * (thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ) +
    qmModeB c d n * qmGammaK c n * (modeWaveNum n : ℂ)

/-- Exact fast-wave sine amplitude `v_0' / (κ_n cos κ_n)` on `(0, 1)`. -/
def qmVSinAmp (c d : ℝ) (n : ℕ) : ℂ :=
  qmDv0 c d n / ((fastWaveNum c n : ℂ) * (Real.cos (fastWaveNum c n) : ℂ))

/-- Residual `v^1` envelope amplitude `v_0 + qmVSinAmp * sin(κ_n)` at `x = 0`. -/
def qmVEnvAmp (c d : ℝ) (n : ℕ) : ℂ :=
  qmV0 c n + qmVSinAmp c d n * (Real.sin (fastWaveNum c n) : ℂ)

/-- Residual `v^1` envelope sine coefficient `3 * qmVEnvAmp / κ_n` matching zero slope at `0`. -/
def qmVEnvSin (c d : ℝ) (n : ℕ) : ℂ :=
  3 * qmVEnvAmp c d n / (fastWaveNum c n : ℂ)

/-- Definitional unfolding of `qmU0`. -/
theorem qmU0_def (c : ℝ) (n : ℕ) : qmU0 c n = (Real.sin (thetaSeq c n) : ℂ) := rfl
/-- Definitional unfolding of `qmGammaTheta`. -/
theorem qmGammaTheta_def (c : ℝ) (n : ℕ) :
    qmGammaTheta c n = -Complex.I * (omegaSeq c n : ℂ) /
      ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2) := rfl
/-- Definitional unfolding of `qmGammaK`. -/
theorem qmGammaK_def (c : ℝ) (n : ℕ) :
    qmGammaK c n = -Complex.I * (omegaSeq c n : ℂ) /
      ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) := rfl
/-- Definitional unfolding of `qmV0`. -/
theorem qmV0_def (c : ℝ) (n : ℕ) :
    qmV0 c n = qmGammaTheta c n * (Real.sin (thetaSeq c n) : ℂ) := rfl
/-- Definitional unfolding of `qmFastCorr`. -/
theorem qmFastCorr_def (c d : ℝ) (n : ℕ) :
    qmFastCorr c d n = -((c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) ^ 2)) := rfl
/-- Definitional unfolding of `qmU0Bl`. -/
theorem qmU0Bl_def (c d : ℝ) (n : ℕ) :
    qmU0Bl c d n = qmU0 c n - qmFastCorr c d n * qmV0 c n := rfl
/-- Definitional unfolding of `qmBlCoeff`. -/
theorem qmBlCoeff_def (c d : ℝ) (n : ℕ) :
    qmBlCoeff c d n = qmU0Bl c d n / blReflExp c d n 0 := rfl
/-- Definitional unfolding of `qmModeB`. -/
theorem qmModeB_def (c d : ℝ) (n : ℕ) :
    qmModeB c d n =
      ((1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
          (qmBlCoeff c d n * dBlReflExp c d n 0) +
        ((1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
            (qmFastCorr c d n * qmGammaTheta c n) - 1) *
          ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))) /
      ((modeWaveNum n : ℂ) *
        (1 - (1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)) *
          (qmFastCorr c d n * qmGammaK c n))) := rfl
/-- Definitional unfolding of `qmDv0`. -/
theorem qmDv0_def (c d : ℝ) (n : ℕ) :
    qmDv0 c d n =
      qmGammaTheta c n * (thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ) +
        qmModeB c d n * qmGammaK c n * (modeWaveNum n : ℂ) := rfl
/-- Definitional unfolding of `qmVSinAmp`. -/
theorem qmVSinAmp_def (c d : ℝ) (n : ℕ) :
    qmVSinAmp c d n =
      qmDv0 c d n / ((fastWaveNum c n : ℂ) * (Real.cos (fastWaveNum c n) : ℂ)) := rfl
/-- Definitional unfolding of `qmVEnvAmp`. -/
theorem qmVEnvAmp_def (c d : ℝ) (n : ℕ) :
    qmVEnvAmp c d n = qmV0 c n + qmVSinAmp c d n * (Real.sin (fastWaveNum c n) : ℂ) := rfl
/-- Definitional unfolding of `qmVEnvSin`. -/
theorem qmVEnvSin_def (c d : ℝ) (n : ℕ) :
    qmVEnvSin c d n = 3 * qmVEnvAmp c d n / (fastWaveNum c n : ℂ) := rfl

private lemma hasDerivAt_mul_add_const (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * (t + b)) a x := by
  simpa using ((hasDerivAt_id x).add_const b).const_mul a

private lemma hasDerivAt_sin_shift (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin (a * (t + b)) : ℂ))
      ((Real.cos (a * (x + b)) * a : ℝ) : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((Real.hasDerivAt_sin _).comp x (hasDerivAt_mul_add_const a b x))

private lemma hasDerivAt_cos_shift (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos (a * (t + b)) : ℂ))
      ((-Real.sin (a * (x + b)) * a : ℝ) : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((Real.hasDerivAt_cos _).comp x (hasDerivAt_mul_add_const a b x))

/-- Explicit piecewise `C^2` quasimode data at frequency `ω_n` for `c > 1`, `d > 0`, and
`κ_n - k_n ≤ 1 / 2`. -/
def quasimodeData {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) : SmoothPiecewiseData where
  u1L := fun x ↦ (Real.sin (thetaSeq c n * (x + 1)) : ℂ) +
    qmModeB c d n * (Real.sin (modeWaveNum n * (x + 1)) : ℂ)
  du1L := fun x ↦ (thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n * (x + 1)) : ℂ) +
    qmModeB c d n * (modeWaveNum n : ℂ) * (Real.cos (modeWaveNum n * (x + 1)) : ℂ)
  ddu1L := fun x ↦ -((thetaSeq c n : ℂ) ^ 2) * (Real.sin (thetaSeq c n * (x + 1)) : ℂ) -
    qmModeB c d n * ((modeWaveNum n : ℂ) ^ 2) * (Real.sin (modeWaveNum n * (x + 1)) : ℂ)
  u1R := fun x ↦ qmBlCoeff c d n * blReflExp c d n x +
    qmFastCorr c d n * (qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
      oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x)
  du1R := fun x ↦ qmBlCoeff c d n * dBlReflExp c d n x +
    qmFastCorr c d n * (qmVSinAmp c d n * (fastWaveNum c n : ℂ) *
      (Real.cos (fastWaveNum c n * (x - 1)) : ℂ) +
      dOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x)
  ddu1R := fun x ↦ qmBlCoeff c d n * ddBlReflExp c d n x +
    qmFastCorr c d n * (-qmVSinAmp c d n * ((fastWaveNum c n : ℂ) ^ 2) *
      (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
      ddOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x)
  v1L := fun x ↦ qmGammaTheta c n * (Real.sin (thetaSeq c n * (x + 1)) : ℂ) +
    qmModeB c d n * qmGammaK c n * (Real.sin (modeWaveNum n * (x + 1)) : ℂ)
  dv1L := fun x ↦ qmGammaTheta c n * (thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n * (x + 1)) : ℂ) +
    qmModeB c d n * qmGammaK c n * (modeWaveNum n : ℂ) * (Real.cos (modeWaveNum n * (x + 1)) : ℂ)
  ddv1L := fun x ↦ -qmGammaTheta c n * ((thetaSeq c n : ℂ) ^ 2) *
      (Real.sin (thetaSeq c n * (x + 1)) : ℂ) -
    qmModeB c d n * qmGammaK c n * ((modeWaveNum n : ℂ) ^ 2) *
      (Real.sin (modeWaveNum n * (x + 1)) : ℂ)
  v1R := fun x ↦ qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
    oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x
  dv1R := fun x ↦ qmVSinAmp c d n * (fastWaveNum c n : ℂ) *
      (Real.cos (fastWaveNum c n * (x - 1)) : ℂ) +
    dOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x
  ddv1R := fun x ↦ -qmVSinAmp c d n * ((fastWaveNum c n : ℂ) ^ 2) *
      (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
    ddOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x
  hu1L := fun x ↦ by
    exact ((hasDerivAt_sin_shift (thetaSeq c n) 1 x).add
      ((hasDerivAt_sin_shift (modeWaveNum n) 1 x).const_mul _)).congr_deriv
      (by simp only [Complex.ofReal_mul]; ring)
  hdu1L := fun x ↦ by
    exact (((hasDerivAt_cos_shift (thetaSeq c n) 1 x).const_mul _).add
      ((hasDerivAt_cos_shift (modeWaveNum n) 1 x).const_mul _)).congr_deriv
      (by simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring)
  hddu1L := by fun_prop
  hu1R := fun x ↦ by
    have hbl := (hasDerivAt_blReflExp c d n x).const_mul (qmBlCoeff c d n)
    have hsin : HasDerivAt (fun t ↦ (Real.sin (fastWaveNum c n * (t - 1)) : ℂ))
        ((Real.cos (fastWaveNum c n * (x - 1)) * fastWaveNum c n : ℝ) : ℂ) x := by
      simpa [sub_eq_add_neg] using hasDerivAt_sin_shift (fastWaveNum c n) (-1) x
    have hv : HasDerivAt
        (fun x ↦ qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
          oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x)
        (qmVSinAmp c d n * (fastWaveNum c n : ℂ) *
          (Real.cos (fastWaveNum c n * (x - 1)) : ℂ) +
          dOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x) x :=
      ((hsin.const_mul (qmVSinAmp c d n)).add
        (hasDerivAt_oscEnvelope (fastWaveNum c n)
          (qmVEnvAmp c d n) (qmVEnvSin c d n) x)).congr_deriv
        (by simp only [Complex.ofReal_mul]; ring)
    exact hbl.add (hv.const_mul (qmFastCorr c d n))
  hdu1R := fun x ↦ by
    have hbl := (hasDerivAt_dBlReflExp c d n x).const_mul (qmBlCoeff c d n)
    have hcos : HasDerivAt (fun t ↦ (Real.cos (fastWaveNum c n * (t - 1)) : ℂ))
        ((-Real.sin (fastWaveNum c n * (x - 1)) * fastWaveNum c n : ℝ) : ℂ) x := by
      simpa [sub_eq_add_neg] using hasDerivAt_cos_shift (fastWaveNum c n) (-1) x
    have hdv : HasDerivAt
        (fun x ↦ qmVSinAmp c d n * (fastWaveNum c n : ℂ) *
          (Real.cos (fastWaveNum c n * (x - 1)) : ℂ) +
          dOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x)
        (-qmVSinAmp c d n * ((fastWaveNum c n : ℂ) ^ 2) *
          (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
          ddOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x) x :=
      ((hcos.const_mul (qmVSinAmp c d n * (fastWaveNum c n : ℂ))).add
        (hasDerivAt_dOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n)
          (qmVEnvSin c d n) x)).congr_deriv
        (by simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring)
    exact hbl.add (hdv.const_mul (qmFastCorr c d n))
  hddu1R := by dsimp only [ddBlReflExp, blReflExp, ddOscEnvelope]; fun_prop
  hv1L := fun x ↦ by
    exact (((hasDerivAt_sin_shift (thetaSeq c n) 1 x).const_mul _).add
      ((hasDerivAt_sin_shift (modeWaveNum n) 1 x).const_mul _)).congr_deriv
      (by simp only [Complex.ofReal_mul]; ring)
  hdv1L := fun x ↦ by
    exact (((hasDerivAt_cos_shift (thetaSeq c n) 1 x).const_mul _).add
      ((hasDerivAt_cos_shift (modeWaveNum n) 1 x).const_mul _)).congr_deriv
      (by simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring)
  hddv1L := by fun_prop
  hv1R := fun x ↦ by
    have hsin : HasDerivAt (fun t ↦ (Real.sin (fastWaveNum c n * (t - 1)) : ℂ))
        ((Real.cos (fastWaveNum c n * (x - 1)) * fastWaveNum c n : ℝ) : ℂ) x := by
      simpa [sub_eq_add_neg] using hasDerivAt_sin_shift (fastWaveNum c n) (-1) x
    exact ((hsin.const_mul (qmVSinAmp c d n)).add
      (hasDerivAt_oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x)).congr_deriv
      (by simp only [Complex.ofReal_mul]; ring)
  hdv1R := fun x ↦ by
    have hcos : HasDerivAt (fun t ↦ (Real.cos (fastWaveNum c n * (t - 1)) : ℂ))
        ((-Real.sin (fastWaveNum c n * (x - 1)) * fastWaveNum c n : ℝ) : ℂ) x := by
      simpa [sub_eq_add_neg] using hasDerivAt_cos_shift (fastWaveNum c n) (-1) x
    exact ((hcos.const_mul (qmVSinAmp c d n * (fastWaveNum c n : ℂ))).add
      (hasDerivAt_dOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n)
        (qmVEnvSin c d n) x)).congr_deriv
      (by simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring)
  hddv1R := by dsimp only [ddOscEnvelope]; fun_prop
  hu1_left := by simp
  hu1_right := by simp [blReflExp_one, oscEnvelope_one]
  hu1_match := by
    have hbl0 : blReflExp c d n 0 ≠ 0 := by
      have hge := norm_blReflExp_zero_ge hc hd n
      have hexp : Real.exp (-2 * Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d))) < 1 :=
        Real.exp_lt_one_iff.mpr (by
          have : 0 < Real.sqrt (Real.sqrt c * (2 * Real.pi) / (2 * d)) :=
            Real.sqrt_pos.mpr (by have := zero_lt_one.trans hc; positivity)
          linarith)
      exact norm_pos_iff.mp (by linarith)
    simp only [zero_add, mul_one, sin_modeWaveNum n, Complex.ofReal_zero, mul_zero, add_zero,
      zero_sub, mul_neg, Real.sin_neg, Complex.ofReal_neg, oscEnvelope_zero]
    dsimp only [qmBlCoeff, qmU0Bl, qmU0, qmVEnvAmp, qmV0]
    rw [div_mul_cancel₀ _ hbl0]; ring
  hv1_left := by simp
  hv1_right := by simp [oscEnvelope_one]
  hv1_match := by
    simp only [zero_add, mul_one, sin_modeWaveNum n, Complex.ofReal_zero, mul_zero, add_zero,
      zero_sub, mul_neg, Real.sin_neg, Complex.ofReal_neg, oscEnvelope_zero]
    dsimp only [qmVEnvAmp, qmV0]; ring
  hdv1_match := by
    have hκ_ne : (fastWaveNum c n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (fastWaveNum_pos hc n).ne'
    have hcos_ne : (Real.cos (fastWaveNum c n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [cos_fastWaveNum_ge_half_of_le hc hsmall])
    simp only [zero_add, mul_one, cos_modeWaveNum n, Complex.ofReal_one, zero_sub, mul_neg,
      Real.cos_neg, dOscEnvelope_zero, qmVEnvSin, mul_div_cancel₀ _ hκ_ne]
    dsimp only [qmVSinAmp]
    have h1 : qmDv0 c d n / ((fastWaveNum c n : ℂ) * (Real.cos (fastWaveNum c n) : ℂ)) *
        (fastWaveNum c n : ℂ) * (Real.cos (fastWaveNum c n) : ℂ) = qmDv0 c d n := by
      field_simp [hκ_ne, hcos_ne]
    rw [h1]; dsimp only [qmDv0]; ring

/-- Right-interval `u^1` component of `quasimodeData`. -/
theorem quasimodeData_u1R_def {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) :
    (quasimodeData hc hd n hsmall).u1R = fun x ↦ qmBlCoeff c d n * blReflExp c d n x +
      qmFastCorr c d n * (qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
        oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x) := rfl
/-- Right-interval `u^1_{xx}` component of `quasimodeData`. -/
theorem quasimodeData_ddu1R_def {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) :
    (quasimodeData hc hd n hsmall).ddu1R = fun x ↦ qmBlCoeff c d n * ddBlReflExp c d n x +
      qmFastCorr c d n * (-qmVSinAmp c d n * ((fastWaveNum c n : ℂ) ^ 2) *
        (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
        ddOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x) := rfl
/-- Left-interval `v^1_x` component of `quasimodeData`. -/
theorem quasimodeData_dv1L_def {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) :
    (quasimodeData hc hd n hsmall).dv1L = fun x ↦
      qmGammaTheta c n * (thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n * (x + 1)) : ℂ) +
        qmModeB c d n * qmGammaK c n * (modeWaveNum n : ℂ) *
          (Real.cos (modeWaveNum n * (x + 1)) : ℂ) := rfl
/-- Right-interval `v^1` component of `quasimodeData`. -/
theorem quasimodeData_v1R_def {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) :
    (quasimodeData hc hd n hsmall).v1R = fun x ↦
      qmVSinAmp c d n * (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
        oscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x := rfl
/-- Right-interval `v^1_{xx}` component of `quasimodeData`. -/
theorem quasimodeData_ddv1R_def {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) :
    (quasimodeData hc hd n hsmall).ddv1R = fun x ↦
      -qmVSinAmp c d n * ((fastWaveNum c n : ℂ) ^ 2) *
        (Real.sin (fastWaveNum c n * (x - 1)) : ℂ) +
        ddOscEnvelope (fastWaveNum c n) (qmVEnvAmp c d n) (qmVEnvSin c d n) x := rfl

lemma quasimodeData_stress_match {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) :
    (quasimodeData hc hd n hsmall).du1L 0 =
      (1 + (Complex.I * (omegaSeq c n : ℂ)) * (d : ℂ)) *
        (quasimodeData hc hd n hsmall).du1R 0 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hω := omegaSeq_pos hc n
  have hk := modeWaveNum_pos n
  have ⟨hω_low, _⟩ := omegaSeq_sq_bounds hc n
  have hκ_ne : (fastWaveNum c n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fastWaveNum_pos hc n).ne'
  have hcos_ne : (Real.cos (fastWaveNum c n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [cos_fastWaveNum_ge_half_of_le hc hsmall])
  have hk_ne : (modeWaveNum n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  set lam1d : ℂ := 1 + Complex.I * (omegaSeq c n : ℂ) * (d : ℂ)
  have hden_ne : 1 - lam1d * (qmFastCorr c d n * qmGammaK c n) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have h1 : 1 - lam1d * (qmFastCorr c d n * qmGammaK c n) =
        1 + (c : ℂ) / ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) -
          Complex.I * ((c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) *
            ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2))) := by
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      have hω_ne : (omegaSeq c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
      have hsub_ne : ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by linarith : omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2 ≠ 0)
      dsimp only [lam1d, qmFastCorr, qmGammaK]
      have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      field_simp [hd_ne, hω_ne, hsub_ne]
      linear_combination -(c : ℂ) * (omegaSeq c n : ℂ) * (d : ℂ) * hi2
    rw [h1] at hre
    have hreal_part :
        (1 + (c : ℂ) / ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) -
          Complex.I * ((c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) *
            ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2)))).re =
        1 + c / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) := by
      have hc1 : (c : ℂ) / ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) =
          ((c / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      have hc2 : (c : ℂ) / ((d : ℂ) * (omegaSeq c n : ℂ) *
          ((omegaSeq c n : ℂ) ^ 2 - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2)) =
          ((c / (d * omegaSeq c n * (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc1, hc2]
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    rw [hreal_part] at hre
    simp only [Complex.zero_re] at hre
    have hpos : 0 < c / (omegaSeq c n ^ 2 - c * modeWaveNum n ^ 2) := div_pos hc0 (by linarith)
    linarith
  dsimp only [quasimodeData]
  simp only [zero_add, mul_one, cos_modeWaveNum n, Complex.ofReal_one, zero_sub, mul_neg,
    Real.cos_neg, dOscEnvelope_zero, qmVEnvSin, mul_div_cancel₀ _ hκ_ne]
  have hdv : qmVSinAmp c d n * (fastWaveNum c n : ℂ) * (Real.cos (fastWaveNum c n) : ℂ) +
      (-3 * qmVEnvAmp c d n + 3 * qmVEnvAmp c d n) = qmDv0 c d n := by
    dsimp only [qmVSinAmp]; field_simp [hκ_ne, hcos_ne]; ring
  rw [hdv]
  change (thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ) + qmModeB c d n * (modeWaveNum n : ℂ) =
    lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0 + qmFastCorr c d n * qmDv0 c d n)
  dsimp only [qmDv0, qmModeB]
  have hmul_den :
      ((lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0) +
          (lam1d * (qmFastCorr c d n * qmGammaTheta c n) - 1) *
            ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))) /
        ((modeWaveNum n : ℂ) * (1 - lam1d * (qmFastCorr c d n * qmGammaK c n)))) *
        (modeWaveNum n : ℂ) =
      (lam1d * (qmBlCoeff c d n * dBlReflExp c d n 0) +
        (lam1d * (qmFastCorr c d n * qmGammaTheta c n) - 1) *
          ((thetaSeq c n : ℂ) * (Real.cos (thetaSeq c n) : ℂ))) /
        (1 - lam1d * (qmFastCorr c d n * qmGammaK c n)) := by
    field_simp [hk_ne, hden_ne]
  rw [hmul_den]
  set D : ℂ := 1 - lam1d * (qmFastCorr c d n * qmGammaK c n)
  have hD_ne : D ≠ 0 := hden_ne
  field_simp [hD_ne]
  dsimp only [D, lam1d]
  ring

lemma quasimode_left_exact {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d) (n : ℕ)
    (hsmall : fastWaveNum c n - modeWaveNum n ≤ 1 / 2) (x : ℝ) :
    let lam : ℂ := Complex.I * (omegaSeq c n : ℂ)
    let P := quasimodeData hc hd n hsmall
    lam ^ 2 * P.u1L x - P.ddu1L x + lam * P.v1L x = 0 ∧
      lam ^ 2 * P.v1L x - (c : ℂ) * P.ddv1L x - lam * P.u1L x = 0 := by
  have hω := omegaSeq_pos hc n
  have hω_ne : (omegaSeq c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hk_disp : (((omegaSeq c n : ℂ) ^ 2) - (modeWaveNum n : ℂ) ^ 2) *
      (((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) =
      (omegaSeq c n : ℂ) ^ 2 := by exact_mod_cast omegaSeq_dispersion hc n
  have hth_disp : (((omegaSeq c n : ℂ) ^ 2) - (thetaSeq c n : ℂ) ^ 2) *
      (((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2) =
      (omegaSeq c n : ℂ) ^ 2 := by exact_mod_cast thetaSeq_dispersion hc n
  have hden_k : ((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (modeWaveNum n : ℂ) ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hk_disp; exact pow_ne_zero 2 hω_ne hk_disp.symm
  have hden_th : ((omegaSeq c n : ℂ) ^ 2) - (c : ℂ) * (thetaSeq c n : ℂ) ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hth_disp; exact pow_ne_zero 2 hω_ne hth_disp.symm
  dsimp only [quasimodeData]
  set lam : ℂ := Complex.I * (omegaSeq c n : ℂ)
  have hlam2 : lam ^ 2 = -(omegaSeq c n : ℂ) ^ 2 := by
    dsimp only [lam]; rw [mul_pow, Complex.I_sq]; ring
  set sTh : ℂ := (Real.sin (thetaSeq c n * (x + 1)) : ℂ)
  set sK : ℂ := (Real.sin (modeWaveNum n * (x + 1)) : ℂ)
  set al : ℂ := qmModeB c d n
  have hcoeff_th : (-(omegaSeq c n : ℂ) ^ 2 + (thetaSeq c n : ℂ) ^ 2) +
      lam * qmGammaTheta c n = 0 := by
    dsimp only [lam, qmGammaTheta]
    have hi : Complex.I * (omegaSeq c n : ℂ) * (-Complex.I * (omegaSeq c n : ℂ)) =
        (omegaSeq c n : ℂ) ^ 2 := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(omegaSeq c n : ℂ) ^ 2 * this
    rw [mul_div_assoc', hi, add_div' _ _ _ hden_th, div_eq_zero_iff]
    left; linear_combination -hth_disp
  have hcoeff_k : (-(omegaSeq c n : ℂ) ^ 2 + (modeWaveNum n : ℂ) ^ 2) +
      lam * qmGammaK c n = 0 := by
    dsimp only [lam, qmGammaK]
    have hi : Complex.I * (omegaSeq c n : ℂ) * (-Complex.I * (omegaSeq c n : ℂ)) =
        (omegaSeq c n : ℂ) ^ 2 := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(omegaSeq c n : ℂ) ^ 2 * this
    rw [mul_div_assoc', hi, add_div' _ _ _ hden_k, div_eq_zero_iff]
    left; linear_combination -hk_disp
  have hv_th : (-(omegaSeq c n : ℂ) ^ 2 + (c : ℂ) * (thetaSeq c n : ℂ) ^ 2) *
      qmGammaTheta c n - lam = 0 := by
    dsimp only [lam, qmGammaTheta]; field_simp [hden_th]; ring
  have hv_k : (-(omegaSeq c n : ℂ) ^ 2 + (c : ℂ) * (modeWaveNum n : ℂ) ^ 2) *
      qmGammaK c n - lam = 0 := by
    dsimp only [lam, qmGammaK]; field_simp [hden_k]; ring
  refine ⟨?_, ?_⟩
  · rw [hlam2]; linear_combination sTh * hcoeff_th + (al * sK) * hcoeff_k
  · rw [hlam2]; linear_combination sTh * hv_th + (al * sK) * hv_k

end Quasimodes
end Papers.arxiv_1909_09838

end
