module

public import PaperLib.Analysis.Semigroups.GearhartPruss
public import Papers.arxiv_1909_09838.QuasimodeBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Coupled Wave System with Localized Kelvin–Voigt Damping: Lack of Exponential Stability

Proves Theorem 4.1 of Fathi Hassine and Nadia Souayeh, *Stability for coupled waves with locally
disturbed Kelvin-Voigt damping* (`arXiv:1909.09838v1`, `main.tex`, Section 4):

* `not_isUniformlyExponentiallyStable_coupledWaveSemigroup`: for `c > 1`, `d > 0`, and any `c`
  satisfying the non-resonance condition `\sin(2 \sqrt{c}\, n \pi) \neq O(n^{-1/2})`
  (Eq. `(4.1)`), the contraction semigroup `coupledWaveSemigroup hc_pos hd.le` is not
  uniformly exponentially stable in `CoupledWaveSpace c hc`.

The proof combines the quasimode norm and resolvent-residual bounds `quasimode_bounds` from
`Papers.arxiv_1909_09838.QuasimodeBounds` with the Gearhart–Prüss–Huang resolvent
characterization on the imaginary axis (Theorem 4.2,
`TauCeti.Semigroups.ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag`
  ).

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`):
  - Section 4, Theorem 4.1 (`main.tex:549–1022`):
    `not_isUniformlyExponentiallyStable_coupledWaveSemigroup`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_1909_09838/ErrataCounterexamples.lean`
for discrepancies in Eqs. `(4.1)`, `(4.39)`, `(4.41)`–`(4.49)`, and `(4.56)` in
`arXiv:1909.09838v1`; the quasimode proof here avoids those intermediate algebraic pitfalls while
proving Theorem 4.1 under the exact hypotheses stated in `main.tex`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter TauCeti

section LackOfExponentialStabilityMain

/-- **Theorem 4.1**: for `c > 1`, `d > 0`, and any `c` satisfying the non-resonance condition
`\sin(2 \sqrt{c}\, n \pi) \neq O(n^{-1/2})` (Eq. `(4.1)`), the contraction semigroup
`coupledWaveSemigroup hc_pos hd.le` is not uniformly exponentially stable in
`CoupledWaveSpace c hc`. -/
theorem not_isUniformlyExponentiallyStable_coupledWaveSemigroup
    {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d)
    (hsin : ¬ (fun n : ℕ ↦ Real.sin (2 * Real.sqrt c * (n : ℝ) * Real.pi)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    ¬ (coupledWaveSemigroup (zero_lt_one.trans hc) hd.le).IsUniformlyExponentiallyStable := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  intro hexp
  have hS := coupledWaveSemigroup_isComplexLinear hc_pos hd.le
  obtain ⟨_, M₀, hres_bd₀⟩ :=
    (Semigroups.ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
      (coupledWaveSemigroup hc_pos hd.le) hS).mp hexp
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hres_bd : ∀ ω : ℝ,
      ‖LinearPMap.resolvent
        ((coupledWaveSemigroup hc_pos hd.le).toStronglyContinuousSemigroup.complexGenerator hS)
        ((ω : ℂ) * Complex.I)‖ ≤ M :=
    fun ω ↦ (hres_bd₀ ω).trans (le_max_left M₀ 1)
  obtain ⟨C_low, C_res, N₀, hC_low, hC_res, hqm⟩ := quasimode_bounds hc hd
  set C_diff : ℝ := (c + 1) / (2 * Real.sqrt c * (c - 1) * (2 * Real.pi))
  set C_need : ℝ := ((2 * C_res / C_low) + 1) / Real.sqrt (2 * Real.pi)
  set C_big : ℝ := C_diff + C_need
  set N_big : ℕ :=
    max (N₀ + 2) (Nat.ceil ((M * (2 * C_res / C_low) + 1) ^ 2 / (2 * Real.pi)) + 2)
  have hfreq : ∃ n ≥ N_big,
      C_big * ‖(n : ℝ) ^ (-(1 / 2 : ℝ))‖ < ‖Real.sin (2 * Real.sqrt c * (n : ℝ) * Real.pi)‖ := by
    by_contra hall; push Not at hall
    apply hsin
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_big, eventually_atTop.mpr ⟨N_big, fun n hn ↦ hall n hn⟩⟩
  obtain ⟨n, hn_ge, hn_gt⟩ := hfreq
  have hn1 : 1 ≤ n := le_trans (by omega) hn_ge
  let m : ℕ := n - 1
  have hm_succ : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := by
    have : m + 1 = n := Nat.sub_add_cancel hn1
    exact_mod_cast this
  have hm_ge : N₀ ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_ge1
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) h1
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hk_eq : modeWaveNum m = 2 * Real.pi * (n : ℝ) := by
    rw [modeWaveNum_def, hm_succ]
  have hsin_m_ge : C_need / Real.sqrt (n : ℝ) ≤ |Real.sin (thetaSeq c m)| := by
    have hrpow : ‖(n : ℝ) ^ (-(1 / 2 : ℝ))‖ = 1 / Real.sqrt (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
        inv_eq_one_div]
    rw [hrpow, Real.norm_eq_abs] at hn_gt
    have hdiff : |Real.sin (thetaSeq c m) - Real.sin (2 * Real.sqrt c * (n : ℝ) * Real.pi)| ≤
        C_diff / (n : ℝ) := by
      have harg : Real.sqrt c * modeWaveNum m = 2 * Real.sqrt c * (n : ℝ) * Real.pi := by
        rw [hk_eq]; ring
      rw [← harg]
      have h1 : |Real.sin (thetaSeq c m) - Real.sin (Real.sqrt c * modeWaveNum m)| ≤
          (c + 1) / (2 * Real.sqrt c * (c - 1) * modeWaveNum m) := by
        refine (Real.abs_sin_sub_sin_le (thetaSeq c m) (Real.sqrt c * modeWaveNum m)).trans ?_
        rw [abs_of_pos (thetaSeq_sub_sqrt_mul_bounds hc m).1]
        exact (thetaSeq_sub_sqrt_mul_bounds hc m).2
      have h2 : (c + 1) / (2 * Real.sqrt c * (c - 1) * modeWaveNum m) = C_diff / (n : ℝ) := by
        rw [hk_eq]
        dsimp only [C_diff]
        field_simp [hsc.ne', hc1.ne', hn_pos.ne']
      exact h1.trans_eq h2
    have hdiff_sqrt : C_diff / (n : ℝ) ≤ C_diff / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_left (by dsimp [C_diff]; positivity) (Real.sqrt_pos.mpr hn_pos) hsqrt_le
    have htri := abs_sub_abs_le_abs_sub (Real.sin (2 * Real.sqrt c * (n : ℝ) * Real.pi))
      (Real.sin (thetaSeq c m))
    rw [abs_sub_comm] at htri
    have h1 : C_diff / Real.sqrt (n : ℝ) + C_need / Real.sqrt (n : ℝ) <
        |Real.sin (2 * Real.sqrt c * (n : ℝ) * Real.pi)| := by
      rw [← add_div, ← show C_big = C_diff + C_need from rfl, div_eq_mul_one_div]
      exact hn_gt
    linarith
  have hsin_k_ge :
      (2 * C_res / C_low + 1) / Real.sqrt (modeWaveNum m) ≤ |Real.sin (thetaSeq c m)| := by
    have h1 : C_need / Real.sqrt (n : ℝ) =
        (2 * C_res / C_low + 1) / Real.sqrt (modeWaveNum m) := by
      dsimp only [C_need]
      have hsq_m : Real.sqrt (modeWaveNum m) = Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) := by
        rw [hk_eq, Real.sqrt_mul (by positivity)]
      rw [hsq_m, div_div]
    linarith
  obtain ⟨U, hU_low, hU_res⟩ := hqm hm_ge
  have hk := modeWaveNum_pos m
  have hU_ge : C_low * modeWaveNum m ^ 2 ≤ ‖(U : CoupledWaveSpace c hc_pos)‖ := by
    have h1 : (2 * C_res + C_low) * modeWaveNum m ^ 2 ≤
        C_low * |Real.sin (thetaSeq c m)| * (modeWaveNum m ^ 2 * Real.sqrt (modeWaveNum m)) := by
      have hmul := mul_le_mul_of_nonneg_right hsin_k_ge
        (show 0 ≤ C_low * (modeWaveNum m ^ 2 * Real.sqrt (modeWaveNum m)) by positivity)
      have hsimp : (2 * C_res / C_low + 1) / Real.sqrt (modeWaveNum m) *
          (C_low * (modeWaveNum m ^ 2 * Real.sqrt (modeWaveNum m))) =
          (2 * C_res + C_low) * modeWaveNum m ^ 2 := by
        field_simp [hC_low.ne', (Real.sqrt_pos.mpr hk).ne']
      linarith
    have h2 : (2 * C_res + C_low) * modeWaveNum m ^ 2 =
        C_low * modeWaveNum m ^ 2 + 2 * (C_res * modeWaveNum m ^ 2) := by ring
    have h3 : 0 ≤ C_res * modeWaveNum m ^ 2 := by positivity
    linarith
  have hRU_le : ‖(Complex.I * (omegaSeq c m : ℂ)) • (U : CoupledWaveSpace c hc_pos) -
      coupledWaveOp c hc_pos d U‖ ≤ 2 * C_res * (modeWaveNum m * Real.sqrt (modeWaveNum m)) := by
    have hs1 : |Real.sin (thetaSeq c m)| ≤ 1 := Real.abs_sin_le_one _
    have hm1 : (1 : ℝ) ≤ modeWaveNum m := by linarith [modeWaveNum_ge m, Real.two_le_pi]
    have hrt1 : (1 : ℝ) ≤ Real.sqrt (modeWaveNum m) := Real.one_le_sqrt.mpr hm1
    have h2 : modeWaveNum m ≤ modeWaveNum m * Real.sqrt (modeWaveNum m) :=
      le_mul_of_one_le_right hk.le hrt1
    calc _ ≤ C_res * (1 * (modeWaveNum m * Real.sqrt (modeWaveNum m)) +
            modeWaveNum m * Real.sqrt (modeWaveNum m)) := by
          refine hU_res.trans (mul_le_mul_of_nonneg_left ?_ hC_res.le)
          gcongr
      _ = _ := by ring
  have hres_inv : ‖(U : CoupledWaveSpace c hc_pos)‖ ≤
      M * ‖(Complex.I * (omegaSeq c m : ℂ)) • (U : CoupledWaveSpace c hc_pos) -
        coupledWaveOp c hc_pos d U‖ := by
    have h0 := imag_mem_resolventSet_coupledWaveOp hc_pos hd (omegaSeq c m)
    have hinv := LinearPMap.resolvent_smul_sub_apply h0 U
    have hbd := hres_bd (omegaSeq c m)
    rw [coupledWaveSemigroup_complexGenerator hc_pos hd.le, mul_comm] at hbd
    have hnorm := ContinuousLinearMap.le_opNorm
      (LinearPMap.resolvent (coupledWaveOp c hc_pos d) (Complex.I * (omegaSeq c m : ℂ)))
      ((Complex.I * (omegaSeq c m : ℂ)) • (U : CoupledWaveSpace c hc_pos) -
        coupledWaveOp c hc_pos d U)
    rw [hinv] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
  have hrt_big : M * (2 * C_res / C_low) + 1 ≤ Real.sqrt (modeWaveNum m) := by
    have h1 : ((M * (2 * C_res / C_low) + 1) ^ 2 / (2 * Real.pi)) ≤ (n : ℝ) := by
      have hc1' : (Nat.ceil ((M * (2 * C_res / C_low) + 1) ^ 2 / (2 * Real.pi)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) hn_ge)
      exact (Nat.le_ceil _).trans hc1'
    rw [Real.le_sqrt (by positivity) hk.le, hk_eq, div_le_iff₀ Real.two_pi_pos] at *
    linarith
  have hcontra1 : M * (2 * C_res * (modeWaveNum m * Real.sqrt (modeWaveNum m))) <
      C_low * modeWaveNum m ^ 2 := by
    have h1 : M * (2 * C_res / C_low) < Real.sqrt (modeWaveNum m) := by linarith
    have h2 : M * (2 * C_res) < C_low * Real.sqrt (modeWaveNum m) := by
      rw [mul_div_assoc', div_lt_iff₀ hC_low] at h1; linarith
    have h3 : (M * (2 * C_res)) * (modeWaveNum m * Real.sqrt (modeWaveNum m)) <
        (C_low * Real.sqrt (modeWaveNum m)) * (modeWaveNum m * Real.sqrt (modeWaveNum m)) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    have hsq : Real.sqrt (modeWaveNum m) * Real.sqrt (modeWaveNum m) = modeWaveNum m :=
      Real.mul_self_sqrt hk.le
    calc M * (2 * C_res * (modeWaveNum m * Real.sqrt (modeWaveNum m)))
        = (M * (2 * C_res)) * (modeWaveNum m * Real.sqrt (modeWaveNum m)) := by ring
      _ < (C_low * Real.sqrt (modeWaveNum m)) * (modeWaveNum m * Real.sqrt (modeWaveNum m)) := h3
      _ = C_low * modeWaveNum m ^ 2 := by linear_combination (C_low * modeWaveNum m) * hsq
  have hcontra2 : ‖(U : CoupledWaveSpace c hc_pos)‖ ≤
      M * (2 * C_res * (modeWaveNum m * Real.sqrt (modeWaveNum m))) :=
    hres_inv.trans (mul_le_mul_of_nonneg_left hRU_le hM_pos.le)
  linarith

end LackOfExponentialStabilityMain

end Papers.arxiv_1909_09838

end
