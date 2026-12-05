module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.FullyDiscretePairing

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Backward Euler Truncation Estimates (Lemma 4.1) and Single-Step Error Inequality

This module formalizes Lemma 4.1 and the localized single-step energy bound
underlying Eq. (4.8) of Danumjaya and Balaje (`arXiv:1911.12795v1`, Section 4.2,
`main.tex`, lines 839–893) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Backward Euler truncation estimates (Lemma 4.1)**:
   `backwardEuler_truncation_L2_le` and `backwardEuler_truncation_energy_le` deduce the `L²(a, b)`
   and DG-energy truncation bounds
   `‖σ‖² ≤ Δt ∫_{t_n}^{t_{n+1}} ‖u_{tt}‖²` and
   `‖σ‖_ℰ² ≤ Δt ∫_{t_n}^{t_{n+1}} ‖u_{tt}‖_ℰ²` from the Banach-space remainder bound
   `backwardEuler_truncation_normSq_le`.
2. **Single-step discrete energy inequality (Eq. (4.8))**: `fullyDiscrete_step_E_le`
   combines `fullyDiscrete_step_energy_error_le`, `abs_brokenNonlinDiffPair_error_le`,
   `abs_rosenauBilinear_global_poly_le`, and Lemma 4.1 into a single-step Gronwall recurrence for
   `E(m) = ‖θ^m‖² + B(θ^m, θ^m)`.

## Main declarations

* `backwardEuler_truncation_L2_le`, `backwardEuler_truncation_energy_le`
* `fullyDiscrete_step_E_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`, lines 839–893):
  - Lemma 4.1 (lines 839–852): `backwardEuler_truncation_L2_le`,
    `backwardEuler_truncation_energy_le`.
  - Eq. (4.8) (lines 880–893): `fullyDiscrete_step_E_le`.

## Formalization notes

* Section 4.2 (`main.tex`, lines 837, 840, 886, 892): `σ^n` denotes `u_t(t_n) - ∂_t u^n` (rather
  than `∂_t U^n`), and Eq. (4.8) relies on the refuted inverse inequality Lemma 3.2 for
  `h^{2μ + β - 3}` (replaced here by `h^{2μ + min 0 (β - 5)}`) and prints `‖σ^{n+1}‖_ℰ^2` in place
  of `‖σ^{n+1}‖_{H^s}^2`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Linear-Map Backward Euler Truncation Estimates (Lemma 4.1) -/

private lemma lp_two_norm_sq_eq_integral_tr {a b : ℝ} (z : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖z‖ ^ 2 = ∫ y in Ioo a b, (z y) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq z]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])

private lemma abs_setIntegral_lp_mul_le_tr {a b : ℝ}
    (w v : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    |∫ y in Ioo a b, w y * v y| ≤ ‖w‖ * ‖v‖ := by
  have heq : ∫ y in Ioo a b, w y * v y = @inner ℝ _ _ v w := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [heq, mul_comm]
  exact abs_real_inner_le_norm v w

private lemma two_mul_young_inv_tr {Δt a b : ℝ} (hΔt : 0 < Δt) :
    2 * (a * b) ≤ Δt⁻¹ * a ^ 2 + Δt * b ^ 2 := by
  have hsq : 0 ≤ (a - Δt * b) ^ 2 := sq_nonneg (a - Δt * b)
  have h1 : 2 * (Δt * (a * b)) ≤ a ^ 2 + Δt ^ 2 * b ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hΔt.le)
  have hid1 : Δt⁻¹ * (2 * (Δt * (a * b))) = 2 * (a * b) := by
    field_simp [hΔt.ne']
  have hid2 : Δt⁻¹ * (a ^ 2 + Δt ^ 2 * b ^ 2) = Δt⁻¹ * a ^ 2 + Δt * b ^ 2 := by
    field_simp [hΔt.ne']
  rw [hid1, hid2] at h2
  exact h2

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {c d : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume c d) :
    ∑ i ∈ s, ∫ τ in c..d, f i τ = ∫ τ in c..d, ∑ i ∈ s, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int : IntervalIntegrable (fun τ ↦ ∑ i ∈ s, f i τ) volume c d := by
      have hpi : (fun τ ↦ ∑ i ∈ s, f i τ) = ∑ i ∈ s, f i :=
        funext fun _ ↦ (Finset.sum_apply ..).symm
      rw [hpi]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [← intervalIntegral.integral_add ha_int hs_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [Finset.sum_insert ha]

private lemma intervalHs_linearMap_truncation_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b s T : ℝ} {u u_t u_tt : ℝ → IntervalHs a b s}
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hutdiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ)) (𝓝[≠] τ) (𝓝 0))
    (hutt_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 T)
    (L : IntervalHs a b s →ₗ[ℝ] E) {K : ℝ}
    (hL_bd : ∀ w, ‖L w‖ ^ 2 ≤ K * intervalHsNormSq w)
    {c d : ℝ} (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T) (hcd : c < d) :
    IntervalIntegrable (fun τ ↦ ‖L (u_tt τ)‖ ^ 2) volume c d ∧
      ‖L (u_t d - (d - c)⁻¹ • (u d - u c))‖ ^ 2 ≤ (d - c) * ∫ τ in c..d, ‖L (u_tt τ)‖ ^ 2 := by
  have hsub : Icc c d ⊆ Icc 0 T := fun τ hτ ↦ ⟨hc.1.trans hτ.1, hτ.2.trans hd.2⟩
  have hutt_sub : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume c d :=
    hutt_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hc)) (mem_uIcc.mpr (Or.inl hd)))
  have hder : ∀ {v v_t : ℝ → IntervalHs a b s},
      (∀ τ ∈ Icc 0 T,
        Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (v r - v τ) - v_t τ)) (𝓝[≠] τ) (𝓝 0)) →
      ∀ τ ∈ Icc c d, HasDerivAt (fun q ↦ L (v q)) (L (v_t τ)) τ := fun {v v_t} hv τ hτ ↦ by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    have h0_lim : Tendsto (fun q ↦ Real.sqrt
        (K * intervalHsNormSq ((q - τ)⁻¹ • (v q - v τ) - v_t τ))) (𝓝[≠] τ) (𝓝 0) := by
      have h0 : Real.sqrt (K * 0) = 0 := by simp
      rw [← h0]; exact (Real.continuous_sqrt.tendsto _).comp ((hv τ (hsub hτ)).const_mul K)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) h0_lim
    rw [slope_def_module, ← map_sub, ← map_smul, ← map_sub]
    have hsq := Real.sqrt_le_sqrt (hL_bd ((q - τ)⁻¹ • (v q - v τ) - v_t τ))
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsq
  let g : ℝ → ℝ := fun τ ↦ 1 + K * intervalHsNormSq (u_tt τ)
  have hg_int : IntervalIntegrable g volume c d :=
    intervalIntegrable_const.add (hutt_sub.const_mul K)
  have hg_bd : ∀ τ ∈ Icc c d, ‖L (u_tt τ)‖ ≤ g τ := fun τ _ ↦ by
    have h1 := hL_bd (u_tt τ)
    nlinarith [norm_nonneg (L (u_tt τ)), sq_nonneg (‖L (u_tt τ)‖ - 1 / 2)]
  obtain ⟨hL_int, _⟩ :=
    intervalIntegrable_of_hasDerivAt_bound hcd.le (hder hutdiff) hg_int hg_bd
  have hsq_int : IntervalIntegrable (fun τ ↦ ‖L (u_tt τ)‖ ^ 2) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp (hutt_sub.const_mul K)).mono'
      (hL_int.1.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hL_bd (u_tt τ)
  have htrunc := backwardEuler_truncation_normSq_le hcd (hder hudiff) (hder hutdiff)
    (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ le_rfl) hsq_int
  rw [map_sub, map_smul, map_sub]
  exact ⟨hsq_int, htrunc⟩

/-- **Lemma 4.1 (`L²` backward Euler truncation estimate, `main.tex:839–850`)**:
for `u, u_t, u_tt : ℝ → IntervalHs a b s` (`1 / 2 < s`) and `c < d` in `[0, T]`,
`σ = u_t(d) - (d - c)⁻¹ • (u d - u c)` satisfies
`‖(brokenHsOfGlobal hx s σ).1‖² ≤ (d - c) ∫_c^d ‖(brokenHsOfGlobal hx s (u_tt τ)).1‖² dτ`. -/
theorem backwardEuler_truncation_L2_le {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s T : ℝ} (hs : 1 / 2 < s)
    {u u_t u_tt : ℝ → IntervalHs a b s}
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hutdiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ)) (𝓝[≠] τ) (𝓝 0))
    (hutt_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 T)
    {c d : ℝ} (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T) (hcd : c < d) :
    let σ := u_t d - (d - c)⁻¹ • (u d - u c)
    ‖(brokenHsOfGlobal hx s σ).1‖ ^ 2 ≤
      (d - c) * ∫ τ in c..d, ‖(brokenHsOfGlobal hx s (u_tt τ)).1‖ ^ 2 := by
  let L : IntervalHs a b s →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    (Submodule.subtype (brokenHsSubmodule hx s)).comp (brokenHsOfGlobal hx s)
  have hL_bd : ∀ w : IntervalHs a b s, ‖L w‖ ^ 2 ≤ 1 * intervalHsNormSq w := fun w ↦ by
    have hval : L w = wkpIntervalDeriv a b ⌊s⌋₊ 0 w.1 := by
      change (brokenHsOfGlobal hx s w).1 = _
      exact brokenHsOfGlobal_coe_val hx hs w
    rw [hval, one_mul, intervalHsNormSq_def]
    have h0 : ‖wkpIntervalDeriv a b ⌊s⌋₊ 0 w.1‖ ^ 2 ≤ ‖w.1‖ ^ 2 := by
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
      exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l w.1‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos _))
    have hnn : 0 ≤ if Int.fract s = 0 then (0 : ℝ)
        else (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ w.1)).toReal := by
      split_ifs <;> positivity
    linarith
  exact (intervalHs_linearMap_truncation_sq_le hudiff hutdiff hutt_int L (K := 1)
    hL_bd hc hd hcd).2

/-- **Lemma 4.1 (DG-energy backward Euler truncation estimate, `main.tex:850`)**:
for `7 / 2 < s`, `0 ≤ σ₀, σ₁`, and `c < d` in `[0, T]`, `σ = u_t(d) - (d - c)⁻¹ • (u d - u c)`
satisfies
`rosenauEnergyNormSq hx β σ₀ σ₁ (brokenHsOfGlobal hx s σ) ≤`
`(d - c) ∫_c^d rosenauEnergyNormSq hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_tt τ)) dτ`. -/
theorem backwardEuler_truncation_energy_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) {s T : ℝ} (hs : 7 / 2 < s)
    {u u_t u_tt : ℝ → IntervalHs a b s}
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hutdiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ)) (𝓝[≠] τ) (𝓝 0))
    (hutt_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 T)
    {c d : ℝ} (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T) (hcd : c < d) :
    let σ := u_t d - (d - c)⁻¹ • (u d - u c)
    rosenauEnergyNormSq hx β σ₀ σ₁ (brokenHsOfGlobal hx s σ) ≤
      (d - c) *
        ∫ τ in c..d, rosenauEnergyNormSq hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_tt τ)) := by
  intro σ
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hh := meshSize_pos hx
  obtain ⟨C_tr, hCtr_pos, htr⟩ := exists_intervalHsTrace_sq_le hab hs
  have hcell_res : ∀ i : Fin N,
      ∃ (L : IntervalHs a b s →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))),
        (∀ w, L w = wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
          (brokenCell hx i (brokenHsOfGlobal hx s w)).1) ∧
        (∀ w, ‖L w‖ ^ 2 ≤ 1 * intervalHsNormSq w) := fun i ↦ by
    let Li : IntervalHs a b s →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ))) :=
      { toFun := fun w ↦ wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
          (brokenCell hx i (brokenHsOfGlobal hx s w)).1
        map_add' := fun w₁ w₂ ↦ by
          rw [map_add, map_add, AddMemClass.coe_add, map_add]
        map_smul' := fun r w ↦ by
          rw [map_smul, map_smul, SetLike.val_smul, map_smul, RingHom.id_apply] }
    refine ⟨Li, fun _ ↦ rfl, fun w ↦ ?_⟩
    rw [one_mul]
    have h1 : ‖Li w‖ ^ 2 ≤ ‖(brokenCell hx i (brokenHsOfGlobal hx s w)).1‖ ^ 2 := by
      dsimp only [Li]
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
      exact Finset.single_le_sum (f := fun l ↦
          ‖wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ l
            (brokenCell hx i (brokenHsOfGlobal hx s w)).1‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by
          have : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
          omega))
    have h2 : ‖(brokenCell hx i (brokenHsOfGlobal hx s w)).1‖ ^ 2 ≤
        intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s w)) := by
      rw [intervalHsNormSq_def]
      have hnn : 0 ≤ if Int.fract s = 0 then (0 : ℝ)
          else (FiniteElement.slobodeckijEnergy1D (Int.fract s) (x i.castSucc) (x i.succ)
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ ⌊s⌋₊
              (brokenCell hx i (brokenHsOfGlobal hx s w)).1)).toReal := by
        split_ifs <;> positivity
      linarith
    have h3 : intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s w)) ≤
        ∑ j : Fin N, intervalHsNormSq (brokenCell hx j (brokenHsOfGlobal hx s w)) :=
      Finset.single_le_sum
        (f := fun j ↦ intervalHsNormSq (brokenCell hx j (brokenHsOfGlobal hx s w)))
        (fun j _ ↦ intervalHsNormSq_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans (h3.trans (sum_intervalHsNormSq_brokenCell_le hx (by linarith) w)))
  choose Lc hLc_eq hLc_bd using hcell_res
  have hcell_trunc : ∀ i : Fin N,
      IntervalIntegrable (fun τ ↦ ‖Lc i (u_tt τ)‖ ^ 2) volume c d ∧
      ‖Lc i σ‖ ^ 2 ≤ (d - c) * ∫ τ in c..d, ‖Lc i (u_tt τ)‖ ^ 2 := fun i ↦
    intervalHs_linearMap_truncation_sq_le hudiff hutdiff hutt_int (Lc i) (K := 1)
      (hLc_bd i) hc hd hcd
  have hnode_bd : ∀ (j : ℕ) (_ : j ≤ 1) (n : Fin (N + 1)) (w : IntervalHs a b s),
      (nodeJump hx j n (brokenHsOfGlobal hx s w)) ^ 2 ≤ 4 * C_tr * intervalHsNormSq w := by
    intro j hj n w
    have hj_s : (j : ℝ) + 1 / 2 < s := by
      have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      linarith
    by_cases hn0 : n.1 = 0
    · have hn_eq : n = 0 := Fin.ext hn0
      subst hn_eq
      rw [nodeJump_zero_node, neg_sq, brokenTraceRight_apply hx j 0 (NeZero.pos N),
        brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
        intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc _).1
          (hx.apply_castSucc_lt_succ _) (hx.isIntervalSubdivision.mem_Icc _).2
          (by linarith) hj_s]
      have hpt : intervalHsTrace hab j w
          ⟨x (⟨(0 : Fin (N + 1)).1, NeZero.pos N⟩ : Fin N).castSucc,
            ⟨(hx.isIntervalSubdivision.mem_Icc _).1.trans
              (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).1,
            (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).2.trans
              (hx.isIntervalSubdivision.mem_Icc _).2⟩⟩ =
          intervalHsTrace hab j w ⟨a, left_mem_Icc.mpr hab.le⟩ :=
        congrArg (intervalHsTrace hab j w)
          (Subtype.ext (by simp [hx.isIntervalSubdivision.apply_zero]))
      rw [hpt]
      exact (htr (by omega) w _).trans (mul_le_mul_of_nonneg_right (by linarith [hCtr_pos])
        (intervalHsNormSq_nonneg w))
    · by_cases hnN : n.1 < N
      · rw [nodeJump_brokenHsOfGlobal_interior_eq_zero hx (by linarith) hj_s w n
          (Nat.pos_of_ne_zero hn0) hnN, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (intervalHsNormSq_nonneg w)
      · have hn_eq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
        subst hn_eq
        rw [nodeJump_last_node, brokenTraceLeft_apply hx j (Fin.last N) (NeZero.pos N),
          brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
          intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc _).1
            (hx.apply_castSucc_lt_succ _) (hx.isIntervalSubdivision.mem_Icc _).2
            (by linarith) hj_s]
        exact (htr (by omega) w _).trans (mul_le_mul_of_nonneg_right (by linarith [hCtr_pos])
          (intervalHsNormSq_nonneg w))
  let L0 : Fin (N + 1) → IntervalHs a b s →ₗ[ℝ] ℝ := fun n ↦
    Real.sqrt (σ₀ / (meshSize hx) ^ β) • (nodeJump hx 0 n).comp (brokenHsOfGlobal hx s)
  let L1 : Fin (N + 1) → IntervalHs a b s →ₗ[ℝ] ℝ := fun n ↦
    Real.sqrt (σ₁ / meshSize hx) • (nodeJump hx 1 n).comp (brokenHsOfGlobal hx s)
  let K0 : ℝ := 4 * C_tr * (σ₀ / (meshSize hx) ^ β)
  let K1 : ℝ := 4 * C_tr * (σ₁ / meshSize hx)
  have hL0_trunc : ∀ n : Fin (N + 1),
      IntervalIntegrable (fun τ ↦ ‖L0 n (u_tt τ)‖ ^ 2) volume c d ∧
      ‖L0 n σ‖ ^ 2 ≤ (d - c) * ∫ τ in c..d, ‖L0 n (u_tt τ)‖ ^ 2 := fun n ↦
    intervalHs_linearMap_truncation_sq_le hudiff hutdiff hutt_int (L0 n) (K := K0)
      (fun w ↦ by
        dsimp only [L0, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        rw [Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (div_nonneg hσ₀ (Real.rpow_nonneg hh.le β))]
        exact (mul_le_mul_of_nonneg_left (hnode_bd 0 (by omega) n w)
          (div_nonneg hσ₀ (Real.rpow_nonneg hh.le β))).trans_eq (by dsimp [K0]; ring)) hc hd hcd
  have hL1_trunc : ∀ n : Fin (N + 1),
      IntervalIntegrable (fun τ ↦ ‖L1 n (u_tt τ)‖ ^ 2) volume c d ∧
      ‖L1 n σ‖ ^ 2 ≤ (d - c) * ∫ τ in c..d, ‖L1 n (u_tt τ)‖ ^ 2 := fun n ↦
    intervalHs_linearMap_truncation_sq_le hudiff hutdiff hutt_int (L1 n) (K := K1)
      (fun w ↦ by
        dsimp only [L1, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hσ₁ hh.le)]
        exact (mul_le_mul_of_nonneg_left (hnode_bd 1 le_rfl n w)
          (div_nonneg hσ₁ hh.le)).trans_eq (by dsimp [K1]; ring)) hc hd hcd
  have hEn_rewrite : ∀ w : IntervalHs a b s,
      rosenauEnergyNormSq hx β σ₀ σ₁ (brokenHsOfGlobal hx s w) =
        (∑ i : Fin N, ‖Lc i w‖ ^ 2) +
        ∑ n : Fin (N + 1), (‖L0 n w‖ ^ 2 + ‖L1 n w‖ ^ 2) := fun w ↦ by
    rw [rosenauEnergyNormSq_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hLc_eq i w, ← lp_two_norm_sq_eq_integral_tr]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [L0, L1, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg hσ₀ (Real.rpow_nonneg hh.le β)),
        Real.sq_sqrt (div_nonneg hσ₁ hh.le)]
  rw [hEn_rewrite σ]
  simp_rw [hEn_rewrite]
  have hsum_c : ∑ i : Fin N, ‖Lc i σ‖ ^ 2 ≤
      (d - c) * ∫ τ in c..d, ∑ i : Fin N, ‖Lc i (u_tt τ)‖ ^ 2 := by
    calc ∑ i : Fin N, ‖Lc i σ‖ ^ 2
        ≤ ∑ i : Fin N, (d - c) * ∫ τ in c..d, ‖Lc i (u_tt τ)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ (hcell_trunc i).2
      _ = (d - c) * ∑ i : Fin N, ∫ τ in c..d, ‖Lc i (u_tt τ)‖ ^ 2 := (Finset.mul_sum ..).symm
      _ = (d - c) * ∫ τ in c..d, ∑ i : Fin N, ‖Lc i (u_tt τ)‖ ^ 2 := by
          congr 1
          exact intervalIntegral_finset_sum Finset.univ fun i _ ↦ (hcell_trunc i).1
  have hsum_n : ∑ n : Fin (N + 1), (‖L0 n σ‖ ^ 2 + ‖L1 n σ‖ ^ 2) ≤
      (d - c) * ∫ τ in c..d, ∑ n : Fin (N + 1), (‖L0 n (u_tt τ)‖ ^ 2 + ‖L1 n (u_tt τ)‖ ^ 2) := by
    calc ∑ n : Fin (N + 1), (‖L0 n σ‖ ^ 2 + ‖L1 n σ‖ ^ 2)
        ≤ ∑ n : Fin (N + 1), (((d - c) * ∫ τ in c..d, ‖L0 n (u_tt τ)‖ ^ 2) +
            (d - c) * ∫ τ in c..d, ‖L1 n (u_tt τ)‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ add_le_add (hL0_trunc n).2 (hL1_trunc n).2
      _ = (d - c) * ∑ n : Fin (N + 1), ((∫ τ in c..d, ‖L0 n (u_tt τ)‖ ^ 2) +
            ∫ τ in c..d, ‖L1 n (u_tt τ)‖ ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (d - c) * ∑ n : Fin (N + 1),
            ∫ τ in c..d, (‖L0 n (u_tt τ)‖ ^ 2 + ‖L1 n (u_tt τ)‖ ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact (intervalIntegral.integral_add (hL0_trunc n).1 (hL1_trunc n).1).symm
      _ = (d - c) * ∫ τ in c..d,
            ∑ n : Fin (N + 1), (‖L0 n (u_tt τ)‖ ^ 2 + ‖L1 n (u_tt τ)‖ ^ 2) := by
          congr 1
          exact intervalIntegral_finset_sum Finset.univ fun n _ ↦
            (hL0_trunc n).1.add (hL1_trunc n).1
  have hInt_c : IntervalIntegrable (fun τ ↦ ∑ i : Fin N, ‖Lc i (u_tt τ)‖ ^ 2) volume c d := by
    have hpi : (fun τ ↦ ∑ i : Fin N, ‖Lc i (u_tt τ)‖ ^ 2) =
        ∑ i : Fin N, fun τ ↦ ‖Lc i (u_tt τ)‖ ^ 2 := by ext τ; simp
    rw [hpi]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hcell_trunc i).1
  have hInt_n : IntervalIntegrable
      (fun τ ↦ ∑ n : Fin (N + 1), (‖L0 n (u_tt τ)‖ ^ 2 + ‖L1 n (u_tt τ)‖ ^ 2)) volume c d := by
    have hpi : (fun τ ↦ ∑ n : Fin (N + 1), (‖L0 n (u_tt τ)‖ ^ 2 + ‖L1 n (u_tt τ)‖ ^ 2)) =
        ∑ n : Fin (N + 1), fun τ ↦ (‖L0 n (u_tt τ)‖ ^ 2 + ‖L1 n (u_tt τ)‖ ^ 2) := by
      ext τ; simp
    rw [hpi]
    exact IntervalIntegrable.sum Finset.univ fun n _ ↦ (hL0_trunc n).1.add (hL1_trunc n).1
  calc (∑ i : Fin N, ‖Lc i σ‖ ^ 2) + ∑ n : Fin (N + 1), (‖L0 n σ‖ ^ 2 + ‖L1 n σ‖ ^ 2)
      ≤ ((d - c) * ∫ τ in c..d, ∑ i : Fin N, ‖Lc i (u_tt τ)‖ ^ 2) +
          (d - c) * ∫ τ in c..d, ∑ n : Fin (N + 1),
            (‖L0 n (u_tt τ)‖ ^ 2 + ‖L1 n (u_tt τ)‖ ^ 2) := add_le_add hsum_c hsum_n
    _ = (d - c) * ((∫ τ in c..d, ∑ i : Fin N, ‖Lc i (u_tt τ)‖ ^ 2) +
          ∫ τ in c..d, ∑ n : Fin (N + 1), (‖L0 n (u_tt τ)‖ ^ 2 + ‖L1 n (u_tt τ)‖ ^ 2)) := by ring
    _ = _ := by rw [← intervalIntegral.integral_add hInt_c hInt_n]

/-! ### 2. Parameterized Single-Step Discrete Energy Inequality (`eqNo:11`) -/

/-- Single-step energy recurrence for backward Euler errors (Eq. (4.8)): parameterized by
mesh-independent constants `(C_L2, C_nl, C_bg)` satisfying the Wheeler `L²`, broken nonlinear
difference, and global-to-broken bilinear bounds. -/
theorem fullyDiscrete_step_E_le (k : ℕ) {a b β σ₀ σ₁ s M_f T : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s) (hMf : 0 ≤ M_f)
    {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤ rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_cd : ContDiff ℝ 1 f)
    {u u_t u_tt : ℝ → IntervalHs a b s}
    (hu_cl : ∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ))
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hutdiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ)) (𝓝[≠] τ) (𝓝 0))
    (hut_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T)
    (hutt_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 T)
    (hweak : ∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u τ))))
    {Δt : ℝ} (hΔt : 0 < Δt) {M : ℕ} {t : ℕ → ℝ} (ht_step : ∀ m < M, t (m + 1) = t m + Δt)
    (ht_mem : ∀ m ≤ M, t m ∈ Icc 0 T) {U : ℕ → BrokenHsPolySpace hx s k}
    (hbe : IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U)
    {C_L2 C_nl C_bg : ℝ} (hCL2_nn : 0 ≤ C_L2) (hCnl_nn : 0 ≤ C_nl)
    (hL2 : ∀ w : IntervalHs a b s, IsClamped (hx.lt_of_pos (NeZero.pos N)) w →
      ‖(brokenHsOfGlobal hx s w - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc w).1).1‖ ^ 2 ≤
        C_L2 * (meshSize hx) ^ (2 * min ((k : ℝ) + 1) s) * intervalHsNormSq w)
    (hnl : ∀ (w : IntervalHs a b s) (_ : IsClamped (hx.lt_of_pos (NeZero.pos N)) w)
      (u_h : BrokenHsPolySpace hx s k),
      let θ := u_h - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc w
      |brokenNonlinDiffPair hx f' u_h.1 (brokenHsOfGlobal hx s w) θ.1| ≤
        C_nl * M_f * (‖θ.1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) +
        C_nl * M_f * (meshSize hx) ^ (2 * min ((k : ℝ) + 1) s + min 0 (β - 5)) *
          intervalHsNormSq w)
    (hbg : ∀ (σ : IntervalHs a b s) (_ : IsClamped (hx.lt_of_pos (NeZero.pos N)) σ)
      (v : BrokenHs hx s),
      |rosenauBilinear hx β σ₀ σ₁ (brokenHsOfGlobal hx s σ) v| ≤
        C_bg * Real.sqrt (intervalHsNormSq σ) * rosenauEnergyNorm hx β σ₀ σ₁ v)
    {j : ℕ} (hj : j < M) :
    let μ := min ((k : ℝ) + 1) s
    let θ : ℕ → BrokenHsPolySpace hx s k := fun m ↦
      U m - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t m))
    let E : ℕ → ℝ := fun m ↦ ‖(θ m).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (θ m).1 (θ m).1
    E (j + 1) - E j ≤
      C_L2 * (meshSize hx) ^ (2 * μ) *
          (∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ)) +
        2 * C_nl * M_f * Δt * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
          intervalHsNormSq (u (t (j + 1))) +
        (1 + C_bg ^ 2) * Δt ^ 2 *
          (∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ)) +
        4 * (1 + C_nl * M_f) * Δt * E (j + 1) := by
  intro μ θ E
  have hh_pos := meshSize_pos hx
  have hj_mem : t j ∈ Icc 0 T := ht_mem j hj.le
  have hj1_mem : t (j + 1) ∈ Icc 0 T := ht_mem (j + 1) hj
  have htj_lt : t j < t (j + 1) := by rw [ht_step j hj]; linarith
  have htj_sub : t (j + 1) - t j = Δt := by rw [ht_step j hj]; ring
  have hstep := fullyDiscrete_step_energy_error_le hx β σ₀ σ₁ hσ₀ hσ₁ hs hcoerc hf hf_cd
    hΔt hbe hj (hweak (t (j + 1)) hj1_mem)
  dsimp only at hstep
  let η_diff : BrokenHs hx s :=
    (brokenHsOfGlobal hx s (u (t (j + 1))) -
        (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t (j + 1)))).1) -
      (brokenHsOfGlobal hx s (u (t j)) -
        (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t j))).1)
  have hη_eq : η_diff = brokenHsOfGlobal hx s (u (t (j + 1)) - u (t j)) -
      (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t (j + 1)) - u (t j))).1 := by
    dsimp only [η_diff]; rw [map_sub, map_sub, Submodule.coe_sub]; abel
  have hη_L2 : ‖η_diff.1‖ ^ 2 ≤ C_L2 * (meshSize hx) ^ (2 * μ) *
      (Δt * ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ)) := by
    rw [hη_eq]
    have hL2_w := hL2 (u (t (j + 1)) - u (t j)) ((hu_cl (t (j + 1))).sub (hu_cl (t j)))
    have hdiff_s := intervalHs_diff_normSq_le hudiff hut_int hj_mem hj1_mem htj_lt.le
    rw [htj_sub] at hdiff_s
    exact hL2_w.trans (mul_le_mul_of_nonneg_left hdiff_s
      (mul_nonneg hCL2_nn (Real.rpow_nonneg hh_pos.le _)))
  have hterm_η :
      2 * ∫ y in Ioo a b, η_diff.1 y * (θ (j + 1)).1.1 y ≤
        Δt * ‖(θ (j + 1)).1.1‖ ^ 2 + C_L2 * (meshSize hx) ^ (2 * μ) *
          ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ) := by
    have hcs := abs_setIntegral_lp_mul_le_tr η_diff.1 (θ (j + 1)).1.1
    have htri := (le_abs_self _).trans hcs
    have hy := two_mul_young_inv_tr hΔt (a := ‖η_diff.1‖) (b := ‖(θ (j + 1)).1.1‖)
    have hinv_η : Δt⁻¹ * ‖η_diff.1‖ ^ 2 ≤ C_L2 * (meshSize hx) ^ (2 * μ) *
        ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ) := by
      have hm := mul_le_mul_of_nonneg_left hη_L2 (inv_nonneg.mpr hΔt.le)
      refine hm.trans_eq ?_
      field_simp [hΔt.ne']
    linarith
  have hterm_nl :
      2 * Δt * brokenNonlinDiffPair hx f' (U (j + 1)).1
          (brokenHsOfGlobal hx s (u (t (j + 1)))) (θ (j + 1)).1 ≤
        2 * C_nl * M_f * Δt * (‖(θ (j + 1)).1.1‖ ^ 2 +
            rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) +
          2 * C_nl * M_f * Δt * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            intervalHsNormSq (u (t (j + 1))) := by
    have hnl_j := (le_abs_self _).trans
      (hnl (u (t (j + 1))) (hu_cl (t (j + 1))) (U (j + 1)))
    have hnl_mul := mul_le_mul_of_nonneg_left hnl_j (mul_nonneg zero_le_two hΔt.le)
    exact hnl_mul.trans_eq (by ring)
  let σ_val : IntervalHs a b s :=
    u_t (t (j + 1)) - backwardDiff Δt (fun m ↦ u (t m)) (j + 1)
  let σ_b : BrokenHs hx s := brokenHsOfGlobal hx s σ_val
  have hσ_eq : σ_val =
      u_t (t (j + 1)) - (t (j + 1) - t j)⁻¹ • (u (t (j + 1)) - u (t j)) := by
    dsimp only [σ_val]; rw [backwardDiff_apply, Nat.add_sub_cancel, htj_sub]
  have hσ_trunc_Hs : intervalHsNormSq σ_val ≤
      Δt * ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ) := by
    rw [hσ_eq]
    exact (backwardEuler_truncation_intervalHs_le hudiff hutdiff hutt_int hj_mem hj1_mem
      htj_lt).trans_eq (by rw [htj_sub])
  have hσ_L2_le_Hs : ‖σ_b.1‖ ^ 2 ≤
      Δt * ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ) := by
    have h1 : ‖σ_b.1‖ ^ 2 ≤ intervalHsNormSq σ_val := by
      have hval : σ_b.1 = wkpIntervalDeriv a b ⌊s⌋₊ 0 σ_val.1 :=
        brokenHsOfGlobal_coe_val hx (by linarith) σ_val
      rw [hval, intervalHsNormSq_def]
      have h0 : ‖wkpIntervalDeriv a b ⌊s⌋₊ 0 σ_val.1‖ ^ 2 ≤ ‖σ_val.1‖ ^ 2 := by
        rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
        exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l σ_val.1‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos _))
      have hnn : 0 ≤ if Int.fract s = 0 then (0 : ℝ)
          else (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ σ_val.1)).toReal := by
        split_ifs <;> positivity
      linarith
    exact h1.trans hσ_trunc_Hs
  have hut_cl : IsClamped (hx.lt_of_pos (NeZero.pos N)) (u_t (t (j + 1))) :=
    isClamped_timeDeriv_of_isClamped (hx.lt_of_pos (NeZero.pos N)) hs hu_cl
      (hudiff (t (j + 1)) hj1_mem)
  have hσ_cl : IsClamped (hx.lt_of_pos (NeZero.pos N)) σ_val := by
    dsimp only [σ_val]
    rw [backwardDiff_apply, Nat.add_sub_cancel]
    exact hut_cl.sub (((hu_cl (t (j + 1))).sub (hu_cl (t j))).smul _)
  have hterm_σL2 :
      2 * Δt * (∫ y in Ioo a b, σ_b.1 y * (θ (j + 1)).1.1 y) ≤
        Δt * (‖σ_b.1‖ ^ 2 + ‖(θ (j + 1)).1.1‖ ^ 2) := by
    have hcs := (le_abs_self _).trans (abs_setIntegral_lp_mul_le_tr σ_b.1 (θ (j + 1)).1.1)
    have hy : 2 * (‖σ_b.1‖ * ‖(θ (j + 1)).1.1‖) ≤ ‖σ_b.1‖ ^ 2 + ‖(θ (j + 1)).1.1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖σ_b.1‖ - ‖(θ (j + 1)).1.1‖)]
    calc 2 * Δt * (∫ y in Ioo a b, σ_b.1 y * (θ (j + 1)).1.1 y)
        = Δt * (2 * ∫ y in Ioo a b, σ_b.1 y * (θ (j + 1)).1.1 y) := by ring
      _ ≤ Δt * (‖σ_b.1‖ ^ 2 + ‖(θ (j + 1)).1.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hΔt.le
  have hterm_σB :
      2 * Δt * rosenauBilinear hx β σ₀ σ₁ σ_b (θ (j + 1)).1 ≤
        Δt * (C_bg ^ 2 * intervalHsNormSq σ_val +
          rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) := by
    have hbg_j := (le_abs_self _).trans (hbg σ_val hσ_cl (θ (j + 1)).1)
    have hE_sq : (rosenauEnergyNorm hx β σ₀ σ₁ (θ (j + 1)).1) ^ 2 =
        rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1 := by
      rw [rosenauEnergyNorm_def,
        Real.sq_sqrt (rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le _)]
    have hσ_sq : (Real.sqrt (intervalHsNormSq σ_val)) ^ 2 = intervalHsNormSq σ_val :=
      Real.sq_sqrt (intervalHsNormSq_nonneg _)
    have hy : 2 * (C_bg * Real.sqrt (intervalHsNormSq σ_val) *
          rosenauEnergyNorm hx β σ₀ σ₁ (θ (j + 1)).1) ≤
        C_bg ^ 2 * intervalHsNormSq σ_val +
          rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1 := by
      nlinarith only [sq_nonneg (C_bg * Real.sqrt (intervalHsNormSq σ_val) -
        rosenauEnergyNorm hx β σ₀ σ₁ (θ (j + 1)).1), hE_sq, hσ_sq]
    calc 2 * Δt * rosenauBilinear hx β σ₀ σ₁ σ_b (θ (j + 1)).1
        = Δt * (2 * rosenauBilinear hx β σ₀ σ₁ σ_b (θ (j + 1)).1) := by ring
      _ ≤ Δt * (C_bg ^ 2 * intervalHsNormSq σ_val +
            rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hbg_j, hy]) hΔt.le
  have hcomb_σ :
      2 * Δt * ((∫ y in Ioo a b, σ_b.1 y * (θ (j + 1)).1.1 y) +
          rosenauBilinear hx β σ₀ σ₁ σ_b (θ (j + 1)).1) ≤
        Δt * (‖(θ (j + 1)).1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) +
          (1 + C_bg ^ 2) * Δt ^ 2 *
            ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ) := by
    have h1 : Δt * ‖σ_b.1‖ ^ 2 + Δt * (C_bg ^ 2 * intervalHsNormSq σ_val) ≤
        (1 + C_bg ^ 2) * Δt ^ 2 * ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ) := by
      have hC := mul_le_mul_of_nonneg_left hσ_trunc_Hs (sq_nonneg C_bg)
      have htot := add_le_add hσ_L2_le_Hs hC
      have hmul := mul_le_mul_of_nonneg_left htot hΔt.le
      calc Δt * ‖σ_b.1‖ ^ 2 + Δt * (C_bg ^ 2 * intervalHsNormSq σ_val)
          = Δt * (‖σ_b.1‖ ^ 2 + C_bg ^ 2 * intervalHsNormSq σ_val) := by ring
        _ ≤ Δt * ((Δt * ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ)) +
              C_bg ^ 2 * (Δt * ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ))) := hmul
        _ = (1 + C_bg ^ 2) * Δt ^ 2 *
              ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ) := by ring
    linarith only [hterm_σL2, hterm_σB, h1]
  have hE_θ :
      Δt * (2 * (1 + C_nl * M_f) * ‖(θ (j + 1)).1.1‖ ^ 2 +
          (1 + 2 * C_nl * M_f) * rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) ≤
        4 * (1 + C_nl * M_f) * Δt * E (j + 1) := by
    have hnn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le (θ (j + 1)).1
    have h1 : 2 * (1 + C_nl * M_f) * ‖(θ (j + 1)).1.1‖ ^ 2 +
          (1 + 2 * C_nl * M_f) * rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1 ≤
        2 * (1 + C_nl * M_f) * (‖(θ (j + 1)).1.1‖ ^ 2 +
          rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) := by
      nlinarith only [hnn]
    have h2 : ‖(θ (j + 1)).1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1 ≤
        2 * E (j + 1) := by
      have hc := hcoerc (θ (j + 1))
      dsimp only [E]
      linarith only [hc, sq_nonneg ‖(θ (j + 1)).1.1‖]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))) hΔt.le
    exact h3.trans_eq (by ring)
  have hmain : E (j + 1) - E j ≤
      C_L2 * (meshSize hx) ^ (2 * μ) *
          (∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ)) +
        2 * C_nl * M_f * Δt * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
          intervalHsNormSq (u (t (j + 1))) +
        (1 + C_bg ^ 2) * Δt ^ 2 *
          (∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ)) +
        Δt * (2 * (1 + C_nl * M_f) * ‖(θ (j + 1)).1.1‖ ^ 2 +
          (1 + 2 * C_nl * M_f) * rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) := by
    have hmul_sum :
        Δt * ‖(θ (j + 1)).1.1‖ ^ 2 +
          (2 * C_nl * M_f * Δt * (‖(θ (j + 1)).1.1‖ ^ 2 +
              rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) +
            Δt * (‖(θ (j + 1)).1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1)) =
        Δt * (2 * (1 + C_nl * M_f) * ‖(θ (j + 1)).1.1‖ ^ 2 +
          (1 + 2 * C_nl * M_f) * rosenauEnergyNormSq hx β σ₀ σ₁ (θ (j + 1)).1) := by ring
    linarith only [hstep, hterm_η, hterm_nl, hcomb_σ, hmul_sum]
  exact hmain.trans (by linarith only [hE_θ])

end Papers.arxiv_1911_12795
