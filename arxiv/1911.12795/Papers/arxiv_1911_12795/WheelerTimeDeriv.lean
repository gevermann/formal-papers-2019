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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1911_12795.WheelerDualityError

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Time-Derivative Commutation and Projection Estimates for the Wheeler Projection

Companion to `Papers.arxiv_1911_12795.WheelerDualityError`, establishing time-derivative
commutation with the linear Wheeler elliptic projection `wheelerProj` and the `l ∈ {0, 1}` combined
energy and `L²` estimates for `η = u - wheelerProj u` and `η_t = u_t - wheelerProj u_t`
(Lemma 3.1 of Danumjaya and Balaje, `arXiv:1911.12795v1`, Section 3.2, lines 453–570).

## Main declarations

* `hasDerivAt_wheelerProj_of_intervalHs`
* `exists_wheeler_timeDeriv_error_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Lemma 3.1 (`l = 0, 1`, lines 453–465 and 566–570):
    `hasDerivAt_wheelerProj_of_intervalHs`, `exists_wheeler_timeDeriv_error_le`.

## Formalization notes

* Lemma 3.1 (`main.tex` line 464): the second displayed inequality omits the `H^s(ℰ_h)`
  subscript on the right-hand side `|||∂_t^m u|||`; the proof (line 564) uses the broken `H^s`
  norm `|||u|||_{H^s(ℰ_h)}`, whereas the formalization uses the global `H^s(a, b)` norm
  `intervalHsNormSq` (for `3 ≤ k` and globally clamped `u ∈ IntervalHs a b s`) in
  `exists_wheeler_timeDeriv_error_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Time-Derivative Commutation and `η_t` Projection Estimates -/

/-- **Time-derivative commutation with `wheelerProj`**: because `wheelerProj` is a time-independent
linear map into finite-dimensional `BrokenHsPolySpace hx s k`, whenever a clamped trajectory
`u : ℝ → IntervalHs a b s` has `H^s`-differentiable time derivative `u_t` at `t` (meaning the
difference quotient `(τ - t)⁻¹ • (u τ - u t) - u_t` tends to `0` in `intervalHsNormSq`), the
projected `L²(a, b)` trajectory `τ ↦ (wheelerProj u(τ)).1.1` has derivative
`(wheelerProj u_t).1.1` at `t`. -/
theorem hasDerivAt_wheelerProj_of_intervalHs {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {γ β σ₀ σ₁ : ℝ} (hγ : IsQuasiUniform hx γ)
    (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ} (hk : 3 ≤ k)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {u : ℝ → IntervalHs a b s} {u_t : IntervalHs a b s} {t : ℝ}
    (hcl : ∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ))
    (hcl_t : IsClamped (hx.lt_of_pos (NeZero.pos N)) u_t)
    (hdiff : Tendsto (fun τ ↦ intervalHsNormSq ((τ - t)⁻¹ • (u τ - u t) - u_t)) (𝓝[≠] t) (𝓝 0)) :
    HasDerivAt (fun τ ↦ (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u τ)).1.1)
      (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u_t).1.1 t := by
  let P_W := wheelerProj hx β hσ₀ hσ₁ hs k hcoerc
  obtain ⟨C_L2, hCL2_pos, hL2⟩ :=
    exists_wheeler_L2_error_le (a := a) (b := b) hk hs hγ.pos hβ hσ₀ hσ₁
  have hab : a < b := hx.lt_of_pos (NeZero.pos N)
  have hs0 : 0 ≤ s := by linarith
  have hW_bd : ∀ w : IntervalHs a b s, IsClamped hab w →
      ‖(P_W w).1.1‖ ^ 2 ≤ (2 + 2 * C_L2 * (meshSize hx) ^ (2 * min ((k : ℝ) + 1) s)) *
        intervalHsNormSq w := by
    intro w hw_cl
    have hη := hL2 hx hγ hcoerc w hw_cl
    have hw_L2 : ‖(brokenHsOfGlobal hx s w).1‖ ^ 2 ≤ intervalHsNormSq w := by
      have hval : (brokenHsOfGlobal hx s w).1 = wkpIntervalDeriv a b ⌊s⌋₊ 0 w.1 := by
        rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
        apply Lp.ext
        have hcell : ∀ i : Fin N,
            ((brokenHsOfGlobal hx s w).1 : ℝ → ℝ) =ᵐ[
              volume.restrict (Ioo (x i.castSucc) (x i.succ))]
            TauCeti.Wkp.value ⌊s⌋₊ w.1 := fun i ↦ by
          have hlt := hx.apply_castSucc_lt_succ i
          have h1 := brokenCell_value_ae_eq hx i (brokenHsOfGlobal hx s w)
          have h_tr := wkpIntervalDeriv_ae_eq_intervalHsTrace hlt hs0 (j := 0)
            (by norm_num; linarith) (brokenCell hx i (brokenHsOfGlobal hx s w))
          have h_glob := ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
            (wkpIntervalDeriv_ae_eq_intervalHsTrace hab hs0 (j := 0) (by norm_num; linarith) w)
          rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at h_tr h_glob
          filter_upwards [h1, h_tr, h_glob, ae_restrict_mem measurableSet_Ioo] with y hy1 hy2 hy3
            hyI
          rw [← hy1, hy2, hy3, brokenCell_brokenHsOfGlobal,
            intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
              hlt (hx.isIntervalSubdivision.mem_Icc i.succ).2 hs0 (by norm_num; linarith) w]
          have hcd_y := congrArg Subtype.val (projIcc_of_mem hlt.le (Ioo_subset_Icc_self hyI))
          have hab_y := congrArg Subtype.val
            (projIcc_of_mem hab.le (Ioo_subset_Icc_self (cell_subset_Ioo hx i hyI)))
          exact congrArg (intervalHsTrace hab 0 w) (Subtype.ext (hcd_y.trans hab_y.symm))
        have hunion : ((brokenHsOfGlobal hx s w).1 : ℝ → ℝ) =ᵐ[
            volume.restrict (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ))]
            TauCeti.Wkp.value ⌊s⌋₊ w.1 := by
          rw [EventuallyEq, ae_restrict_iUnion_iff]; exact hcell
        rwa [Measure.restrict_congr_set (iUnion_cells_ae_eq_Ioo hx)] at hunion
      rw [hval, intervalHsNormSq_def, norm_sq_wkp_eq_sum_wkpIntervalDeriv a b ⌊s⌋₊ w.1]
      have h0le : ‖wkpIntervalDeriv a b ⌊s⌋₊ 0 w.1‖ ^ 2 ≤
          ∑ j ∈ Finset.range (⌊s⌋₊ + 1), ‖wkpIntervalDeriv a b ⌊s⌋₊ j w.1‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ j w.1‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos _))
      have hfr_nn : 0 ≤ if Int.fract s = 0 then (0 : ℝ)
          else (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ w.1)).toReal := by
        split_ifs <;> positivity
      linarith
    have htri : ‖(P_W w).1.1‖ ^ 2 ≤
        2 * ‖(brokenHsOfGlobal hx s w).1‖ ^ 2 +
        2 * ‖(brokenHsOfGlobal hx s w - (P_W w).1).1‖ ^ 2 := by
      have h1 : ‖(P_W w).1.1‖ ≤ ‖(brokenHsOfGlobal hx s w).1‖ +
          ‖(brokenHsOfGlobal hx s w - (P_W w).1).1‖ := by
        have heq : (P_W w).1.1 = (brokenHsOfGlobal hx s w).1 -
            (brokenHsOfGlobal hx s w - (P_W w).1).1 := by
          change (P_W w).1.1 = (brokenHsOfGlobal hx s w).1 -
            ((brokenHsOfGlobal hx s w).1 - (P_W w).1.1)
          abel
        rw [heq]; exact norm_sub_le _ _
      nlinarith [norm_nonneg (P_W w).1.1, norm_nonneg (brokenHsOfGlobal hx s w).1,
        norm_nonneg (brokenHsOfGlobal hx s w - (P_W w).1).1,
        sq_nonneg (‖(brokenHsOfGlobal hx s w).1‖ - ‖(brokenHsOfGlobal hx s w - (P_W w).1).1‖)]
    linarith [htri, hw_L2, hη]
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  set K := 2 + 2 * C_L2 * (meshSize hx) ^ (2 * min ((k : ℝ) + 1) s)
  have hK_nn : 0 ≤ K := by
    have := (meshSize_pos hx).le; positivity
  have hsq_lim : Tendsto (fun τ ↦ Real.sqrt (K * intervalHsNormSq ((τ - t)⁻¹ • (u τ - u t) - u_t)))
      (𝓝[≠] t) (𝓝 0) := by
    have h0 : Real.sqrt (K * 0) = 0 := by simp
    rw [← h0]
    exact (Real.continuous_sqrt.tendsto _).comp (hdiff.const_mul K)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hsq_lim
  rw [slope_def_module]
  have hlin : (τ - t)⁻¹ • ((P_W (u τ)).1.1 - (P_W (u t)).1.1) - (P_W u_t).1.1 =
      (P_W ((τ - t)⁻¹ • (u τ - u t) - u_t)).1.1 := by
    rw [map_sub, Submodule.coe_sub, Submodule.coe_sub, map_smul, SetLike.val_smul, SetLike.val_smul,
      map_sub, Submodule.coe_sub, Submodule.coe_sub]
  rw [hlin]
  have hcl_dq : IsClamped hab ((τ - t)⁻¹ • (u τ - u t) - u_t) :=
    (((hcl τ).sub (hcl t)).smul _).sub hcl_t
  have hbd := hW_bd ((τ - t)⁻¹ • (u τ - u t) - u_t) hcl_dq
  have hsqrt := Real.sqrt_le_sqrt hbd
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- **Lemma 3.1 (`l ∈ {0, 1}` combined energy and `L²` estimates for `η` and `η_t`)**:
for `k ≥ 3`, `s > 7/2`, `a < b`, `γ > 0`, `β ≥ 3`, and `σ₀, σ₁ > 0`, there exists a
mesh-independent constant `C > 0` such that for any clamped `u, u_t ∈ IntervalHs a b s`
(`μ = min((k : ℝ) + 1, s)`), the time-derivative error `η_t = u_t - wheelerProj u_t` satisfies
the optimal energy (`h^{μ - 2}`) and `L²` (`h^μ`) bounds in terms of
`‖u‖_{H^s}² + ‖u_t‖_{H^s}²`. -/
theorem exists_wheeler_timeDeriv_error_le {a b γ β σ₀ σ₁ : ℝ} {k : ℕ} (hk : 3 ≤ k)
    {s : ℝ} (hs : 7 / 2 < s) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ (u u_t : IntervalHs a b s),
        IsClamped (hx.lt_of_pos (NeZero.pos N)) u →
        IsClamped (hx.lt_of_pos (NeZero.pos N)) u_t →
        rosenauEnergyNormSq hx β σ₀ σ₁
          (brokenHsOfGlobal hx s u_t - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u_t).1) ≤
          C * (meshSize hx) ^ (2 * (μ - 2)) * (intervalHsNormSq u + intervalHsNormSq u_t) ∧
        ‖(brokenHsOfGlobal hx s u_t - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u_t).1).1‖ ^ 2 ≤
          C * (meshSize hx) ^ (2 * μ) * (intervalHsNormSq u + intervalHsNormSq u_t) := by
  intro μ
  obtain ⟨C_en, hCen_pos, hen⟩ :=
    exists_wheeler_energy_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁
  obtain ⟨C_L2, hCL2_pos, hL2⟩ :=
    exists_wheeler_L2_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁
  refine ⟨max C_en C_L2, lt_of_lt_of_le hCen_pos (le_max_left _ _),
    fun {N} _ {x} hx hγ hcoerc u u_t _ hut_cl ↦ ?_⟩
  have hh := (meshSize_pos hx).le
  have h1 := hen hx hγ hcoerc u_t hut_cl
  have h2 := hL2 hx hγ hcoerc u_t hut_cl
  have hu_nn := intervalHsNormSq_nonneg u
  have hut_nn := intervalHsNormSq_nonneg u_t
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · have hle1 : C_en ≤ max C_en C_L2 := le_max_left _ _
    have hle2 : intervalHsNormSq u_t ≤ intervalHsNormSq u + intervalHsNormSq u_t :=
      le_add_of_nonneg_left hu_nn
    have hp_nn : 0 ≤ (meshSize hx) ^ (2 * (μ - 2)) := Real.rpow_nonneg hh _
    calc C_en * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u_t
        ≤ max C_en C_L2 * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u_t := by gcongr
      _ ≤ max C_en C_L2 * (meshSize hx) ^ (2 * (μ - 2)) *
            (intervalHsNormSq u + intervalHsNormSq u_t) := by gcongr
  · have hle1 : C_L2 ≤ max C_en C_L2 := le_max_right _ _
    have hle2 : intervalHsNormSq u_t ≤ intervalHsNormSq u + intervalHsNormSq u_t :=
      le_add_of_nonneg_left hu_nn
    have hp_nn : 0 ≤ (meshSize hx) ^ (2 * μ) := Real.rpow_nonneg hh _
    calc C_L2 * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u_t
        ≤ max C_en C_L2 * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u_t := by gcongr
      _ ≤ max C_en C_L2 * (meshSize hx) ^ (2 * μ) *
            (intervalHsNormSq u + intervalHsNormSq u_t) := by gcongr

end Papers.arxiv_1911_12795
