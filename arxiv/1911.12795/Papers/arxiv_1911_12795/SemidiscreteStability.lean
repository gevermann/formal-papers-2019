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

public import Mathlib.Analysis.ODE.Gronwall
public import Papers.arxiv_1911_12795.RosenauBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semidiscrete Discontinuous Galerkin Formulation and A Priori Stability Bounds

This module formalizes the semidiscrete interior penalty discontinuous Galerkin finite element
method and its mesh-independent *a priori* stability theory for the 1D Rosenau equation on
`(a, b)`:

1. Cellwise broken nonlinear flux-derivative pairing `brokenNonlinDerivPair`, its equivalence with
   the cellwise spatial derivative of `f(w)`, cellwise integration by parts, integrability, and
   Cauchy--Schwarz bounds.
2. Semidiscrete trajectory predicate `IsSemidiscreteSol` on `BrokenHsPolySpace hx s k` and the
   symmetric bilinear time-differentiation identity `hasDerivAt_rosenauEnergy_bilinear`.
3. Mesh-independent quadratic Gronwall estimate `semidiscrete_energy_gronwall_le` and linear
   *a priori* `L²` + DG-energy bound `semidiscrete_apriori_bound` for bounded `f'` on `[0, T]`,
   together with zero-data uniqueness and exact energy conservation when `f' = 0`.

## Main declarations

* `brokenNonlinDerivPair`, `brokenNonlinDerivPair_eq_sum_deriv_comp`,
  `brokenNonlinDerivPair_eq_sum_ibp`, `abs_brokenNonlinDerivPair_le`
* `IsSemidiscreteSol`, `isSemidiscreteSol_iff`, `hasDerivAt_rosenauEnergy_bilinear`
* `IsSemidiscreteSol.hasDerivAt_energy`, `IsSemidiscreteSol.energy_eq_add_integral`
* `le_gronwallBound_of_hasDerivAt_Icc`, `semidiscrete_energy_gronwall_le`,
  `semidiscrete_apriori_bound`
* `eq_zero_of_isSemidiscreteSol_zero_init`, `semidiscrete_energy_conservation_zero_flux`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Eq. (3.1)--Eq. (3.2) (lines 358--366): `brokenNonlinDerivPair`,
    `brokenNonlinDerivPair_eq_sum_deriv_comp`, `IsSemidiscreteSol`.
  - Eq. (3.4), Eq. (3.5) (lines 398--411): `hasDerivAt_rosenauEnergy_bilinear`,
    `IsSemidiscreteSol.hasDerivAt_energy`, `IsSemidiscreteSol.energy_eq_add_integral`,
    `semidiscrete_energy_conservation_zero_flux`.
  - Section 3.1 *a priori* bound and Eq. (3.6)--Eq. (3.7) (lines 390--428):
    `abs_brokenNonlinDerivPair_le`, `semidiscrete_energy_gronwall_le`,
    `semidiscrete_apriori_bound`, `eq_zero_of_isSemidiscreteSol_zero_init`.

## Formalization notes

* Formalization note on Eq. (3.5) (`main.tex`, lines 404--410): multiplying
  `\frac{1}{2}\frac{d}{dt}\|u^h\|^2 + \frac{1}{2}\frac{d}{dt} B(u^h, u^h) = (f'(u^h)u^h_x, u^h)`
  by `2` and integrating over `[0, t]` produces `2 \int_0^t (f'(u^h)u^h_x, u^h)\,ds`
  (`IsSemidiscreteSol.energy_eq_add_integral`); in Eq. (3.5) the factor `2` is omitted before
  the integral and absorbed into the generic constant `C` in Eq. (3.6) (line 416).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Broken Nonlinear Flux-Derivative Pairing and Cellwise Calculus -/

/-- Cellwise broken nonlinear flux-derivative pairing
`∑_i ∫_{I_i} f'(w(y)) w_x(y) v(y) dy` on `BrokenHs hx s`. -/
def brokenNonlinDerivPair {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (f' : ℝ → ℝ) (w v : BrokenHs hx s) : ℝ :=
  ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
    f' (w.1 y) * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y * v.1 y

/-- Definitional formula for `brokenNonlinDerivPair`. -/
theorem brokenNonlinDerivPair_def {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (f' : ℝ → ℝ) (w v : BrokenHs hx s) :
    brokenNonlinDerivPair hx f' w v = ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      f' (w.1 y) * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y *
        v.1 y := by
  rw [brokenNonlinDerivPair]

@[simp] theorem brokenNonlinDerivPair_zero_flux {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (w v : BrokenHs hx s) :
    brokenNonlinDerivPair hx 0 w v = 0 := by
  rw [brokenNonlinDerivPair_def]; simp

@[simp] theorem brokenNonlinDerivPair_zero_left {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (f' : ℝ → ℝ) (v : BrokenHs hx s) :
    brokenNonlinDerivPair hx f' 0 v = 0 := by
  rw [brokenNonlinDerivPair_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hae : (fun y ↦ f' ((0 : BrokenHs hx s).1 y) *
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
        (brokenCell hx i (0 : BrokenHs hx s)).1 y * v.1 y) =ᵐ[
      volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun _ ↦ (0 : ℝ) := by
    simp only [map_zero, ZeroMemClass.coe_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))] with y hy
    change _ * ((0 : Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) y) * _ = 0
    rw [hy, Pi.zero_apply, mul_zero, zero_mul]
  exact (integral_congr_ae hae).trans (MeasureTheory.integral_zero _ _)

@[simp] theorem brokenNonlinDerivPair_zero_right {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (f' : ℝ → ℝ) (w : BrokenHs hx s) :
    brokenNonlinDerivPair hx f' w 0 = 0 := by
  rw [brokenNonlinDerivPair_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hae0 := ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b)))
  have hae : (fun y ↦ f' (w.1 y) *
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y *
        (0 : BrokenHs hx s).1 y) =ᵐ[
      volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun _ ↦ (0 : ℝ) := by
    rw [ZeroMemClass.coe_zero]; filter_upwards [hae0] with y hy; rw [hy, Pi.zero_apply, mul_zero]
  exact (integral_congr_ae hae).trans (MeasureTheory.integral_zero _ _)

private lemma brokenCell_val_ae_eq_trace {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 1 ≤ s)
    (i : Fin N) (w : BrokenHs hx s) :
    (w.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun y ↦
      brokenCellTrace hx 0 i w
        (projIcc (x i.castSucc) (x i.succ) (hx.apply_castSucc_lt_succ i).le y) := by
  have hlt := hx.apply_castSucc_lt_succ i
  have hae2 := wkpIntervalDeriv_ae_eq_intervalHsTrace hlt (by linarith) (j := 0)
    (by norm_num; linarith) (brokenCell hx i w)
  filter_upwards [brokenCell_value_ae_eq hx i w, hae2] with y h1 h2
  rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at h2
  rw [← h1, h2, brokenCellTrace_def, LinearMap.comp_apply]

private lemma brokenCell_deriv1_ae_eq_trace {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 2 ≤ s)
    (i : Fin N) (w : BrokenHs hx s) :
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun y ↦
      brokenCellTrace hx 1 i w
        (projIcc (x i.castSucc) (x i.succ) (hx.apply_castSucc_lt_succ i).le y) := by
  filter_upwards [wkpIntervalDeriv_ae_eq_intervalHsTrace (hx.apply_castSucc_lt_succ i)
    (by linarith) (j := 1) (by norm_num; linarith) (brokenCell hx i w)] with y hy
  rw [hy, brokenCellTrace_def, LinearMap.comp_apply]

private lemma wkpIntervalTrace_zero_sub_eq_integral {c d : ℝ} (hcd : c < d) :
    ∀ (K : ℕ) (_ : 1 ≤ K) (u : TauCeti.Wkp volume ⟨Ioo c d, isOpen_Ioo⟩ 2 K) (p q : Icc c d),
      wkpIntervalTrace hcd K 0 u q - wkpIntervalTrace hcd K 0 u p =
        ∫ τ in p.1..q.1, wkpIntervalDeriv c d K 1 u τ
  | m + 1, _, u, p, q => by
      rw [wkpIntervalTrace_succ_zero, ContinuousLinearMap.comp_apply,
        TauCeti.Wkp.firstOrderL_apply, wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply,
        wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, wkpIntervalDerivStep_def]
      exact (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hcd _ p q).symm

private lemma hasDerivAt_brokenCellTrace_zero {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 2 ≤ s)
    (i : Fin N) (w : BrokenHs hx s) {y : ℝ} (hy : y ∈ Ioo (x i.castSucc) (x i.succ)) :
    let hlt := hx.apply_castSucc_lt_succ i
    HasDerivAt (fun z ↦ brokenCellTrace hx 0 i w (projIcc (x i.castSucc) (x i.succ) hlt.le z))
      (brokenCellTrace hx 1 i w (projIcc (x i.castSucc) (x i.succ) hlt.le y)) y := by
  intro hlt
  have hfl : 2 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  set c := x i.castSucc; set d := x i.succ
  let W : C(Icc c d, ℝ) := brokenCellTrace hx 0 i w
  let g : ℝ → ℝ := fun z ↦ brokenCellTrace hx 1 i w (projIcc c d hlt.le z)
  have hg_cont : Continuous g := (brokenCellTrace hx 1 i w).continuous.comp continuous_projIcc
  let p₀ : Icc c d := ⟨c, left_mem_Icc.mpr hlt.le⟩
  have hae_g := brokenCell_deriv1_ae_eq_trace hx hs i w
  have heq_on : ∀ z ∈ Ioo c d, W (projIcc c d hlt.le z) = W p₀ + ∫ τ in c..z, g τ := by
    intro z hz
    have hq : W (projIcc c d hlt.le z) - W p₀ =
        ∫ τ in c..(projIcc c d hlt.le z).1,
          wkpIntervalDeriv c d ⌊s⌋₊ 1 (brokenCell hx i w).1 τ := by
      dsimp [W, p₀]
      rw [brokenCellTrace_def, LinearMap.comp_apply,
        intervalHsTrace_of_lt hlt (by omega : 0 < ⌊s⌋₊)]
      exact wkpIntervalTrace_zero_sub_eq_integral hlt ⌊s⌋₊ (by omega) (brokenCell hx i w).1 p₀ _
    rw [congrArg Subtype.val (projIcc_of_mem hlt.le (Ioo_subset_Icc_self hz))] at hq
    have hsub : uIoc c z ⊆ Ioo c d := by
      rw [uIoc_of_le hz.1.le]; exact fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt hz.2⟩
    linarith [intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset hsub hae_g)]
  have hprim : HasDerivAt (fun z ↦ W p₀ + ∫ τ in c..z, g τ) (g y) y := by
    simpa using (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_cont.intervalIntegrable c y) (hg_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hg_cont.continuousAt).hasDerivAt.const_add (W p₀)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz; exact heq_on z hz

/-- Cellwise integrability of the broken nonlinear flux-derivative pairing when `1 ≤ s` and `f'`
is continuous on `ℝ`. -/
theorem integrableOn_brokenNonlinDerivPair_cell_of_continuous {N : ℕ} {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 1 ≤ s)
    {f' : ℝ → ℝ} (hf' : Continuous f') (w v : BrokenHs hx s) (i : Fin N) :
    IntegrableOn (fun y ↦ f' (w.1 y) *
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y * v.1 y)
      (Ioo (x i.castSucc) (x i.succ)) volume := by
  have hlt := hx.apply_castSucc_lt_succ i
  set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1
  set gv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1
  let φ : ℝ → ℝ := fun y ↦ f' (brokenCellTrace hx 0 i w (projIcc _ _ hlt.le y))
  have hφ_cont : Continuous φ :=
    hf'.comp ((brokenCellTrace hx 0 i w).continuous.comp continuous_projIcc)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := φ) hφ_cont.continuousOn
  refine (((Lp.memLp dw).integrable_mul (Lp.memLp gv)).bdd_mul hφ_cont.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ hM y (Ioo_subset_Icc_self hy))).congr ?_
  filter_upwards [brokenCell_val_ae_eq_trace hx hs i w, brokenCell_value_ae_eq hx i v] with y hw hv
  have hgv : gv y = v.1 y := by dsimp [gv]; rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hv]
  have hφ : φ y = f' (w.1 y) := by dsimp [φ]; rw [hw]
  rw [hφ, Pi.mul_apply, hgv, mul_assoc]

/-- For `2 ≤ s` and any everywhere differentiable flux `f` with derivative `f'`, the broken pairing
`brokenNonlinDerivPair hx f' w v` equals the cellwise pairing `(f(w)_x, v)` of the classical
derivative of the continuous cell trace `y ↦ f(w|_{I_i}(y))` against `v`. -/
theorem brokenNonlinDerivPair_eq_sum_deriv_comp {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 2 ≤ s)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (w v : BrokenHs hx s) :
    brokenNonlinDerivPair hx f' w v = ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      deriv (fun z ↦ f (brokenCellTrace hx 0 i w
        (projIcc (x i.castSucc) (x i.succ) (hx.apply_castSucc_lt_succ i).le z))) y * v.1 y := by
  rw [brokenNonlinDerivPair_def]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  have hlt := hx.apply_castSucc_lt_succ i
  filter_upwards [brokenCell_val_ae_eq_trace hx (by linarith) i w,
    brokenCell_deriv1_ae_eq_trace hx hs i w, ae_restrict_mem measurableSet_Ioo] with y hw hdw hy
  have hcomp : HasDerivAt
      (fun z ↦ f (brokenCellTrace hx 0 i w (projIcc (x i.castSucc) (x i.succ) hlt.le z)))
      (f' (brokenCellTrace hx 0 i w (projIcc (x i.castSucc) (x i.succ) hlt.le y)) *
        brokenCellTrace hx 1 i w (projIcc (x i.castSucc) (x i.succ) hlt.le y)) y :=
    (hf _).comp y (hasDerivAt_brokenCellTrace_zero hx hs i w hy)
  rw [hcomp.deriv, hw, hdw]

/-- Cellwise integration by parts for `brokenNonlinDerivPair`: when `2 ≤ s`, `f` has derivative `f'`
everywhere, and `f'` is continuous, `∑_i ∫_{I_i} f'(w) w_x v` splits into cell-boundary traces minus
`∑_i ∫_{I_i} f(w) v_x`. -/
theorem brokenNonlinDerivPair_eq_sum_ibp {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 2 ≤ s)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf'_cont : Continuous f')
    (w v : BrokenHs hx s) :
    brokenNonlinDerivPair hx f' w v =
      (∑ i : Fin N,
        (f (brokenCellTrace hx 0 i w
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) *
          brokenCellTrace hx 0 i v ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
         f (brokenCellTrace hx 0 i w
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) *
          brokenCellTrace hx 0 i v
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) -
      ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        f (w.1 y) * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y := by
  have hf_cont : Continuous f := Differentiable.continuous fun y ↦ (hf y).differentiableAt
  rw [brokenNonlinDerivPair_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt := hx.apply_castSucc_lt_succ i
  set c := x i.castSucc; set d := x i.succ
  let W : ℝ → ℝ := fun z ↦ brokenCellTrace hx 0 i w (projIcc c d hlt.le z)
  let W' : ℝ → ℝ := fun z ↦ brokenCellTrace hx 1 i w (projIcc c d hlt.le z)
  let V : ℝ → ℝ := fun z ↦ brokenCellTrace hx 0 i v (projIcc c d hlt.le z)
  let V' : ℝ → ℝ := fun z ↦ brokenCellTrace hx 1 i v (projIcc c d hlt.le z)
  have hW_cont : Continuous W := (brokenCellTrace hx 0 i w).continuous.comp continuous_projIcc
  have hW'_cont : Continuous W' := (brokenCellTrace hx 1 i w).continuous.comp continuous_projIcc
  have hV_cont : Continuous V := (brokenCellTrace hx 0 i v).continuous.comp continuous_projIcc
  have hV'_cont : Continuous V' := (brokenCellTrace hx 1 i v).continuous.comp continuous_projIcc
  let F : ℝ → ℝ := fun z ↦ f (W z) * V z
  let A : ℝ → ℝ := fun z ↦ f' (W z) * W' z * V z
  let B : ℝ → ℝ := fun z ↦ f (W z) * V' z
  have hF_cont : Continuous F := (hf_cont.comp hW_cont).mul hV_cont
  have hA_cont : Continuous A := ((hf'_cont.comp hW_cont).mul hW'_cont).mul hV_cont
  have hB_cont : Continuous B := (hf_cont.comp hW_cont).mul hV'_cont
  have hF_deriv : ∀ y ∈ Ioo c d, HasDerivAt F (A y + B y) y := fun y hy ↦
    ((hf (W y)).comp y (hasDerivAt_brokenCellTrace_zero hx hs i w hy)).mul
      (hasDerivAt_brokenCellTrace_zero hx hs i v hy)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
    hF_cont.continuousOn hF_deriv ((hA_cont.add hB_cont).intervalIntegrable c d)
  rw [intervalIntegral.integral_add (hA_cont.intervalIntegrable c d)
      (hB_cont.intervalIntegrable c d),
    intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hftc
  have hA_eq : (∫ y in Ioo c d,
      f' (w.1 y) * wkpIntervalDeriv c d ⌊s⌋₊ 1 (brokenCell hx i w).1 y * v.1 y) =
      ∫ y in Ioo c d, A y := by
    refine integral_congr_ae ?_
    filter_upwards [brokenCell_val_ae_eq_trace hx (by linarith) i w,
      brokenCell_deriv1_ae_eq_trace hx hs i w,
      brokenCell_val_ae_eq_trace hx (by linarith) i v] with y hw hdw hv
    dsimp [A, W, W', V]; rw [hw, hdw, hv]
  have hB_eq : (∫ y in Ioo c d,
      f (w.1 y) * wkpIntervalDeriv c d ⌊s⌋₊ 1 (brokenCell hx i v).1 y) = ∫ y in Ioo c d, B y := by
    refine integral_congr_ae ?_
    filter_upwards [brokenCell_val_ae_eq_trace hx (by linarith) i w,
      brokenCell_deriv1_ae_eq_trace hx hs i v] with y hw hdv
    dsimp [B, W, V']; rw [hw, hdv]
  have hFc : F c = f (brokenCellTrace hx 0 i w ⟨c, left_mem_Icc.mpr hlt.le⟩) *
      brokenCellTrace hx 0 i v ⟨c, left_mem_Icc.mpr hlt.le⟩ := by
    dsimp [F, W, V]; rw [projIcc_of_mem hlt.le (left_mem_Icc.mpr hlt.le)]
  have hFd : F d = f (brokenCellTrace hx 0 i w ⟨d, right_mem_Icc.mpr hlt.le⟩) *
      brokenCellTrace hx 0 i v ⟨d, right_mem_Icc.mpr hlt.le⟩ := by
    dsimp [F, W, V]; rw [projIcc_of_mem hlt.le (right_mem_Icc.mpr hlt.le)]
  rw [hA_eq, hB_eq, ← hFc, ← hFd]; linarith

private lemma norm_abs_lp2_eq_sqrt {S : Set ℝ} (g : Lp ℝ 2 (volume.restrict S)) :
    ‖(|g| : Lp ℝ 2 (volume.restrict S))‖ = Real.sqrt (∫ y in S, (g y) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg |g|), ← Lp.integral_norm_sq_eq_norm_sq |g|]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_abs g] with y hg
  rw [hg, Real.norm_eq_abs, abs_abs, sq_abs]

/-- Cauchy--Schwarz bound on `brokenNonlinDerivPair` for bounded `|f'| ≤ M_f`. -/
theorem abs_brokenNonlinDerivPair_le {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s M_f : ℝ}
    {f' : ℝ → ℝ} (hMf : 0 ≤ M_f) (hf' : ∀ y, |f' y| ≤ M_f) (w v : BrokenHs hx s) :
    |brokenNonlinDerivPair hx f' w v| ≤
      M_f * Real.sqrt (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y) ^ 2) *
        ‖v.1‖ := by
  rw [brokenNonlinDerivPair_def]
  let A : Fin N → ℝ := fun i ↦ Real.sqrt (∫ y in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y) ^ 2)
  let B : Fin N → ℝ := fun i ↦ Real.sqrt (∫ y in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 y) ^ 2)
  have hcell : ∀ i : Fin N,
      |∫ y in Ioo (x i.castSucc) (x i.succ),
        f' (w.1 y) * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y *
          v.1 y| ≤ M_f * (A i * B i) := by
    intro i
    set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1
    set gv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1
    have hprod_int : Integrable (fun y ↦ |dw y| * |gv y|)
        (volume.restrict (Ioo (x i.castSucc) (x i.succ))) :=
      (Lp.memLp dw).norm.integrable_mul (Lp.memLp gv).norm
    have hae_le : (fun y ↦ |f' (w.1 y) * dw y * v.1 y|) ≤ᵐ[
        volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun y ↦ M_f * (|dw y| * |gv y|) := by
      filter_upwards [brokenCell_value_ae_eq hx i v] with y hv
      have hgv : gv y = v.1 y := by
        dsimp [gv]; rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hv]
      rw [← hgv, abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hf' (w.1 y)) (by positivity)
    have hstep1 : |∫ y in Ioo (x i.castSucc) (x i.succ), f' (w.1 y) * dw y * v.1 y| ≤
        M_f * ∫ y in Ioo (x i.castSucc) (x i.succ), |dw y| * |gv y| := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hprod_int.const_mul M_f) hae_le
    have hinner : ∫ y in Ioo (x i.castSucc) (x i.succ), |dw y| * |gv y| =
        @inner ℝ _ _ |gv| |dw| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs dw, Lp.coeFn_abs gv] with y hdw hgv
      rw [RCLike.inner_apply, conj_trivial, hdw, hgv]
    have hcs : ∫ y in Ioo (x i.castSucc) (x i.succ), |dw y| * |gv y| ≤ A i * B i := by
      dsimp [A, B]
      rw [hinner, ← norm_abs_lp2_eq_sqrt dw, ← norm_abs_lp2_eq_sqrt gv, mul_comm]
      exact (le_abs_self _).trans (abs_real_inner_le_norm |gv| |dw|)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hcs hMf)
  have hnorm_v : ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 y) ^ 2 =
      ‖v.1‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq v.1]
    have hint : IntegrableOn (fun y ↦ ‖v.1 y‖ ^ 2) (Ioo a b) volume :=
      ((Lp.memLp v.1).integrable_mul (Lp.memLp v.1)).congr
        (ae_of_all _ fun y ↦ by simp [sq, Real.norm_eq_abs])
    rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
      ← sum_setIntegral_Ioo_eq_biUnion hx hint]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [brokenCell_value_ae_eq hx i v] with y hy
    rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hy]; simp [Real.norm_eq_abs]
  have hsum_cs : ∑ i : Fin N, A i * B i ≤
      Real.sqrt (∑ i : Fin N, (A i) ^ 2) * Real.sqrt (∑ i : Fin N, (B i) ^ 2) := by
    have hA_nn : 0 ≤ ∑ i : Fin N, (A i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hAB_nn : 0 ≤ ∑ i : Fin N, A i * B i :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hAB_nn, ← Real.sqrt_mul hA_nn]
    exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B)
  have hA_sq : ∑ i : Fin N, (A i) ^ 2 = ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : Real.sqrt (∑ i : Fin N, (B i) ^ 2) = ‖v.1‖ := by
    rw [(Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).trans
      hnorm_v, Real.sqrt_sq (norm_nonneg v.1)]
  calc |∑ i : Fin N, _|
      ≤ ∑ i : Fin N, |∫ y in Ioo (x i.castSucc) (x i.succ), _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, M_f * (A i * B i) := Finset.sum_le_sum fun i _ ↦ hcell i
    _ = M_f * ∑ i : Fin N, A i * B i := (Finset.mul_sum ..).symm
    _ ≤ M_f * (Real.sqrt (∑ i : Fin N, (A i) ^ 2) * Real.sqrt (∑ i : Fin N, (B i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_cs hMf
    _ = _ := by rw [hA_sq, hB_sq, mul_assoc]

/-! ### 2. Semidiscrete Discontinuous Galerkin Problem and Bilinear Chain Rule -/

/-- A trajectory `u_h : ℝ → BrokenHsPolySpace hx s k` with time derivative `u_ht` solves the
semidiscrete DGFEM problem on `[0, T]` when `HasDerivAt u_h (u_ht t) t` and
`(u_{h,t}(t), χ) + B(u_{h,t}(t), χ) = brokenNonlinDerivPair hx f' u_h(t) χ` hold for all
`t ∈ [0, T]` and `χ ∈ BrokenHsPolySpace hx s k`. -/
def IsSemidiscreteSol {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    (f' : ℝ → ℝ) (T : ℝ) (u_h u_ht : ℝ → BrokenHsPolySpace hx s k) : Prop :=
  ∀ t ∈ Icc 0 T,
    HasDerivAt u_h (u_ht t) t ∧
    ∀ χ : BrokenHsPolySpace hx s k,
      (∫ y in Ioo a b, (u_ht t).1.1 y * χ.1.1 y) +
        rosenauBilinear hx β σ₀ σ₁ (u_ht t).1 χ.1 =
      brokenNonlinDerivPair hx f' (u_h t).1 χ.1

@[simp] theorem isSemidiscreteSol_iff {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    (f' : ℝ → ℝ) (T : ℝ) (u_h u_ht : ℝ → BrokenHsPolySpace hx s k) :
    IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht ↔
      ∀ t ∈ Icc 0 T,
        HasDerivAt u_h (u_ht t) t ∧
        ∀ χ : BrokenHsPolySpace hx s k,
          (∫ y in Ioo a b, (u_ht t).1.1 y * χ.1.1 y) +
            rosenauBilinear hx β σ₀ σ₁ (u_ht t).1 χ.1 =
          brokenNonlinDerivPair hx f' (u_h t).1 χ.1 := by
  rw [IsSemidiscreteSol]

private lemma setIntegral_zero_lp_mul {a b : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ y in Ioo a b, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) y * f y = 0 := by
  have hae : (fun y ↦ (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) y * f y) =ᵐ[
      volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy
    rw [hy, Pi.zero_apply, zero_mul]
  exact (integral_congr_ae hae).trans (MeasureTheory.integral_zero _ _)

/-- Every constant discrete state `fun _ ↦ u₀` solves the semidiscrete DGFEM problem with zero
time derivative when `f' = 0`. -/
theorem isSemidiscreteSol_const_zero_flux {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    (T : ℝ) (u₀ : BrokenHsPolySpace hx s k) :
    IsSemidiscreteSol hx β σ₀ σ₁ 0 T (fun _ ↦ u₀) 0 := by
  rw [isSemidiscreteSol_iff]
  refine fun t _ ↦ ⟨hasDerivAt_const t u₀, fun χ ↦ ?_⟩
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, add_zero,
    brokenNonlinDerivPair_zero_flux]
  exact setIntegral_zero_lp_mul χ.1.1

/-- The identically zero trajectory solves the semidiscrete DGFEM problem for any `f'`. -/
theorem isSemidiscreteSol_zero {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ s : ℝ) (k : ℕ)
    (f' : ℝ → ℝ) (T : ℝ) :
    IsSemidiscreteSol hx β σ₀ σ₁ f' T
      (0 : ℝ → BrokenHsPolySpace hx s k) (0 : ℝ → BrokenHsPolySpace hx s k) := by
  rw [isSemidiscreteSol_iff]
  refine fun t _ ↦ ⟨hasDerivAt_const t (0 : BrokenHsPolySpace hx s k), fun χ ↦ ?_⟩
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, add_zero,
    brokenNonlinDerivPair_zero_left]
  exact setIntegral_zero_lp_mul χ.1.1

private lemma hasDerivAt_symm_bilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : E → E → ℝ)
    (hadd_l : ∀ w₁ w₂ z, Φ (w₁ + w₂) z = Φ w₁ z + Φ w₂ z)
    (hsmul_l : ∀ (c : ℝ) w z, Φ (c • w) z = c * Φ w z)
    (hadd_r : ∀ w z₁ z₂, Φ w (z₁ + z₂) = Φ w z₁ + Φ w z₂)
    (hsmul_r : ∀ (c : ℝ) w z, Φ w (c • z) = c * Φ w z)
    (hsym : ∀ w z, Φ w z = Φ z w) {u : ℝ → E} {v : E} {t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun τ ↦ Φ (u τ) (u τ)) (2 * Φ v (u t)) t := by
  let L₁ : E → (E →L[ℝ] ℝ) := fun w ↦ LinearMap.toContinuousLinearMap
    { toFun := Φ w, map_add' := hadd_r w, map_smul' := fun c z ↦ hsmul_r c w z }
  have hL₁ : ∀ w z : E, L₁ w z = Φ w z :=
    fun w z ↦ DFunLike.congr_fun (LinearMap.coe_toContinuousLinearMap _) z
  let B : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := L₁
      map_add' := fun w₁ w₂ ↦ ContinuousLinearMap.ext fun z ↦ by
        change L₁ (w₁ + w₂) z = L₁ w₁ z + L₁ w₂ z; rw [hL₁, hL₁, hL₁, hadd_l]
      map_smul' := fun c w ↦ ContinuousLinearMap.ext fun z ↦ by
        change L₁ (c • w) z = c * L₁ w z; rw [hL₁, hL₁, hsmul_l] }
  have hB : ∀ w z : E, B w z = Φ w z := fun w z ↦
    (congrArg (fun g : E →L[ℝ] ℝ ↦ g z)
      (DFunLike.congr_fun (LinearMap.coe_toContinuousLinearMap _) w)).trans (hL₁ w z)
  have hprod := (B.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hu
  have hfun : (fun y ↦ ((⇑B ∘ u) y) (u y)) = fun τ ↦ Φ (u τ) (u τ) :=
    funext fun τ ↦ hB (u τ) (u τ)
  have hval : B v (u t) + ((⇑B ∘ u) t) v = 2 * Φ v (u t) := by
    dsimp only [Function.comp_apply]; rw [hB, hB, hsym (u t) v]; ring
  rwa [hfun, hval] at hprod

/-- Symmetric bilinear chain rule on `BrokenHsPolySpace hx s k`: if `HasDerivAt u_h v t`, then
`τ ↦ ‖(u_h τ).1.1‖² + rosenauBilinear hx β σ₀ σ₁ (u_h τ).1 (u_h τ).1` has derivative
`2 * ((∫_{Ioo a b} v · u_h(t)) + rosenauBilinear hx β σ₀ σ₁ v.1 (u_h t).1)` at `t`. -/
theorem hasDerivAt_rosenauEnergy_bilinear {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ}
    {u_h : ℝ → BrokenHsPolySpace hx s k} {v : BrokenHsPolySpace hx s k} {t : ℝ}
    (hu : HasDerivAt u_h v t) :
    HasDerivAt
      (fun τ ↦ ‖(u_h τ).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h τ).1 (u_h τ).1)
      (2 * ((∫ y in Ioo a b, v.1.1 y * (u_h t).1.1 y) +
        rosenauBilinear hx β σ₀ σ₁ v.1 (u_h t).1)) t := by
  have hd₁ := hasDerivAt_symm_bilinear
    (fun w z : BrokenHsPolySpace hx s k ↦ @inner ℝ _ _ w.1.1 z.1.1)
    (fun w₁ w₂ z ↦ by rw [AddMemClass.coe_add, AddMemClass.coe_add, inner_add_left])
    (fun c w z ↦ by rw [SetLike.val_smul, SetLike.val_smul, real_inner_smul_left])
    (fun w z₁ z₂ ↦ by rw [AddMemClass.coe_add, AddMemClass.coe_add, inner_add_right])
    (fun c w z ↦ by rw [SetLike.val_smul, SetLike.val_smul, real_inner_smul_right])
    (fun w z ↦ real_inner_comm z.1.1 w.1.1) hu
  have hfun₁ : (fun τ ↦ @inner ℝ _ _ (u_h τ).1.1 (u_h τ).1.1) = fun τ ↦ ‖(u_h τ).1.1‖ ^ 2 :=
    funext fun τ ↦ real_inner_self_eq_norm_sq (u_h τ).1.1
  have hinner : @inner ℝ _ _ v.1.1 (u_h t).1.1 = ∫ y in Ioo a b, v.1.1 y * (u_h t).1.1 y := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hfun₁, hinner] at hd₁
  have hd₂ := hasDerivAt_symm_bilinear
    (fun w z : BrokenHsPolySpace hx s k ↦ rosenauBilinear hx β σ₀ σ₁ w.1 z.1)
    (fun w₁ w₂ z ↦ by rw [AddMemClass.coe_add, map_add, LinearMap.add_apply])
    (fun c w z ↦ by rw [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun w z₁ z₂ ↦ by rw [AddMemClass.coe_add, map_add])
    (fun c w z ↦ by rw [SetLike.val_smul, map_smul, smul_eq_mul])
    (fun w z ↦ rosenauBilinear_symm hx β σ₀ σ₁ w.1 z.1) hu
  have hsum := hd₁.add hd₂
  rwa [← mul_add] at hsum

/-- Instantaneous energy-balance derivative identity along any semidiscrete solution:
`d/dt (‖u_h(t)‖² + B(u_h(t), u_h(t))) = 2 * brokenNonlinDerivPair hx f' u_h(t) u_h(t)`. -/
theorem IsSemidiscreteSol.hasDerivAt_energy {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    {hx : Order.IsStrictIntervalSubdivision x a b} {β σ₀ σ₁ s : ℝ} {k : ℕ}
    {f' : ℝ → ℝ} {T : ℝ} {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}
    (hsol : IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt
      (fun τ ↦ ‖(u_h τ).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h τ).1 (u_h τ).1)
      (2 * brokenNonlinDerivPair hx f' (u_h t).1 (u_h t).1) t := by
  obtain ⟨hderiv, heq⟩ := (isSemidiscreteSol_iff ..).mp hsol t ht
  rw [← heq (u_h t)]
  exact hasDerivAt_rosenauEnergy_bilinear hx β σ₀ σ₁ hderiv

private lemma continuousOn_comp_linear_on_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F] [Module ℝ F]
    [ContinuousSMul ℝ F] (T : E → F) (hadd : ∀ x y, T (x + y) = T x + T y)
    (hsmul : ∀ (c : ℝ) x, T (c • x) = c • T x)
    {u u' : ℝ → E} {S : Set ℝ} (hu : ∀ τ ∈ S, HasDerivAt u (u' τ) τ) :
    ContinuousOn (fun τ ↦ T (u τ)) S := by
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional
    { toFun := T, map_add' := hadd, map_smul' := hsmul }
  exact fun τ hτ ↦ (hT.continuousAt.comp (hu τ hτ).continuousAt).continuousWithinAt

/-- Integrated semidiscrete energy identity on `[0, t] ⊆ [0, T]` when `2 ≤ s` and `f'` is
continuous:
`‖u_h(t)‖² + B(u_h(t), u_h(t)) = ‖u_h(0)‖² + B(u_h(0), u_h(0)) + 2 ∫_0^t (f'(u_h) u_{h,x}, u_h)`. -/
theorem IsSemidiscreteSol.energy_eq_add_integral {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} {hx : Order.IsStrictIntervalSubdivision x a b} {β σ₀ σ₁ s : ℝ}
    (hs : 2 ≤ s) {k : ℕ} {f' : ℝ → ℝ} (hf'_cont : Continuous f') {T : ℝ}
    {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}
    (hsol : IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(u_h t).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h t).1 (u_h t).1 =
      ‖(u_h 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h 0).1 (u_h 0).1 +
        2 * ∫ τ in (0 : ℝ)..t, brokenNonlinDerivPair hx f' (u_h τ).1 (u_h τ).1 := by
  let E : ℝ → ℝ := fun τ ↦ ‖(u_h τ).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h τ).1 (u_h τ).1
  have hsub : Icc 0 t ⊆ Icc 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hE_deriv : ∀ τ ∈ Icc 0 t,
      HasDerivAt E (2 * brokenNonlinDerivPair hx f' (u_h τ).1 (u_h τ).1) τ :=
    fun τ hτ ↦ hsol.hasDerivAt_energy (hsub hτ)
  have hu_deriv : ∀ τ ∈ Icc 0 t, HasDerivAt u_h (u_ht τ) τ :=
    fun τ hτ ↦ ((isSemidiscreteSol_iff ..).mp hsol τ (hsub hτ)).1
  have hrhs_cont : ContinuousOn
      (fun τ ↦ brokenNonlinDerivPair hx f' (u_h τ).1 (u_h τ).1) (Icc 0 t) := by
    have hcell_cont : ∀ i : Fin N, ContinuousOn
        (fun τ ↦ ∫ y in Ioo (x i.castSucc) (x i.succ),
          f' ((u_h τ).1.1 y) *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i (u_h τ).1).1 y *
            (u_h τ).1.1 y) (Icc 0 t) := by
      intro i
      have hlt := hx.apply_castSucc_lt_succ i
      set c := x i.castSucc; set d := x i.succ
      have htr : ∀ j : ℕ, Continuous ((Icc 0 t).domRestrict
          (fun τ ↦ brokenCellTrace hx j i (u_h τ).1)) := fun j ↦
        continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_comp_linear_on_finiteDimensional
            (fun v : BrokenHsPolySpace hx s k ↦ brokenCellTrace hx j i v.1)
            (fun v₁ v₂ ↦ by rw [AddMemClass.coe_add, map_add])
            (fun r v ↦ by rw [SetLike.val_smul, map_smul]) hu_deriv)
      have hev : ∀ j : ℕ, Continuous (fun q : Icc 0 t × ℝ ↦
          brokenCellTrace hx j i (u_h q.1.1).1 (projIcc c d hlt.le q.2)) := fun j ↦
        ((htr j).comp continuous_fst).eval (continuous_projIcc.comp continuous_snd)
      let G : Icc 0 t → ℝ → ℝ := fun p y ↦
        f' (brokenCellTrace hx 0 i (u_h p.1).1 (projIcc c d hlt.le y)) *
          brokenCellTrace hx 1 i (u_h p.1).1 (projIcc c d hlt.le y) *
          brokenCellTrace hx 0 i (u_h p.1).1 (projIcc c d hlt.le y)
      have hparam := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := G) (((hf'_cont.comp (hev 0)).mul (hev 1)).mul (hev 0)) c d
      refine continuousOn_iff_continuous_domRestrict.mpr (hparam.congr fun p ↦ ?_)
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [brokenCell_val_ae_eq_trace hx (by linarith) i (u_h p.1).1,
        brokenCell_deriv1_ae_eq_trace hx hs i (u_h p.1).1] with y hw hdw
      dsimp [G]; rw [hw, hdw]
    exact (continuousOn_finsetSum Finset.univ fun i _ ↦ hcell_cont i).congr
      fun τ _ ↦ brokenNonlinDerivPair_def hx f' (u_h τ).1 (u_h τ).1
  have hint := hrhs_cont.intervalIntegrable_of_Icc (μ := volume) ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun τ hτ ↦ (hE_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ hE_deriv τ (Ioo_subset_Icc_self hτ)) (hint.const_mul 2)
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [E] at hftc; linarith

/-! ### 3. Gronwall Lemma, A Priori Bounds, and Zero-Flux Conservation -/

/-- Scalar Gronwall inequality on `[a, b]` for everywhere-differentiable trajectories on `[a, b]`
satisfying `E'(t) ≤ K * E(t) + ε` on `[a, b)`. -/
theorem le_gronwallBound_of_hasDerivAt_Icc {E E' : ℝ → ℝ} {δ K ε a b : ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt E (E' t) t)
    (ha : E a ≤ δ) (hbound : ∀ t ∈ Ico a b, E' t ≤ K * E t + ε) :
    ∀ t ∈ Icc a b, E t ≤ gronwallBound δ K ε (t - a) := by
  refine le_gronwallBound_of_liminf_deriv_right_le
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht r hr ↦ ?_) ha hbound
  simpa only [slope_def_module, smul_eq_mul] using
    (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hr

/-- Quadratic Gronwall energy estimate for semidiscrete DGFEM solutions on `γ`-quasi-uniform meshes
with `3 ≤ β` and bounded `|f'| ≤ M_f`. -/
theorem semidiscrete_energy_gronwall_le (k : ℕ) {a b γ β : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) :
    ∃ σ₀_min > 0, ∃ σ₁_min > 0,
      ∀ {σ₀ σ₁ M_f : ℝ}, σ₀_min ≤ σ₀ → σ₁_min ≤ σ₁ → 0 ≤ M_f →
      ∃ K ≥ 0, ∀ {T : ℝ} (_hT : 0 ≤ T) {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
        (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
        ∀ {s : ℝ} (_hs : 7 / 2 < s) {f' : ℝ → ℝ} (_hf' : ∀ y, |f' y| ≤ M_f)
          {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}, IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht →
          ∀ t ∈ Icc 0 T,
            ‖(u_h t).1.1‖ ^ 2 + (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ (u_h t).1 ≤
              (‖(u_h 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h 0).1 (u_h 0).1) *
                Real.exp (K * t) := by
  obtain ⟨σ₀_min, hσ₀_min, σ₁_min, hσ₁_min, hcoerc⟩ :=
    exists_rosenauBilinear_coercive k (a := a) (b := b) hγ_pos hβ
  refine ⟨σ₀_min, hσ₀_min, σ₁_min, hσ₁_min, fun {σ₀ σ₁ M_f} hσ₀ hσ₁ hMf ↦ ?_⟩
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le hσ₀_min hσ₀
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le hσ₁_min hσ₁
  obtain ⟨C_P, hCP_pos, hP⟩ :=
    exists_broken_poincare_le hab hγ_pos (by linarith : 1 ≤ β) hσ₀_pos hσ₁_pos
  set K := Real.sqrt 2 * M_f * Real.sqrt C_P
  refine ⟨K, by positivity, fun {T} _hT {N} _ {x} hx hγ {s} hs {f'} hf' {u_h u_ht} hsol t ht ↦ ?_⟩
  let E : ℝ → ℝ := fun τ ↦ ‖(u_h τ).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h τ).1 (u_h τ).1
  have hE_lo : ∀ τ : ℝ,
      ‖(u_h τ).1.1‖ ^ 2 + (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ (u_h τ).1 ≤ E τ :=
    fun τ ↦ by linarith [hcoerc hσ₀ hσ₁ hx hγ hs (u_h τ)]
  have hE_diff_ineq : ∀ τ ∈ Ico 0 T,
      2 * brokenNonlinDerivPair hx f' (u_h τ).1 (u_h τ).1 ≤ K * E τ + 0 := by
    intro τ _hτ
    have hcs := abs_brokenNonlinDerivPair_le hx hMf hf' (u_h τ).1 (u_h τ).1
    have hEsq_nn := rosenauEnergyNormSq_nonneg hx β hσ₀_pos.le hσ₁_pos.le (u_h τ).1
    have hsqrt_le : Real.sqrt (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
          (brokenCell hx i (u_h τ).1).1 y) ^ 2) ≤
        Real.sqrt C_P * rosenauEnergyNorm hx β σ₀ σ₁ (u_h τ).1 := by
      rw [rosenauEnergyNorm_def, ← Real.sqrt_mul hCP_pos.le]
      exact Real.sqrt_le_sqrt (hP hx hγ hs (u_h τ).1).1
    set en := rosenauEnergyNorm hx β σ₀ σ₁ (u_h τ).1
    set nr := ‖(u_h τ).1.1‖
    have hen_sq : en ^ 2 = rosenauEnergyNormSq hx β σ₀ σ₁ (u_h τ).1 := by
      dsimp only [en]; rw [rosenauEnergyNorm_def, Real.sq_sqrt hEsq_nn]
    have hamgm : Real.sqrt 2 * en * nr ≤ E τ := by
      have hexp : (en - Real.sqrt 2 * nr) ^ 2 =
          en ^ 2 - 2 * Real.sqrt 2 * en * nr + 2 * nr ^ 2 := by
        calc (en - Real.sqrt 2 * nr) ^ 2
            = en ^ 2 - 2 * en * (Real.sqrt 2 * nr) + (Real.sqrt 2) ^ 2 * nr ^ 2 := by ring
          _ = en ^ 2 - 2 * Real.sqrt 2 * en * nr + 2 * nr ^ 2 := by
              rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      linarith [sq_nonneg (en - Real.sqrt 2 * nr), hexp, hE_lo τ, hen_sq]
    have hnl : brokenNonlinDerivPair hx f' (u_h τ).1 (u_h τ).1 ≤
        M_f * (Real.sqrt C_P * en) * nr :=
      (le_abs_self _).trans (hcs.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hMf) (norm_nonneg _)))
    have hK_mul : 2 * (M_f * (Real.sqrt C_P * en) * nr) ≤ K * E τ := by
      calc 2 * (M_f * (Real.sqrt C_P * en) * nr)
          = (Real.sqrt 2) ^ 2 * (M_f * (Real.sqrt C_P * en) * nr) := by
              rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        _ = K * (Real.sqrt 2 * en * nr) := by dsimp [K]; ring
        _ ≤ K * E τ := mul_le_mul_of_nonneg_left hamgm (by positivity)
    linarith
  have hgron := le_gronwallBound_of_hasDerivAt_Icc
    (fun τ hτ ↦ hsol.hasDerivAt_energy hτ) le_rfl hE_diff_ineq t ht
  rw [sub_zero, gronwallBound_ε0] at hgron
  exact (hE_lo t).trans hgron

/-- Mesh-independent *a priori* `L²` and DG-energy stability bound for the semidiscrete DGFEM
scheme on `(a, b)` (`3 ≤ β`, bounded `|f'| ≤ M_f`): for `σ₀ ≥ σ₀_min` and `σ₁ ≥ σ₁_min`, there
exists `C > 0` independent of `N`, `x`, `s`, and `u_h` such that
`‖u_h(t)‖_{L²(a, b)} + ‖u_h(t)‖_ℰ ≤ C * ‖u_h(0)‖_ℰ` for all `t ∈ [0, T]`. -/
theorem semidiscrete_apriori_bound (k : ℕ) {a b γ β : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) :
    ∃ σ₀_min > 0, ∃ σ₁_min > 0,
      ∀ {σ₀ σ₁ M_f T : ℝ}, σ₀_min ≤ σ₀ → σ₁_min ≤ σ₁ → 0 ≤ M_f → 0 ≤ T →
      ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
        (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
        ∀ {s : ℝ} (_hs : 7 / 2 < s) {f' : ℝ → ℝ} (_hf' : ∀ y, |f' y| ≤ M_f)
          {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}, IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht →
          ∀ t ∈ Icc 0 T,
            ‖(u_h t).1.1‖ + rosenauEnergyNorm hx β σ₀ σ₁ (u_h t).1 ≤
              C * rosenauEnergyNorm hx β σ₀ σ₁ (u_h 0).1 := by
  obtain ⟨σ₀_min, hσ₀_min, σ₁_min, hσ₁_min, hgron⟩ :=
    semidiscrete_energy_gronwall_le k hab hγ_pos hβ
  refine ⟨σ₀_min, hσ₀_min, σ₁_min, hσ₁_min, fun {σ₀ σ₁ M_f T} hσ₀ hσ₁ hMf hT ↦ ?_⟩
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le hσ₀_min hσ₀
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le hσ₁_min hσ₁
  obtain ⟨K, hK_nn, hE_bd⟩ := hgron hσ₀ hσ₁ hMf
  obtain ⟨C_cont, hCcont_pos, hcont⟩ :=
    exists_rosenauBilinear_cont_on_poly k (a := a) (b := b) hγ_pos hβ hσ₀_pos hσ₁_pos
  obtain ⟨C_P, hCP_pos, hP⟩ :=
    exists_broken_poincare_le hab hγ_pos (by linarith : 1 ≤ β) hσ₀_pos hσ₁_pos
  set C := 2 * Real.sqrt ((C_P + C_cont) * Real.exp (K * T))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {N} _ {x} hx hγ {s} hs {f'} hf' {u_h u_ht} hsol t ht ↦ ?_⟩
  have hstep := hE_bd hT hx hγ hs hf' hsol t ht
  have hE0_nn := rosenauEnergyNormSq_nonneg hx β hσ₀_pos.le hσ₁_pos.le (u_h 0).1
  have hEt_nn := rosenauEnergyNormSq_nonneg hx β hσ₀_pos.le hσ₁_pos.le (u_h t).1
  have hL2_0 := (hP hx hγ hs (u_h 0).1).2.1
  have hB_0 : rosenauBilinear hx β σ₀ σ₁ (u_h 0).1 (u_h 0).1 ≤
      C_cont * rosenauEnergyNormSq hx β σ₀ σ₁ (u_h 0).1 := by
    have hb := (le_abs_self _).trans (hcont hx hγ hs (u_h 0) (u_h 0))
    rwa [mul_assoc, ← sq, rosenauEnergyNorm_def, Real.sq_sqrt hE0_nn] at hb
  have hinit_nn : 0 ≤ ‖(u_h 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h 0).1 (u_h 0).1 := by
    have h0 := hE_bd hT hx hγ hs hf' hsol 0 ⟨le_rfl, hT⟩
    rw [mul_zero, Real.exp_zero, mul_one] at h0; linarith [sq_nonneg ‖(u_h 0).1.1‖]
  have hrhs_le : (‖(u_h 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h 0).1 (u_h 0).1) *
      Real.exp (K * t) ≤
      (C_P + C_cont) * Real.exp (K * T) * rosenauEnergyNormSq hx β σ₀ σ₁ (u_h 0).1 := by
    calc (‖(u_h 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h 0).1 (u_h 0).1) * Real.exp (K * t)
        ≤ (‖(u_h 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h 0).1 (u_h 0).1) *
            Real.exp (K * T) := mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)) hinit_nn
      _ ≤ ((C_P + C_cont) * rosenauEnergyNormSq hx β σ₀ σ₁ (u_h 0).1) * Real.exp (K * T) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (C_P + C_cont) * Real.exp (K * T) * rosenauEnergyNormSq hx β σ₀ σ₁ (u_h 0).1 := by ring
  set X := ‖(u_h t).1.1‖
  set Y := rosenauEnergyNorm hx β σ₀ σ₁ (u_h t).1
  have hY_sq : Y ^ 2 = rosenauEnergyNormSq hx β σ₀ σ₁ (u_h t).1 := by
    dsimp only [Y]; rw [rosenauEnergyNorm_def, Real.sq_sqrt hEt_nn]
  have hXY_sq : (X + Y) ^ 2 ≤ 4 * (X ^ 2 + (1 / 2 : ℝ) * Y ^ 2) := by
    nlinarith [sq_nonneg X, sq_nonneg (X - Y)]
  have hC_sq : (C * rosenauEnergyNorm hx β σ₀ σ₁ (u_h 0).1) ^ 2 =
      4 * ((C_P + C_cont) * Real.exp (K * T) * rosenauEnergyNormSq hx β σ₀ σ₁ (u_h 0).1) := by
    rw [mul_pow, show C ^ 2 = 4 * ((C_P + C_cont) * Real.exp (K * T)) by
        dsimp [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num,
      rosenauEnergyNorm_def, Real.sq_sqrt hE0_nn, mul_assoc]
  exact le_of_sq_le_sq (by rw [hC_sq]; linarith [hstep, hrhs_le, hY_sq])
    (mul_nonneg hC_pos.le (rosenauEnergyNorm_nonneg hx β σ₀ σ₁ (u_h 0).1))

/-- Zero-initial-data uniqueness for semidiscrete DGFEM solutions under bounded `|f'| ≤ M_f`: if
`u_h 0 = 0` and `σ₀, σ₁` exceed the coercivity thresholds, then `u_h t = 0` on `[0, T]`. -/
theorem eq_zero_of_isSemidiscreteSol_zero_init (k : ℕ) {a b γ β : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) :
    ∃ σ₀_min > 0, ∃ σ₁_min > 0,
      ∀ {σ₀ σ₁ M_f T : ℝ}, σ₀_min ≤ σ₀ → σ₁_min ≤ σ₁ → 0 ≤ M_f → 0 ≤ T →
      ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
        (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
        ∀ {s : ℝ} (_hs : 7 / 2 < s) {f' : ℝ → ℝ} (_hf' : ∀ y, |f' y| ≤ M_f)
          {u_h u_ht : ℝ → BrokenHsPolySpace hx s k},
          IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht → u_h 0 = 0 →
          ∀ t ∈ Icc 0 T, u_h t = 0 := by
  obtain ⟨σ₀_min, hσ₀_min, σ₁_min, hσ₁_min, hapriori⟩ :=
    semidiscrete_apriori_bound k hab hγ_pos hβ
  refine ⟨σ₀_min, hσ₀_min, σ₁_min, hσ₁_min,
    fun {σ₀ σ₁ M_f T} hσ₀ hσ₁ hMf hT {N} _ {x} hx hγ {s} hs {f'} hf' {u_h u_ht} hsol hu0 t ht ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := hapriori hσ₀ hσ₁ hMf hT
  have hbd := hC hx hγ hs hf' hsol t ht
  have hz0 : rosenauEnergyNorm hx β σ₀ σ₁ (0 : BrokenHs hx s) = 0 := by
    rw [rosenauEnergyNorm_def, rosenauEnergyNormSq_zero, Real.sqrt_zero]
  rw [hu0, ZeroMemClass.coe_zero, hz0, mul_zero] at hbd
  have hn0 : ‖(u_h t).1.1‖ = 0 := by
    linarith [norm_nonneg (u_h t).1.1, rosenauEnergyNorm_nonneg hx β σ₀ σ₁ (u_h t).1]
  exact Subtype.ext (Subtype.ext (norm_eq_zero.mp hn0))

/-- Exact discrete energy conservation along any semidiscrete DGFEM trajectory when `f' = 0`:
`‖u_h(t)‖² + B(u_h(t), u_h(t)) = ‖u_h(0)‖² + B(u_h(0), u_h(0))` for all `t ∈ [0, T]`. -/
theorem semidiscrete_energy_conservation_zero_flux {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (β σ₀ σ₁ : ℝ) {s : ℝ} {k : ℕ} {T : ℝ} {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}
    (hsol : IsSemidiscreteSol hx β σ₀ σ₁ 0 T u_h u_ht) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(u_h t).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h t).1 (u_h t).1 =
      ‖(u_h 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h 0).1 (u_h 0).1 := by
  let E : ℝ → ℝ := fun τ ↦ ‖(u_h τ).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (u_h τ).1 (u_h τ).1
  have hderiv0 : ∀ τ ∈ Icc 0 T, HasDerivAt E 0 τ := fun τ hτ ↦ by
    simpa only [brokenNonlinDerivPair_zero_flux, mul_zero] using hsol.hasDerivAt_energy hτ
  have hle : E t ≤ E 0 := by
    simpa only [sub_zero, gronwallBound_ε0, zero_mul, Real.exp_zero, mul_one] using
      le_gronwallBound_of_hasDerivAt_Icc hderiv0 le_rfl (K := 0) (ε := 0) (fun _ _ ↦ by norm_num)
        t ht
  have hge : (-E) t ≤ (-E) 0 := by
    have hneg : ∀ τ ∈ Icc 0 T, HasDerivAt (-E) 0 τ := fun τ hτ ↦ by
      simpa only [neg_zero] using (hderiv0 τ hτ).neg
    simpa only [sub_zero, gronwallBound_ε0, zero_mul, Real.exp_zero, mul_one] using
      le_gronwallBound_of_hasDerivAt_Icc hneg le_rfl (K := 0) (ε := 0) (fun _ _ ↦ by norm_num) t ht
  linarith [show (-E) t = -E t from rfl, show (-E) 0 = -E 0 from rfl]

end Papers.arxiv_1911_12795
