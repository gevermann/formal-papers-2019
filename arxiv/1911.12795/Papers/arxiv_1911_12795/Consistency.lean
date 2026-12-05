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

public import Papers.arxiv_1911_12795.RosenauBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Consistency of the Discontinuous Galerkin Weak Formulation for the 1D Rosenau Equation

Companion to `Papers.arxiv_1911_12795.RosenauBounds`, formalizing the discontinuous Galerkin weak
formulation (Eq. (2.9)–Eq. (2.10)) of the 1D Rosenau equation (`arXiv:1911.12795v1`,
lines 267–346, Theorem 2.1) and its two-way consistency with the clamped boundary-value problem:

1. **Weak formulation**: `brokenFluxDeriv`, `IsRosenauWeakSolAt`, and `IsRosenauWeakSol`.
2. **Forward consistency**: clamped `W^{4, 2}(a, b)` or `IntervalHs a b s` (`4 ≤ s`) solutions of
   `ut + ut_{xxxx} = g` satisfy `IsRosenauWeakSolAt` (`weakFormulation_of_wkp4`,
   `weakFormulation_of_classical_rosenau`).
3. **Converse regularity & patching**: any weak solution `ut_b ∈ BrokenHs hx s` (`7 / 2 < s`)
   agreeing a.e. with `H^2(a, b)` lifts on each cell to `W^{4, 2}(I_i)` solving `ut + ut_{xxxx} = g`
   (`cell_wkp4_of_isRosenauWeakSolAt`), has vanishing interior jumps `[ut_{xx}] = [ut_{xxx}] = 0`
   and clamped boundary traces `ut(a) = ut(b) = ut_x(a) = ut_x(b) = 0`, and patches to a unique
   clamped `U ∈ W^{4, 2}(a, b)` (`classical_rosenau_of_weakFormulation`,
   `isRosenauWeakSolAt_iff_exists_clamped_wkp4`). Clamped initial data `u₀` recovers Eq. (1.3) on
   `[0, T]` (`classical_bc_of_weakSol_clamped_init`).
4. **Formalization notes & counterexample**: (a) comparing Eq. (2.14) and Eq. (2.15)
   (`main.tex:320–336`) requires both `[u_{xxxt}(x_k)] = 0` and `[u_{xxt}(x_k)] = 0` (line 336 omits
   `[u_{xxt}(x_k)] = 0`); (b) Eq. (2.9) constrains only `u_t` at `{a, b}`, so unclamped `u₀ ≡ 1`
   gives a constant weak solution `u ≡ 1` violating Eq. (1.3)
   (`rosenau_weak_unclamped_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Polynomial Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

/-! ### 1. Cellwise `L²` Assembly and Weak Formulation Predicates (Eqs. (2.9)–(2.10)) -/

private noncomputable def assembleCellRaw {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (_hx : Order.IsStrictIntervalSubdivision x a b)
    (F : (i : Fin N) → Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) (y : ℝ) : ℝ :=
  ∑ i : Fin N, (Ioo (x i.castSucc) (x i.succ)).indicator (F i) y

private lemma assembleCellRaw_memLp {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    (F : (i : Fin N) → Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) :
    MemLp (assembleCellRaw hx F) 2 (volume.restrict (Ioo a b)) := by
  suffices h : ∀ s : Finset (Fin N), MemLp (fun y ↦
      ∑ i ∈ s, (Ioo (x i.castSucc) (x i.succ)).indicator (F i) y) 2 (volume.restrict (Ioo a b)) from
    h Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hterm : MemLp ((Ioo (x j.castSucc) (x j.succ)).indicator (F j))
        2 (volume.restrict (Ioo a b)) :=
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
        (Lp.memLp (F j))).mono_measure Measure.restrict_le_self
    rw [show (fun y ↦ ∑ i ∈ insert j s, (Ioo (x i.castSucc) (x i.succ)).indicator (F i) y) =
      (Ioo (x j.castSucc) (x j.succ)).indicator (F j) +
        fun y ↦ ∑ i ∈ s, (Ioo (x i.castSucc) (x i.succ)).indicator (F i) y from
      funext fun _ ↦ Finset.sum_insert hj]
    exact hterm.add ih

private noncomputable def assembleCellLp {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    (F : (i : Fin N) → Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (assembleCellRaw_memLp hx F).toLp (assembleCellRaw hx F)

private lemma assembleCellLp_ae_eq_cell {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    (F : (i : Fin N) → Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))) (i : Fin N) :
    (assembleCellLp hx F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))] F i := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
      (assembleCellRaw_memLp hx F).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with y hy hyI
  rw [assembleCellLp, hy]; unfold assembleCellRaw
  rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem
      (fun hyj ↦ Set.disjoint_left.mp (cell_disjoint hx hji) hyj hyI) _)
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))), indicator_of_mem hyI]

private lemma cellFluxDeriv_memLp {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {s : ℝ}
    (w : BrokenHs hx s) (i : Fin N) :
    MemLp (fun y ↦ deriv f (brokenCellTrace hx 0 i w
        (projIcc (x i.castSucc) (x i.succ) (hx.apply_castSucc_lt_succ i).le y)) *
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y)
      2 (volume.restrict (Ioo (x i.castSucc) (x i.succ))) := by
  let g : ℝ → ℝ := fun y ↦ deriv f (brokenCellTrace hx 0 i w
    (projIcc (x i.castSucc) (x i.succ) (hx.apply_castSucc_lt_succ i).le y))
  have hg : Continuous g := (hf.continuous_deriv le_rfl).comp
    ((brokenCellTrace hx 0 i w).continuous.comp continuous_projIcc)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn : ContinuousOn g (Icc (x i.castSucc) (x i.succ)))
  set d := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1
  refine MemLp.of_le_mul (Lp.memLp d)
    (hg.aestronglyMeasurable.mul (Lp.memLp d).aestronglyMeasurable) (c := max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hM y (Ioo_subset_Icc_self hy)).trans (le_max_left M 0)) (norm_nonneg _)

/-- Cellwise nonlinear spatial flux derivative `f(w)_x = f'(w) w_x` assembled in `L²(a, b)`. -/
def brokenFluxDeriv {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {s : ℝ}
    (w : BrokenHs hx s) : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  assembleCellLp hx fun i ↦ (cellFluxDeriv_memLp hx hf w i).toLp _

/-- Almost-everywhere cellwise formula for `brokenFluxDeriv`. -/
theorem brokenFluxDeriv_ae_eq_cell {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {s : ℝ}
    (w : BrokenHs hx s) (i : Fin N) :
    (brokenFluxDeriv hx hf w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      fun y ↦ deriv f (brokenCellTrace hx 0 i w
          (projIcc (x i.castSucc) (x i.succ) (hx.apply_castSucc_lt_succ i).le y)) *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y := by
  rw [brokenFluxDeriv]
  exact (assembleCellLp_ae_eq_cell hx _ i).trans (cellFluxDeriv_memLp hx hf w i).coeFn_toLp

/-- Pairing `brokenFluxDeriv` with `v ∈ BrokenHs hx s` expands into cell integrals. -/
theorem integral_brokenFluxDeriv_mul {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {s : ℝ}
    (w v : BrokenHs hx s) :
    ∫ y in Ioo a b, brokenFluxDeriv hx hf w y * v.1 y =
      ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        deriv f (brokenCellTrace hx 0 i w
            (projIcc (x i.castSucc) (x i.succ) (hx.apply_castSucc_lt_succ i).le y)) *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y * v.1 y := by
  have hint : IntegrableOn (fun y ↦ brokenFluxDeriv hx hf w y * v.1 y) (Ioo a b) volume :=
    ((Lp.memLp (brokenFluxDeriv hx hf w)).integrable_mul (Lp.memLp v.1)).congr
      (ae_of_all _ fun _ ↦ rfl)
  rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
    ← sum_setIntegral_Ioo_eq_biUnion hx hint]
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae
    ((brokenFluxDeriv_ae_eq_cell hx hf w i).mono fun y hy ↦ by dsimp only; rw [hy])

/-- For `1 / 2 < s`, pairing `brokenFluxDeriv` with `v` evaluates `deriv f` directly on `w.1`. -/
theorem integral_brokenFluxDeriv_mul_of_gt_half {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {s : ℝ}
    (hs : 1 / 2 < s) (w v : BrokenHs hx s) :
    ∫ y in Ioo a b, brokenFluxDeriv hx hf w y * v.1 y =
      ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        deriv f (w.1 y) *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i w).1 y * v.1 y := by
  rw [integral_brokenFluxDeriv_mul]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  have htr := wkpIntervalDeriv_ae_eq_intervalHsTrace (hx.apply_castSucc_lt_succ i)
    (by linarith) (j := 0) (by simpa using hs) (brokenCell hx i w)
  rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at htr
  filter_upwards [(brokenCell_value_ae_eq hx i w).symm.trans htr] with y hy
  rw [brokenCellTrace_def, LinearMap.comp_apply, ← hy]

/-- Fixed-time DG weak formulation `(ut, v)_{L²(a, b)} + B(ut, v) = (g, v)_{L²(a, b)}`. -/
def IsRosenauWeakSolAt {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (ut : BrokenHs hx s) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) : Prop :=
  ∀ v : BrokenHs hx s,
    (∫ y in Ioo a b, ut.1 y * v.1 y) + rosenauBilinear hx β σ₀ σ₁ ut v = ∫ y in Ioo a b, g y * v.1 y

/-- Definitional expansion of `IsRosenauWeakSolAt`. -/
theorem isRosenauWeakSolAt_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (ut : BrokenHs hx s) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IsRosenauWeakSolAt hx β σ₀ σ₁ ut g = ∀ v : BrokenHs hx s,
      (∫ y in Ioo a b, ut.1 y * v.1 y) + rosenauBilinear hx β σ₀ σ₁ ut v =
        ∫ y in Ioo a b, g y * v.1 y := by rw [IsRosenauWeakSolAt]

/-- Equivalence characterization of `IsRosenauWeakSolAt`. -/
theorem isRosenauWeakSolAt_iff {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (ut : BrokenHs hx s) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IsRosenauWeakSolAt hx β σ₀ σ₁ ut g ↔ ∀ v : BrokenHs hx s,
      (∫ y in Ioo a b, ut.1 y * v.1 y) + rosenauBilinear hx β σ₀ σ₁ ut v =
        ∫ y in Ioo a b, g y * v.1 y := by rw [IsRosenauWeakSolAt]

/-- The zero broken function solves the homogeneous fixed-time weak formulation. -/
@[simp] theorem isRosenauWeakSolAt_zero {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} :
    IsRosenauWeakSolAt hx β σ₀ σ₁ (0 : BrokenHs hx s) 0 := by
  rw [isRosenauWeakSolAt_iff]; intro v
  simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- Time-dependent DG weak formulation of the 1D Rosenau equation on `[0, T]`
(Eqs. (2.9)–(2.10)). -/
def IsRosenauWeakSol {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ T : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {s : ℝ} (u ut : ℝ → BrokenHs hx s) (u₀ : BrokenHs hx s) : Prop :=
  u 0 = u₀ ∧
    (∀ i : Fin N, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ (brokenCell hx i (u τ)).1)
        ((brokenCell hx i (ut t)).1) (Icc 0 T) t) ∧
    ∀ t ∈ Ioc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (ut t) (brokenFluxDeriv hx hf (u t))

/-- Definitional expansion of `IsRosenauWeakSol`. -/
theorem isRosenauWeakSol_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ T : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {s : ℝ} (u ut : ℝ → BrokenHs hx s) (u₀ : BrokenHs hx s) :
    IsRosenauWeakSol hx β σ₀ σ₁ T hf u ut u₀ =
      (u 0 = u₀ ∧ (∀ i : Fin N, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ (brokenCell hx i (u τ)).1)
          ((brokenCell hx i (ut t)).1) (Icc 0 T) t) ∧
        ∀ t ∈ Ioc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (ut t) (brokenFluxDeriv hx hf (u t))) := by
  rw [IsRosenauWeakSol]

/-- Equivalence characterization of `IsRosenauWeakSol`. -/
theorem isRosenauWeakSol_iff {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ T : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {s : ℝ} (u ut : ℝ → BrokenHs hx s) (u₀ : BrokenHs hx s) :
    IsRosenauWeakSol hx β σ₀ σ₁ T hf u ut u₀ ↔
      u 0 = u₀ ∧ (∀ i : Fin N, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ (brokenCell hx i (u τ)).1)
          ((brokenCell hx i (ut t)).1) (Icc 0 T) t) ∧
        ∀ t ∈ Ioc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (ut t) (brokenFluxDeriv hx hf (u t)) := by
  rw [IsRosenauWeakSol]

/-! ### 2. Trace Compatibility Between Global `W^{m, 2}(a, b)` and `BrokenHs hx s` -/

private lemma add_half_lt_of_le_three {s : ℝ} (hs : 7 / 2 < s) {j : ℕ} (hj : j ≤ 3) :
    (j : ℝ) + 1 / 2 < s := by
  have : (j : ℝ) ≤ 3 := Nat.cast_le.mpr hj; linarith

private lemma brokenTraceRight_zero_eq {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (v : BrokenHs hx s) :
    brokenTraceRight hx j 0 (NeZero.pos N) v = brokenCellTrace hx j ⟨0, NeZero.pos N⟩ v
      ⟨x (⟨0, NeZero.pos N⟩ : Fin N).castSucc,
        left_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨0, NeZero.pos N⟩).le⟩ :=
  brokenTraceRight_apply hx j (0 : Fin (N + 1)) (by exact NeZero.pos N) v

private lemma brokenTraceLeft_last_eq {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (v : BrokenHs hx s) :
    brokenTraceLeft hx j (Fin.last N) (NeZero.pos N) v =
      brokenCellTrace hx j ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ v
        ⟨x (⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ : Fin N).succ,
          right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩ := by
  have h := brokenTraceLeft_apply hx j (Fin.last N) (by exact NeZero.pos N) v
  have hi : (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N) =
      ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := Fin.ext (by simp)
  exact (show brokenTraceLeft hx j (Fin.last N) (NeZero.pos N) v = _ from h).trans
    (by cases hi; rfl)

private lemma continuousMap_eq_of_projIcc_ae_eq_local {c d : ℝ} (hcd : c < d)
    {w₁ w₂ : C(Icc c d, ℝ)} (hae_eq : (fun t ↦ w₁ (projIcc c d hcd.le t))
      =ᵐ[volume.restrict (Ioo c d)] fun t ↦ w₂ (projIcc c d hcd.le t)) (p : Icc c d) :
    w₁ p = w₂ p := by
  have heq_cl := (Measure.eqOn_open_of_ae_eq hae_eq isOpen_Ioo
      (w₁.continuous.comp continuous_projIcc).continuousOn
      (w₂.continuous.comp continuous_projIcc).continuousOn).closure
    (w₁.continuous.comp continuous_projIcc) (w₂.continuous.comp continuous_projIcc)
  rw [closure_Ioo hcd.ne] at heq_cl
  simpa [projIcc_of_mem hcd.le p.2] using heq_cl p.2

private lemma brokenHs_ae_eq_of_cells {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f g : ℝ → ℝ}
    (hcells : ∀ i : Fin N, f =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))] g) :
    f =ᵐ[volume.restrict (Ioo a b)] g := by
  have hu : f =ᵐ[volume.restrict (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ))] g :=
    (ae_restrict_iUnion_iff _ _).mpr hcells
  rwa [Measure.restrict_congr_set (iUnion_cells_ae_eq_Ioo hx)] at hu

private lemma nodeJump_and_avg_of_global_trace {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} {j : ℕ} (ub : BrokenHs hx s)
    (G : Icc a b → ℝ) (htr : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      brokenCellTrace hx j i ub p = G ⟨p.1, (hx.isIntervalSubdivision.mem_Icc i.castSucc).1.trans
        p.2.1, p.2.2.trans (hx.isIntervalSubdivision.mem_Icc i.succ).2⟩) :
    let hab := hx.lt_of_pos (NeZero.pos N)
    (∀ n : Fin (N + 1), 0 < n.1 → n.1 < N → nodeJump hx j n ub = 0) ∧
    nodeJump hx j 0 ub = -G ⟨a, left_mem_Icc.mpr hab.le⟩ ∧
    nodeJump hx j (Fin.last N) ub = G ⟨b, right_mem_Icc.mpr hab.le⟩ ∧
    (∀ n : Fin (N + 1), nodeAvg hx j n ub = G ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩) := by
  intro hab
  have hlast : (⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ : Fin N).succ = Fin.last N :=
    Fin.ext (by simp; have := NeZero.pos N; omega)
  refine ⟨fun n hn0 hnN ↦ ?_, ?_, ?_, fun n ↦ ?_⟩
  · rw [nodeJump_def]; simp only [hn0.ne', hnN, ↓reduceDIte, LinearMap.sub_apply,
      brokenTraceLeft_apply, brokenTraceRight_apply, htr]
    have hL : x (⟨n.1 - 1, by omega⟩ : Fin N).succ = x n := congrArg x (Fin.ext (by simp; omega))
    exact sub_eq_zero.mpr (congrArg G (Subtype.ext hL))
  · rw [nodeJump_zero_node, brokenTraceRight_zero_eq, htr]
    exact congrArg Neg.neg (congrArg G (Subtype.ext hx.isIntervalSubdivision.apply_zero))
  · rw [nodeJump_last_node, brokenTraceLeft_last_eq, htr]
    exact congrArg G (Subtype.ext ((congrArg x hlast).trans hx.isIntervalSubdivision.apply_last))
  · by_cases hn0 : n.1 = 0
    · rw [show n = 0 from Fin.ext hn0, nodeAvg_zero_node, brokenTraceRight_zero_eq, htr]
      exact congrArg G (Subtype.ext rfl)
    · by_cases hnN : n.1 < N
      · rw [nodeAvg_def]; simp only [hn0, hnN, ↓reduceDIte, LinearMap.smul_apply,
          LinearMap.add_apply, smul_eq_mul, brokenTraceLeft_apply, brokenTraceRight_apply, htr]
        have hL : x (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ = x n :=
          congrArg x (Fin.ext (by simp; have := n.2; omega))
        calc 1 / 2 * (G _ + G _)
            = 1 / 2 * (G ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ +
                G ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩) := by
              congr 2; exact congrArg G (Subtype.ext hL)
          _ = G ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ := by ring
      · rw [show n = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := n.2; omega),
          nodeAvg_last_node, brokenTraceLeft_last_eq, htr]
        exact congrArg G (Subtype.ext (congrArg x hlast))

private lemma brokenCell_deriv_ae_eq_of_wkp {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} {m K : ℕ} (hKm : K ≤ m) (hKs : K ≤ ⌊s⌋₊)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) (ub : BrokenHs hx s)
    (hae : (TauCeti.Wkp.value m u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ub.1)
    (i : Fin N) {j : ℕ} (hj : j ≤ K) :
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i ub).1 : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))] wkpIntervalDeriv a b m j u := by
  induction j with
  | zero =>
    rw [wkpIntervalDeriv_zero, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.valueL_apply]
    exact (brokenCell_value_ae_eq hx i ub).trans
      (ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i) hae.symm)
  | succ j ih =>
    have hw1 := hasWeakLineDerivOn_wkpIntervalDeriv _ _ ⌊s⌋₊ j (hj.trans hKs) (brokenCell hx i ub).1
    have hw2 := (hasWeakLineDerivOn_wkpIntervalDeriv a b m j (hj.trans hKm) u).mono
      (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
        cell_subset_Ioo hx i)
    exact (hw1.congr_ae (ih (Nat.le_of_succ_le hj))).ae_eq hw2

private lemma nodeJump_and_avg_of_wkp {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 7 / 2 < s) {m : ℕ} (_hm : m ≤ 4)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) (ub : BrokenHs hx s)
    (hae : (TauCeti.Wkp.value m u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ub.1)
    {j : ℕ} (hjm : j < m) (hj3 : j ≤ 3) :
    let hab := hx.lt_of_pos (NeZero.pos N)
    (∀ n : Fin (N + 1), 0 < n.1 → n.1 < N → nodeJump hx j n ub = 0) ∧
    nodeJump hx j 0 ub = -wkpIntervalTrace hab m j u ⟨a, left_mem_Icc.mpr hab.le⟩ ∧
    nodeJump hx j (Fin.last N) ub = wkpIntervalTrace hab m j u ⟨b, right_mem_Icc.mpr hab.le⟩ ∧
    (∀ n : Fin (N + 1), nodeAvg hx j n ub =
      wkpIntervalTrace hab m j u ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩) := by
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hs0 : 0 ≤ s := by linarith
  have hfl3 : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  refine nodeJump_and_avg_of_global_trace hx ub (wkpIntervalTrace hab m j u) fun i p ↦ ?_
  have hlt := hx.apply_castSucc_lt_succ i
  let w₂ : C(Icc (x i.castSucc) (x i.succ), ℝ) := (wkpIntervalTrace hab m j u).comp
    ⟨fun q ↦ ⟨q.1, (hx.isIntervalSubdivision.mem_Icc i.castSucc).1.trans q.2.1,
      q.2.2.trans (hx.isIntervalSubdivision.mem_Icc i.succ).2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hae1 := wkpIntervalDeriv_ae_eq_intervalHsTrace hlt hs0 (add_half_lt_of_le_three hs hj3)
    (brokenCell hx i ub)
  have hae2 := brokenCell_deriv_ae_eq_of_wkp hx (min_le_left m 3) ((min_le_right m 3).trans hfl3)
    u ub hae i (le_min hjm.le hj3)
  have hae3 := ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
    (wkpIntervalDeriv_ae_eq_wkpIntervalTrace hab m j hjm u)
  refine continuousMap_eq_of_projIcc_ae_eq_local (w₁ := brokenCellTrace hx j i ub) (w₂ := w₂)
    hlt ?_ p
  filter_upwards [hae1.symm.trans (hae2.trans hae3), ae_restrict_mem measurableSet_Ioo]
    with t ht htI
  dsimp only [w₂]; rw [brokenCellTrace_def, LinearMap.comp_apply]
  have hcd_t := congrArg Subtype.val (projIcc_of_mem hlt.le (Ioo_subset_Icc_self htI))
  have hab_t := congrArg Subtype.val
    (projIcc_of_mem hab.le (Ioo_subset_Icc_self (cell_subset_Ioo hx i htI)))
  exact ht.trans (congrArg (wkpIntervalTrace hab m j u) (Subtype.ext (hab_t.trans hcd_t.symm)))

private lemma brokenHsOfGlobal_value_ae_eq {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 1 / 2 < s) (u : IntervalHs a b s) :
    ((brokenHsOfGlobal hx s u).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      TauCeti.Wkp.value ⌊s⌋₊ u.1 := by
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hs0 : 0 ≤ s := by linarith
  have hj0 : (0 : ℕ) + (1 / 2 : ℝ) < s := by simpa using hs
  refine brokenHs_ae_eq_of_cells hx fun i ↦ ?_
  have hlt := hx.apply_castSucc_lt_succ i
  have hae_tr1 := wkpIntervalDeriv_ae_eq_intervalHsTrace hlt hs0 hj0
    (brokenCell hx i (brokenHsOfGlobal hx s u))
  have hae_tr2 := ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
    (wkpIntervalDeriv_ae_eq_intervalHsTrace hab hs0 hj0 u)
  rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at hae_tr1 hae_tr2
  filter_upwards [(brokenCell_value_ae_eq hx i (brokenHsOfGlobal hx s u)).symm.trans hae_tr1,
    hae_tr2, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htI
  rw [ht1, ht2, brokenCell_brokenHsOfGlobal,
    intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1 hlt
      (hx.isIntervalSubdivision.mem_Icc i.succ).2 hs0 hj0]
  have hcd_t := congrArg Subtype.val (projIcc_of_mem hlt.le (Ioo_subset_Icc_self htI))
  have hab_t := congrArg Subtype.val
    (projIcc_of_mem hab.le (Ioo_subset_Icc_self (cell_subset_Ioo hx i htI)))
  exact congrArg (intervalHsTrace hab 0 u) (Subtype.ext (hcd_t.trans hab_t.symm))

/-! ### 3. Forward Consistency of the Discontinuous Galerkin Weak Formulation -/

/-- Forward consistency on `W^{4, 2}(a, b) ∩ BrokenHs hx s` (`7 / 2 < s`). -/
theorem weakFormulation_of_wkp4 {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} (hs : 7 / 2 < s)
    (ut : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4) (ut_b : BrokenHs hx s)
    (hae : (TauCeti.Wkp.value 4 ut : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ut_b.1)
    (hua0 : wkpIntervalTrace (hx.lt_of_pos (NeZero.pos N)) 4 0 ut
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub0 : wkpIntervalTrace (hx.lt_of_pos (NeZero.pos N)) 4 0 ut
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hua1 : wkpIntervalTrace (hx.lt_of_pos (NeZero.pos N)) 4 1 ut
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub1 : wkpIntervalTrace (hx.lt_of_pos (NeZero.pos N)) 4 1 ut
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hpde : (fun y ↦ wkpIntervalDeriv a b 4 0 ut y + wkpIntervalDeriv a b 4 4 ut y)
      =ᵐ[volume.restrict (Ioo a b)] g) :
    IsRosenauWeakSolAt hx β σ₀ σ₁ ut_b g := by
  rw [isRosenauWeakSolAt_iff]; intro v
  have hfl3 : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hj01 : ∀ j ≤ 1, ∀ n : Fin (N + 1), nodeJump hx j n ut_b = 0 := fun j hj n ↦ by
    obtain ⟨hj_int, hj_0, hj_N, _⟩ :=
      nodeJump_and_avg_of_wkp hx hs le_rfl ut ut_b hae (j := j) (by omega) (by omega)
    by_cases hn0 : n.1 = 0
    · rw [show n = 0 from Fin.ext hn0, hj_0]
      interval_cases j
      · rw [hua0, neg_zero]
      · rw [hua1, neg_zero]
    · by_cases hnN : n.1 < N
      · exact hj_int n (Nat.pos_of_ne_zero hn0) hnN
      · rw [show n = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := n.2; omega), hj_N]
        interval_cases j
        · exact hub0
        · exact hub1
  obtain ⟨_, _, _, havg2⟩ :=
    nodeJump_and_avg_of_wkp hx hs le_rfl ut ut_b hae (j := 2) (by omega) (by omega)
  obtain ⟨_, _, _, havg3⟩ :=
    nodeJump_and_avg_of_wkp hx hs le_rfl ut ut_b hae (j := 3) (by omega) (by omega)
  have hbil : rosenauBilinear hx β σ₀ σ₁ ut_b v =
      ∫ y in Ioo a b, wkpIntervalDeriv a b 4 4 ut y * v.1 y := by
    rw [mixed_sum_fourthDeriv_eq_bilinear hx hs ut v, rosenauBilinear_apply]
    have hvol : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i ut_b).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) =
        ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ), wkpIntervalDeriv a b 4 2 ut t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t :=
      Finset.sum_congr rfl fun i _ ↦ integral_congr_ae
        ((brokenCell_deriv_ae_eq_of_wkp hx (K := 3) (by omega) hfl3 ut ut_b hae i
          (j := 2) (by omega)).mono fun t ht ↦ by dsimp only; rw [ht])
    rw [hvol]
    simp only [hj01 0 (by omega), hj01 1 (by omega), havg2, havg3, mul_zero, zero_mul, add_zero,
      Finset.sum_const_zero]
  have hut0 : ∫ y in Ioo a b, ut_b.1 y * v.1 y =
      ∫ y in Ioo a b, wkpIntervalDeriv a b 4 0 ut y * v.1 y :=
    integral_congr_ae (hae.mono fun y hy ↦ by
      dsimp only; rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hy])
  have hint0 : IntegrableOn (fun y ↦ wkpIntervalDeriv a b 4 0 ut y * v.1 y) (Ioo a b) volume :=
    ((Lp.memLp _).integrable_mul (Lp.memLp v.1)).congr (ae_of_all _ fun _ ↦ rfl)
  have hint4 : IntegrableOn (fun y ↦ wkpIntervalDeriv a b 4 4 ut y * v.1 y) (Ioo a b) volume :=
    ((Lp.memLp _).integrable_mul (Lp.memLp v.1)).congr (ae_of_all _ fun _ ↦ rfl)
  rw [hut0, hbil, ← integral_add hint0 hint4]
  exact integral_congr_ae (hpde.mono fun y hy ↦ by dsimp only at hy ⊢; rw [← add_mul, hy])

/-- Forward consistency on `IntervalHs a b s` (`4 ≤ s`): clamped classical solutions satisfy
`IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s ut) g`. -/
theorem weakFormulation_of_classical_rosenau {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} (hs : 4 ≤ s)
    (ut : IntervalHs a b s)
    (hua0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 ut
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub0 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 0 ut
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hua1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 ut
      ⟨a, left_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    (hub1 : intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) 1 ut
      ⟨b, right_mem_Icc.mpr (hx.lt_of_pos (NeZero.pos N)).le⟩ = 0)
    {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hpde : (fun y ↦ wkpIntervalDeriv a b ⌊s⌋₊ 0 ut.1 y + wkpIntervalDeriv a b ⌊s⌋₊ 4 ut.1 y)
      =ᵐ[volume.restrict (Ioo a b)] g) :
    IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s ut) g := by
  rw [isRosenauWeakSolAt_iff]; intro v
  have hfl4 : 4 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hae_val := (brokenHsOfGlobal_value_ae_eq hx (by linarith) ut).symm
  rw [rosenauBilinear_consistency hx β σ₀ σ₁ hs ut hua0 hub0 hua1 hub1 v]
  have hint0 : IntegrableOn (fun y ↦ wkpIntervalDeriv a b ⌊s⌋₊ 0 ut.1 y * v.1 y) (Ioo a b) volume :=
    ((Lp.memLp _).integrable_mul (Lp.memLp v.1)).congr (ae_of_all _ fun _ ↦ rfl)
  have hint4 : IntegrableOn (fun y ↦ wkpIntervalDeriv a b ⌊s⌋₊ 4 ut.1 y * v.1 y) (Ioo a b) volume :=
    ((Lp.memLp _).integrable_mul (Lp.memLp v.1)).congr (ae_of_all _ fun _ ↦ rfl)
  have hsum4 : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4
        (brokenCell hx i (brokenHsOfGlobal hx s ut)).1 t * v.1 t) =
      ∫ y in Ioo a b, wkpIntervalDeriv a b ⌊s⌋₊ 4 ut.1 y * v.1 y := by
    rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
      ← sum_setIntegral_Ioo_eq_biUnion hx hint4]
    exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae
      ((brokenCell_deriv_ae_eq_of_wkp hx hfl4 hfl4 ut.1 (brokenHsOfGlobal hx s ut) hae_val i
        (j := 4) le_rfl).mono fun t ht ↦ by dsimp only; rw [ht])
  have hut0 : ∫ y in Ioo a b, (brokenHsOfGlobal hx s ut).1 y * v.1 y =
      ∫ y in Ioo a b, wkpIntervalDeriv a b ⌊s⌋₊ 0 ut.1 y * v.1 y :=
    integral_congr_ae (hae_val.mono fun y hy ↦ by
      dsimp only; rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hy])
  rw [hut0, hsum4, ← integral_add hint0 hint4]
  exact integral_congr_ae (hpde.mono fun y hy ↦ by dsimp only at hy ⊢; rw [← add_mul, hy])

/-! ### 4. Converse Regularity: Cellwise `W^{4, 2}`, Zero Jumps, Clamped Traces, and Patching -/

private lemma iteratedDeriv_eq_zero_of_notMem_tsupport {φ : ℝ → ℝ} {y : ℝ}
    (hy : y ∉ tsupport φ) : ∀ j : ℕ, iteratedDeriv j φ y = 0
  | 0 => by rw [iteratedDeriv_zero]; exact image_eq_zero_of_notMem_tsupport hy
  | j + 1 => by
      obtain ⟨U, hU_sub, hU_open, hyU⟩ := eventually_nhds_iff.mp
        (notMem_tsupport_iff_eventuallyEq.mp hy)
      have hd0 : deriv φ =ᶠ[𝓝 y] (0 : ℝ → ℝ) := eventually_nhds_iff.mpr ⟨U, fun z hz ↦ by
        have hz0 : φ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := eventually_nhds_iff.mpr ⟨U, hU_sub, hU_open, hz⟩
        exact hz0.deriv_eq.trans (deriv_const z (0 : ℝ)), hU_open, hyU⟩
      rw [iteratedDeriv_succ']
      exact iteratedDeriv_eq_zero_of_notMem_tsupport (notMem_tsupport_iff_eventuallyEq.mpr hd0) j

private lemma node_notMem_cell {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) (n : Fin (N + 1)) :
    x n ∉ Ioo (x i.castSucc) (x i.succ) := fun hmem ↦ by
  by_cases hle : n.1 ≤ i.1
  · exact lt_irrefl _ (hmem.1.trans_le (hx.isIntervalSubdivision.monotone
      (by rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; exact hle)))
  · exact lt_irrefl _ ((hx.isIntervalSubdivision.monotone
      (by rw [Fin.le_iff_val_le_val, Fin.val_succ]; omega)).trans_lt hmem.2)

private lemma wkpLiftStep1D {c d : ℝ} (m : ℕ) (u : Lp ℝ 2 (volume.restrict (Ioo c d)))
    (w : TauCeti.Wkp volume ⟨Ioo c d, isOpen_Ioo⟩ 2 m)
    (hwk : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ u (TauCeti.Wkp.value m w) 1) :
    ∃ W : TauCeti.Wkp volume ⟨Ioo c d, isOpen_Ioo⟩ 2 (m + 1),
      TauCeti.Wkp.value (m + 1) W = u ∧ wkpIntervalDerivStep c d m W = w := by
  obtain ⟨W, hW⟩ := (TauCeti.Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn m u).mpr
    fun v ↦ ⟨v • w, by
      rw [TauCeti.Wkp.value_smul]
      have hv := hwk.smul_direction v; rw [smul_eq_mul, mul_one] at hv
      exact hv.congr_ae_deriv (Lp.coeFn_smul v _).symm⟩
  have hw_step := hasWeakLineDerivOn_wkpIntervalDerivStep c d m W; rw [hW] at hw_step
  exact ⟨W, hW, TauCeti.Wkp.ext m (Lp.ext (hw_step.ae_eq hwk))⟩

private lemma wkpLiftFour1D {c d : ℝ} (u₀ u₁ u₂ u₃ u₄ : Lp ℝ 2 (volume.restrict (Ioo c d)))
    (hw₀ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ u₀ u₁ 1)
    (hw₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ u₁ u₂ 1)
    (hw₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ u₂ u₃ 1)
    (hw₃ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ u₃ u₄ 1) :
    ∃ U : TauCeti.Wkp volume ⟨Ioo c d, isOpen_Ioo⟩ 2 4,
      TauCeti.Wkp.value 4 U = u₀ ∧ wkpIntervalDeriv c d 4 0 U = u₀ ∧
      wkpIntervalDeriv c d 4 1 U = u₁ ∧ wkpIntervalDeriv c d 4 2 U = u₂ ∧
      wkpIntervalDeriv c d 4 3 U = u₃ ∧ wkpIntervalDeriv c d 4 4 U = u₄ := by
  obtain ⟨W₁, hW₁, hs₁⟩ := wkpLiftStep1D 0 u₃ u₄ (by rwa [TauCeti.Wkp.value_zero])
  obtain ⟨W₂, hW₂, hs₂⟩ := wkpLiftStep1D 1 u₂ W₁ (by rwa [hW₁])
  obtain ⟨W₃, hW₃, hs₃⟩ := wkpLiftStep1D 2 u₁ W₂ (by rwa [hW₂])
  obtain ⟨U, hU, hs₄⟩ := wkpLiftStep1D 3 u₀ W₃ (by rwa [hW₃])
  refine ⟨U, hU, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hU]
  · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hs₄, wkpIntervalDeriv_zero,
      TauCeti.Wkp.valueL_apply, hW₃]
  · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hs₄, wkpIntervalDeriv_succ_succ,
      ContinuousLinearMap.comp_apply, hs₃, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hW₂]
  · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hs₄, wkpIntervalDeriv_succ_succ,
      ContinuousLinearMap.comp_apply, hs₃, wkpIntervalDeriv_succ_succ,
      ContinuousLinearMap.comp_apply, hs₂, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hW₁]
  · rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, hs₄, wkpIntervalDeriv_succ_succ,
      ContinuousLinearMap.comp_apply, hs₃, wkpIntervalDeriv_succ_succ,
      ContinuousLinearMap.comp_apply, hs₂, wkpIntervalDeriv_succ_succ,
      ContinuousLinearMap.comp_apply, hs₁, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.value_zero]

/-- Cellwise interior `W^{4, 2}(I_i)` regularity of weak solutions (`7 / 2 < s`). -/
theorem cell_wkp4_of_isRosenauWeakSolAt {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {β σ₀ σ₁ : ℝ} {s : ℝ} (hs : 7 / 2 < s)
    {ut_b : BrokenHs hx s} {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hweak : IsRosenauWeakSolAt hx β σ₀ σ₁ ut_b g) (i : Fin N) :
    ∃! U_i : TauCeti.Wkp volume ⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ 2 4,
      (∀ j ≤ 3,
        wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 j U_i =
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i ut_b).1 ∧
        wkpIntervalTrace (hx.apply_castSucc_lt_succ i) 4 j U_i = brokenCellTrace hx j i ut_b) ∧
      (fun y ↦ wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 0 U_i y +
          wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 4 U_i y)
        =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))] g := by
  set c := x i.castSucc; set d := x i.succ
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hcd : c < d := hx.apply_castSucc_lt_succ i
  have hs0 : 0 ≤ s := by linarith
  have hfl3 : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  set wc := (brokenCell hx i ut_b).1
  set u₀ := wkpIntervalDeriv c d ⌊s⌋₊ 0 wc; set u₁ := wkpIntervalDeriv c d ⌊s⌋₊ 1 wc
  set u₂ := wkpIntervalDeriv c d ⌊s⌋₊ 2 wc; set u₃ := wkpIntervalDeriv c d ⌊s⌋₊ 3 wc
  have hg_mem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioo c d)) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono (cell_subset_Ioo hx i) le_rfl)
  set g_i : Lp ℝ 2 (volume.restrict (Ioo c d)) := hg_mem.toLp g
  set u₄ : Lp ℝ 2 (volume.restrict (Ioo c d)) := g_i - u₀
  have htest_eq : ∀ φ : 𝓓(⟨Ioo c d, isOpen_Ioo⟩, ℝ),
      (∫ y in Ioo c d, u₀ y * (φ : ℝ → ℝ) y) +
        ∫ y in Ioo c d, u₂ y * iteratedDeriv 2 (φ : ℝ → ℝ) y =
      ∫ y in Ioo c d, g y * (φ : ℝ → ℝ) y := by
    intro φ
    have hφ_cd : ContDiff ℝ (⌊s⌋₊ + 1 : ℕ) (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    let vφ : BrokenHs hx s := brokenHsOfGlobal hx s (intervalHsOfContDiff a b s φ hφ_cd)
    have hvφ_tr : ∀ (m : Fin N) (j : ℕ), j ≤ 3 → ∀ p : Icc (x m.castSucc) (x m.succ),
        brokenCellTrace hx j m vφ p = iteratedDeriv j (φ : ℝ → ℝ) p.1 := fun m j hj3 p ↦ by
      have hjs := add_half_lt_of_le_three hs hj3
      rw [brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
        intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc m.castSucc).1
          (hx.apply_castSucc_lt_succ m) (hx.isIntervalSubdivision.mem_Icc m.succ).2 hs0 hjs,
        intervalHsTrace_intervalHsOfContDiff hab hs0 hjs hφ_cd]
    have hvφ_ae : (vφ.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (φ : ℝ → ℝ) := by
      refine brokenHs_ae_eq_of_cells hx fun m ↦ ?_
      have hlt_m := hx.apply_castSucc_lt_succ m
      have hae_t := wkpIntervalDeriv_ae_eq_intervalHsTrace hlt_m hs0 (j := 0)
        (add_half_lt_of_le_three hs (by omega)) (brokenCell hx m vφ)
      rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at hae_t
      filter_upwards [(brokenCell_value_ae_eq hx m vφ).symm.trans hae_t,
        ae_restrict_mem measurableSet_Ioo] with y hy hyI
      rw [hy, ← LinearMap.comp_apply, ← brokenCellTrace_def, hvφ_tr m 0 (by omega),
        projIcc_of_mem hlt_m.le (Ioo_subset_Icc_self hyI), iteratedDeriv_zero]
    have hnode0 : ∀ j ≤ 3, ∀ n : Fin (N + 1),
        nodeJump hx j n vφ = 0 ∧ nodeAvg hx j n vφ = 0 := fun j hj3 n ↦ by
      obtain ⟨hj_int, hj_0, hj_N, havg_all⟩ := nodeJump_and_avg_of_global_trace hx vφ
        (fun q ↦ iteratedDeriv j (φ : ℝ → ℝ) q.1) fun m p ↦ hvφ_tr m j hj3 p
      have hvan : ∀ z ∉ Ioo c d, iteratedDeriv j (φ : ℝ → ℝ) z = 0 := fun z hz ↦
        iteratedDeriv_eq_zero_of_notMem_tsupport (fun hmem ↦ hz (φ.tsupport_subset hmem)) j
      dsimp only at hj_0 hj_N
      refine ⟨?_, (havg_all n).trans (hvan _ (node_notMem_cell hx i n))⟩
      by_cases hn0 : n.1 = 0
      · rw [show n = 0 from Fin.ext hn0, hj_0, ← hx.isIntervalSubdivision.apply_zero,
          hvan _ (node_notMem_cell hx i 0), neg_zero]
      · by_cases hnN : n.1 < N
        · exact hj_int n (Nat.pos_of_ne_zero hn0) hnN
        · rw [show n = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := n.2; omega), hj_N,
            ← hx.isIntervalSubdivision.apply_last, hvan _ (node_notMem_cell hx i (Fin.last N))]
    have hbil_φ : rosenauBilinear hx β σ₀ σ₁ ut_b vφ =
        ∫ y in Ioo c d, u₂ y * iteratedDeriv 2 (φ : ℝ → ℝ) y := by
      rw [rosenauBilinear_apply]
      simp only [(fun n ↦ (hnode0 0 (by omega) n).1), (fun n ↦ (hnode0 1 (by omega) n).1),
        (fun n ↦ (hnode0 2 (by omega) n).2), (fun n ↦ (hnode0 3 (by omega) n).2),
        mul_zero, zero_mul, add_zero, sub_zero, Finset.sum_const_zero]
      rw [Finset.sum_eq_single i]
      · refine integral_congr_ae ?_
        filter_upwards [wkpIntervalDeriv_ae_eq_intervalHsTrace hcd hs0 (j := 2)
          (add_half_lt_of_le_three hs (by omega)) (brokenCell hx i vφ),
          ae_restrict_mem measurableSet_Ioo] with y hy hyI
        rw [hy, ← LinearMap.comp_apply, ← brokenCellTrace_def, hvφ_tr i 2 (by omega),
          projIcc_of_mem hcd.le (Ioo_subset_Icc_self hyI)]
      · intro m _ hmi
        have hlt_m := hx.apply_castSucc_lt_succ m
        refine (integral_congr_ae (g := 0) ?_).trans (MeasureTheory.integral_zero _ _)
        filter_upwards [wkpIntervalDeriv_ae_eq_intervalHsTrace hlt_m hs0 (j := 2)
          (add_half_lt_of_le_three hs (by omega)) (brokenCell hx m vφ),
          ae_restrict_mem measurableSet_Ioo] with y hy hyI
        rw [hy, ← LinearMap.comp_apply, ← brokenCellTrace_def, hvφ_tr m 2 (by omega),
          projIcc_of_mem hlt_m.le (Ioo_subset_Icc_self hyI),
          iteratedDeriv_eq_zero_of_notMem_tsupport
            (fun hmem ↦ Set.disjoint_left.mp (cell_disjoint hx hmi) hyI (φ.tsupport_subset hmem)) 2,
          mul_zero, Pi.zero_apply]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hl2_restrict : ∀ F : Lp ℝ 2 (volume.restrict (Ioo a b)),
        ∫ y in Ioo a b, F y * vφ.1 y = ∫ y in Ioo c d, F y * (φ : ℝ → ℝ) y := fun F ↦ by
      refine (integral_congr_ae (hvφ_ae.mono fun y hy ↦ by rw [hy])).trans ?_
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [image_eq_zero_of_notMem_tsupport
            (fun hmem ↦ hy (cell_subset_Ioo hx i (φ.tsupport_subset hmem))), mul_zero],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hy (φ.tsupport_subset hmem)), mul_zero]]
    have hu0_eq : ∫ y in Ioo c d, ut_b.1 y * (φ : ℝ → ℝ) y =
        ∫ y in Ioo c d, u₀ y * (φ : ℝ → ℝ) y :=
      integral_congr_ae ((brokenCell_value_ae_eq hx i ut_b).mono fun y hy ↦ by
        dsimp only [u₀]; rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hy])
    have hwk_φ := (isRosenauWeakSolAt_iff hx β σ₀ σ₁ ut_b g).mp hweak vφ
    rwa [hl2_restrict ut_b.1, hl2_restrict g, hu0_eq, hbil_φ] at hwk_φ
  have hw₂₃ := hasWeakLineDerivOn_wkpIntervalDeriv c d ⌊s⌋₊ 2 hfl3 wc
  have hw₃₄ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ u₃ u₄ 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
      Lp.locallyIntegrableOn u₃ (by norm_num), Lp.locallyIntegrableOn u₄ (by norm_num), fun φ ↦ ?_⟩
    let ψ : 𝓓(⟨Ioo c d, isOpen_Ioo⟩, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
    have hψ_coe : ∀ y : ℝ, (ψ : ℝ → ℝ) y = deriv (φ : ℝ → ℝ) y := fun y ↦
      (TestFunction.lineDerivCLM_apply_of_le (𝕜 := ℝ) (v := (1 : ℝ)) (f := φ) (x := y)
        le_top).trans TauCeti.lineDeriv_one
    have hibp := hw₂₃.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← TauCeti.setIntegral_smul_eq_integral_smul] at hibp
    change ∫ x in Ioo c d, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • u₂ x =
      -∫ x in Ioo c d, (ψ : ℝ → ℝ) x • u₃ x at hibp
    have hibp' : ∫ y in Ioo c d, u₂ y * iteratedDeriv 2 (φ : ℝ → ℝ) y =
        -∫ y in Ioo c d, deriv (φ : ℝ → ℝ) y * u₃ y := by
      have h1 : ∫ y in Ioo c d, u₂ y * iteratedDeriv 2 (φ : ℝ → ℝ) y =
          ∫ x in Ioo c d, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • u₂ x :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [TauCeti.lineDeriv_one, funext hψ_coe, iteratedDeriv_succ,
            iteratedDeriv_one, smul_eq_mul, mul_comm])
      have h2 : ∫ x in Ioo c d, (ψ : ℝ → ℝ) x • u₃ x =
          ∫ y in Ioo c d, deriv (φ : ℝ → ℝ) y * u₃ y :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hψ_coe y, smul_eq_mul])
      rw [h1, hibp, h2]
    have hmain := htest_eq φ; rw [hibp'] at hmain
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← TauCeti.setIntegral_smul_eq_integral_smul]
    change ∫ y in Ioo c d, lineDeriv ℝ (φ : ℝ → ℝ) y 1 • u₃ y =
      -∫ x in Ioo c d, (φ : ℝ → ℝ) x • u₄ x
    have hL : ∫ y in Ioo c d, lineDeriv ℝ (φ : ℝ → ℝ) y 1 • u₃ y =
        ∫ y in Ioo c d, deriv (φ : ℝ → ℝ) y * u₃ y :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [TauCeti.lineDeriv_one, smul_eq_mul])
    have hint_g : IntegrableOn (fun y ↦ g y * (φ : ℝ → ℝ) y) (Ioo c d) volume :=
      (φ.integrable_smul (Lp.locallyIntegrableOn g_i (by norm_num))).integrableOn.congr_fun_ae
        (hg_mem.coeFn_toLp.mono fun y hy ↦ by
          change (φ : ℝ → ℝ) y • g_i y = g y * (φ : ℝ → ℝ) y; rw [hy, smul_eq_mul, mul_comm])
    have hint_u0 : IntegrableOn (fun y ↦ u₀ y * (φ : ℝ → ℝ) y) (Ioo c d) volume :=
      (φ.integrable_smul (Lp.locallyIntegrableOn u₀ (by norm_num))).integrableOn.congr_fun_ae
        (Eventually.of_forall fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
    have hR : ∫ x in Ioo c d, (φ : ℝ → ℝ) x • u₄ x =
        (∫ y in Ioo c d, g y * (φ : ℝ → ℝ) y) - ∫ y in Ioo c d, u₀ y * (φ : ℝ → ℝ) y := by
      rw [← integral_sub hint_g hint_u0]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g_i u₀, hg_mem.coeFn_toLp] with y hsub hgi
      dsimp only [u₄]; rw [hsub, Pi.sub_apply, hgi, smul_eq_mul]; ring
    rw [hL, hR]; linarith
  obtain ⟨U_i, hval_U, hd0, hd1, hd2, hd3, hd4⟩ := wkpLiftFour1D u₀ u₁ u₂ u₃ u₄
    (hasWeakLineDerivOn_wkpIntervalDeriv c d ⌊s⌋₊ 0 (by omega) wc)
    (hasWeakLineDerivOn_wkpIntervalDeriv c d ⌊s⌋₊ 1 (by omega) wc) hw₂₃ hw₃₄
  have htr_U : ∀ j ≤ 3, wkpIntervalTrace hcd 4 j U_i = brokenCellTrace hx j i ut_b := by
    intro j hj3; ext p
    have hdj : wkpIntervalDeriv c d 4 j U_i = wkpIntervalDeriv c d ⌊s⌋₊ j wc := by
      interval_cases j <;> assumption
    have hae1 := wkpIntervalDeriv_ae_eq_wkpIntervalTrace hcd 4 j (by omega) U_i; rw [hdj] at hae1
    refine continuousMap_eq_of_projIcc_ae_eq_local hcd ?_ p
    filter_upwards [hae1.symm.trans (wkpIntervalDeriv_ae_eq_intervalHsTrace hcd hs0
      (add_half_lt_of_le_three hs hj3) (brokenCell hx i ut_b))] with t ht
    rw [brokenCellTrace_def, LinearMap.comp_apply]; exact ht
  refine ⟨U_i, ⟨fun j hj3 ↦ ⟨by interval_cases j <;> assumption, htr_U j hj3⟩, ?_⟩, ?_⟩
  · rw [hd0, hd4]; filter_upwards [Lp.coeFn_sub g_i u₀, hg_mem.coeFn_toLp] with y hsub hgi
    dsimp only [u₄]; rw [hsub, Pi.sub_apply, hgi, add_sub_cancel]
  · intro V ⟨hV_d, _⟩; apply TauCeti.Wkp.ext 4
    have hV0 := (hV_d 0 (by omega)).1
    rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at hV0; rw [hV0, hval_U]

private noncomputable def jetPoly (r : ℕ) (α β : ℝ) : ℝ[X] := (X - C α) ^ r * (X - C β) ^ 4

private lemma jetPoly_props {r : ℕ} (hr : r ≤ 3) (α β : ℝ) :
    jetPoly r α β ∈ degreeLE ℝ 7 ∧
    (∀ j ≤ 3, (Polynomial.derivative^[j] (jetPoly r α β)).eval β = 0) ∧
    (∀ j < r, (Polynomial.derivative^[j] (jetPoly r α β)).eval α = 0) ∧
    (Polynomial.derivative^[r] (jetPoly r α β)).eval α = (Nat.factorial r : ℝ) * (α - β) ^ 4 := by
  refine ⟨mem_degreeLE.mpr (by unfold jetPoly; interval_cases r <;> compute_degree!),
    fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · interval_cases r <;> interval_cases j <;> {
      simp only [jetPoly, Function.iterate_succ', Function.iterate_zero, Function.comp_apply, id_eq,
        derivative_mul, derivative_add, derivative_sub, derivative_pow, derivative_X, derivative_C,
        derivative_one, derivative_zero, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C,
        eval_one, eval_zero]; ring }
  · interval_cases r <;> interval_cases j <;> {
      simp only [jetPoly, Function.iterate_succ', Function.iterate_zero, Function.comp_apply, id_eq,
        derivative_mul, derivative_add, derivative_sub, derivative_pow, derivative_X, derivative_C,
        derivative_one, derivative_zero, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C,
        eval_one, eval_zero]; ring }
  · interval_cases r <;> {
      simp only [jetPoly, Nat.factorial, Nat.cast_one, Nat.cast_ofNat, Function.iterate_succ',
        Function.iterate_zero, Function.comp_apply, id_eq, derivative_mul, derivative_add,
        derivative_sub, derivative_pow, derivative_X, derivative_C, derivative_one, derivative_zero,
        eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one, eval_zero]; ring }

private lemma interface_residual_of_weakSolAt {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {β σ₀ σ₁ : ℝ} {s : ℝ} (hs : 7 / 2 < s)
    (ut_glob : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (ut_b : BrokenHs hx s)
    (hae : (TauCeti.Wkp.value 2 ut_glob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ut_b.1)
    {g : Lp ℝ 2 (volume.restrict (Ioo a b))} (hweak : IsRosenauWeakSolAt hx β σ₀ σ₁ ut_b g)
    (v : BrokenHs hx s) :
    (∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ) else if _ : n.1 < N then
        nodeJump hx 3 n ut_b * nodeAvg hx 0 n v - nodeJump hx 2 n ut_b * nodeAvg hx 1 n v else 0) =
    (nodeAvg hx 3 0 v * nodeJump hx 0 0 ut_b - nodeAvg hx 2 0 v * nodeJump hx 1 0 ut_b +
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 0 ut_b * nodeJump hx 0 0 v) +
        σ₁ / meshSize hx * (nodeJump hx 1 0 ut_b * nodeJump hx 1 0 v))) +
    (nodeAvg hx 3 (Fin.last N) v * nodeJump hx 0 (Fin.last N) ut_b -
      nodeAvg hx 2 (Fin.last N) v * nodeJump hx 1 (Fin.last N) ut_b +
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 (Fin.last N) ut_b * nodeJump hx 0 (Fin.last N) v) +
        σ₁ / meshSize hx * (nodeJump hx 1 (Fin.last N) ut_b * nodeJump hx 1 (Fin.last N) v))) := by
  have hfl3 : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  obtain ⟨hj0_int, _, _, _⟩ :=
    nodeJump_and_avg_of_wkp hx hs (by omega) ut_glob ut_b hae (j := 0) (by omega) (by omega)
  obtain ⟨hj1_int, _, _, _⟩ :=
    nodeJump_and_avg_of_wkp hx hs (by omega) ut_glob ut_b hae (j := 1) (by omega) (by omega)
  let U : (i : Fin N) → TauCeti.Wkp volume ⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ 2 4 :=
    fun i ↦ (cell_wkp4_of_isRosenauWeakSolAt hx hs hweak i).exists.choose
  have hU := fun i ↦ (cell_wkp4_of_isRosenauWeakSolAt hx hs hweak i).exists.choose_spec
  let trL (w : BrokenHs hx s) (j : ℕ) (i : Fin N) : ℝ :=
    brokenCellTrace hx j i w ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
  let trR (w : BrokenHs hx s) (j : ℕ) (i : Fin N) : ℝ :=
    brokenCellTrace hx j i w ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
  have hgv_split : ∫ y in Ioo a b, g y * v.1 y = (∫ y in Ioo a b, ut_b.1 y * v.1 y) +
      ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 4 (U i) y *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 y := by
    have hint_gv : IntegrableOn (fun y ↦ g y * v.1 y) (Ioo a b) volume :=
      ((Lp.memLp g).integrable_mul (Lp.memLp v.1)).congr (ae_of_all _ fun _ ↦ rfl)
    have hint_uv : IntegrableOn (fun y ↦ ut_b.1 y * v.1 y) (Ioo a b) volume :=
      ((Lp.memLp ut_b.1).integrable_mul (Lp.memLp v.1)).congr (ae_of_all _ fun _ ↦ rfl)
    rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
      ← sum_setIntegral_Ioo_eq_biUnion hx hint_gv,
      ← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
      ← sum_setIntegral_Ioo_eq_biUnion hx hint_uv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_d4 : IntegrableOn (fun y ↦ wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 4 (U i) y *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 y)
        (Ioo (x i.castSucc) (x i.succ)) volume :=
      ((Lp.memLp _).integrable_mul (Lp.memLp _)).congr (ae_of_all _ fun _ ↦ rfl)
    rw [← integral_add (hint_uv.mono_set (cell_subset_Ioo hx i)) hint_d4]
    refine integral_congr_ae ?_
    filter_upwards [(hU i).2, brokenCell_value_ae_eq hx i ut_b,
      brokenCell_value_ae_eq hx i v] with y hpde hu hv
    have hu0 : wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 0 (U i) y =
        TauCeti.Wkp.value ⌊s⌋₊ (brokenCell hx i ut_b).1 y := by
      rw [((hU i).1 0 (by omega)).1, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
    change g y * v.1 y = ut_b.1 y * v.1 y + _
    rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hv, ← hpde, hu0, hu, add_mul]
  have hcell_ibp : ∀ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 4 (U i) y *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 y =
      (∫ y in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i ut_b).1 y *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 y) +
      (trR ut_b 3 i * trR v 0 i - trL ut_b 3 i * trL v 0 i) -
      (trR ut_b 2 i * trR v 1 i - trL ut_b 2 i * trL v 1 i) := fun i ↦ by
    have hlt := hx.apply_castSucc_lt_succ i
    rw [mixed_setIntegral_fourthDeriv_mul_eq_ibp hlt (by omega : 2 ≤ ⌊s⌋₊) (U i)
      (brokenCell hx i v).1, ((hU i).1 2 (by omega)).1, ((hU i).1 3 (by omega)).2,
      ((hU i).1 2 (by omega)).2]
    simp only [trL, trR, brokenCellTrace_def, LinearMap.comp_apply,
      intervalHsTrace_of_lt hlt (by omega : 0 < ⌊s⌋₊),
      intervalHsTrace_of_lt hlt (by omega : 1 < ⌊s⌋₊)]
  have hbdry_sum : ∀ j k : ℕ, (∑ i : Fin N, (trR ut_b j i * trR v k i - trL ut_b j i * trL v k i)) =
      (∑ n : Fin (N + 1), nodeAvg hx j n ut_b * nodeJump hx k n v) +
      ∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ)
        else if _ : n.1 < N then nodeJump hx j n ut_b * nodeAvg hx k n v else 0 := fun j k ↦ by
    rw [sum_cell_boundary_eq_jump_avg (trL ut_b j) (trR ut_b j) (trL v k) (trR v k),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn0 : n.1 = 0
    · rw [show n = 0 from Fin.ext hn0, nodeAvg_zero_node, nodeJump_zero_node,
        brokenTraceRight_zero_eq, brokenTraceRight_zero_eq]
      simp only [Fin.val_zero, ↓reduceDIte, add_zero, trL]
    · by_cases hnN : n.1 < N
      · rw [nodeAvg_def hx s j n, nodeJump_def hx s k n, nodeJump_def hx s j n,
          nodeAvg_def hx s k n]
        simp only [hn0, hnN, ↓reduceDIte, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.sub_apply, smul_eq_mul, brokenTraceLeft_apply, brokenTraceRight_apply, trL,
          trR]; ring
      · rw [show n = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := n.2; omega),
          nodeAvg_last_node, nodeJump_last_node, brokenTraceLeft_last_eq, brokenTraceLeft_last_eq]
        simp only [Fin.val_last, NeZero.ne N, lt_self_iff_false, ↓reduceDIte, add_zero, trR]
  have hsum_all : (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 4 (U i) y *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 y) =
      (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i ut_b).1 y *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 y) +
      ((∑ n : Fin (N + 1), nodeAvg hx 3 n ut_b * nodeJump hx 0 n v) +
        ∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ)
          else if _ : n.1 < N then nodeJump hx 3 n ut_b * nodeAvg hx 0 n v else 0) -
      ((∑ n : Fin (N + 1), nodeAvg hx 2 n ut_b * nodeJump hx 1 n v) +
        ∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ)
          else if _ : n.1 < N then nodeJump hx 2 n ut_b * nodeAvg hx 1 n v else 0) :=
    (Finset.sum_congr rfl fun i _ ↦ hcell_ibp i).trans
      (by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hbdry_sum 3 0, hbdry_sum 2 1])
  have hsplit_ends : ∀ F : Fin (N + 1) → ℝ,
      (∀ n : Fin (N + 1), 0 < n.1 → n.1 < N → F n = 0) →
      ∑ n : Fin (N + 1), F n = F 0 + F (Fin.last N) := fun F hF ↦ by
    rw [Fin.sum_univ_succ, add_right_inj]
    refine (Finset.sum_eq_single ⟨N - 1, by have := NeZero.pos N; omega⟩ (fun m _ hne ↦ ?_)
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans
      (congrArg F (Fin.ext (by simp; have := NeZero.pos N; omega)))
    have hm_ne : m.1 ≠ N - 1 := fun h ↦ hne (Fin.ext h)
    exact hF m.succ (Nat.succ_pos m.1) (by simp; have := m.2; omega)
  have hwk_v := (isRosenauWeakSolAt_iff hx β σ₀ σ₁ ut_b g).mp hweak v
  rw [hgv_split, hsum_all, rosenauBilinear_apply] at hwk_v
  simp only [Finset.sum_add_distrib] at hwk_v
  rw [hsplit_ends (fun n ↦ nodeAvg hx 3 n v * nodeJump hx 0 n ut_b)
      (fun n hn0 hnN ↦ by rw [hj0_int n hn0 hnN, mul_zero]),
    hsplit_ends (fun n ↦ nodeAvg hx 2 n v * nodeJump hx 1 n ut_b)
      (fun n hn0 hnN ↦ by rw [hj1_int n hn0 hnN, mul_zero]),
    hsplit_ends (fun n ↦ σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n ut_b * nodeJump hx 0 n v))
      (fun n hn0 hnN ↦ by rw [hj0_int n hn0 hnN, zero_mul, mul_zero]),
    hsplit_ends (fun n ↦ σ₁ / meshSize hx * (nodeJump hx 1 n ut_b * nodeJump hx 1 n v))
      (fun n hn0 hnN ↦ by rw [hj1_int n hn0 hnN, zero_mul, mul_zero])] at hwk_v
  have hint_sub : (∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ) else if _ : n.1 < N then
      nodeJump hx 3 n ut_b * nodeAvg hx 0 n v - nodeJump hx 2 n ut_b * nodeAvg hx 1 n v else 0) =
      (∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ)
        else if _ : n.1 < N then nodeJump hx 3 n ut_b * nodeAvg hx 0 n v else 0) -
      ∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ)
        else if _ : n.1 < N then nodeJump hx 2 n ut_b * nodeAvg hx 1 n v else 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_; split_ifs <;> ring
  rw [hint_sub]; linarith

private lemma hasWeakLineDerivOn_assembleCellLp {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    (F D : (i : Fin N) → Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ))))
    (tr : (i : Fin N) → C(Icc (x i.castSucc) (x i.succ), ℝ))
    (hF_tr : ∀ i : Fin N, (F i : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      fun y ↦ tr i (projIcc (x i.castSucc) (x i.succ) (hx.apply_castSucc_lt_succ i).le y))
    (hwk : ∀ i : Fin N,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ (F i) (D i) 1)
    (hjump : ∀ (n : Fin (N + 1)) (_ : 0 < n.1) (hnN : n.1 < N),
      tr ⟨n.1 - 1, by omega⟩ ⟨x (⟨n.1 - 1, by omega⟩ : Fin N).succ,
        right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩ =
      tr ⟨n.1, hnN⟩ ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc,
        left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (assembleCellLp hx F) (assembleCellLp hx D) 1 := by
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    Lp.locallyIntegrableOn _ (by norm_num), Lp.locallyIntegrableOn _ (by norm_num), fun φ ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← TauCeti.setIntegral_smul_eq_integral_smul]
  change ∫ y in Ioo a b, lineDeriv ℝ (φ : ℝ → ℝ) y 1 • assembleCellLp hx F y =
    -∫ y in Ioo a b, (φ : ℝ → ℝ) y • assembleCellLp hx D y
  have hint_L : IntegrableOn (fun y ↦ lineDeriv ℝ (φ : ℝ → ℝ) y 1 • assembleCellLp hx F y)
      (Ioo a b) volume :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (Lp.locallyIntegrableOn _ (by norm_num)) φ 1).integrableOn
  have hint_R : IntegrableOn (fun y ↦ (φ : ℝ → ℝ) y • assembleCellLp hx D y) (Ioo a b) volume :=
    (φ.integrable_smul (Lp.locallyIntegrableOn _ (by norm_num))).integrableOn
  rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
    ← sum_setIntegral_Ioo_eq_biUnion hx hint_L,
    ← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
    ← sum_setIntegral_Ioo_eq_biUnion hx hint_R]
  let pL (i : Fin N) : ℝ := (φ : ℝ → ℝ) (x i.castSucc)
  let pR (i : Fin N) : ℝ := (φ : ℝ → ℝ) (x i.succ)
  let qL (i : Fin N) : ℝ := tr i ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
  let qR (i : Fin N) : ℝ := tr i ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
  have hcell : ∀ i : Fin N,
      ∫ y in Ioo (x i.castSucc) (x i.succ), lineDeriv ℝ (φ : ℝ → ℝ) y 1 • assembleCellLp hx F y =
        (pR i * qR i - pL i * qL i) -
          ∫ y in Ioo (x i.castSucc) (x i.succ), (φ : ℝ → ℝ) y • assembleCellLp hx D y := fun i ↦ by
    have hlt := hx.apply_castSucc_lt_succ i
    let vi : ℝ → ℝ := fun y ↦ tr i (projIcc (x i.castSucc) (x i.succ) hlt.le y)
    have hvi : ContinuousOn vi (Icc (x i.castSucc) (x i.succ)) :=
      ((tr i).continuous.comp continuous_projIcc).continuousOn
    have hibp := (hwk i).integral_deriv_smul_eq_sub ((Lp.memLp (D i)).integrable one_le_two)
      hvi (hF_tr i) hlt.le hφ1
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
    have hL : ∫ y in Ioo (x i.castSucc) (x i.succ),
        lineDeriv ℝ (φ : ℝ → ℝ) y 1 • assembleCellLp hx F y =
        ∫ y in Ioo (x i.castSucc) (x i.succ), deriv (φ : ℝ → ℝ) y • vi y :=
      integral_congr_ae (((assembleCellLp_ae_eq_cell hx F i).trans (hF_tr i)).mono fun y hy ↦ by
        dsimp only; rw [TauCeti.lineDeriv_one, hy])
    have hR : ∫ y in Ioo (x i.castSucc) (x i.succ), (φ : ℝ → ℝ) y • assembleCellLp hx D y =
        ∫ y in Ioo (x i.castSucc) (x i.succ), (φ : ℝ → ℝ) y • D i y :=
      integral_congr_ae ((assembleCellLp_ae_eq_cell hx D i).mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hL, hR, hibp]; simp only [vi, pL, pR, qL, qR, smul_eq_mul,
      projIcc_of_mem hlt.le (left_mem_Icc.mpr hlt.le),
      projIcc_of_mem hlt.le (right_mem_Icc.mpr hlt.le)]
  have hbdry0 : ∑ i : Fin N, (pR i * qR i - pL i * qL i) = 0 := by
    rw [sum_cell_boundary_eq_jump_avg pL pR qL qR]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    split_ifs with hn0 hnN
    · have h0_cs : (⟨0, NeZero.pos N⟩ : Fin N).castSucc = 0 := Fin.ext rfl
      have ha0 : (φ : ℝ → ℝ) (x (⟨0, NeZero.pos N⟩ : Fin N).castSucc) = 0 := by
        rw [h0_cs, hx.isIntervalSubdivision.apply_zero]
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ (φ.tsupport_subset hmem).1.ne rfl
      dsimp only [pL]; rw [ha0, zero_mul]
    · have hp : pR ⟨n.1 - 1, by omega⟩ = pL ⟨n.1, hnN⟩ :=
        congrArg (φ : ℝ → ℝ) (congrArg x (Fin.ext (by simp; omega)))
      have hq : qR ⟨n.1 - 1, by omega⟩ = qL ⟨n.1, hnN⟩ := hjump n (Nat.pos_of_ne_zero hn0) hnN
      rw [hp, hq]; ring
    · have hlast : (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ = Fin.last N :=
        Fin.ext (by simp; have := NeZero.pos N; omega)
      have hb0 : (φ : ℝ → ℝ) (x (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ) = 0 := by
        rw [hlast, hx.isIntervalSubdivision.apply_last]
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ (φ.tsupport_subset hmem).2.ne' rfl
      dsimp only [pR]; rw [hb0, zero_mul]
  exact (Finset.sum_congr rfl fun i _ ↦ hcell i).trans
    (by rw [Finset.sum_sub_distrib, hbdry0, zero_sub])

/-- Converse consistency of the DG weak formulation (`7 / 2 < s`): any `ut_b ∈ BrokenHs hx s`
agreeing a.e. with `ut_glob ∈ W^{2, 2}(a, b)` and solving `IsRosenauWeakSolAt hx β σ₀ σ₁ ut_b g`
has vanishing interior jumps `[ut''] = [ut'''] = 0`, vanishing boundary traces at `{a, b}`, and
lifts to a unique clamped `U ∈ W^{4, 2}(a, b)` solving `U + U'''' = g` a.e. on `(a, b)`. -/
theorem classical_rosenau_of_weakFormulation {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} (hs : 7 / 2 < s)
    (ut_glob : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (ut_b : BrokenHs hx s)
    (hae : (TauCeti.Wkp.value 2 ut_glob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ut_b.1)
    {g : Lp ℝ 2 (volume.restrict (Ioo a b))} (hweak : IsRosenauWeakSolAt hx β σ₀ σ₁ ut_b g) :
    let hab := hx.lt_of_pos (NeZero.pos N)
    (∀ n : Fin (N + 1), 0 < n.1 → n.1 < N → nodeJump hx 2 n ut_b = 0 ∧ nodeJump hx 3 n ut_b = 0) ∧
    (nodeJump hx 0 0 ut_b = 0 ∧ nodeJump hx 0 (Fin.last N) ut_b = 0 ∧
      nodeJump hx 1 0 ut_b = 0 ∧ nodeJump hx 1 (Fin.last N) ut_b = 0) ∧
    ∃! U : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4,
      TauCeti.Wkp.value 4 U = ut_b.1 ∧
      wkpIntervalTrace hab 4 0 U ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 0 U ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 1 U ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 1 U ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
      (fun y ↦ wkpIntervalDeriv a b 4 0 U y + wkpIntervalDeriv a b 4 4 U y)
        =ᵐ[volume.restrict (Ioo a b)] g := by
  intro hab
  have hs0 : 0 ≤ s := by linarith
  have h0N : 0 < N := NeZero.pos N
  have hres := interface_residual_of_weakSolAt hx hs ut_glob ut_b hae hweak
  have cancel_jet : ∀ (r : ℕ) {δ z : ℝ}, δ ≠ 0 →
      ((Nat.factorial r : ℝ) * δ ^ 4) * z = 0 → z = 0 := fun r _ _ hδ hz ↦
    (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) (pow_ne_zero 4 hδ))
  let mkSingle (i : Fin N) (Q : degreeLE ℝ 7) : BrokenHs hx s :=
    (brokenPolyOfTuple hx s 7 fun m ↦ if m = i then Q else 0).1
  have htr_single : ∀ (i m : Fin N) (Q : degreeLE ℝ 7) (j : ℕ), j ≤ 3 →
      ∀ p : Icc (x m.castSucc) (x m.succ), brokenCellTrace hx j m (mkSingle i Q) p =
        if m = i then (Polynomial.derivative^[j] Q.1).eval p.1 else 0 := fun i m Q j hj3 p ↦ by
    rw [brokenCellTrace_brokenPolyOfTuple hx hs0 (add_half_lt_of_le_three hs hj3) _ m p]
    split_ifs <;> simp
  have hL_zero_of_succ : ∀ (i : Fin N) (Q : degreeLE ℝ 7),
      (∀ j ≤ 3, (Polynomial.derivative^[j] Q.1).eval (x i.succ) = 0) →
      (∀ j ≤ 3, ∀ (n : Fin (N + 1)) (hn0 : 0 < n.1),
        brokenTraceLeft hx j n hn0 (mkSingle i Q) = 0) ∧
      (∀ j ≤ 3, ∀ (n : Fin (N + 1)) (hnN : n.1 < N),
        brokenTraceRight hx j n hnN (mkSingle i Q) =
          if n = i.castSucc then (Polynomial.derivative^[j] Q.1).eval (x i.castSucc) else 0) ∧
      (∀ j ≤ 3, ∀ n : Fin (N + 1), n.1 ≠ 0 → n.1 < N → nodeAvg hx j n (mkSingle i Q) =
        if n = i.castSucc then 1 / 2 * (Polynomial.derivative^[j] Q.1).eval (x i.castSucc)
        else 0) := by
    intro i Q hQ
    have hL : ∀ j ≤ 3, ∀ (n : Fin (N + 1)) (hn0 : 0 < n.1),
        brokenTraceLeft hx j n hn0 (mkSingle i Q) = 0 := fun j hj3 n hn0 ↦ by
      rw [brokenTraceLeft_apply, htr_single i _ Q j hj3]
      split_ifs with h; · cases h; exact hQ j hj3
      · rfl
    have hR : ∀ j ≤ 3, ∀ (n : Fin (N + 1)) (hnN : n.1 < N),
        brokenTraceRight hx j n hnN (mkSingle i Q) =
          if n = i.castSucc then (Polynomial.derivative^[j] Q.1).eval (x i.castSucc) else 0 :=
      fun j hj3 n hnN ↦ by
        rw [brokenTraceRight_apply, htr_single i _ Q j hj3]
        have heq : (⟨n.1, hnN⟩ = i) ↔ (n = i.castSucc) := ⟨fun h ↦ by cases h; rfl,
          fun h ↦ Fin.ext (by have := congrArg Fin.val h; simpa using this)⟩
        by_cases hn : n = i.castSucc; · subst hn; simp
        · simp [mt heq.mp hn, hn]
    refine ⟨hL, hR, fun j hj3 n hn0 hnN ↦ ?_⟩
    rw [nodeAvg_def]
    simp only [hn0, hnN, ↓reduceDIte, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      hL j hj3, hR j hj3]; split_ifs <;> ring
  -- Step 1: Left endpoint `n = 0` (`i₀ = 0`)
  let i₀ : Fin N := ⟨0, h0N⟩
  have hlen0 : x i₀.castSucc - x i₀.succ ≠ 0 := (sub_lt_zero.mpr (hx.apply_castSucc_lt_succ i₀)).ne
  have hres_left : ∀ r ≤ 3,
      let ev := fun j ↦ (Polynomial.derivative^[j] (jetPoly r (x i₀.castSucc) (x i₀.succ))).eval
        (x i₀.castSucc)
      0 = ev 3 * nodeJump hx 0 0 ut_b - ev 2 * nodeJump hx 1 0 ut_b +
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 0 ut_b * (-ev 0)) +
          σ₁ / meshSize hx * (nodeJump hx 1 0 ut_b * (-ev 1))) := by
    intro r hr; dsimp only
    obtain ⟨hd, hβ, _, _⟩ := jetPoly_props hr (x i₀.castSucc) (x i₀.succ)
    let Q : degreeLE ℝ 7 := ⟨_, hd⟩
    obtain ⟨hL0, hR_eq, havg_int⟩ := hL_zero_of_succ i₀ Q hβ
    have hv := hres (mkSingle i₀ Q)
    have hsum0 : (∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ) else if _ : n.1 < N then
        nodeJump hx 3 n ut_b * nodeAvg hx 0 n (mkSingle i₀ Q) -
          nodeJump hx 2 n ut_b * nodeAvg hx 1 n (mkSingle i₀ Q) else 0) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        split_ifs with hn0 hnN; · rfl
        · have hn_ne : n ≠ i₀.castSucc := fun h ↦ hn0 (by simp [h, i₀])
          rw [havg_int 0 (by omega) n hn0 hnN, havg_int 1 (by omega) n hn0 hnN]; simp [hn_ne]
        · rfl
    have h0_eq : ∀ j ≤ 3, nodeAvg hx j 0 (mkSingle i₀ Q) =
        (Polynomial.derivative^[j] Q.1).eval (x i₀.castSucc) ∧
        nodeJump hx j 0 (mkSingle i₀ Q) = -(Polynomial.derivative^[j] Q.1).eval (x i₀.castSucc) :=
      fun j hj3 ↦ by
        rw [nodeAvg_zero_node, nodeJump_zero_node, hR_eq j hj3 0 h0N]
        have h0c : (0 : Fin (N + 1)) = i₀.castSucc := Fin.ext rfl; simp [h0c]
    have hN_eq : ∀ j ≤ 3, nodeAvg hx j (Fin.last N) (mkSingle i₀ Q) = 0 ∧
        nodeJump hx j (Fin.last N) (mkSingle i₀ Q) = 0 := fun j hj3 ↦ by
      rw [nodeAvg_last_node, nodeJump_last_node, hL0 j hj3 (Fin.last N) h0N]; exact ⟨rfl, rfl⟩
    rw [hsum0, (h0_eq 3 (by omega)).1, (h0_eq 2 (by omega)).1, (h0_eq 0 (by omega)).2,
      (h0_eq 1 (by omega)).2, (hN_eq 3 (by omega)).1, (hN_eq 2 (by omega)).1,
      (hN_eq 0 (by omega)).2, (hN_eq 1 (by omega)).2] at hv; linarith
  have hj0_0 : nodeJump hx 0 0 ut_b = 0 := by
    obtain ⟨_, _, hα_lt, hα_eq⟩ := jetPoly_props (r := 3) (by omega) (x i₀.castSucc) (x i₀.succ)
    have h3 := hres_left 3 (by omega); dsimp only at h3
    rw [hα_eq, hα_lt 2 (by omega), hα_lt 1 (by omega), hα_lt 0 (by omega)] at h3
    exact cancel_jet 3 hlen0 (h3.trans (by ring)).symm
  have hj1_0 : nodeJump hx 1 0 ut_b = 0 := by
    obtain ⟨_, _, hα_lt, hα_eq⟩ := jetPoly_props (r := 2) (by omega) (x i₀.castSucc) (x i₀.succ)
    have h2 := hres_left 2 (by omega); dsimp only at h2
    rw [hj0_0, hα_eq, hα_lt 1 (by omega), hα_lt 0 (by omega)] at h2
    exact cancel_jet 2 hlen0 (neg_eq_zero.mp (h2.trans (by ring)).symm)
  -- Step 2: Right endpoint `n = Fin.last N` (`iN = N - 1`)
  let iN : Fin N := ⟨N - 1, Nat.sub_lt h0N Nat.one_pos⟩
  have hlenN : x iN.succ - x iN.castSucc ≠ 0 := (sub_pos.mpr (hx.apply_castSucc_lt_succ iN)).ne'
  have hres_right : ∀ r ≤ 3,
      let ev := fun j ↦ (Polynomial.derivative^[j] (jetPoly r (x iN.succ) (x iN.castSucc))).eval
        (x iN.succ)
      0 = ev 3 * nodeJump hx 0 (Fin.last N) ut_b - ev 2 * nodeJump hx 1 (Fin.last N) ut_b +
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 (Fin.last N) ut_b * ev 0) +
          σ₁ / meshSize hx * (nodeJump hx 1 (Fin.last N) ut_b * ev 1)) := by
    intro r hr; dsimp only
    obtain ⟨hd, hβ, _, _⟩ := jetPoly_props hr (x iN.succ) (x iN.castSucc)
    let Q : degreeLE ℝ 7 := ⟨_, hd⟩
    have hv := hres (mkSingle iN Q)
    have hsum0 : (∑ n : Fin (N + 1), if _ : n.1 = 0 then (0 : ℝ) else if _ : n.1 < N then
        nodeJump hx 3 n ut_b * nodeAvg hx 0 n (mkSingle iN Q) -
          nodeJump hx 2 n ut_b * nodeAvg hx 1 n (mkSingle iN Q) else 0) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        split_ifs with hn0 hnN; · rfl
        · have hL_ne : (⟨n.1 - 1, by omega⟩ : Fin N) ≠ iN := fun h ↦ by
            have := congrArg Fin.val h; dsimp [iN] at this; omega
          rw [nodeAvg_def, nodeAvg_def]
          simp only [hn0, hnN, ↓reduceDIte, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
            brokenTraceLeft_apply, brokenTraceRight_apply, htr_single iN _ Q 0 (by omega),
            htr_single iN _ Q 1 (by omega), hL_ne, ↓reduceIte]
          by_cases hR : (⟨n.1, hnN⟩ : Fin N) = iN
          · simp only [hR, ↓reduceIte]; dsimp only [Q]
            rw [hβ 0 (by omega), hβ 1 (by omega)]; ring
          · simp [hR]
        · rfl
    have hN_eq : ∀ j ≤ 3, nodeAvg hx j (Fin.last N) (mkSingle iN Q) =
        (Polynomial.derivative^[j] Q.1).eval (x iN.succ) ∧
        nodeJump hx j (Fin.last N) (mkSingle iN Q) =
        (Polynomial.derivative^[j] Q.1).eval (x iN.succ) := fun j hj3 ↦ by
      rw [nodeAvg_last_node, nodeJump_last_node, brokenTraceLeft_last_eq, htr_single iN iN Q j hj3]
      simp only [↓reduceIte]; exact ⟨rfl, rfl⟩
    rw [hsum0, hj0_0, hj1_0, (hN_eq 3 (by omega)).1, (hN_eq 2 (by omega)).1,
      (hN_eq 0 (by omega)).2, (hN_eq 1 (by omega)).2] at hv; linarith
  have hj0_N : nodeJump hx 0 (Fin.last N) ut_b = 0 := by
    obtain ⟨_, _, hα_lt, hα_eq⟩ := jetPoly_props (r := 3) (by omega) (x iN.succ) (x iN.castSucc)
    have h3 := hres_right 3 (by omega); dsimp only at h3
    rw [hα_eq, hα_lt 2 (by omega), hα_lt 1 (by omega), hα_lt 0 (by omega)] at h3
    exact cancel_jet 3 hlenN (h3.trans (by ring)).symm
  have hj1_N : nodeJump hx 1 (Fin.last N) ut_b = 0 := by
    obtain ⟨_, _, hα_lt, hα_eq⟩ := jetPoly_props (r := 2) (by omega) (x iN.succ) (x iN.castSucc)
    have h2 := hres_right 2 (by omega); dsimp only at h2
    rw [hj0_N, hα_eq, hα_lt 1 (by omega), hα_lt 0 (by omega)] at h2
    exact cancel_jet 2 hlenN (neg_eq_zero.mp (h2.trans (by ring)).symm)
  -- Step 3: Interior jumps `[ut''(x_k)] = 0` and `[ut'''(x_k)] = 0` for `0 < k < N`
  have hint_jumps : ∀ k : Fin (N + 1), 0 < k.1 → k.1 < N →
      nodeJump hx 2 k ut_b = 0 ∧ nodeJump hx 3 k ut_b = 0 := fun k hk0 hkN ↦ by
    let ik : Fin N := ⟨k.1, hkN⟩
    have hik_cs : ik.castSucc = k := Fin.ext rfl
    have hlenk : x ik.castSucc - x ik.succ ≠ 0 :=
      (sub_lt_zero.mpr (hx.apply_castSucc_lt_succ ik)).ne
    have hres_int : ∀ r ≤ 3,
        let ev := fun j ↦ (Polynomial.derivative^[j] (jetPoly r (x ik.castSucc) (x ik.succ))).eval
          (x ik.castSucc)
        nodeJump hx 3 k ut_b * (1 / 2 * ev 0) - nodeJump hx 2 k ut_b * (1 / 2 * ev 1) = 0 := by
      intro r hr; dsimp only
      obtain ⟨hd, hβ, _, _⟩ := jetPoly_props hr (x ik.castSucc) (x ik.succ)
      let Q : degreeLE ℝ 7 := ⟨_, hd⟩
      obtain ⟨_, _, havg_int⟩ := hL_zero_of_succ ik Q hβ
      have hv := hres (mkSingle ik Q)
      rw [hj0_0, hj1_0, hj0_N, hj1_N] at hv
      simp only [mul_zero, zero_mul, add_zero, sub_zero] at hv
      rw [Finset.sum_eq_single k (fun n _ hnk ↦ by
          split_ifs with hn0 hnN; · rfl
          · have hn_ne : n ≠ ik.castSucc := fun h ↦ hnk (h.trans hik_cs)
            rw [havg_int 0 (by omega) n hn0 hnN, havg_int 1 (by omega) n hn0 hnN]; simp [hn_ne]
          · rfl)
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))] at hv
      simp only [hk0.ne', hkN, ↓reduceDIte] at hv
      rw [havg_int 0 (by omega) k hk0.ne' hkN, havg_int 1 (by omega) k hk0.ne' hkN] at hv
      simpa only [hik_cs.symm, ↓reduceIte] using hv
    have hj2_k : nodeJump hx 2 k ut_b = 0 := by
      obtain ⟨_, _, hα_lt, hα_eq⟩ := jetPoly_props (r := 1) (by omega) (x ik.castSucc) (x ik.succ)
      have h1 := hres_int 1 (by omega); dsimp only at h1; rw [hα_eq, hα_lt 0 (by omega)] at h1
      exact cancel_jet 1 hlenk ((mul_eq_zero.mp ((by ring :
        (-1 / 2 : ℝ) * (((Nat.factorial 1 : ℝ) * (x ik.castSucc - x ik.succ) ^ 4) *
          nodeJump hx 2 k ut_b) = _).trans h1)).resolve_left (by norm_num))
    have hj3_k : nodeJump hx 3 k ut_b = 0 := by
      obtain ⟨_, _, _, hα_eq⟩ := jetPoly_props (r := 0) (by omega) (x ik.castSucc) (x ik.succ)
      have h0 := hres_int 0 (by omega); dsimp only at h0; rw [hj2_k, hα_eq] at h0
      exact cancel_jet 0 hlenk ((mul_eq_zero.mp ((by ring :
        (1 / 2 : ℝ) * (((Nat.factorial 0 : ℝ) * (x ik.castSucc - x ik.succ) ^ 4) *
          nodeJump hx 3 k ut_b) = _).trans h0)).resolve_left (by norm_num))
    exact ⟨hj2_k, hj3_k⟩
  -- Step 4: Global `W^{4, 2}(a, b)` patching
  obtain ⟨hj0_int, _, _, _⟩ :=
    nodeJump_and_avg_of_wkp hx hs (by omega) ut_glob ut_b hae (j := 0) (by omega) (by omega)
  obtain ⟨hj1_int, _, _, _⟩ :=
    nodeJump_and_avg_of_wkp hx hs (by omega) ut_glob ut_b hae (j := 1) (by omega) (by omega)
  let Ucell : (i : Fin N) → TauCeti.Wkp volume ⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ 2 4 :=
    fun i ↦ (cell_wkp4_of_isRosenauWeakSolAt hx hs hweak i).exists.choose
  have hUcell := fun i ↦ (cell_wkp4_of_isRosenauWeakSolAt hx hs hweak i).exists.choose_spec
  let D (j : ℕ) : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    assembleCellLp hx fun i ↦ wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 j (Ucell i)
  have hwk_D : ∀ j ≤ 3, TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (D j) (D (j + 1)) 1 := fun j hj3 ↦ by
    have hj_all : ∀ n : Fin (N + 1), 0 < n.1 → n.1 < N → nodeJump hx j n ut_b = 0 :=
      fun n hn0 hnN ↦ by
        interval_cases j
        · exact hj0_int n hn0 hnN
        · exact hj1_int n hn0 hnN
        · exact (hint_jumps n hn0 hnN).1
        · exact (hint_jumps n hn0 hnN).2
    refine hasWeakLineDerivOn_assembleCellLp hx _ _ (fun i ↦ brokenCellTrace hx j i ut_b)
      (fun i ↦ ?_) (fun i ↦ hasWeakLineDerivOn_wkpIntervalDeriv _ _ 4 j (by omega) (Ucell i))
      (fun n hn0 hnN ↦ ?_)
    · have hae_c := wkpIntervalDeriv_ae_eq_wkpIntervalTrace (hx.apply_castSucc_lt_succ i)
        4 j (by omega) (Ucell i)
      rwa [((hUcell i).1 j hj3).2] at hae_c
    · have hjmp := hj_all n hn0 hnN; rw [nodeJump_def] at hjmp
      simpa only [hn0.ne', hnN, ↓reduceDIte, LinearMap.sub_apply, brokenTraceLeft_apply,
        brokenTraceRight_apply, sub_eq_zero] using hjmp
  obtain ⟨U_glob, hval_glob, hd0_g, _, _, _, hd4_g⟩ := wkpLiftFour1D (D 0) (D 1) (D 2) (D 3) (D 4)
    (hwk_D 0 (by omega)) (hwk_D 1 (by omega)) (hwk_D 2 (by omega)) (hwk_D 3 (by omega))
  have hD0_eq : D 0 = ut_b.1 := by
    apply Lp.ext; refine brokenHs_ae_eq_of_cells hx fun i ↦ ?_
    refine (assembleCellLp_ae_eq_cell hx _ i).trans ?_
    rw [((hUcell i).1 0 (by omega)).1, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
    exact brokenCell_value_ae_eq hx i ut_b
  rw [hD0_eq] at hval_glob hd0_g
  have hae_glob : (TauCeti.Wkp.value 4 U_glob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ut_b.1 :=
    hval_glob ▸ EventuallyEq.rfl
  obtain ⟨_, htr0_a, htr0_b, _⟩ :=
    nodeJump_and_avg_of_wkp hx hs le_rfl U_glob ut_b hae_glob (j := 0) (by omega) (by omega)
  obtain ⟨_, htr1_a, htr1_b, _⟩ :=
    nodeJump_and_avg_of_wkp hx hs le_rfl U_glob ut_b hae_glob (j := 1) (by omega) (by omega)
  have hpde_glob : (fun y ↦ wkpIntervalDeriv a b 4 0 U_glob y +
      wkpIntervalDeriv a b 4 4 U_glob y) =ᵐ[volume.restrict (Ioo a b)] g := by
    rw [hd0_g, hd4_g]; refine brokenHs_ae_eq_of_cells hx fun i ↦ ?_
    filter_upwards [(brokenCell_value_ae_eq hx i ut_b).symm, assembleCellLp_ae_eq_cell hx _ i,
      (hUcell i).2] with y hu0 hd4 hpde
    have hu0' : ut_b.1 y = wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 0 (Ucell i) y := by
      rw [hu0, ((hUcell i).1 0 (by omega)).1, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
    change ut_b.1 y + D 4 y = g y; rw [hu0', hd4, hpde]
  refine ⟨hint_jumps, ⟨hj0_0, hj0_N, hj1_0, hj1_N⟩, U_glob,
    ⟨hval_glob, by linarith [htr0_a, hj0_0], by linarith [htr0_b, hj0_N],
      by linarith [htr1_a, hj1_0], by linarith [htr1_b, hj1_N], hpde_glob⟩,
    fun V ⟨hV, _⟩ ↦ TauCeti.Wkp.ext 4 (hV.trans hval_glob.symm)⟩

/-- Two-way characterization of fixed-time DG weak solutions (`7 / 2 < s`). -/
theorem isRosenauWeakSolAt_iff_exists_clamped_wkp4 {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (hs : 7 / 2 < s) (ut_b : BrokenHs hx s) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    let hab := hx.lt_of_pos (NeZero.pos N)
    ((∃ ut_glob : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
        (TauCeti.Wkp.value 2 ut_glob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ut_b.1) ∧
      IsRosenauWeakSolAt hx β σ₀ σ₁ ut_b g) ↔
    ∃ U : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4,
      (TauCeti.Wkp.value 4 U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ut_b.1 ∧
      wkpIntervalTrace hab 4 0 U ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 0 U ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 1 U ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      wkpIntervalTrace hab 4 1 U ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
      (fun y ↦ wkpIntervalDeriv a b 4 0 U y + wkpIntervalDeriv a b 4 4 U y)
        =ᵐ[volume.restrict (Ioo a b)] g := by
  intro hab; constructor
  · rintro ⟨⟨ut_glob, hae⟩, hweak⟩
    obtain ⟨_, _, U, ⟨hval, ha0, hb0, ha1, hb1, hpde⟩, _⟩ :=
      classical_rosenau_of_weakFormulation hx β σ₀ σ₁ hs ut_glob ut_b hae hweak
    exact ⟨U, hval ▸ EventuallyEq.rfl, ha0, hb0, ha1, hb1, hpde⟩
  · rintro ⟨U, hae, ha0, hb0, ha1, hb1, hpde⟩
    refine ⟨⟨TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 U), ?_⟩,
      weakFormulation_of_wkp4 hx β σ₀ σ₁ hs U ut_b hae ha0 hb0 ha1 hb1 hpde⟩
    rwa [← TauCeti.Wkp.value_succ, ← TauCeti.Wkp.value_succ]

/-! ### 5. Time-Integrated Boundary Recovery and Unclamped Counterexample -/

private lemma const_on_Icc_of_deriv_zero {T : ℝ} {φ φ' : ℝ → ℝ}
    (hd : ∀ τ ∈ Icc 0 T, HasDerivWithinAt φ (φ' τ) (Icc 0 T) τ)
    (hz : ∀ τ ∈ Ioc 0 T, φ' τ = 0) {t : ℝ} (ht : t ∈ Icc 0 T) : φ t = φ 0 := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rfl
  · have hcont : ContinuousOn φ (Icc 0 t) := fun τ hτ ↦
      (hd τ ⟨hτ.1, hτ.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos hcont fun τ hτ ↦
      (hd τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
    rw [hz c ⟨hc.1, hc.2.le.trans ht.2⟩, sub_zero, eq_comm, div_eq_zero_iff] at hslope
    exact sub_eq_zero.mp (hslope.resolve_right ht_pos.ne')

/-- Recovery of homogeneous clamped boundary conditions `(1.3)` on `[0, T]` from `IsRosenauWeakSol`
when `ut(t) ∈ H^2(a, b) ∩ BrokenHs hx s` (`7 / 2 < s`) and `u₀` is clamped. -/
theorem classical_bc_of_weakSol_clamped_init {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {β σ₀ σ₁ T : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {s : ℝ} (hs : 7 / 2 < s) {u ut : ℝ → BrokenHs hx s}
    {u₀ : BrokenHs hx s} (hsol : IsRosenauWeakSol hx β σ₀ σ₁ T hf u ut u₀)
    (hut_reg : ∀ t ∈ Ioc 0 T, ∃ ut_glob : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      (TauCeti.Wkp.value 2 ut_glob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (ut t).1)
    (hu0_a0 : brokenTraceRight hx 0 0 (NeZero.pos N) u₀ = 0)
    (hu0_b0 : brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u₀ = 0)
    (hu0_a1 : brokenTraceRight hx 1 0 (NeZero.pos N) u₀ = 0)
    (hu0_b1 : brokenTraceLeft hx 1 (Fin.last N) (NeZero.pos N) u₀ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    brokenTraceRight hx 0 0 (NeZero.pos N) (u t) = 0 ∧
    brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) (u t) = 0 ∧
    brokenTraceRight hx 1 0 (NeZero.pos N) (u t) = 0 ∧
    brokenTraceLeft hx 1 (Fin.last N) (NeZero.pos N) (u t) = 0 := by
  have hfl3 : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  obtain ⟨hu_init, hu_dt, hu_wk⟩ := (isRosenauWeakSol_iff hx β σ₀ σ₁ T hf u ut u₀).mp hsol
  have htr_dt : ∀ (i : Fin N) (j : ℕ), j ≤ 1 → ∀ (p : Icc (x i.castSucc) (x i.succ))
      (τ : ℝ), τ ∈ Icc 0 T → HasDerivWithinAt (fun r ↦ brokenCellTrace hx j i (u r) p)
        (brokenCellTrace hx j i (ut τ) p) (Icc 0 T) τ := fun i j hj1 p τ hτ ↦ by
    have hlt := hx.apply_castSucc_lt_succ i
    let L : TauCeti.Wkp volume ⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ 2 ⌊s⌋₊ →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ p).comp (wkpIntervalTrace hlt ⌊s⌋₊ j)
    have hfun : ∀ w : BrokenHs hx s, brokenCellTrace hx j i w p = L (brokenCell hx i w).1 :=
      fun w ↦ by rw [brokenCellTrace_def, LinearMap.comp_apply,
        intervalHsTrace_of_lt hlt (by omega)]; rfl
    simp_rw [hfun]; exact L.hasFDerivAt.comp_hasDerivWithinAt τ (hu_dt i τ hτ)
  have hut_bc : ∀ τ ∈ Ioc 0 T,
      nodeJump hx 0 0 (ut τ) = 0 ∧ nodeJump hx 0 (Fin.last N) (ut τ) = 0 ∧
      nodeJump hx 1 0 (ut τ) = 0 ∧ nodeJump hx 1 (Fin.last N) (ut τ) = 0 := fun τ hτ ↦ by
    obtain ⟨ut_g, hae_g⟩ := hut_reg τ hτ
    exact (classical_rosenau_of_weakFormulation hx β σ₀ σ₁ hs ut_g (ut τ) hae_g (hu_wk τ hτ)).2.1
  have hR_eq : ∀ j ≤ 1, brokenTraceRight hx j 0 (NeZero.pos N) (u t) =
      brokenTraceRight hx j 0 (NeZero.pos N) u₀ := fun j hj1 ↦ by
    rw [← hu_init]; simp_rw [brokenTraceRight_zero_eq]
    refine const_on_Icc_of_deriv_zero (fun τ hτ ↦ htr_dt _ j hj1 _ τ hτ) (fun τ hτ ↦ ?_) ht
    have h := hut_bc τ hτ; interval_cases j
    · have h0 := h.1; rwa [nodeJump_zero_node, brokenTraceRight_zero_eq, neg_eq_zero] at h0
    · have h1 := h.2.2.1; rwa [nodeJump_zero_node, brokenTraceRight_zero_eq, neg_eq_zero] at h1
  have hL_eq : ∀ j ≤ 1, brokenTraceLeft hx j (Fin.last N) (NeZero.pos N) (u t) =
      brokenTraceLeft hx j (Fin.last N) (NeZero.pos N) u₀ := fun j hj1 ↦ by
    rw [← hu_init]; simp_rw [brokenTraceLeft_last_eq]
    refine const_on_Icc_of_deriv_zero (fun τ hτ ↦ htr_dt _ j hj1 _ τ hτ) (fun τ hτ ↦ ?_) ht
    have h := hut_bc τ hτ; interval_cases j
    · have h0 := h.2.1; rwa [nodeJump_last_node, brokenTraceLeft_last_eq] at h0
    · have h1 := h.2.2.2; rwa [nodeJump_last_node, brokenTraceLeft_last_eq] at h1
  exact ⟨(hR_eq 0 (by omega)).trans hu0_a0, (hL_eq 0 (by omega)).trans hu0_b0,
    (hR_eq 1 (by omega)).trans hu0_a1, (hL_eq 1 (by omega)).trans hu0_b1⟩

/-- Unclamped initial-data counterexample: `u(x, t) ≡ 1` (`ut ≡ 0`, `u₀ ≡ 1`) satisfies
`IsRosenauWeakSol` with `u(t), ut(t) ∈ H^2(a, b) ∩ BrokenHs hx s` (`7 / 2 < s`), yet `u(a, t) = 1`
and `u(b, t) = 1` at every time `t`. -/
theorem rosenau_weak_unclamped_counterexample {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ T : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {s : ℝ} (hs : 7 / 2 < s) :
    ∃ (u ut : ℝ → BrokenHs hx s) (u₀ : BrokenHs hx s),
      IsRosenauWeakSol hx β σ₀ σ₁ T hf u ut u₀ ∧
      (∀ t : ℝ,
        (∃ u_glob : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
          (TauCeti.Wkp.value 2 u_glob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (u t).1) ∧
        (∃ ut_glob : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
          (TauCeti.Wkp.value 2 ut_glob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (ut t).1)) ∧
      (∀ t : ℝ, brokenTraceRight hx 0 0 (NeZero.pos N) (u t) = 1 ∧
        brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) (u t) = 1) := by
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hs0 : 0 ≤ s := by linarith
  let oneHs : BrokenHs hx s := brokenHsOfGlobal hx s (intervalHsOfPolynomial a b s 1)
  have hone_ae : (oneHs.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ) :=
    (brokenHsOfGlobal_value_ae_eq hx (by linarith) _).trans
      (by simpa using intervalHsOfPolynomial_value_ae_eq a b s 1)
  have hone_tr : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      brokenCellTrace hx 0 i oneHs p = 1 := fun i p ↦ by
    rw [brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
      intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc _).1
        (hx.apply_castSucc_lt_succ _) (hx.isIntervalSubdivision.mem_Icc _).2 hs0
        (add_half_lt_of_le_three hs (by omega)),
      intervalHsTrace_intervalHsOfPolynomial hab hs0 (add_half_lt_of_le_three hs (by omega))]; simp
  have hflux0 : brokenFluxDeriv hx hf oneHs = 0 := by
    apply Lp.ext; refine (brokenHs_ae_eq_of_cells hx fun i ↦ ?_).trans
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))).symm
    have hlt := hx.apply_castSucc_lt_succ i
    have hd1 : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i oneHs).1 :
        ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun _ ↦ (0 : ℝ) := by
      refine (wkpIntervalDeriv_ae_eq_intervalHsTrace hlt hs0 (j := 1)
        (add_half_lt_of_le_three hs (by omega)) _).trans ?_
      filter_upwards with y
      rw [brokenCell_brokenHsOfGlobal,
        intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1 hlt
          (hx.isIntervalSubdivision.mem_Icc i.succ).2 hs0 (add_half_lt_of_le_three hs (by omega)),
        intervalHsTrace_intervalHsOfPolynomial hab hs0 (add_half_lt_of_le_three hs (by omega))]
      simp
    filter_upwards [brokenFluxDeriv_ae_eq_cell hx hf oneHs i, hd1] with y hfl hd0
    rw [hfl, hd0, mul_zero]; rfl
  refine ⟨fun _ ↦ oneHs, fun _ ↦ 0, oneHs, ?_, fun _ ↦ ⟨?_, ?_⟩, fun _ ↦
    ⟨(brokenTraceRight_zero_eq hx 0 oneHs).trans (hone_tr _ _),
      (brokenTraceLeft_last_eq hx 0 oneHs).trans (hone_tr _ _)⟩⟩
  · rw [isRosenauWeakSol_iff]; refine ⟨rfl, fun i _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · simpa using hasDerivWithinAt_const _ (Icc 0 T) (brokenCell hx i oneHs).1
    · rw [hflux0]; exact isRosenauWeakSolAt_zero hx β σ₀ σ₁
  · exact ⟨wkpOfContDiff a b 2 (fun _ ↦ 1) contDiff_const,
      (wkpOfContDiff_value_ae_eq a b 2 contDiff_const).trans hone_ae.symm⟩
  · exact ⟨0, by rw [ZeroMemClass.coe_zero, ← TauCeti.Wkp.valueL_apply, map_zero]⟩

end Papers.arxiv_1911_12795
