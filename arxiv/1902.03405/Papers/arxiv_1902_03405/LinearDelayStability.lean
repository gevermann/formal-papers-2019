module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayvant Patade, Sachin Bhalekar, "A new
   class of special functions arising from the solution of differential equations involving
   multiple proportional delays", arXiv:1902.03405, https://arxiv.org/abs/1902.03405. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_1902_03405.LinearDelayKernel
public import Papers.arxiv_1902_03405.Stability
public import Papers.arxiv_1902_03405.TimeDepDelayDef

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_1902_03405.TimeDepDelayODE

/-!
# Linearization-Based Stability for Time-Dependent Delay Differential Equations

Formalization of the linearization stability corollary in Section 4 of
J. Patade and S. Bhalekar, *"A new class of special functions arising from the solution of
differential equations involving multiple proportional delays"* (`arXiv:1902.03405`, dated
2019-02-09, under standard Lean axioms):

1. Coordinate partial derivatives (`partialDerivAt`), Fréchet derivative decomposition, and
   `C^1` local linearization and Lipschitz bounds (`c1_local_bounds_of_contDiffAt`).
2. Nonlinear asymptotic stability of the frozen constant-delay equation via coordinate clamping,
   Duhamel representation (`LinearDelayKernel.duhamel_rep_of_inhomog_linear`), and an exponential
   bootstrap argument (`isAsympStable_frozen_of_contDiffAt`).
3. Repaired finite-horizon stability results (`repaired_cor_4_1_comparison` and
   `repaired_cor_4_1_fixed_horizon`).
4. Counterexamples documenting missing regularity and index omission in the literal Corollary 4.1
   statement (`not_cor_4_1_non_c1_axis_partials`, `not_cor_4_1_missing_zero_index_frozen`),
   together with a non-degenerate `n = 2` nonlinear witness (`witness_n2_cor_4_1`).

## Main declarations

* **Coordinate partial derivatives and `C^1` bounds**:
  `Papers.arxiv_1902_03405.partialDerivAt`,
  `Papers.arxiv_1902_03405.partialDerivAt_eq_fderiv`,
  `Papers.arxiv_1902_03405.fderiv_apply_eq_sum_partialDerivAt`,
  `Papers.arxiv_1902_03405.c1_local_bounds_of_contDiffAt`.
* **Nonlinear frozen asymptotic stability and repaired finite-horizon stability**:
  `Papers.arxiv_1902_03405.isAsympStable_frozen_of_contDiffAt`,
  `Papers.arxiv_1902_03405.repaired_cor_4_1_comparison`,
  `Papers.arxiv_1902_03405.repaired_cor_4_1_fixed_horizon`.
* **Counterexamples and `n = 2` witness**:
  `Papers.arxiv_1902_03405.corNonC1G`,
  `Papers.arxiv_1902_03405.corNonC1Sol`,
  `Papers.arxiv_1902_03405.not_cor_4_1_non_c1_axis_partials`,
  `Papers.arxiv_1902_03405.not_cor_4_1_missing_zero_index_frozen`,
  `Papers.arxiv_1902_03405.witness_n2_cor_4_1`.

## Source correspondence

* `main.tex` (, `arXiv:1902.03405`):
  Section 4 Corollary 4.1 (`main.tex:223-226`) and its repaired formulations.

## Formalization Notes

* **Erratum 3 (`main.tex:223-226`)**: the literal statement of Corollary 4.1 exhibits two
  discrepancies: (1) requiring only axis partial derivatives at `y^*` without `C^1` or local
  Lipschitz regularity permits non-uniqueness and instability even at `τ ≡ 0`
  (`not_cor_4_1_non_c1_axis_partials`); and (2) writing `a_i = \partial_i f` with `i = 1, ..., n`
  (omitting `i = 0`, together with the `f` typo for `g`) leaves `a_0` decoupled from
  `\partial_0 g(y^*)`, allowing unstable flows (`not_cor_4_1_missing_zero_index_frozen`).
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_1902_03405

/-! ### 1. Coordinate Partial Derivatives and `C^1` Local Linearization Bounds -/

/-- Partial derivative of `g : (Fin (n + 1) → ℝ) → ℝ` with respect to coordinate `j` at `u`. -/
noncomputable def partialDerivAt {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  deriv (fun r : ℝ ↦ g (Function.update u j r)) (u j)

/-- Definitional unfolding of `partialDerivAt`. -/
theorem partialDerivAt_def {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    partialDerivAt g u j = deriv (fun r : ℝ ↦ g (Function.update u j r)) (u j) :=
  rfl

private lemma hasDerivAt_update_single {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    HasDerivAt (fun r : ℝ ↦ Function.update u j r) (Pi.single j (1 : ℝ)) (u j) := by
  have hfn : (fun r : ℝ ↦ Function.update u j r) =
      fun r : ℝ ↦ u + (r - u j) • (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) := by
    ext r k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]
  rw [hfn]
  have hd : HasDerivAt (fun r : ℝ ↦ u + (r - u j) • (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ))
      ((1 : ℝ) • (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ)) (u j) :=
    (((hasDerivAt_id (u j)).sub_const (u j)).smul_const
      (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ)).const_add u
  simpa using hd

/-- When `g` is Fréchet differentiable at `u`, each coordinate partial derivative equals the
Fréchet derivative evaluated on the corresponding standard basis vector. -/
theorem partialDerivAt_eq_fderiv {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} {u : Fin (n + 1) → ℝ}
    (hg : DifferentiableAt ℝ g u) (j : Fin (n + 1)) :
    partialDerivAt g u j = fderiv ℝ g u (Pi.single j 1) := by
  rw [partialDerivAt_def]
  have hcomp : HasDerivAt (fun r : ℝ ↦ g (Function.update u j r))
      (fderiv ℝ g u (Pi.single j 1)) (u j) := by
    have h1 : HasFDerivAt g (fderiv ℝ g u) (Function.update u j (u j)) := by
      simpa [Function.update_eq_self] using hg.hasFDerivAt
    change HasDerivAt (g ∘ Function.update u j) (fderiv ℝ g u (Pi.single j 1)) (u j)
    exact h1.comp_hasDerivAt (u j) (hasDerivAt_update_single u j)
  exact hcomp.deriv

/-- Decomposition of `fderiv ℝ g u v` as the linear combination of coordinate partial
derivatives. -/
theorem fderiv_apply_eq_sum_partialDerivAt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {u : Fin (n + 1) → ℝ} (hg : DifferentiableAt ℝ g u) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ g u v = ∑ j : Fin (n + 1), partialDerivAt g u j * v j := by
  have hv : v = ∑ j : Fin (n + 1), v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, partialDerivAt_eq_fderiv hg j, mul_comm]

private lemma pi_norm_le_sum_abs {n : ℕ} (w : Fin (n + 1) → ℝ) :
    ‖w‖ ≤ ∑ j : Fin (n + 1), |w j| := by
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (w j))]
  intro j
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (w k)) (Finset.mem_univ j)

/-- **Local `C^1` bounds**: if `g` is `C^1` at `yBar := fun _ ↦ yStar`, then for every error
tolerance `η₁ > 0` there exist a box radius `R₁ > 0` and Lipschitz constant `M_f ≥ 0` such that on
the closed `R₁`-box around `yBar`:
1. `g` is differentiable with `‖fderiv ℝ g u - fderiv ℝ g yBar‖ ≤ η₁`;
2. when `g yBar = 0`, `|g (yBar + v) - ∑ j, partialDerivAt g yBar j * v j| ≤ η₁ * ‖v‖`;
3. `|g u - g v| ≤ ∑ j, M_f * |u j - v j|`. -/
theorem c1_local_bounds_of_contDiffAt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {yStar η₁ : ℝ} (hg_cd : ContDiffAt ℝ 1 g (fun _ ↦ yStar)) (hη₁ : 0 < η₁) :
    ∃ R₁ > 0, ∃ M_f ≥ 0,
      (∀ u : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) →
        DifferentiableAt ℝ g u ∧ ‖fderiv ℝ g u - fderiv ℝ g (fun _ ↦ yStar)‖ ≤ η₁) ∧
      (g (fun _ ↦ yStar) = 0 → ∀ v : Fin (n + 1) → ℝ, (∀ j, |v j| ≤ R₁) →
        |g ((fun _ ↦ yStar) + v) - ∑ j, partialDerivAt g (fun _ ↦ yStar) j * v j| ≤
          η₁ * ‖v‖) ∧
      (∀ u v : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) → (∀ j, |v j - yStar| ≤ R₁) →
        |g u - g v| ≤ ∑ j, M_f * |u j - v j|) := by
  let yBar : Fin (n + 1) → ℝ := fun _ ↦ yStar
  have hdiff_ev : ∀ᶠ u in 𝓝 yBar, DifferentiableAt ℝ g u :=
    (hg_cd.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt_one
  have hfderiv_cont : ContinuousAt (fderiv ℝ g) yBar :=
    hg_cd.continuousAt_fderiv one_ne_zero
  have hfderiv_ev : ∀ᶠ u in 𝓝 yBar, ‖fderiv ℝ g u - fderiv ℝ g yBar‖ ≤ η₁ := by
    have hmem := hfderiv_cont.eventually (Metric.closedBall_mem_nhds (fderiv ℝ g yBar) hη₁)
    exact hmem.mono fun u hu ↦ by simpa [dist_eq_norm] using hu
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hdiff_ev.and hfderiv_ev)
  let R₁ : ℝ := r / 2
  have hR₁_pos : 0 < R₁ := half_pos hr_pos
  have hbox : ∀ u : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) → u ∈ Metric.closedBall yBar R₁ :=
    fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR₁_pos.le]
      intro j
      simpa [yBar, Real.norm_eq_abs] using hu j
  have hbox_prop : ∀ u : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) →
      DifferentiableAt ℝ g u ∧ ‖fderiv ℝ g u - fderiv ℝ g yBar‖ ≤ η₁ := by
    intro u hu
    have hmem_ball : u ∈ Metric.ball yBar r := by
      have hdist : dist u yBar ≤ R₁ := Metric.mem_closedBall.mp (hbox u hu)
      exact Metric.mem_ball.mpr (hdist.trans_lt (half_lt_self hr_pos))
    exact hr_sub hmem_ball
  let M_f : ℝ := ‖fderiv ℝ g yBar‖ + η₁
  have hMf_nn : 0 ≤ M_f := add_nonneg (norm_nonneg _) hη₁.le
  refine ⟨R₁, hR₁_pos, M_f, hMf_nn, hbox_prop, ?_, ?_⟩
  · intro hg0 v hv
    have hyBar_mem : yBar ∈ Metric.closedBall yBar R₁ := Metric.mem_closedBall_self hR₁_pos.le
    have hyBar_v_mem : yBar + v ∈ Metric.closedBall yBar R₁ := by
      refine hbox (yBar + v) fun j ↦ ?_
      simpa [yBar] using hv j
    have hmvi := (convex_closedBall yBar R₁).norm_image_sub_le_of_norm_fderiv_le'
      (fun u hu ↦ (hbox_prop u fun j ↦ by
        have h1 : ‖u - yBar‖ ≤ R₁ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
        simpa [yBar, Real.norm_eq_abs] using (norm_le_pi_norm (u - yBar) j).trans h1).1)
      (fun u hu ↦ (hbox_prop u fun j ↦ by
        have h1 : ‖u - yBar‖ ≤ R₁ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
        simpa [yBar, Real.norm_eq_abs] using (norm_le_pi_norm (u - yBar) j).trans h1).2)
      hyBar_mem hyBar_v_mem
    have hmvi' : |g (yBar + v) - fderiv ℝ g yBar v| ≤ η₁ * ‖v‖ := by
      simpa [yBar, hg0, Real.norm_eq_abs] using hmvi
    rwa [fderiv_apply_eq_sum_partialDerivAt hg_cd.differentiableAt_one v] at hmvi'
  · intro u v hu hv
    have hu_mem : u ∈ Metric.closedBall yBar R₁ := hbox u hu
    have hv_mem : v ∈ Metric.closedBall yBar R₁ := hbox v hv
    have hnorm_bd : ∀ w ∈ Metric.closedBall yBar R₁, ‖fderiv ℝ g w‖ ≤ M_f := by
      intro w hw
      have hw_diff := (hbox_prop w fun j ↦ by
        have h1 : ‖w - yBar‖ ≤ R₁ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
        simpa [yBar, Real.norm_eq_abs] using (norm_le_pi_norm (w - yBar) j).trans h1).2
      have htri : ‖fderiv ℝ g w‖ ≤ ‖fderiv ℝ g yBar‖ + ‖fderiv ℝ g w - fderiv ℝ g yBar‖ := by
        rw [norm_sub_rev]
        simpa [add_comm] using norm_le_norm_add_norm_sub (fderiv ℝ g yBar) (fderiv ℝ g w)
      calc ‖fderiv ℝ g w‖ ≤ ‖fderiv ℝ g yBar‖ + ‖fderiv ℝ g w - fderiv ℝ g yBar‖ := htri
        _ ≤ ‖fderiv ℝ g yBar‖ + η₁ := add_le_add le_rfl hw_diff
        _ = M_f := rfl
    have hmvi := (convex_closedBall yBar R₁).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hbox_prop w fun j ↦ by
        have h1 : ‖w - yBar‖ ≤ R₁ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
        simpa [yBar, Real.norm_eq_abs] using (norm_le_pi_norm (w - yBar) j).trans h1).1)
      hnorm_bd hv_mem hu_mem
    rw [Real.norm_eq_abs] at hmvi
    calc |g u - g v| ≤ M_f * ‖u - v‖ := hmvi
      _ ≤ M_f * ∑ j, |u j - v j| := mul_le_mul_of_nonneg_left (pi_norm_le_sum_abs (u - v)) hMf_nn
      _ = ∑ j, M_f * |u j - v j| := Finset.mul_sum _ _ _

/-! ### 2. Nonlinear Frozen Asymptotic Stability via Clamping and Duhamel Bootstrap -/

private noncomputable def clampR (R x : ℝ) : ℝ :=
  max (-R) (min R x)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampR R x| ≤ R := by
  dsimp [clampR]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampR R x = x := by
  have hx' := abs_le.mp hx
  dsimp [clampR]
  rw [min_eq_right hx'.2, max_eq_right hx'.1]

private lemma abs_clampR_sub_clampR_le (R x y : ℝ) :
    |clampR R x - clampR R y| ≤ |x - y| := by
  dsimp [clampR]
  have h1 : ∀ a b : ℝ, max (-R) (min R a) - max (-R) (min R b) ≤ |a - b| := by
    intro a b
    have ha_le : min R a ≤ R := min_le_left R a
    rcases le_total (-R) (min R a) with ha | ha
    · rw [max_eq_right ha]
      rcases le_total (-R) (min R b) with hb | hb
      · rw [max_eq_right hb]
        rcases le_total R a with haR | haR
        · rw [min_eq_left haR]
          rcases le_total R b with hbR | hbR
          · rw [min_eq_left hbR, sub_self]; exact abs_nonneg _
          · rw [min_eq_right hbR]; exact (by linarith : R - b ≤ a - b).trans (le_abs_self _)
        · rw [min_eq_right haR]
          rcases le_total R b with hbR | hbR
          · rw [min_eq_left hbR]; exact (by linarith : a - R ≤ 0).trans (abs_nonneg _)
          · rw [min_eq_right hbR]; exact le_abs_self _
      · rw [max_eq_left hb]
        have hba : min R b ≤ -R := hb
        rcases le_total R b with hbR | hbR
        · rw [min_eq_left hbR] at hba
          exact (by linarith : min R a - -R ≤ 0).trans (abs_nonneg _)
        · rw [min_eq_right hbR] at hba
          exact (sub_le_sub (min_le_right R a) hba).trans (le_abs_self _)
    · rw [max_eq_left ha]
      exact (sub_nonpos.mpr (le_max_left _ _)).trans (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨h1 x y, abs_sub_comm x y ▸ h1 y x⟩

private noncomputable def gClamp {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (yStar R₁ : ℝ)
    (u : Fin (n + 1) → ℝ) : ℝ :=
  g (fun j ↦ yStar + clampR R₁ (u j - yStar))

private lemma gClamp_lip {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} {yStar R₁ M_f : ℝ}
    (hR₁ : 0 < R₁) (hMf : 0 ≤ M_f)
    (hg_lip : ∀ u v : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) →
      (∀ j, |v j - yStar| ≤ R₁) → |g u - g v| ≤ ∑ j, M_f * |u j - v j|)
    (u v : Fin (n + 1) → ℝ) :
    |gClamp g yStar R₁ u - gClamp g yStar R₁ v| ≤ ∑ j, M_f * |u j - v j| := by
  dsimp [gClamp]
  refine (hg_lip _ _ (fun j ↦ by simpa using abs_clampR_le hR₁.le (u j - yStar))
    (fun j ↦ by simpa using abs_clampR_le hR₁.le (v j - yStar))).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ hMf
  simpa [sub_sub_sub_cancel_right] using
    abs_clampR_sub_clampR_le R₁ (u j - yStar) (v j - yStar)

private lemma gClamp_eq_of_mem {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (yStar R₁ : ℝ)
    {u : Fin (n + 1) → ℝ} (hu : ∀ j, |u j - yStar| ≤ R₁) :
    gClamp g yStar R₁ u = g u := by
  dsimp [gClamp]
  congr 1
  ext j
  rw [clampR_eq_self (hu j)]
  ring

private lemma continuous_gClamp {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} {yStar R₁ M_f : ℝ}
    (hR₁ : 0 < R₁) (hMf : 0 ≤ M_f)
    (hg_lip : ∀ u v : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) →
      (∀ j, |v j - yStar| ≤ R₁) → |g u - g v| ≤ ∑ j, M_f * |u j - v j|) :
    Continuous (gClamp g yStar R₁) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let K : ℝ := (n + 1 : ℝ) * M_f + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun v hdist ↦ ?_⟩
  rw [Real.dist_eq]
  refine (gClamp_lip hR₁ hMf hg_lip v u).trans_lt ?_
  have hsum : ∑ j : Fin (n + 1), M_f * |v j - u j| ≤ ((n + 1 : ℝ) * M_f) * (ε / K) := by
    calc ∑ j : Fin (n + 1), M_f * |v j - u j|
        ≤ ∑ _j : Fin (n + 1), M_f * (ε / K) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((dist_le_pi_dist v u j).trans_lt hdist).le hMf
      _ = ((n + 1 : ℝ) * M_f) * (ε / K) := by simp; ring
  refine hsum.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ hK]
  have : (n + 1 : ℝ) * M_f < K := by dsimp [K]; linarith
  nlinarith

private lemma integral_exp_neg_mul_sub {γ T : ℝ} (hγ : 0 < γ) :
    ∫ s in (0 : ℝ)..T, Real.exp (-γ * (T - s)) ≤ 1 / γ := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (-γ * (T - r)) / γ) (Real.exp (-γ * (T - s))) s := by
    intro s _
    have hd : HasDerivAt (fun r ↦ -γ * (T - r)) γ s := by
      simpa using ((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (-γ)
    convert (hd.exp).div_const γ using 1
    field_simp [hγ.ne']
  have hcont : ContinuousOn (fun s ↦ Real.exp (-γ * (T - s))) (uIcc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_self,
    mul_zero, Real.exp_zero, sub_zero]
  have hnn : 0 ≤ Real.exp (-γ * T) / γ := div_nonneg (Real.exp_pos _).le hγ.le
  linarith

private lemma global_sol_bootstrap_of_c1 {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τconst : Fin n → ℝ} {t₀ yStar R₁ η₁ M_f C_K C_lin γ₂ : ℝ}
    (hτ : ∀ i, 0 ≤ τconst i) (hR₁ : 0 < R₁) (hη₁ : 0 < η₁) (hMf : 0 ≤ M_f)
    (hCK : 0 < C_K) (hClin : 1 ≤ C_lin) (hγ₂ : 0 < γ₂) (hg0 : g (fun _ ↦ yStar) = 0)
    (hroots : ∀ w : ℂ, delayCharPoly (fun j ↦ partialDerivAt g (fun _ ↦ yStar) j)
      (Fin.cons 0 τconst) w = 0 → w.re < 0)
    (hK_bd : ∀ t ≥ 0, |linearFrozenKernel (fun j ↦ partialDerivAt g (fun _ ↦ yStar) j)
      (Fin.cons 0 τconst) 1 t| ≤ C_K * Real.exp (-γ₂ * t))
    (hClin_bd : ∀ z₀ t : ℝ, 0 ≤ t → |linearFrozenHomogSol
      (fun j ↦ partialDerivAt g (fun _ ↦ yStar) j) (Fin.cons 0 τconst) 1 z₀ t| ≤
        C_lin * |z₀| * Real.exp (-γ₂ * t))
    (hη₁_small : 2 * C_K * η₁ * Real.exp ((γ₂ / 2) * ∑ i, τconst i) / (γ₂ / 2) ≤ 1 / 4)
    (h_rem : ∀ v : Fin (n + 1) → ℝ, (∀ j, |v j| ≤ R₁) →
      |g ((fun _ ↦ yStar) + v) - ∑ j, partialDerivAt g (fun _ ↦ yStar) j * v j| ≤ η₁ * ‖v‖)
    (hg_lip : ∀ u v : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) →
      (∀ j, |v j - yStar| ≤ R₁) → |g u - g v| ≤ ∑ j, M_f * |u j - v j|)
    (hg_bdd : ∃ M_g ≥ 0, ∀ u : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) → |g u| ≤ M_g)
    {y₀ : ℝ} (hy₀ : |y₀ - yStar| < R₁ / (4 * C_lin)) :
    ∃ y : ℝ → ℝ, IsGlobalTimeDepDelaySol g (fun i _ ↦ τconst i) t₀ y₀ y ∧
      (∀ t : ℝ, |y t - yStar| ≤ R₁ / 2) ∧
      ∀ x ≥ t₀, |y x - yStar| ≤ 2 * C_lin * |y₀ - yStar| * Real.exp (-(γ₂ / 2) * (x - t₀)) := by
  let γ : ℝ := γ₂ / 2
  have hγ : 0 < γ := half_pos hγ₂
  let τStar : Fin (n + 1) → ℝ := Fin.cons 0 τconst
  have hτStar : ∀ j, 0 ≤ τStar j := Fin.cases le_rfl hτ
  let τMax : ℝ := ∑ i : Fin n, τconst i
  have hτMax_nn : 0 ≤ τMax := Finset.sum_nonneg fun i _ ↦ hτ i
  have hτStar_le : ∀ j : Fin (n + 1), τStar j ≤ τMax :=
    Fin.cases hτMax_nn fun i ↦ Finset.single_le_sum (fun k _ ↦ hτ k) (Finset.mem_univ i)
  let a : Fin (n + 1) → ℝ := fun j ↦ partialDerivAt g (fun _ ↦ yStar) j
  by_cases hy₀_eq : y₀ = yStar
  · refine ⟨fun _ ↦ yStar, ?_, fun _ ↦ by simp; linarith, fun x _ ↦ by simp [hy₀_eq]⟩
    refine ⟨fun _ _ ↦ hy₀_eq.symm, continuousOn_const, fun t _ ↦ ?_⟩
    simpa [delayState_const, hg0] using hasDerivWithinAt_const t (Ici t₀) yStar
  · have hz₀_pos : 0 < |y₀ - yStar| := abs_pos.mpr (sub_ne_zero.mpr hy₀_eq)
    let τ_fr : Fin n → ℝ → ℝ := fun i _ ↦ τconst i
    obtain ⟨yExt, hyExt_sol, _⟩ := exists_unique_globalSol_of_lipschitz
      (g := gClamp g yStar R₁) (τ := τ_fr) (t₀ := t₀) (y₀ := y₀) (L := fun _ ↦ M_f)
      (fun _ ↦ hMf) (gClamp_lip hR₁ hMf hg_lip) (fun i _ _ ↦ hτ i) (fun _ ↦ continuousOn_const)
    let z₀ : ℝ := y₀ - yStar
    let u : ℝ → ℝ := fun s ↦ yExt (t₀ + s) - yStar
    have hu_init : ∀ s ≤ 0, u s = z₀ := fun s hs ↦ by
      dsimp [u, z₀]; rw [hyExt_sol.init (by linarith)]
    have hu_cont : ContinuousOn u (Ici 0) :=
      (hyExt_sol.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ by simp [mem_Ici.mp hs]).sub continuousOn_const
    have hu_cont_all : Continuous u := by
      rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 from Iic_union_Ici.symm]
      exact (continuousOn_const.congr fun s hs ↦ hu_init s hs).union_of_isClosed hu_cont
        isClosed_Iic isClosed_Ici
    have hds_u : ∀ s : ℝ, delayState τ_fr yExt (t₀ + s) = fun j ↦ yStar + u (s - τStar j) := by
      intro s
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [u, τStar]
      · simp [u, τStar, τ_fr, add_sub_assoc]
    let h : ℝ → ℝ := fun s ↦
      gClamp g yStar R₁ (delayState τ_fr yExt (t₀ + s)) - ∑ j, a j * u (s - τStar j)
    have hu_deriv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt u ((∑ j, a j * u (s - τStar j)) + h s) (Ici 0) s := by
      intro s hs
      have hcomp := (hyExt_sol.hasDerivWithinAt (by simp [mem_Ici.mp hs] : t₀ + s ∈ Ici t₀)).comp s
        (((hasDerivAt_id s).const_add t₀).hasDerivWithinAt (s := Ici 0))
        (fun r hr ↦ by simp [mem_Ici.mp hr])
      have hsub := hcomp.sub_const yStar
      have heq : (∑ j, a j * u (s - τStar j)) + h s =
          gClamp g yStar R₁ (delayState τ_fr yExt (t₀ + s)) * 1 := by
        dsimp [h]; ring
      rwa [heq]
    have hg_cl_cont : Continuous (gClamp g yStar R₁) := continuous_gClamp hR₁ hMf hg_lip
    have hh_cont : ContinuousOn h (Ici 0) := by
      have h1 : Continuous fun s ↦ gClamp g yStar R₁ (fun j ↦ yStar + u (s - τStar j)) :=
        hg_cl_cont.comp (continuous_pi fun j ↦
          continuous_const.add (hu_cont_all.comp (continuous_id.sub continuous_const)))
      have h2 : Continuous fun s ↦ ∑ j, a j * u (s - τStar j) := by fun_prop
      exact (h1.sub h2).continuousOn.congr fun s _ ↦ by dsimp [h]; rw [hds_u s]
    obtain ⟨M_g, hMg_nn, hMg_bd⟩ := hg_bdd
    have hgClamp_bd : ∀ w : Fin (n + 1) → ℝ, |gClamp g yStar R₁ w| ≤ M_g := fun w ↦ by
      dsimp [gClamp]
      exact hMg_bd _ fun j ↦ by simpa using abs_clampR_le hR₁.le (w j - yStar)
    have hu_lin_bd : ∀ s ≥ 0, |u s| ≤ |z₀| + M_g * s := fun s hs ↦ by
      have hmvi := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := u) (f' := fun r ↦ gClamp g yStar R₁ (delayState τ_fr yExt (t₀ + r)))
        (fun r hr ↦ by
          have hd := hu_deriv r hr
          rwa [show (∑ j, a j * u (r - τStar j)) + h r =
            gClamp g yStar R₁ (delayState τ_fr yExt (t₀ + r)) by dsimp [h]; ring] at hd)
        (fun r _ ↦ by simpa [Real.norm_eq_abs] using hgClamp_bd _)
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs,
        hu_init 0 le_rfl] at hmvi
      linarith [abs_sub_abs_le_abs_sub (u s) z₀]
    have hh_growth : ∃ B Mh : ℝ, 0 ≤ Mh ∧ ∀ s ≥ 0, |h s| ≤ Mh * Real.exp (B * s) := by
      let A : ℝ := ∑ j, |a j|
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      refine ⟨1, M_g + A * (|z₀| + M_g), by positivity, fun s hs ↦ ?_⟩
      have hexp_ge1 : 1 ≤ Real.exp (1 * s) := Real.one_le_exp_iff.mpr (by linarith)
      have hu_shift_bd : ∀ j, |u (s - τStar j)| ≤ (|z₀| + M_g) * Real.exp (1 * s) := by
        intro j
        rcases le_or_gt (s - τStar j) 0 with hle | hpos
        · rw [hu_init _ hle]
          calc |z₀| ≤ (|z₀| + M_g) * 1 := by linarith
            _ ≤ (|z₀| + M_g) * Real.exp (1 * s) :=
                mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
        · have hs_exp : s ≤ Real.exp (1 * s) := by
            simpa only [one_mul] using le_trans (by linarith : s ≤ s + 1) (Real.add_one_le_exp s)
          have hle_s : s - τStar j ≤ s := sub_le_self s (hτStar j)
          calc |u (s - τStar j)| ≤ |z₀| + M_g * (s - τStar j) := hu_lin_bd _ hpos.le
            _ ≤ |z₀| + M_g * s := by gcongr
            _ ≤ |z₀| * Real.exp (1 * s) + M_g * Real.exp (1 * s) :=
                add_le_add (le_mul_of_one_le_right (abs_nonneg _) hexp_ge1)
                  (mul_le_mul_of_nonneg_left hs_exp hMg_nn)
            _ = (|z₀| + M_g) * Real.exp (1 * s) := by ring
      have hsum_bd : |∑ j, a j * u (s - τStar j)| ≤
          A * ((|z₀| + M_g) * Real.exp (1 * s)) := by
        calc |∑ j, a j * u (s - τStar j)|
            ≤ ∑ j, |a j * u (s - τStar j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |a j| * |u (s - τStar j)| := by simp_rw [abs_mul]
          _ ≤ ∑ j, |a j| * ((|z₀| + M_g) * Real.exp (1 * s)) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu_shift_bd j) (abs_nonneg _)
          _ = A * ((|z₀| + M_g) * Real.exp (1 * s)) := (Finset.sum_mul _ _ _).symm
      calc |h s| ≤ |gClamp g yStar R₁ (delayState τ_fr yExt (t₀ + s))| +
              |∑ j, a j * u (s - τStar j)| := by
            simpa [h, sub_eq_add_neg] using
              abs_add_le (gClamp g yStar R₁ (delayState τ_fr yExt (t₀ + s)))
                (-(∑ j, a j * u (s - τStar j)))
        _ ≤ M_g * Real.exp (1 * s) + A * (|z₀| + M_g) * Real.exp (1 * s) := by
            refine add_le_add ?_ (by linarith)
            exact (hgClamp_bd _).trans (le_mul_of_one_le_right hMg_nn hexp_ge1)
        _ = (M_g + A * (|z₀| + M_g)) * Real.exp (1 * s) := by ring
    have hduh := duhamel_rep_of_inhomog_linear hτStar hroots hu_init hu_cont hu_deriv
      hh_cont hh_growth
    have hu_exp_bd : ∀ s ≥ 0, |u s| ≤ 2 * C_lin * |z₀| * Real.exp (-γ * s) := by
      by_contra hnot
      push Not at hnot
      let E : Set ℝ := {s ∈ Ici (0 : ℝ) | 2 * C_lin * |z₀| * Real.exp (-γ * s) ≤ |u s|}
      have hE_ne : E.Nonempty := by
        obtain ⟨s, hs, hgt⟩ := hnot
        exact ⟨s, hs, hgt.le⟩
      have hE_closed : IsClosed E := by
        have hc : Continuous fun s : ℝ ↦ |u s| - 2 * C_lin * |z₀| * Real.exp (-γ * s) :=
          hu_cont_all.abs.sub (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)))
        have hEq : E = Ici 0 ∩ {s | 0 ≤ |u s| - 2 * C_lin * |z₀| * Real.exp (-γ * s)} := by
          ext s
          simp [E, sub_nonneg]
        rw [hEq]
        exact isClosed_Ici.inter (isClosed_le continuous_const hc)
      have hE_bdd : BddBelow E := ⟨0, fun _ hx ↦ hx.1⟩
      let T : ℝ := sInf E
      have hT_mem : T ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
      have hT_pos : 0 < T := by
        refine lt_of_le_of_ne hT_mem.1 ?_
        intro h0
        have hge := hT_mem.2
        rw [← h0, hu_init 0 le_rfl, mul_zero, Real.exp_zero, mul_one] at hge
        nlinarith [hz₀_pos, hClin]
      have hIco_lt : ∀ s ∈ Ico (0 : ℝ) T, |u s| < 2 * C_lin * |z₀| * Real.exp (-γ * s) := by
        intro s hs
        by_contra hs_ge
        push Not at hs_ge
        exact (not_lt_of_ge (csInf_le hE_bdd ⟨hs.1, hs_ge⟩)) hs.2
      have hT_le : |u T| ≤ 2 * C_lin * |z₀| * Real.exp (-γ * T) := by
        have hlim_l : Tendsto (fun s ↦ |u s|) (𝓝[Ico 0 T] T) (𝓝 |u T|) :=
          hu_cont_all.abs.continuousWithinAt
        have hlim_r : Tendsto (fun s ↦ 2 * C_lin * |z₀| * Real.exp (-γ * s))
            (𝓝[Ico 0 T] T) (𝓝 (2 * C_lin * |z₀| * Real.exp (-γ * T))) :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousWithinAt
        have hne : (𝓝[Ico 0 T] T).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT_pos.ne]
          exact ⟨hT_pos.le, le_rfl⟩
        exact le_of_tendsto_of_tendsto hlim_l hlim_r
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco_lt s hs).le)
      have hIcc_bd : ∀ s ∈ Icc (0 : ℝ) T, |u s| ≤ 2 * C_lin * |z₀| * Real.exp (-γ * s) := by
        intro s hs
        rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · exact (hIco_lt s ⟨hs.1, hlt⟩).le
        · exact hT_le
      have h2Cz_lt : 2 * C_lin * |z₀| < R₁ / 2 := by
        have hpos : 0 < 4 * C_lin := by positivity
        rw [lt_div_iff₀ hpos] at hy₀
        linarith
      have hh_Icc_bd : ∀ s ∈ Icc (0 : ℝ) T,
          |h s| ≤ η₁ * (2 * C_lin * |z₀| * Real.exp (γ * τMax) * Real.exp (-γ * s)) := by
        intro s hs
        let v : Fin (n + 1) → ℝ := fun j ↦ u (s - τStar j)
        have hv_bd : ∀ j : Fin (n + 1),
            |v j| ≤ 2 * C_lin * |z₀| * Real.exp (γ * τMax) * Real.exp (-γ * s) := by
          intro j
          dsimp [v]
          rcases le_or_gt (s - τStar j) 0 with hle | hpos
          · rw [hu_init _ hle]
            have hexp_ge1 : 1 ≤ Real.exp (γ * τMax - γ * s) := by
              rw [Real.one_le_exp_iff]
              have : s ≤ τMax := (sub_nonpos.mp hle).trans (hτStar_le j)
              nlinarith [hγ]
            calc |z₀| ≤ 2 * C_lin * |z₀| * 1 := by
                  nlinarith [hz₀_pos, hClin]
              _ ≤ 2 * C_lin * |z₀| * Real.exp (γ * τMax - γ * s) :=
                  mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
              _ = 2 * C_lin * |z₀| * Real.exp (γ * τMax) * Real.exp (-γ * s) := by
                  rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
          · have hmem : s - τStar j ∈ Icc (0 : ℝ) T :=
              ⟨hpos.le, (sub_le_self s (hτStar j)).trans hs.2⟩
            have hexp_le :
                Real.exp (-γ * (s - τStar j)) ≤ Real.exp (γ * τMax) * Real.exp (-γ * s) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hτStar_le j, hγ])
            calc |u (s - τStar j)| ≤ 2 * C_lin * |z₀| * Real.exp (-γ * (s - τStar j)) :=
                  hIcc_bd _ hmem
              _ ≤ 2 * C_lin * |z₀| * (Real.exp (γ * τMax) * Real.exp (-γ * s)) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
              _ = 2 * C_lin * |z₀| * Real.exp (γ * τMax) * Real.exp (-γ * s) := by ring
        have hv_box : ∀ j : Fin (n + 1), |v j| ≤ R₁ := fun j ↦ by
          dsimp [v]
          rcases le_or_gt (s - τStar j) 0 with hle | hpos
          · rw [hu_init _ hle]
            have : |z₀| ≤ 2 * C_lin * |z₀| := by nlinarith [hz₀_pos, hClin]
            linarith [hR₁]
          · have hmem : s - τStar j ∈ Icc (0 : ℝ) T :=
              ⟨hpos.le, (sub_le_self s (hτStar j)).trans hs.2⟩
            have hexp_le1 : Real.exp (-γ * (s - τStar j)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
            calc |u (s - τStar j)| ≤ 2 * C_lin * |z₀| * Real.exp (-γ * (s - τStar j)) :=
                  hIcc_bd _ hmem
              _ ≤ 2 * C_lin * |z₀| * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
              _ ≤ R₁ := by linarith
        have hv_norm :
            ‖v‖ ≤ 2 * C_lin * |z₀| * Real.exp (γ * τMax) * Real.exp (-γ * s) := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro j
          simpa [Real.norm_eq_abs] using hv_bd j
        have hcl_eq :
            gClamp g yStar R₁ (delayState τ_fr yExt (t₀ + s)) = g ((fun _ ↦ yStar) + v) := by
          rw [hds_u s]
          exact gClamp_eq_of_mem g yStar R₁ fun j ↦ by simpa [v] using hv_box j
        have hh_eq : h s = g ((fun _ ↦ yStar) + v) - ∑ j, a j * v j := by
          dsimp [h, v]; rw [hcl_eq]
        rw [hh_eq]
        exact (h_rem v hv_box).trans (mul_le_mul_of_nonneg_left hv_norm hη₁.le)
      have hT_duh := hduh T hT_pos.le
      have hhom_bd : |linearFrozenHomogSol a τStar 1 z₀ T| ≤
          C_lin * |z₀| * Real.exp (-γ * T) := by
        have hexp_le : Real.exp (-γ₂ * T) ≤ Real.exp (-γ * T) :=
          Real.exp_le_exp.mpr (by dsimp [γ]; nlinarith [hγ₂, hT_pos])
        exact (hClin_bd z₀ T hT_pos.le).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have hint_bd : |∫ s in (0 : ℝ)..T, linearFrozenKernel a τStar 1 (T - s) * h s| ≤
          (1 / 4 : ℝ) * C_lin * |z₀| * Real.exp (-γ * T) := by
        let A_c : ℝ := 2 * C_K * η₁ * Real.exp (γ * τMax) * C_lin * |z₀| * Real.exp (-γ * T)
        have hAc_nn : 0 ≤ A_c := by positivity
        have hint_integrable : IntervalIntegrable
            (fun s ↦ linearFrozenKernel a τStar 1 (T - s) * h s) volume 0 T := by
          obtain ⟨σStar, hσStar, c, hc, hgap⟩ :=
            exists_abscissa_neg_of_roots_re_neg a τStar hτStar hroots
          have hσ_gt : max σStar (-1 / 2) < 1 := (max_lt hσStar (by norm_num)).trans zero_lt_one
          have hK_ext : Continuous (linearFrozenKernelExt a τStar 1) :=
            continuous_linearFrozenKernelExt hτStar hc hgap hσ_gt
          have hcont_prod : ContinuousOn
              (fun s ↦ linearFrozenKernelExt a τStar 1 (T - s) * h s) (Icc 0 T) :=
            (hK_ext.comp (continuous_const.sub continuous_id)).continuousOn.mul
              (hh_cont.mono Icc_subset_Ici_self)
          have hcongr : ContinuousOn
              (fun s ↦ linearFrozenKernel a τStar 1 (T - s) * h s) (Icc 0 T) :=
            hcont_prod.congr fun s hs ↦ by
              rw [linearFrozenKernel_of_nonneg a τStar 1 (sub_nonneg.mpr hs.2)]
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le]
          exact hcongr.integrableOn_Icc
        have hpt_bd : ∀ s ∈ Ioo (0 : ℝ) T,
            ‖linearFrozenKernel a τStar 1 (T - s) * h s‖ ≤ A_c * Real.exp (-γ * (T - s)) := by
          intro s hs
          have hs_Icc : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
          have hK_s : |linearFrozenKernel a τStar 1 (T - s)| ≤ C_K * Real.exp (-γ₂ * (T - s)) :=
            hK_bd (T - s) (sub_nonneg.mpr hs.2.le)
          have hh_s := hh_Icc_bd s hs_Icc
          rw [Real.norm_eq_abs, abs_mul]
          calc |linearFrozenKernel a τStar 1 (T - s)| * |h s|
              ≤ (C_K * Real.exp (-γ₂ * (T - s))) *
                  (η₁ * (2 * C_lin * |z₀| * Real.exp (γ * τMax) * Real.exp (-γ * s))) :=
                mul_le_mul hK_s hh_s (abs_nonneg _) (by positivity)
            _ = 2 * C_K * η₁ * Real.exp (γ * τMax) * C_lin * |z₀| *
                  (Real.exp (-γ₂ * (T - s)) * Real.exp (-γ * s)) := by ring
            _ = 2 * C_K * η₁ * Real.exp (γ * τMax) * C_lin * |z₀| *
                  (Real.exp (-γ * T) * Real.exp (-γ * (T - s))) := by
                congr 1
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                dsimp [γ]
                ring
            _ = A_c * Real.exp (-γ * (T - s)) := by dsimp [A_c]; ring
        have hint_rhs : IntervalIntegrable (fun s ↦ A_c * Real.exp (-γ * (T - s))) volume 0 T :=
          (Continuous.intervalIntegrable (by fun_prop) 0 T)
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hT_pos.le).trans ?_
        refine (intervalIntegral.integral_mono_on_of_le_Ioo hT_pos.le hint_integrable.norm
          hint_rhs hpt_bd).trans ?_
        rw [intervalIntegral.integral_const_mul]
        calc A_c * ∫ s in (0 : ℝ)..T, Real.exp (-γ * (T - s))
            ≤ A_c * (1 / γ) :=
              mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub hγ) hAc_nn
          _ = (2 * C_K * η₁ * Real.exp (γ * τMax) / γ) * C_lin * |z₀| * Real.exp (-γ * T) := by
              dsimp [A_c]; ring
          _ ≤ (1 / 4 : ℝ) * C_lin * |z₀| * Real.exp (-γ * T) := by
              have hexp_nn : 0 ≤ C_lin * |z₀| * Real.exp (-γ * T) := by positivity
              have h1 := mul_le_mul_of_nonneg_right hη₁_small hexp_nn
              simpa [mul_assoc] using h1
      have hcontra : |u T| < 2 * C_lin * |z₀| * Real.exp (-γ * T) := by
        have htri : |u T| ≤ |linearFrozenHomogSol a τStar 1 z₀ T| +
            |∫ s in (0 : ℝ)..T, linearFrozenKernel a τStar 1 (T - s) * h s| := by
          rw [hT_duh]; exact abs_add_le _ _
        have hpos_rhs : 0 < C_lin * |z₀| * Real.exp (-γ * T) := by positivity
        linarith [htri, hhom_bd, hint_bd]
      exact not_le_of_gt hcontra hT_mem.2
    have h2Cz_lt : 2 * C_lin * |z₀| < R₁ / 2 := by
      have hpos : 0 < 4 * C_lin := by positivity
      rw [lt_div_iff₀ hpos] at hy₀
      linarith
    have hyExt_half : ∀ t : ℝ, |yExt t - yStar| ≤ R₁ / 2 := fun t ↦ by
      rcases le_or_gt t t₀ with hle | hgt
      · rw [hyExt_sol.init hle]
        have : |z₀| ≤ 2 * C_lin * |z₀| := by nlinarith [hz₀_pos, hClin]
        linarith
      · have hmem := hu_exp_bd (t - t₀) (sub_nonneg.mpr hgt.le)
        have hsub : u (t - t₀) = yExt t - yStar := by dsimp [u]; ring_nf
        have hexp_le1 : Real.exp (-γ * (t - t₀)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hgt.le))
        rw [← hsub]
        calc |u (t - t₀)| ≤ 2 * C_lin * |z₀| * Real.exp (-γ * (t - t₀)) := hmem
          _ ≤ 2 * C_lin * |z₀| * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
          _ ≤ R₁ / 2 := by linarith
    have hyExt_unclamped : IsGlobalTimeDepDelaySol g τ_fr t₀ y₀ yExt := by
      refine ⟨hyExt_sol.1, hyExt_sol.2.1, fun t ht ↦ ?_⟩
      have heq : gClamp g yStar R₁ (delayState τ_fr yExt t) = g (delayState τ_fr yExt t) := by
        refine gClamp_eq_of_mem g yStar R₁ fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
        · exact (hyExt_half t).trans (by linarith)
        · exact (hyExt_half (t - τ_fr i t)).trans (by linarith)
      rw [← heq]
      exact hyExt_sol.2.2 t ht
    refine ⟨yExt, hyExt_unclamped, hyExt_half, fun x hx ↦ ?_⟩
    have hmem := hu_exp_bd (x - t₀) (sub_nonneg.mpr hx)
    have hsub : u (x - t₀) = yExt x - yStar := by dsimp [u]; ring_nf
    simpa [z₀, γ, ← hsub] using hmem

/-- **Linearized asymptotic stability of the frozen-delay equation**: if `g` is `C^1` at the
equilibrium `yStar`, all frozen delays `τ i t₀ ≥ 0`, and every root of the characteristic
quasipolynomial `delayCharPoly (partialDerivAt g (fun _ ↦ yStar)) (Fin.cons 0 (fun i ↦ τ i t₀))`
has strictly negative real part, then the frozen-delay equation is asymptotically stable at `yStar`
on `[t₀, ∞)`. -/
theorem isAsympStable_frozen_of_contDiffAt {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ yStar : ℝ} (hg0 : g (fun _ ↦ yStar) = 0)
    (hg_cd : ContDiffAt ℝ 1 g (fun _ ↦ yStar)) (hτ : ∀ i, 0 ≤ τ i t₀)
    (hroots : ∀ w : ℂ, delayCharPoly (fun j ↦ partialDerivAt g (fun _ ↦ yStar) j)
      (Fin.cons 0 fun i ↦ τ i t₀) w = 0 → w.re < 0) :
    IsAsympStable g (fun i _ ↦ τ i t₀) t₀ yStar := by
  let yBar : Fin (n + 1) → ℝ := fun _ ↦ yStar
  let a : Fin (n + 1) → ℝ := fun j ↦ partialDerivAt g yBar j
  let τconst : Fin n → ℝ := fun i ↦ τ i t₀
  let τStar : Fin (n + 1) → ℝ := Fin.cons 0 τconst
  have hτStar : ∀ j, 0 ≤ τStar j := Fin.cases le_rfl hτ
  obtain ⟨σStar, hσStar, c, hc, hgap⟩ := exists_abscissa_neg_of_roots_re_neg a τStar hτStar hroots
  obtain ⟨hγ₂, C_K, hCK, hK_bd⟩ := exists_exp_decay_linearFrozenKernel hτStar hσStar hc hgap
  obtain ⟨_, C_lin, hClin, hClin_bd⟩ := exists_exp_decay_linearFrozenHomogSol hτStar hσStar hc hgap
  let γ₂ : ℝ := -(max σStar (-1 / 2)) / 2
  have hγ₂_pos : 0 < γ₂ := hγ₂
  let γ : ℝ := γ₂ / 2
  have hγ_pos : 0 < γ := half_pos hγ₂_pos
  let τMax : ℝ := ∑ i : Fin n, τconst i
  have hτMax_nn : 0 ≤ τMax := Finset.sum_nonneg fun i _ ↦ hτ i
  let η₁ : ℝ := γ / (8 * C_K * Real.exp (γ * τMax))
  have hη₁ : 0 < η₁ := by positivity
  have hη₁_small : 2 * C_K * η₁ * Real.exp (γ * τMax) / γ ≤ 1 / 4 := by
    dsimp [η₁]
    have hden : 8 * C_K * Real.exp (γ * τMax) ≠ 0 := by positivity
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    field_simp
    norm_num
  obtain ⟨R₁, hR₁, M_f, hMf, hbox_diff, h_rem_raw, hg_lip⟩ :=
    c1_local_bounds_of_contDiffAt hg_cd hη₁
  have hg_cont : ContinuousOn g (Metric.closedBall yBar R₁) := fun w hw ↦
    (hbox_diff w fun j ↦ by
      have h1 : ‖w - yBar‖ ≤ R₁ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
      simpa [yBar, Real.norm_eq_abs] using (norm_le_pi_norm (w - yBar) j).trans h1).1.continuousAt
      |>.continuousWithinAt
  obtain ⟨M_g0, hMg0⟩ := (isCompact_closedBall yBar R₁).exists_bound_of_continuousOn hg_cont
  have hg_bdd : ∃ M_g ≥ 0, ∀ u : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R₁) → |g u| ≤ M_g := by
    refine ⟨max M_g0 0, le_max_right _ _, fun u hu ↦ ?_⟩
    have hu_mem : u ∈ Metric.closedBall yBar R₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR₁.le]
      intro j
      simpa [yBar, Real.norm_eq_abs] using hu j
    have h1 : |g u| ≤ M_g0 := by simpa [Real.norm_eq_abs] using hMg0 u hu_mem
    exact h1.trans (le_max_left _ _)
  let δ₀ : ℝ := R₁ / (4 * C_lin)
  have hδ₀ : 0 < δ₀ := by positivity
  have hsol_near : ∀ y₀ : ℝ, |y₀ - yStar| < δ₀ →
      (∃ yExt : ℝ → ℝ, IsGlobalTimeDepDelaySol g (fun i _ ↦ τconst i) t₀ y₀ yExt ∧
        (∀ t : ℝ, |yExt t - yStar| ≤ R₁ / 2) ∧
        ∀ x ≥ t₀, |yExt x - yStar| ≤ 2 * C_lin * |y₀ - yStar| * Real.exp (-γ * (x - t₀))) ∧
      ∀ y : ℝ → ℝ, IsGlobalTimeDepDelaySol g (fun i _ ↦ τconst i) t₀ y₀ y →
        ∀ x ≥ t₀, |y x - yStar| ≤ 2 * C_lin * |y₀ - yStar| * Real.exp (-γ * (x - t₀)) := by
    intro y₀ hy₀
    obtain ⟨yExt, hyExt_sol, hyExt_half, hyExt_decay⟩ :=
      global_sol_bootstrap_of_c1 hτ hR₁ hη₁ hMf hCK hClin hγ₂_pos hg0 hroots hK_bd hClin_bd
        hη₁_small (h_rem_raw hg0) hg_lip hg_bdd hy₀
    refine ⟨⟨yExt, hyExt_sol, hyExt_half, hyExt_decay⟩, fun y hy x hx ↦ ?_⟩
    have hy_in_box : ∀ t ≥ t₀, |y t - yStar| < R₁ := by
      by_contra hnot
      push Not at hnot
      let F : Set ℝ := {t ∈ Ici t₀ | R₁ ≤ |y t - yStar|}
      have hF_ne : F.Nonempty := hnot
      have hF_closed : IsClosed F :=
        ((hy.continuousOn.sub continuousOn_const).abs).preimage_isClosed_of_isClosed
          isClosed_Ici isClosed_Ici
      have hF_bdd : BddBelow F := ⟨t₀, fun _ ht ↦ ht.1⟩
      let tExit : ℝ := sInf F
      have htExit_mem : tExit ∈ F := hF_closed.csInf_mem hF_ne hF_bdd
      have ht₀_lt : t₀ < tExit := by
        refine lt_of_le_of_ne htExit_mem.1 ?_
        intro heq
        have hge := htExit_mem.2
        rw [← heq, hy.init le_rfl] at hge
        have : |y₀ - yStar| < R₁ := hy₀.trans_le (div_le_self hR₁.le (by linarith))
        linarith
      have hIco_lt : ∀ s ∈ Ico t₀ tExit, |y s - yStar| < R₁ := by
        intro s hs
        by_contra hs_ge
        push Not at hs_ge
        exact (not_lt_of_ge (csInf_le hF_bdd ⟨hs.1, hs_ge⟩)) hs.2
      have htExit_le : |y tExit - yStar| ≤ R₁ := by
        have hcont : ContinuousOn (fun s ↦ |y s - yStar|) (Icc t₀ tExit) :=
          ((hy.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const).abs
        have hlim : Tendsto (fun s ↦ |y s - yStar|) (𝓝[Ico t₀ tExit] tExit)
            (𝓝 |y tExit - yStar|) :=
          (hcont tExit ⟨ht₀_lt.le, le_rfl⟩).mono_left (nhdsWithin_mono tExit Ico_subset_Icc_self)
        have hne : (𝓝[Ico t₀ tExit] tExit).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀_lt.ne]
          exact ⟨ht₀_lt.le, le_rfl⟩
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco_lt s hs).le)
      have hy_mem_exit : ∀ s ≤ tExit, |y s - yStar| ≤ R₁ := by
        intro s hs
        rcases le_or_gt s t₀ with hs0 | hs0
        · rw [hy.init hs0]
          exact (hy₀.trans_le (div_le_self hR₁.le (by linarith))).le
        · rcases lt_or_eq_of_le hs with hlt | rfl
          · exact (hIco_lt s ⟨hs0.le, hlt⟩).le
          · exact htExit_le
      have hgr := gronwall_timeDep_diff_le (R₀ := R₁) (M_err := 0) (fun _ ↦ hMf) hg_lip
        (fun i _ _ ↦ hτ i) (fun i _ _ ↦ hτ i) (fun _ ↦ continuousOn_const)
        (fun _ ↦ continuousOn_const) (hy.toSolIcc tExit) (hyExt_sol.toSolIcc tExit)
        hy_mem_exit (fun s _ ↦ (hyExt_half s).trans (by linarith))
        (fun s _ ↦ by simp) tExit ⟨ht₀_lt.le, le_rfl⟩
      simp only [sub_self, abs_zero, zero_mul, add_zero] at hgr
      have heq_exit : y tExit = yExt tExit :=
        sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hgr (abs_nonneg _)))
      have : |y tExit - yStar| ≤ R₁ / 2 := by rw [heq_exit]; exact hyExt_half tExit
      linarith [htExit_mem.2]
    have hy_mem_x : ∀ s ≤ x, |y s - yStar| ≤ R₁ := fun s hs ↦ by
      rcases le_or_gt s t₀ with hs0 | hs0
      · rw [hy.init hs0]; exact (hy₀.trans_le (div_le_self hR₁.le (by linarith))).le
      · exact (hy_in_box s hs0.le).le
    have hgr := gronwall_timeDep_diff_le (R₀ := R₁) (M_err := 0) (fun _ ↦ hMf) hg_lip
      (fun i _ _ ↦ hτ i) (fun i _ _ ↦ hτ i) (fun _ ↦ continuousOn_const)
      (fun _ ↦ continuousOn_const) (hy.toSolIcc x) (hyExt_sol.toSolIcc x)
      hy_mem_x (fun s _ ↦ (hyExt_half s).trans (by linarith))
      (fun s _ ↦ by simp) x ⟨hx, le_rfl⟩
    simp only [sub_self, abs_zero, zero_mul, add_zero] at hgr
    have heq_x : y x = yExt x := by
      have h0 : |y x - yExt x| = 0 := le_antisymm hgr (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    rw [heq_x]
    exact hyExt_decay x hx
  refine ⟨⟨hg0, fun ε hε ↦ ⟨min δ₀ (ε / (2 * C_lin)), lt_min hδ₀ (div_pos hε (by positivity)),
    fun y₀ hy₀ ↦ ⟨?_, fun y hy x hx ↦ ?_⟩⟩⟩, δ₀, hδ₀, fun y₀ hy₀ y hy ↦ ?_⟩
  · obtain ⟨⟨yExt, hyExt_sol, _⟩, _⟩ := hsol_near y₀ (hy₀.trans_le (min_le_left _ _))
    exact ⟨yExt, hyExt_sol⟩
  · have hdec := (hsol_near y₀ (hy₀.trans_le (min_le_left _ _))).2 y hy x hx
    have hexp_le : Real.exp (-γ * (x - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx))
    have hlt_eps : |y₀ - yStar| < ε / (2 * C_lin) := hy₀.trans_le (min_le_right _ _)
    calc |y x - yStar| ≤ 2 * C_lin * |y₀ - yStar| * Real.exp (-γ * (x - t₀)) := hdec
      _ ≤ 2 * C_lin * |y₀ - yStar| * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 2 * C_lin * |y₀ - yStar| := mul_one _
      _ < 2 * C_lin * (ε / (2 * C_lin)) := mul_lt_mul_of_pos_left hlt_eps (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (show Tendsto
        (fun x : ℝ ↦ 2 * C_lin * |y₀ - yStar| * Real.exp (γ * t₀) * Real.exp (-γ * x))
        atTop (𝓝 0) from by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -γ < 0))).const_mul
        (2 * C_lin * |y₀ - yStar| * Real.exp (γ * t₀)))
    filter_upwards [eventually_ge_atTop t₀] with x hx
    have hdec := (hsol_near y₀ hy₀).2 y hy x hx
    have hexp_split : Real.exp (-γ * (x - t₀)) = Real.exp (γ * t₀) * Real.exp (-γ * x) := by
      rw [← Real.exp_add]; congr 1; ring
    simpa only [Real.norm_eq_abs, abs_abs, hexp_split, mul_assoc] using hdec

/-! ### 3. Repaired Linearization Stability Theorems -/

/-- **Repaired linearization finite-horizon stability (comparison form)**: if `g` is `C^1` at
the equilibrium `yStar`, `τ` is continuous and nonnegative on `[t₀, t₀ + c)`, all characteristic
roots of the frozen linearization have strictly negative real part, and the non-strict delay
perturbation bound holds on `[t₀, xBarMax)` with radius `R₀ > 0`, then for every tolerance
`δ_ε > 0` there exist `xBar > t₀` and `δ > 0` such that all solutions starting within `δ` of
`yStar` exist on `[t₀, xBar)` and remain within `δ_ε` of `yStar`. -/
theorem repaired_cor_4_1_comparison {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ c xBarMax yStar R₀ : ℝ} {ε : Fin n → ℝ}
    (hxBarMax_gt : t₀ < xBarMax) (hxBarMax_lt : xBarMax < t₀ + c) (hR₀ : 0 < R₀)
    (hg0 : g (fun _ ↦ yStar) = 0) (hg_cd : ContDiffAt ℝ 1 g (fun _ ↦ yStar))
    (hτ_nn : ∀ i, ∀ t ∈ Ico t₀ (t₀ + c), 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Ico t₀ (t₀ + c)))
    (hε : ∀ i, 0 < ε i)
    (hroots : ∀ w : ℂ, delayCharPoly (fun j ↦ partialDerivAt g (fun _ ↦ yStar) j)
      (Fin.cons 0 fun i ↦ τ i t₀) w = 0 → w.re < 0)
    (hPerturb : ∀ y₀ y, IsTimeDepDelaySolOn g τ t₀ xBarMax y₀ y →
      (∀ x, |y x - yStar| ≤ R₀) →
      ∀ x ∈ Ico t₀ xBarMax, ∀ x₁ : Fin n → ℝ, (∀ i, x₁ i ∈ Ico t₀ (t₀ + c)) →
        |g (delayState τ y x) -
            g (Fin.cons (y x) fun i ↦ y (x - τ i (x₁ i)))| ≤
          ∑ i : Fin n, ε i * |x - x₁ i|) :
    ∀ δ_ε > 0, ∃ xBar > t₀, ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ →
      (∃ y, IsTimeDepDelaySolOn g τ t₀ xBar y₀ y) ∧
        ∀ y, IsTimeDepDelaySolOn g τ t₀ xBar y₀ y → ∀ x ∈ Ico t₀ xBar, |y x - yStar| < δ_ε := by
  have hFrozen : IsAsympStable g (fun i _ ↦ τ i t₀) t₀ yStar :=
    isAsympStable_frozen_of_contDiffAt hg0 hg_cd (fun i ↦ hτ_nn i t₀ ⟨le_rfl, by linarith⟩) hroots
  obtain ⟨R₁, hR₁, M_f, hMf, _, _, hg_lip⟩ := c1_local_bounds_of_contDiffAt hg_cd zero_lt_one
  let R : ℝ := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hg_lip_R : ∀ u v : Fin (n + 1) → ℝ, (∀ j, |u j - yStar| ≤ R) →
      (∀ j, |v j - yStar| ≤ R) → |g u - g v| ≤ ∑ j, M_f * |u j - v j| :=
    fun u v hu hv ↦ hg_lip u v (fun j ↦ (hu j).trans (min_le_right _ _))
      (fun j ↦ (hv j).trans (min_le_right _ _))
  have hPerturb_R : ∀ y₀ y, IsTimeDepDelaySolOn g τ t₀ xBarMax y₀ y →
      (∀ x, |y x - yStar| ≤ R) →
      ∀ x ∈ Ico t₀ xBarMax, ∀ x₁ : Fin n → ℝ, (∀ i, x₁ i ∈ Ico t₀ (t₀ + c)) →
        |g (delayState τ y x) - g (Fin.cons (y x) fun i ↦ y (x - τ i (x₁ i)))| ≤
          ∑ i : Fin n, ε i * |x - x₁ i| :=
    fun y₀ y hy hy_mem ↦ hPerturb y₀ y hy (fun x ↦ (hy_mem x).trans (min_le_left _ _))
  exact repaired_thm_4_1_comparison hxBarMax_gt hxBarMax_lt hR (fun _ ↦ hMf) hg_lip_R
    hτ_nn hτ_cont hε hFrozen.1 hPerturb_R

/-- **Repaired linearization finite-horizon stability (fixed-horizon form)**: for any `c > 0`,
if `g` is `C^1` at the equilibrium `yStar` (`g (fun _ ↦ yStar) = 0`) and `τ` is continuous and
nonnegative on `[t₀, t₀ + c)`, then there exists a fixed horizon `xBar > t₀` on which the
time-dependent equation is Lyapunov stable at `yStar`. -/
theorem repaired_cor_4_1_fixed_horizon {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ c yStar : ℝ}
    (hc : 0 < c) (hg0 : g (fun _ ↦ yStar) = 0)
    (hg_cd : ContDiffAt ℝ 1 g (fun _ ↦ yStar))
    (hτ_nn : ∀ i, ∀ t ∈ Ico t₀ (t₀ + c), 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Ico t₀ (t₀ + c))) :
    ∃ xBar > t₀, IsLyapunovStableOn g τ t₀ xBar yStar := by
  obtain ⟨R₁, hR₁, M_f, hMf, _, _, hg_lip⟩ := c1_local_bounds_of_contDiffAt hg_cd zero_lt_one
  exact repaired_thm_4_1_fixed_horizon hc hR₁ hg0 (fun _ ↦ hMf) hg_lip hτ_nn hτ_cont

/-! ### 4. Counterexamples to the Literal Linearization Corollary -/

/-- Continuous right-hand side `g (u₀, u₁) = -2 u₀ + √(min |u₀| |u₁|)` possessing both coordinate
partial derivatives at `(0, 0)` while failing to be `C^1` or locally Lipschitz at `0`. -/
noncomputable def corNonC1G (u : Fin 2 → ℝ) : ℝ :=
  -2 * u 0 + Real.sqrt (min |u 0| |u 1|)

/-- Definitional unfolding of `corNonC1G`. -/
theorem corNonC1G_def (u : Fin 2 → ℝ) :
    corNonC1G u = -2 * u 0 + Real.sqrt (min |u 0| |u 1|) :=
  rfl

/-- Spontaneous nonzero solution `u(x) = ((1 - exp(-x)) / 2)^2` for `x > 0` (and `0` for
`x ≤ 0`) of the non-`C^1` system `corNonC1G` at `τ ≡ 0`. -/
noncomputable def corNonC1Sol (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else ((1 - Real.exp (-x)) / 2) ^ 2

/-- Definitional unfolding of `corNonC1Sol`. -/
theorem corNonC1Sol_def (x : ℝ) :
    corNonC1Sol x = if x ≤ 0 then 0 else ((1 - Real.exp (-x)) / 2) ^ 2 :=
  rfl

/-- **Non-`C^1` axis-partial-derivative counterexample**:
`corNonC1G` is continuous, vanishes at `0`, admits both coordinate partial derivatives at `0`
(`(-2, 0)`), and its formal linearization has only root `-2 < 0`; nevertheless, even for constant
zero delay `τ ≡ 0`, `corNonC1Sol` is a nontrivial global solution starting at `0`, so the
system is unstable on `[0, xBar)` for every `xBar > 0`. -/
theorem not_cor_4_1_non_c1_axis_partials :
    let τ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    Continuous corNonC1G ∧
      corNonC1G (fun _ ↦ 0) = 0 ∧
      HasDerivAt (fun r : ℝ ↦ corNonC1G (Function.update (fun _ ↦ 0) 0 r)) (-2) 0 ∧
      HasDerivAt (fun r : ℝ ↦ corNonC1G (Function.update (fun _ ↦ 0) 1 r)) 0 0 ∧
      partialDerivAt corNonC1G (fun _ ↦ 0) = ![-2, 0] ∧
      (∀ w : ℂ, delayCharPoly (fun j ↦ partialDerivAt corNonC1G (fun _ ↦ 0) j)
        (Fin.cons 0 fun i ↦ τ i 0) w = 0 → w.re < 0) ∧
      IsGlobalTimeDepDelaySol corNonC1G τ 0 0 corNonC1Sol ∧
      (∀ xBar > 0, ¬ IsLyapunovStableOn corNonC1G τ 0 xBar 0) := by
  let τ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  have hcont : Continuous corNonC1G := by
    have hfn : corNonC1G = fun u : Fin 2 → ℝ ↦ -2 * u 0 + Real.sqrt (min |u 0| |u 1|) :=
      funext corNonC1G_def
    rw [hfn]
    fun_prop
  have hzero : corNonC1G (fun _ ↦ 0) = 0 := by simp [corNonC1G_def]
  have hd0 : HasDerivAt (fun r : ℝ ↦ corNonC1G (Function.update (fun _ ↦ 0) 0 r)) (-2) 0 := by
    have hfn : (fun r : ℝ ↦ corNonC1G (Function.update (fun _ ↦ 0) 0 r)) = fun r : ℝ ↦ -2 * r := by
      ext r
      rw [corNonC1G_def]
      simp
    rw [hfn]
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
  have hd1 : HasDerivAt (fun r : ℝ ↦ corNonC1G (Function.update (fun _ ↦ 0) 1 r)) 0 0 := by
    have hfn : (fun r : ℝ ↦ corNonC1G (Function.update (fun _ ↦ 0) 1 r)) = fun _ : ℝ ↦ 0 := by
      ext r
      rw [corNonC1G_def]
      simp
    rw [hfn]
    exact hasDerivAt_const 0 0
  have hpd : partialDerivAt corNonC1G (fun _ ↦ 0) = ![-2, 0] := by
    ext j
    fin_cases j
    · simpa [partialDerivAt_def] using hd0.deriv
    · simpa [partialDerivAt_def] using hd1.deriv
  have hroots : ∀ w : ℂ, delayCharPoly (fun j ↦ partialDerivAt corNonC1G (fun _ ↦ 0) j)
      (Fin.cons 0 fun i ↦ τ i 0) w = 0 → w.re < 0 := by
    intro w hw
    have hw_eq : w + 2 = 0 := by
      rw [hpd, delayCharPoly_def, Fin.sum_univ_two] at hw
      simp [τ] at hw
      linear_combination hw
    have hw_val : w = -2 := by linear_combination hw_eq
    rw [hw_val]
    norm_num
  have hsol_val : ∀ x : ℝ,
      corNonC1Sol x = if x ≤ 0 then 0 else ((1 - Real.exp (-x)) / 2) ^ 2 :=
    corNonC1Sol_def
  have hsol_nonneg : ∀ x : ℝ, 0 ≤ corNonC1Sol x := fun x ↦ by
    rw [hsol_val]
    split_ifs <;> positivity
  have hsol_eq_sq : ∀ {x : ℝ}, 0 ≤ x → corNonC1Sol x = ((1 - Real.exp (-x)) / 2) ^ 2 := by
    intro x hx
    rw [hsol_val]
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · simp [not_le.mpr hpos]
  have hglobal : IsGlobalTimeDepDelaySol corNonC1G τ 0 0 corNonC1Sol := by
    refine ⟨fun x hx ↦ by rw [hsol_val]; simp [hx], ?_, fun x hx ↦ ?_⟩
    · have hc : ContinuousOn (fun x : ℝ ↦ ((1 - Real.exp (-x)) / 2) ^ 2) (Ici 0) := by fun_prop
      exact hc.congr fun x hx ↦ hsol_eq_sq hx
    · have h1e_nn : 0 ≤ (1 - Real.exp (-x)) / 2 := by
        have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hx])
        linarith
      have hds : corNonC1G (delayState τ corNonC1Sol x) =
          -2 * ((1 - Real.exp (-x)) / 2) ^ 2 + (1 - Real.exp (-x)) / 2 := by
        have h0 : delayState τ corNonC1Sol x 0 = ((1 - Real.exp (-x)) / 2) ^ 2 := by
          rw [delayState_zero, hsol_eq_sq hx]
        have h1 : delayState τ corNonC1Sol x 1 = ((1 - Real.exp (-x)) / 2) ^ 2 := by
          have hs : delayState τ corNonC1Sol x (0 : Fin 1).succ =
              corNonC1Sol (x - τ 0 x) := delayState_succ τ corNonC1Sol x 0
          simpa [τ, hsol_eq_sq hx] using hs
        rw [corNonC1G_def, h0, h1, min_self, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq h1e_nn]
      have hd : HasDerivAt (fun r : ℝ ↦ ((1 - Real.exp (-r)) / 2) ^ 2)
          (-2 * ((1 - Real.exp (-x)) / 2) ^ 2 + (1 - Real.exp (-x)) / 2) x := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (1 - Real.exp (-r)) / 2) (Real.exp (-x) / 2) x := by
          have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1) x := (hasDerivAt_id x).neg
          convert ((hasDerivAt_const x 1).sub hneg.exp).div_const 2 using 1
          ring
        convert h1.pow 2 using 1
        ring
      rw [hds]
      exact hd.hasDerivWithinAt.congr (fun r hr ↦ hsol_eq_sq hr) (hsol_eq_sq hx)
  refine ⟨hcont, hzero, hd0, hd1, hpd, hroots, hglobal, fun xBar hxBar hstab ↦ ?_⟩
  let t : ℝ := min (xBar / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hxBar) zero_lt_one
  have ht_lt : t < xBar := (min_le_left _ _).trans_lt (half_lt_self hxBar)
  have hu_pos : 0 < corNonC1Sol t := by
    rw [hsol_eq_sq ht_pos.le]
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    positivity
  obtain ⟨δ, hδ, hstab_eps⟩ := hstab.2 (corNonC1Sol t) hu_pos
  have hbd := (hstab_eps 0 (by simpa using hδ)).2 corNonC1Sol (hglobal.toSolOn xBar) t
    ⟨ht_pos.le, ht_lt⟩
  rw [sub_zero, abs_of_nonneg (hsol_nonneg t)] at hbd
  exact lt_irrefl _ hbd

/-- **Omitted zero-index counterexample**:
for `g (u₀, u₁) = u₀`, the partial derivative with respect to `u₀` is `1` while the partial
derivative with respect to `u₁` is `0`. Choosing `a = ![-1, 0]` (agreeing with `∂_i g(0)` for
`i ≥ 1` while leaving `a₀` unconstrained) gives characteristic polynomial `λ + 1` with root `-1`,
yet the frozen equation `y'(x) = y(x)` is neither Lyapunov stable nor asymptotically stable on
`[0, ∞)`. -/
theorem not_cor_4_1_missing_zero_index_frozen :
    let g : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0
    let τ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let a : Fin 2 → ℝ := ![-1, 0]
    ContDiff ℝ ⊤ g ∧
      g (fun _ ↦ 0) = 0 ∧
      (∀ i : Fin 1, a i.succ = partialDerivAt g (fun _ ↦ 0) i.succ) ∧
      partialDerivAt g (fun _ ↦ 0) 0 = 1 ∧
      (∀ w : ℂ, delayCharPoly a (Fin.cons 0 fun i ↦ τ i 0) w = 0 → w.re < 0) ∧
      ¬ IsLyapunovStable g τ 0 0 ∧
      ¬ IsAsympStable g τ 0 0 := by
  let g : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0
  let τ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let a : Fin 2 → ℝ := ![-1, 0]
  have hg_cd : ContDiff ℝ ⊤ g := by
    change ContDiff ℝ ⊤ fun u : Fin 2 → ℝ ↦ u 0
    fun_prop
  have hpd1 : partialDerivAt g (fun _ ↦ 0) 1 = 0 := by
    rw [partialDerivAt_def]
    have hfn : (fun r : ℝ ↦ g (Function.update (fun _ ↦ 0) 1 r)) = fun _ : ℝ ↦ 0 := by
      ext r; simp [g]
    rw [hfn]
    simp
  have hpd0 : partialDerivAt g (fun _ ↦ 0) 0 = 1 := by
    rw [partialDerivAt_def]
    have hfn : (fun r : ℝ ↦ g (Function.update (fun _ ↦ 0) 0 r)) = fun r : ℝ ↦ r := by
      ext r; simp [g]
    rw [hfn]
    simp
  have hroots : ∀ w : ℂ, delayCharPoly a (Fin.cons 0 fun i ↦ τ i 0) w = 0 → w.re < 0 := by
    intro w hw
    rw [delayCharPoly_def, Fin.sum_univ_two] at hw
    have hw_eq : w + 1 = 0 := by simpa [a, τ] using hw
    have hw_val : w = -1 := eq_neg_of_add_eq_zero_left hw_eq
    rw [hw_val]
    norm_num
  have hnot_lyap : ¬ IsLyapunovStable g τ 0 0 := by
    intro hstab
    obtain ⟨δ, hδ, hstab_eps⟩ := hstab.2 1 zero_lt_one
    let y₀ : ℝ := min (δ / 2) (1 / 2)
    have hy₀_pos : 0 < y₀ := lt_min (half_pos hδ) (by norm_num)
    have hy₀_lt_δ : |y₀ - 0| < δ := by
      rw [sub_zero, abs_of_pos hy₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    let y : ℝ → ℝ := fun x ↦ if x ≤ 0 then y₀ else y₀ * Real.exp x
    have hy_sol : IsGlobalTimeDepDelaySol g τ 0 y₀ y := by
      refine ⟨fun x hx ↦ by simp [y, hx], ?_, fun x hx ↦ ?_⟩
      · have hcont : ContinuousOn (fun x : ℝ ↦ y₀ * Real.exp x) (Ici 0) := by fun_prop
        refine hcont.congr fun x hx ↦ ?_
        rcases eq_or_lt_of_le hx with rfl | hpos
        · simp [y]
        · simp [y, not_le.mpr hpos]
      · have hy_eq : ∀ s ∈ Ici (0 : ℝ), y s = y₀ * Real.exp s := fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hpos
          · simp [y]
          · simp [y, not_le.mpr hpos]
        have hds : g (delayState τ y x) = y₀ * Real.exp x := by
          dsimp [g]
          rw [hy_eq x hx]
        have hd : HasDerivAt (fun s : ℝ ↦ y₀ * Real.exp s) (y₀ * Real.exp x) x :=
          (Real.hasDerivAt_exp x).const_mul y₀
        rw [hds]
        exact hd.hasDerivWithinAt.congr (fun s hs ↦ hy_eq s hs) (hy_eq x hx)
    let xBig : ℝ := Real.log (2 / y₀) + 1
    have hxBig_pos : 0 < xBig := by
      have hy₀_le : y₀ ≤ 1 / 2 := min_le_right _ _
      have hge4 : 4 ≤ 2 / y₀ := by
        rw [le_div_iff₀ hy₀_pos]
        linarith
      have hlog : 0 < Real.log (2 / y₀) := Real.log_pos (by linarith)
      linarith
    have hbd := (hstab_eps y₀ hy₀_lt_δ).2 y hy_sol xBig hxBig_pos.le
    have hy_big : y xBig = 2 * Real.exp 1 := by
      simp only [y, not_le.mpr hxBig_pos, ↓reduceIte, xBig]
      rw [Real.exp_add, Real.exp_log (div_pos two_pos hy₀_pos)]
      field_simp [hy₀_pos.ne']
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
    rw [sub_zero, hy_big, abs_of_pos (by positivity)] at hbd
    linarith
  exact ⟨hg_cd, rfl, fun i ↦ by fin_cases i; exact hpd1.symm, hpd0, hroots, hnot_lyap,
    fun hasymp ↦ hnot_lyap hasymp.1⟩

/-! ### 5. Concrete Non-Degenerate `n = 2` Nonlinear Witness -/

/-- Concrete non-degenerate `n = 2` nonlinear witness with
`g(u₀, u₁, u₂) = -4 u₀ + u₁ + u₂ + u₀^2` and time-dependent delays `τ₀(x) = (1 + x) / 8`,
`τ₁(x) = (1 + x) / 4` at `t₀ = 0`, `y^* = 0`, `c = 1`, `xBarMax = 1 / 2`, `R₀ = 1`:
all hypotheses of the repaired linearization stability theorems hold (and on `(1 / 3, 1 / 2)` both
delayed arguments enter `(0, 1 / 2)`), yielding asymptotic stability of the frozen equation as well
as finite-horizon comparison and fixed-horizon stability of the time-dependent system. -/
theorem witness_n2_cor_4_1 :
    let g : (Fin 3 → ℝ) → ℝ := fun u ↦ -4 * u 0 + u 1 + u 2 + u 0 ^ 2
    let τ : Fin 2 → ℝ → ℝ := fun i x ↦ ((i : ℝ) + 1) / 8 * (1 + x)
    g (fun _ ↦ 0) = 0 ∧
      ContDiffAt ℝ 1 g (fun _ ↦ 0) ∧
      partialDerivAt g (fun _ ↦ 0) = ![-4, 1, 1] ∧
      (∀ w : ℂ, delayCharPoly (fun j ↦ partialDerivAt g (fun _ ↦ 0) j)
        (Fin.cons 0 fun i ↦ τ i 0) w = 0 → w.re < 0) ∧
      IsAsympStable g (fun i _ ↦ τ i 0) 0 0 ∧
      (∀ δ_ε > 0, ∃ xBar > (0 : ℝ), ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - 0| < δ →
        (∃ y, IsTimeDepDelaySolOn g τ 0 xBar y₀ y) ∧
          ∀ y, IsTimeDepDelaySolOn g τ 0 xBar y₀ y → ∀ x ∈ Ico (0 : ℝ) xBar, |y x - 0| < δ_ε) ∧
      (∃ xBar > (0 : ℝ), IsLyapunovStableOn g τ 0 xBar 0) ∧
      (∀ x ∈ Ioo (1 / 3 : ℝ) (1 / 2), ∀ i : Fin 2, x - τ i x ∈ Ioo (0 : ℝ) (1 / 2)) := by
  let g : (Fin 3 → ℝ) → ℝ := fun u ↦ -4 * u 0 + u 1 + u 2 + u 0 ^ 2
  let τ : Fin 2 → ℝ → ℝ := fun i x ↦ ((i : ℝ) + 1) / 8 * (1 + x)
  have hg0 : g (fun _ ↦ 0) = 0 := by simp [g]
  have hg_cd : ContDiffAt ℝ 1 g (fun _ ↦ 0) := by
    have hcd : ContDiff ℝ ⊤ g := by
      change ContDiff ℝ ⊤ fun u : Fin 3 → ℝ ↦ -4 * u 0 + u 1 + u 2 + u 0 ^ 2
      fun_prop
    exact hcd.contDiffAt.of_le le_top
  have hpd : partialDerivAt g (fun _ ↦ 0) = ![-4, 1, 1] := by
    ext j
    fin_cases j
    · change partialDerivAt g (fun _ ↦ 0) 0 = -4
      rw [partialDerivAt_def]
      have hfn : (fun r : ℝ ↦ g (Function.update (fun _ ↦ 0) 0 r)) =
          fun r : ℝ ↦ -4 * r + r ^ 2 := by
        ext r; simp [g]
      rw [hfn]
      have hd : HasDerivAt (fun r : ℝ ↦ -4 * r + r ^ 2) (-4) 0 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -4 * r) (-4) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-4)
        have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (0 : ℝ)) 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ))
        convert h1.add h2 using 1
        ring
      exact hd.deriv
    · change partialDerivAt g (fun _ ↦ 0) 1 = 1
      rw [partialDerivAt_def]
      have hfn : (fun r : ℝ ↦ g (Function.update (fun _ ↦ 0) 1 r)) = fun r : ℝ ↦ r := by
        ext r; simp [g]
      rw [hfn]
      simp
    · change partialDerivAt g (fun _ ↦ 0) 2 = 1
      rw [partialDerivAt_def]
      have hfn : (fun r : ℝ ↦ g (Function.update (fun _ ↦ 0) 2 r)) = fun r : ℝ ↦ r := by
        ext r; simp [g]
      rw [hfn]
      simp
  have hτ0 : (fun i : Fin 2 ↦ τ i 0) = ![1 / 8, 1 / 4] := by
    ext i
    fin_cases i <;> simp [τ]; norm_num
  have hroots : ∀ w : ℂ, delayCharPoly (fun j ↦ partialDerivAt g (fun _ ↦ 0) j)
      (Fin.cons 0 fun i ↦ τ i 0) w = 0 → w.re < 0 := by
    intro w hw
    rw [hpd, hτ0, delayCharPoly_def, Fin.sum_univ_three] at hw
    have hw_eq : w + 4 =
        Complex.exp (-w * (1 / 8 : ℂ)) + Complex.exp (-w * (1 / 4 : ℂ)) := by
      have ha0 : (![-4, 1, 1] : Fin 3 → ℝ) 0 = -4 := by simp
      have ha1 : (![-4, 1, 1] : Fin 3 → ℝ) 1 = 1 := by simp
      have ha2 : (![-4, 1, 1] : Fin 3 → ℝ) 2 = 1 := by simp
      have ht0 : (Fin.cons (0 : ℝ) (![1 / 8, 1 / 4] : Fin 2 → ℝ) : Fin 3 → ℝ) 0 = 0 := by simp
      have ht1 : (Fin.cons (0 : ℝ) (![1 / 8, 1 / 4] : Fin 2 → ℝ) : Fin 3 → ℝ) 1 = 1 / 8 := by
        simp
      have ht2 : (Fin.cons (0 : ℝ) (![1 / 8, 1 / 4] : Fin 2 → ℝ) : Fin 3 → ℝ) 2 = 1 / 4 := by
        simp
      rw [ha0, ha1, ha2, ht0, ht1, ht2] at hw
      push_cast at hw
      have hz : (-w * (0 : ℂ)) = 0 := by ring
      rw [hz, Complex.exp_zero] at hw
      linear_combination hw
    by_contra hge
    push Not at hge
    have hre_le : 4 ≤ ‖w + 4‖ := by
      have h1 : (4 : ℝ) ≤ (w + 4).re := by simp [hge]
      exact h1.trans (Complex.re_le_norm (w + 4))
    have hexp1 : ‖Complex.exp (-w * (1 / 8 : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-w * (1 / 8 : ℂ)).re = -w.re / 8 := by
        simp [Complex.mul_re]
        ring
      linarith
    have hexp2 : ‖Complex.exp (-w * (1 / 4 : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-w * (1 / 4 : ℂ)).re = -w.re / 4 := by
        simp [Complex.mul_re]
        ring
      linarith
    have hnorm_le : ‖w + 4‖ ≤ 2 := by
      rw [hw_eq]
      exact (norm_add_le _ _).trans (by linarith)
    linarith
  have hτ_nn : ∀ i : Fin 2, ∀ t ∈ Ico (0 : ℝ) (0 + 1), 0 ≤ τ i t := fun i t ht ↦ by
    dsimp [τ]
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have ht0 : 0 ≤ t := ht.1
    positivity
  have hτ_cont : ∀ i : Fin 2, ContinuousOn (τ i) (Ico (0 : ℝ) (0 + 1)) := fun i ↦ by
    dsimp [τ]
    fun_prop
  have hfrozen : IsAsympStable g (fun i _ ↦ τ i 0) 0 0 :=
    isAsympStable_frozen_of_contDiffAt hg0 hg_cd (fun i ↦ hτ_nn i 0 ⟨le_rfl, by norm_num⟩) hroots
  have hPerturb : ∀ y₀ y, IsTimeDepDelaySolOn g τ 0 (1 / 2) y₀ y →
      (∀ x, |y x - 0| ≤ (1 : ℝ)) →
      ∀ x ∈ Ico (0 : ℝ) (1 / 2), ∀ x₁ : Fin 2 → ℝ, (∀ i, x₁ i ∈ Ico (0 : ℝ) (0 + 1)) →
        |g (delayState τ y x) - g (Fin.cons (y x) fun i ↦ y (x - τ i (x₁ i)))| ≤
          ∑ i : Fin 2, (![2, 2] : Fin 2 → ℝ) i * |x - x₁ i| := by
    intro y₀ y hy hy_bd x hx x₁ hx₁
    have hy_abs : ∀ z : ℝ, |y z| ≤ 1 := fun z ↦ by simpa using hy_bd z
    have hderiv_bd : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ‖g (delayState τ y t)‖ ≤ (7 : ℝ) := by
      intro t _
      rw [Real.norm_eq_abs]
      have hs0 : delayState τ y t 0 = y t := delayState_zero τ y t
      have hs1 : delayState τ y t 1 = y (t - τ 0 t) := delayState_succ τ y t 0
      have hs2 : delayState τ y t 2 = y (t - τ 1 t) := delayState_succ τ y t 1
      have hg_val : g (delayState τ y t) =
          -4 * y t + y (t - τ 0 t) + y (t - τ 1 t) + y t ^ 2 := by
        change -4 * delayState τ y t 0 + delayState τ y t 1 + delayState τ y t 2 +
            delayState τ y t 0 ^ 2 = _
        rw [hs0, hs1, hs2]
      rw [hg_val]
      have h0 : |y t| ≤ 1 := hy_abs t
      have h1 : |y (t - τ 0 t)| ≤ 1 := hy_abs _
      have h2 : |y (t - τ 1 t)| ≤ 1 := hy_abs _
      have hsq : |y t ^ 2| ≤ 1 := by
        rw [abs_pow]
        nlinarith [abs_nonneg (y t)]
      have h4 : |-4 * y t| ≤ 4 := by
        rw [abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
        linarith
      calc |-4 * y t + y (t - τ 0 t) + y (t - τ 1 t) + y t ^ 2|
          ≤ |-4 * y t + y (t - τ 0 t) + y (t - τ 1 t)| + |y t ^ 2| := abs_add_le _ _
        _ ≤ (|-4 * y t + y (t - τ 0 t)| + |y (t - τ 1 t)|) + |y t ^ 2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (|-4 * y t| + |y (t - τ 0 t)|) + |y (t - τ 1 t)| + |y t ^ 2| := by
            gcongr; exact abs_add_le _ _
        _ ≤ 4 + 1 + 1 + 1 := by linarith
        _ = 7 := by norm_num
    have hy_lip_Ico : ∀ {s t : ℝ}, s ∈ Ico (0 : ℝ) (1 / 2) → t ∈ Ico (0 : ℝ) (1 / 2) →
        |y s - y t| ≤ 7 * |s - t| := fun {s t} hs ht ↦ by
      simpa [Real.norm_eq_abs] using
        (convex_Ico (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ hy.hasDerivWithinAt hr) hderiv_bd ht hs
    have hy_lip_lt : ∀ {s t : ℝ}, s < 1 / 2 → t < 1 / 2 → |y s - y t| ≤ 7 * |s - t| := by
      intro s t hs ht
      rcases le_or_gt s 0 with hs0 | hs0
      · rcases le_or_gt t 0 with ht0 | ht0
        · rw [hy.init hs0, hy.init ht0, sub_self, abs_zero]
          positivity
        · have h0 : y s = y 0 := by rw [hy.init hs0, hy.init le_rfl]
          rw [h0]
          have hbd := hy_lip_Ico ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht⟩
          have hdist : |0 - t| ≤ |s - t| := by
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
          exact hbd.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
      · rcases le_or_gt t 0 with ht0 | ht0
        · have h0 : y t = y 0 := by rw [hy.init ht0, hy.init le_rfl]
          rw [h0]
          have hbd := hy_lip_Ico ⟨hs0.le, hs⟩ ⟨le_rfl, by norm_num⟩
          have hdist : |s - 0| ≤ |s - t| := by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith
          exact hbd.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
        · exact hy_lip_Ico ⟨hs0.le, hs⟩ ⟨ht0.le, ht⟩
    have hcomp : ∀ i : Fin 2, |y (x - τ i x) - y (x - τ i (x₁ i))| ≤ 2 * |x - x₁ i| := by
      intro i
      have hx_sub : x - τ i x < 1 / 2 := by
        have hτx : 0 ≤ τ i x := hτ_nn i x ⟨hx.1, hx.2.trans (by norm_num)⟩
        linarith [hx.2]
      have hx₁_sub : x - τ i (x₁ i) < 1 / 2 := by
        have hτx₁ : 0 ≤ τ i (x₁ i) := hτ_nn i (x₁ i) (hx₁ i)
        linarith [hx.2]
      have hτ_lip : |τ i x - τ i (x₁ i)| ≤ (1 / 4 : ℝ) * |x - x₁ i| := by
        have hdiff : τ i x - τ i (x₁ i) = (((i : ℝ) + 1) / 8) * (x - x₁ i) := by
          dsimp [τ]
          ring
        rw [hdiff, abs_mul]
        have hcoeff_nn : 0 ≤ ((i : ℝ) + 1) / 8 := by positivity
        have hcoeff_le : ((i : ℝ) + 1) / 8 ≤ 1 / 4 := by
          fin_cases i <;> norm_num
        rw [abs_of_nonneg hcoeff_nn]
        exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
      have harg_eq : |(x - τ i x) - (x - τ i (x₁ i))| = |τ i x - τ i (x₁ i)| := by
        rw [show (x - τ i x) - (x - τ i (x₁ i)) = -(τ i x - τ i (x₁ i)) by ring, abs_neg]
      calc |y (x - τ i x) - y (x - τ i (x₁ i))|
          ≤ 7 * |(x - τ i x) - (x - τ i (x₁ i))| := hy_lip_lt hx_sub hx₁_sub
        _ = 7 * |τ i x - τ i (x₁ i)| := by rw [harg_eq]
        _ ≤ 7 * ((1 / 4 : ℝ) * |x - x₁ i|) := by gcongr
        _ ≤ 2 * |x - x₁ i| := by
            have hnn : 0 ≤ |x - x₁ i| := abs_nonneg _
            linarith
    have hg_eq : g (delayState τ y x) - g (Fin.cons (y x) fun i ↦ y (x - τ i (x₁ i))) =
        (y (x - τ 0 x) - y (x - τ 0 (x₁ 0))) + (y (x - τ 1 x) - y (x - τ 1 (x₁ 1))) := by
      have hs0 : delayState τ y x 0 = y x := delayState_zero τ y x
      have hs1 : delayState τ y x 1 = y (x - τ 0 x) := delayState_succ τ y x 0
      have hs2 : delayState τ y x 2 = y (x - τ 1 x) := delayState_succ τ y x 1
      let v : Fin 3 → ℝ := Fin.cons (y x) fun i : Fin 2 ↦ y (x - τ i (x₁ i))
      have hc0 : v 0 = y x := by simp [v]
      have hc1 : v 1 = y (x - τ 0 (x₁ 0)) := by simp [v]
      have hc2 : v 2 = y (x - τ 1 (x₁ 1)) := by
        dsimp [v]
        rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, Fin.cons_succ]
      have hgl : g (delayState τ y x) =
          -4 * y x + y (x - τ 0 x) + y (x - τ 1 x) + y x ^ 2 := by
        change -4 * delayState τ y x 0 + delayState τ y x 1 + delayState τ y x 2 +
            delayState τ y x 0 ^ 2 = _
        rw [hs0, hs1, hs2]
      have hgr : g (Fin.cons (y x) fun i ↦ y (x - τ i (x₁ i))) =
          -4 * y x + y (x - τ 0 (x₁ 0)) + y (x - τ 1 (x₁ 1)) + y x ^ 2 := by
        change -4 * v 0 + v 1 + v 2 + v 0 ^ 2 = _
        rw [hc0, hc1, hc2]
      rw [hgl, hgr]
      ring
    rw [hg_eq]
    calc |(y (x - τ 0 x) - y (x - τ 0 (x₁ 0))) + (y (x - τ 1 x) - y (x - τ 1 (x₁ 1)))|
        ≤ |y (x - τ 0 x) - y (x - τ 0 (x₁ 0))| + |y (x - τ 1 x) - y (x - τ 1 (x₁ 1))| :=
          abs_add_le _ _
      _ ≤ 2 * |x - x₁ 0| + 2 * |x - x₁ 1| := add_le_add (hcomp 0) (hcomp 1)
      _ = ∑ i : Fin 2, (![2, 2] : Fin 2 → ℝ) i * |x - x₁ i| := by
          rw [Fin.sum_univ_two]
          simp
  have hcomp := repaired_cor_4_1_comparison (t₀ := 0) (c := 1) (xBarMax := 1 / 2) (yStar := 0)
    (R₀ := 1) (ε := ![2, 2]) (by norm_num) (by norm_num) one_pos hg0 hg_cd hτ_nn hτ_cont
    (fun i ↦ by fin_cases i <;> norm_num) hroots hPerturb
  have hfixed := repaired_cor_4_1_fixed_horizon (t₀ := 0) (c := 1) (yStar := 0)
    one_pos hg0 hg_cd hτ_nn hτ_cont
  have hdyn : ∀ x ∈ Ioo (1 / 3 : ℝ) (1 / 2), ∀ i : Fin 2,
      x - τ i x ∈ Ioo (0 : ℝ) (1 / 2) := by
    intro x hx i
    dsimp [τ]
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]
  exact ⟨hg0, hg_cd, hpd, hroots, hfrozen, hcomp, hfixed, hdyn⟩

end Papers.arxiv_1902_03405
