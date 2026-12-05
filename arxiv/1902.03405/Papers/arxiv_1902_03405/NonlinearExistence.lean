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

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_1902_03405.Preliminaries
public import Papers.arxiv_1902_03405.SpecialFunction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Nonlinear Proportional-Delay Equations: DJM Convergence, Counterexample, and Repairs

Formalization of Section 3 (Existence, uniqueness and convergence: Nonlinear Case) of J. Patade
and S. Bhalekar, *"A new class of special functions arising from the solution of differential
equations involving multiple proportional delays"* (`arXiv:1902.03405`, in Lean with standard
axioms), together with a counterexample showing the necessity of an invariance hypothesis on the
rectangle and repaired local and global existence, uniqueness, and uniform convergence theorems.

## Main declarations

* **Nonlinear proportional-delay DJM terms and solutions**:
  `Papers.arxiv_1902_03405.djmDelayTerm`,
  `Papers.arxiv_1902_03405.djmDelayPartialSum`,
  `Papers.arxiv_1902_03405.djmDelayOp`,
  `Papers.arxiv_1902_03405.djmDelayTerm_eq_djmTerm_on_Icc`,
  `Papers.arxiv_1902_03405.djmDelay_fixedPoint_of_hasSum`,
  `Papers.arxiv_1902_03405.djmDelayTerm_linear_eq_picard`,
  `Papers.arxiv_1902_03405.IsProportionalDelaySol`,
  `Papers.arxiv_1902_03405.isProportionalDelaySol_iff_integral`.
* **Counterexample to the unamended rectangle statement**:
  `Papers.arxiv_1902_03405.thm_3_1_counterexample_blowup`,
  `Papers.arxiv_1902_03405.not_thm_3_1_uniform_convergence`.
* **Repaired local rectangle convergence, existence, and uniqueness**:
  `Papers.arxiv_1902_03405.rectInvarianceBound`,
  `Papers.arxiv_1902_03405.djm_rectangle_uniform_convergence`,
  `Papers.arxiv_1902_03405.djm_rectangle_uniform_convergence_standing`,
  `Papers.arxiv_1902_03405.existsUnique_proportionalDelaySol_on_rectangle`,
  `Papers.arxiv_1902_03405.existsUnique_proportionalDelaySol_on_rectangle_standing`.
* **Repaired global strip theorem and nonlinear witness**:
  `Papers.arxiv_1902_03405.djm_global_uniform_convergence`,
  `Papers.arxiv_1902_03405.existsUnique_proportionalDelaySol_global`,
  `Papers.arxiv_1902_03405.witness_n1_nonlinear_djm_rectangle`.

## Source correspondence

* `main.tex` (`\section{Existence, uniqueness and
  convergence:Nonlinear Case}`, , `main.tex:127--190`, Eqs. `(1)`--`(3)`):
  * Nonlinear proportional-delay DDE and DJM series: `djmDelayTerm`, `djmDelayPartialSum`,
    `djmDelayTerm_eq_djmTerm_on_Icc`, `djmDelayTerm_linear_eq_picard`,
    `IsProportionalDelaySol`.
  * Repaired Theorem 3.1 (local rectangle and global strip):
    `djm_rectangle_uniform_convergence`, `existsUnique_proportionalDelaySol_on_rectangle`,
    `djm_global_uniform_convergence`, `existsUnique_proportionalDelaySol_global`.

## Formalization Notes

* Section 3 Theorem 3.1 (`main.tex:143--150`) assumes continuity, boundedness `|f| ≤ M`, and the
  Lipschitz bound only on the bounded rectangle `R = [0, b] × ∏_i [-δ_i, δ_i]`, without an
  invariance condition keeping the DJM partial sums inside `[-δ_i, δ_i]` on `[0, b]`. With
  `q = ![1, 1/2]`, `y(0) = 1/2`, `δ = ![1, 1]`, `M = 257`, `L = ![1/2, 1/2]`, and
  `f(x, v) = 256 + (v₀ + v₁)/2 + max(v₀ - 1, 0)²` (`|y(0)| < δ_i`, `0 < L_i`, `0 < q₁ < 1`),
  Theorem 3.1's hypotheses hold on `R`, yet partial sums exit `[-1, 1]` and diverge at `x = 1`
  (`thm_3_1_counterexample_blowup`, `not_thm_3_1_uniform_convergence`). Adding either
  `|yInit| + rectInvarianceBound M (∑ j, L j) b ≤ δ_i` (`djm_rectangle_uniform_convergence`,
  `existsUnique_proportionalDelaySol_on_rectangle`) or global strip hypotheses on
  `[0, b] × ℝ^{n+1}` (`djm_global_uniform_convergence`,
  `existsUnique_proportionalDelaySol_global`) restores uniform convergence, existence, and
  uniqueness.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_1902_03405

/-! ### 1. Nonlinear Proportional-Delay DJM Terms, Operator Link, and Solution Predicate -/

section DJMDelayDefinitions

/-- The `m`-th Daftardar--Gejji and Jafari series term generated for the multiple proportional
delay initial value problem `y'(x) = f x (fun i ↦ y (q i * x))`, `y 0 = yInit`. -/
noncomputable def djmDelayTerm {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (yInit : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  match m with
  | 0 => yInit
  | m + 1 =>
      ∫ t in (0 : ℝ)..x,
        (f t (fun i ↦ ∑ j : Fin (m + 1), djmDelayTerm f q yInit j (q i * t)) -
          if m = 0 then 0 else
            f t (fun i ↦ ∑ j : Fin m, djmDelayTerm f q yInit j (q i * t)))
termination_by m
decreasing_by
  · exact j.isLt
  · exact Nat.lt_succ_of_lt j.isLt

/-- Base DJM term `y₀(x) = yInit`. -/
@[simp, grind =]
theorem djmDelayTerm_zero {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ) (q : Fin (n + 1) → ℝ)
    (yInit x : ℝ) :
    djmDelayTerm f q yInit 0 x = yInit := by
  rw [djmDelayTerm]

/-- Recurrence unfolding of `djmDelayTerm` at index `m + 1`. -/
theorem djmDelayTerm_succ {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ) (q : Fin (n + 1) → ℝ)
    (yInit : ℝ) (m : ℕ) (x : ℝ) :
    djmDelayTerm f q yInit (m + 1) x =
      ∫ t in (0 : ℝ)..x,
        (f t (fun i ↦ ∑ j ∈ Finset.range (m + 1), djmDelayTerm f q yInit j (q i * t)) -
          if m = 0 then 0 else
            f t (fun i ↦ ∑ j ∈ Finset.range m, djmDelayTerm f q yInit j (q i * t))) := by
  rw [djmDelayTerm.eq_2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h1 : (fun i : Fin (n + 1) ↦ ∑ j : Fin (m + 1), djmDelayTerm f q yInit j (q i * t)) =
      fun i ↦ ∑ j ∈ Finset.range (m + 1), djmDelayTerm f q yInit j (q i * t) :=
    funext fun i ↦ Fin.sum_univ_eq_sum_range (fun j ↦ djmDelayTerm f q yInit j (q i * t)) (m + 1)
  have h2 : (fun i : Fin (n + 1) ↦ ∑ j : Fin m, djmDelayTerm f q yInit j (q i * t)) =
      fun i ↦ ∑ j ∈ Finset.range m, djmDelayTerm f q yInit j (q i * t) :=
    funext fun i ↦ Fin.sum_univ_eq_sum_range (fun j ↦ djmDelayTerm f q yInit j (q i * t)) m
  rw [h1]
  split_ifs <;> [rfl; rw [h2]]

/-- First integral iterate `y₁(x) = ∫₀ˣ f(t, yInit, ..., yInit) dt`. -/
theorem djmDelayTerm_one {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ) (q : Fin (n + 1) → ℝ)
    (yInit x : ℝ) :
    djmDelayTerm f q yInit 1 x = ∫ t in (0 : ℝ)..x, f t (fun _ ↦ yInit) := by
  rw [djmDelayTerm_succ f q yInit 0 x]
  simp

/-- The `m`-th DJM partial sum `∑_{j=0}^m y_j(x)`. -/
noncomputable def djmDelayPartialSum {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (yInit : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), djmDelayTerm f q yInit j x

/-- Definitional unfolding of `djmDelayPartialSum`. -/
theorem djmDelayPartialSum_def {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (yInit : ℝ) (m : ℕ) (x : ℝ) :
    djmDelayPartialSum f q yInit m x =
      ∑ j ∈ Finset.range (m + 1), djmDelayTerm f q yInit j x :=
  rfl

/-- Base partial sum `S₀(x) = yInit`. -/
@[simp, grind =]
theorem djmDelayPartialSum_zero {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (yInit x : ℝ) :
    djmDelayPartialSum f q yInit 0 x = yInit := by
  simp [djmDelayPartialSum]

/-- Successive partial sum identity `S_{m+1}(x) = S_m(x) + y_{m+1}(x)`. -/
theorem djmDelayPartialSum_succ {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (yInit : ℝ) (m : ℕ) (x : ℝ) :
    djmDelayPartialSum f q yInit (m + 1) x =
      djmDelayPartialSum f q yInit m x + djmDelayTerm f q yInit (m + 1) x := by
  simp [djmDelayPartialSum, Finset.sum_range_succ]

/-- Higher DJM term `y_{m+2}(x)` expressed in terms of partial sums `S_{m+1}` and `S_m`. -/
theorem djmDelayTerm_succ_succ {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ) (q : Fin (n + 1) → ℝ)
    (yInit : ℝ) (m : ℕ) (x : ℝ) :
    djmDelayTerm f q yInit (m + 2) x =
      ∫ t in (0 : ℝ)..x,
        (f t (fun i ↦ djmDelayPartialSum f q yInit (m + 1) (q i * t)) -
          f t (fun i ↦ djmDelayPartialSum f q yInit m (q i * t))) := by
  simp [djmDelayTerm_succ, djmDelayPartialSum_def]

private lemma delay_mem_Icc {q t b : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (ht : t ∈ Set.Icc 0 b) :
    q * t ∈ Set.Icc 0 b :=
  ⟨mul_nonneg hq.1 ht.1, (mul_le_of_le_one_left ht.1 hq.2).trans ht.2⟩

/-- Continuity on `ℝ` of each DJM term `djmDelayTerm f q yInit m` when `f` is jointly
continuous. -/
theorem continuous_djmDelayTerm {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (q : Fin (n + 1) → ℝ) (yInit : ℝ) (m : ℕ) :
    Continuous (djmDelayTerm f q yInit m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have h0 : djmDelayTerm f q yInit 0 = fun _ ↦ yInit := funext (djmDelayTerm_zero f q yInit)
      rw [h0]
      exact continuous_const
    | succ m =>
      have hS_cont : ∀ k ≤ m,
          Continuous fun t ↦ ∑ j ∈ Finset.range (k + 1), djmDelayTerm f q yInit j t := by
        intro k hk
        exact continuous_finsetSum (Finset.range (k + 1)) fun j hj ↦
          ih j (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ hk))
      have hint_cont : Continuous fun t : ℝ ↦
          f t (fun i ↦ ∑ j ∈ Finset.range (m + 1), djmDelayTerm f q yInit j (q i * t)) -
            if m = 0 then 0 else
              f t (fun i ↦ ∑ j ∈ Finset.range m, djmDelayTerm f q yInit j (q i * t)) := by
        have h1 : Continuous fun t : ℝ ↦
            f t (fun i ↦ ∑ j ∈ Finset.range (m + 1), djmDelayTerm f q yInit j (q i * t)) :=
          hf.comp (continuous_id.prodMk
            (continuous_pi fun i ↦ (hS_cont m le_rfl).comp (continuous_const.mul continuous_id)))
        by_cases hm0 : m = 0
        · subst hm0
          simpa using h1
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have h2 : Continuous fun t : ℝ ↦
              f t (fun i ↦ ∑ j ∈ Finset.range (k + 1), djmDelayTerm f q yInit j (q i * t)) :=
            hf.comp (continuous_id.prodMk (continuous_pi fun i ↦
              (hS_cont k (Nat.le_succ k)).comp (continuous_const.mul continuous_id)))
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact Continuous.sub h1 h2
      have heq : djmDelayTerm f q yInit (m + 1) = fun x ↦
          ∫ t in (0 : ℝ)..x,
            (f t (fun i ↦ ∑ j ∈ Finset.range (m + 1), djmDelayTerm f q yInit j (q i * t)) -
              if m = 0 then 0 else
                f t (fun i ↦ ∑ j ∈ Finset.range m, djmDelayTerm f q yInit j (q i * t))) :=
        funext (djmDelayTerm_succ f q yInit m)
      rw [heq]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (hint_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt

/-- Nonlinear Volterra integral operator `u ↦ (x ↦ ∫₀ˣ f(t, u(q₀ t), ..., u(qₙ t)) dt)` on
`C(Set.Icc 0 b, ℝ)` for continuous `f`, `0 ≤ b`, and `0 ≤ qᵢ ≤ 1`. -/
noncomputable def djmDelayOp {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ) (q : Fin (n + 1) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hf : Continuous (Function.uncurry f))
    (u : C(Set.Icc (0 : ℝ) b, ℝ)) : C(Set.Icc (0 : ℝ) b, ℝ) where
  toFun x := ∫ t in (0 : ℝ)..(x : ℝ), f t (fun i ↦ u (Set.projIcc 0 b hb (q i * t)))
  continuous_toFun := by
    have hint_cont : Continuous fun t : ℝ ↦
        f t (fun i ↦ u (Set.projIcc 0 b hb (q i * t))) :=
      hf.comp (continuous_id.prodMk (continuous_pi fun i ↦
        u.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))))
    exact (continuous_iff_continuousAt.mpr fun x ↦
      (hint_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt).comp
      continuous_subtype_val

/-- Pointwise evaluation of `djmDelayOp`. -/
theorem djmDelayOp_apply {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ) (q : Fin (n + 1) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hf : Continuous (Function.uncurry f))
    (u : C(Set.Icc (0 : ℝ) b, ℝ)) (x : Set.Icc (0 : ℝ) b) :
    djmDelayOp f q b hb hf u x =
      ∫ t in (0 : ℝ)..(x : ℝ), f t (fun i ↦ u (Set.projIcc 0 b hb (q i * t))) :=
  rfl

/-- Continuity of `djmDelayOp` on the Banach space `C(Set.Icc 0 b, ℝ)`. -/
theorem continuous_djmDelayOp {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ) (q : Fin (n + 1) → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hf : Continuous (Function.uncurry f)) :
    Continuous (djmDelayOp f q b hb hf) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let R : ℝ := ‖u‖ + 1
  let K : Set (ℝ × (Fin (n + 1) → ℝ)) :=
    Set.Icc 0 b ×ˢ Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-R) R
  have hunif : UniformContinuousOn (Function.uncurry f) K :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).uniformContinuousOn_of_continuous
      hf.continuousOn
  have hεb : 0 < ε / (b + 1) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (b + 1)) hεb
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun v hdist ↦ ?_⟩
  have hv1 : dist v u < 1 := hdist.trans_le (min_le_left 1 δ)
  have hvδ : dist v u < δ := hdist.trans_le (min_le_right 1 δ)
  have : Nonempty (Set.Icc (0 : ℝ) b) := ⟨⟨0, left_mem_Icc.mpr hb⟩⟩
  rw [ContinuousMap.dist_lt_iff_of_nonempty]
  intro x
  rw [Real.dist_eq, djmDelayOp_apply, djmDelayOp_apply]
  have hint_cont : ∀ w : C(Set.Icc (0 : ℝ) b, ℝ),
      Continuous fun t : ℝ ↦ f t (fun i ↦ w (Set.projIcc 0 b hb (q i * t))) := fun w ↦
    hf.comp (continuous_id.prodMk (continuous_pi fun i ↦
      w.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))))
  have hi_v := (hint_cont v).intervalIntegrable (μ := volume) 0 (x : ℝ)
  have hi_u := (hint_cont u).intervalIntegrable (μ := volume) 0 (x : ℝ)
  rw [← intervalIntegral.integral_sub hi_v hi_u, ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (x : ℝ),
      ‖f t (fun i ↦ v (Set.projIcc 0 b hb (q i * t))) -
          f t (fun i ↦ u (Set.projIcc 0 b hb (q i * t)))‖ ≤ ε / (b + 1) := by
    intro t ht
    have ht_b : t ∈ Set.Icc 0 b := ⟨ht.1, ht.2.trans x.2.2⟩
    let p₁ : ℝ × (Fin (n + 1) → ℝ) := (t, fun i ↦ v (Set.projIcc 0 b hb (q i * t)))
    let p₂ : ℝ × (Fin (n + 1) → ℝ) := (t, fun i ↦ u (Set.projIcc 0 b hb (q i * t)))
    have hp₁ : p₁ ∈ K := ⟨ht_b, fun i _ ↦ abs_le.mp (by
      have hd : |v (Set.projIcc 0 b hb (q i * t)) - u (Set.projIcc 0 b hb (q i * t))| < 1 := by
        rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist _).trans_lt hv1
      have htri := abs_add_le (v (Set.projIcc 0 b hb (q i * t)) -
        u (Set.projIcc 0 b hb (q i * t))) (u (Set.projIcc 0 b hb (q i * t)))
      have hu := u.norm_coe_le_norm (Set.projIcc 0 b hb (q i * t))
      rw [Real.norm_eq_abs] at hu
      rw [sub_add_cancel] at htri
      dsimp only [R, p₁]; linarith)⟩
    have hp₂ : p₂ ∈ K := ⟨ht_b, fun i _ ↦ abs_le.mp ((u.norm_coe_le_norm _).trans (by simp [R]))⟩
    have hp_dist : dist p₁ p₂ < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [p₁, p₂] using hδ, (dist_pi_lt_iff hδ).mpr fun i ↦
        (ContinuousMap.dist_apply_le_dist _).trans_lt hvδ⟩
    exact (hδ_unif p₁ hp₁ p₂ hp₂ hp_dist).le
  calc ‖∫ t in (0 : ℝ)..(x : ℝ),
          (f t (fun i ↦ v (Set.projIcc 0 b hb (q i * t))) -
            f t (fun i ↦ u (Set.projIcc 0 b hb (q i * t))))‖
      ≤ ∫ t in (0 : ℝ)..(x : ℝ),
          ‖f t (fun i ↦ v (Set.projIcc 0 b hb (q i * t))) -
            f t (fun i ↦ u (Set.projIcc 0 b hb (q i * t)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm x.2.1
    _ ≤ ∫ _ in (0 : ℝ)..(x : ℝ), ε / (b + 1) :=
        intervalIntegral.integral_mono_on x.2.1 (hi_v.sub hi_u).norm intervalIntegrable_const hpt
    _ = (x : ℝ) * (ε / (b + 1)) := by simp [mul_div_assoc']
    _ ≤ b * (ε / (b + 1)) := mul_le_mul_of_nonneg_right x.2.2 hεb.le
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < b + 1)]; nlinarith

/-- On `[0, b]`, the nonlinear proportional-delay DJM terms coincide with the abstract DJM terms
`Preliminaries.djmTerm` on the Banach space `C(Set.Icc 0 b, ℝ)` with linear part `0` and
nonlinear operator `djmDelayOp`. -/
theorem djmDelayTerm_eq_djmTerm_on_Icc {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (yInit b : ℝ) (hb : 0 ≤ b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hf : Continuous (Function.uncurry f)) (m : ℕ) (x : Set.Icc (0 : ℝ) b) :
    djmDelayTerm f q yInit m (x : ℝ) =
      djmTerm (0 : C(Set.Icc (0 : ℝ) b, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) b, ℝ))
        (djmDelayOp f q b hb hf) (ContinuousMap.const (Set.Icc (0 : ℝ) b) yInit) m x := by
  let L0 : C(Set.Icc (0 : ℝ) b, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) b, ℝ) := 0
  let Nop := djmDelayOp f q b hb hf
  let f₀ := ContinuousMap.const (Set.Icc (0 : ℝ) b) yInit
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    cases m with
    | zero =>
      simp [djmDelayTerm_zero, djmTerm_zero]
    | succ m =>
      cases m with
      | zero =>
        rw [djmDelayTerm_succ, djmTerm_succ]
        simp [zero_apply, djmNonlin_zero, djmTerm_zero, djmDelayOp_apply]
      | succ k =>
        rw [djmDelayTerm_succ, djmTerm_succ]
        simp only [zero_apply, zero_add, djmNonlin_succ, ContinuousMap.sub_apply, djmDelayOp_apply]
        have hsum_eq : ∀ r ≤ k + 1, ∀ z : Set.Icc (0 : ℝ) b,
            (∑ j ∈ Finset.range (r + 1), djmDelayTerm f q yInit j (z : ℝ)) =
              (∑ j ∈ Finset.range (r + 1), djmTerm L0 Nop f₀ j) z := by
          intro r hr z
          rw [ContinuousMap.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact ih j (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ hr)) z
        have hint : ∀ r ≤ k + 1, IntervalIntegrable
            (fun t : ℝ ↦
              f t (fun i ↦ (∑ j ∈ Finset.range (r + 1), djmTerm L0 Nop f₀ j)
                (Set.projIcc 0 b hb (q i * t)))) volume 0 (x : ℝ) := fun r _ ↦
          (hf.comp (continuous_id.prodMk (continuous_pi fun i ↦
            (∑ j ∈ Finset.range (r + 1), djmTerm L0 Nop f₀ j).continuous.comp
              (continuous_projIcc.comp (continuous_const.mul continuous_id))))).intervalIntegrable
            0 (x : ℝ)
        rw [← intervalIntegral.integral_sub (hint (k + 1) le_rfl) (hint k (Nat.le_succ k))]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le x.2.1] at ht
        have ht_b : t ∈ Set.Icc 0 b := ⟨ht.1, ht.2.trans x.2.2⟩
        have harg : ∀ r ≤ k + 1,
            (fun i ↦ ∑ j ∈ Finset.range (r + 1), djmDelayTerm f q yInit j (q i * t)) =
              fun i ↦ (∑ j ∈ Finset.range (r + 1), djmTerm L0 Nop f₀ j)
                (Set.projIcc 0 b hb (q i * t)) := fun r hr ↦ by
          ext i
          have hqi : q i * t ∈ Set.Icc 0 b := delay_mem_Icc (hq i) ht_b
          rw [Set.projIcc_of_mem hb hqi]
          exact hsum_eq r hr ⟨q i * t, hqi⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [harg (k + 1) le_rfl, harg k (Nat.le_succ k)]

/-- Fixed-point connection via `Preliminaries.djm_fixedPoint_of_hasSum`: if the restricted DJM
terms are `HasSum` to `u` in `C(Set.Icc 0 b, ℝ)`, then `u` satisfies the Volterra fixed-point
equation on `[0, b]`. -/
theorem djmDelay_fixedPoint_of_hasSum {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (yInit b : ℝ) (hb : 0 ≤ b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hf : Continuous (Function.uncurry f)) (u : C(Set.Icc (0 : ℝ) b, ℝ))
    (hu : HasSum (fun m : ℕ ↦
        (⟨fun x : Set.Icc (0 : ℝ) b ↦ djmDelayTerm f q yInit m (x : ℝ),
          (continuous_djmDelayTerm hf q yInit m).comp continuous_subtype_val⟩ :
          C(Set.Icc (0 : ℝ) b, ℝ))) u) :
    ∀ x : Set.Icc (0 : ℝ) b,
      u x = yInit + ∫ t in (0 : ℝ)..(x : ℝ), f t (fun i ↦ u (Set.projIcc 0 b hb (q i * t))) := by
  let L0 : C(Set.Icc (0 : ℝ) b, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) b, ℝ) := 0
  let Nop := djmDelayOp f q b hb hf
  let f₀ := ContinuousMap.const (Set.Icc (0 : ℝ) b) yInit
  have hu' : HasSum (djmTerm L0 Nop f₀) u := by
    refine hu.congr_fun fun m ↦ ?_
    ext x
    exact (djmDelayTerm_eq_djmTerm_on_Icc f q yInit b hb hq hf m x).symm
  have hfix := djm_fixedPoint_of_hasSum L0 Nop f₀ u hu'
    (continuous_djmDelayOp f q b hb hf).continuousAt
  intro x
  have hpt := congrArg (fun w : C(Set.Icc (0 : ℝ) b, ℝ) ↦ w x) hfix
  simpa [L0, Nop, f₀, ContinuousMap.add_apply, zero_apply, djmDelayOp_apply] using hpt

/-- When the right-hand side is linear `f _ v = ∑ i, a i * v i` and `yInit = 1`, the nonlinear
DJM terms agree identically with the Picard sequence `picardLinearSeq`. -/
theorem djmDelayTerm_linear_eq_picard {n : ℕ} (a q : Fin (n + 1) → ℝ) (m : ℕ) (x : ℝ) :
    djmDelayTerm (fun _ v ↦ ∑ i : Fin (n + 1), a i * v i) q 1 m x = picardLinearSeq a q m x := by
  let f : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun _ v ↦ ∑ i : Fin (n + 1), a i * v i
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    cases m with
    | zero =>
      simp [djmDelayTerm_zero, picardLinearSeq_zero]
    | succ m =>
      cases m with
      | zero =>
        rw [djmDelayTerm_one, picardLinearSeq_succ]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp [picardLinearSeq_zero]
      | succ k =>
        rw [djmDelayTerm_succ_succ, picardLinearSeq_succ]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [f]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [djmDelayPartialSum_succ, mul_add, add_sub_cancel_left]
        exact congrArg (a i * ·) (ih (k + 1) (Nat.lt_succ_self (k + 1)) (q i * t))

/-- Under `|qᵢ| ≤ 1`, the linear DJM series converges to `specialRReal a q x`. -/
theorem hasSum_djmDelayTerm_linear {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1)
    (x : ℝ) :
    HasSum (fun m : ℕ ↦ djmDelayTerm (fun _ v ↦ ∑ i : Fin (n + 1), a i * v i) q 1 m x)
      (specialRReal a q x) := by
  refine (hasSum_picardLinearSeq (a := a) hq x).congr_fun fun m ↦ ?_
  exact djmDelayTerm_linear_eq_picard a q m x

/-- Predicate expressing that `y : ℝ → ℝ` is a continuously differentiable solution on `[0, b]`
to the multiple-proportional-delay initial value problem
`y'(x) = f(x, y(q₀ x), ..., y(qₙ x))`, `y(0) = yInit`. -/
def IsProportionalDelaySol {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (b yInit : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = yInit ∧ ContinuousOn y (Set.Icc 0 b) ∧
    ∀ x ∈ Set.Icc 0 b, HasDerivWithinAt y (f x (fun i ↦ y (q i * x))) (Set.Icc 0 b) x

/-- Definitional unfolding of `IsProportionalDelaySol`. -/
theorem isProportionalDelaySol_def {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (b yInit : ℝ) (y : ℝ → ℝ) :
    IsProportionalDelaySol f q b yInit y =
      (y 0 = yInit ∧ ContinuousOn y (Set.Icc 0 b) ∧
        ∀ x ∈ Set.Icc 0 b, HasDerivWithinAt y (f x (fun i ↦ y (q i * x))) (Set.Icc 0 b) x) :=
  rfl

/-- Equivalence characterization of `IsProportionalDelaySol`. -/
@[simp, grind =]
theorem isProportionalDelaySol_iff {n : ℕ} (f : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (q : Fin (n + 1) → ℝ) (b yInit : ℝ) (y : ℝ → ℝ) :
    IsProportionalDelaySol f q b yInit y ↔
      y 0 = yInit ∧ ContinuousOn y (Set.Icc 0 b) ∧
        ∀ x ∈ Set.Icc 0 b, HasDerivWithinAt y (f x (fun i ↦ y (q i * x))) (Set.Icc 0 b) x :=
  Iff.rfl

/-- Integral equation equivalence for `IsProportionalDelaySol` on `[0, b]` when `0 < b` and the
composite right-hand side `t ↦ f t (fun i ↦ y (q i * t))` is continuous on `[0, b]`. -/
theorem isProportionalDelaySol_iff_integral {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit : ℝ} {y : ℝ → ℝ} (hb : 0 < b)
    (hcont : ContinuousOn (fun t ↦ f t (fun i ↦ y (q i * t))) (Set.Icc 0 b)) :
    IsProportionalDelaySol f q b yInit y ↔
      ContinuousOn y (Set.Icc 0 b) ∧
        ∀ x ∈ Set.Icc 0 b, y x = yInit + ∫ t in (0 : ℝ)..x, f t (fun i ↦ y (q i * t)) := by
  constructor
  · rintro ⟨hy0, hy_cont, hy_deriv⟩
    refine ⟨hy_cont, fun x hx ↦ ?_⟩
    have hint : IntervalIntegrable (fun t ↦ f t (fun i ↦ y (q i * t))) volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
      exact (hcont.mono (Set.Icc_subset_Icc_right hx.2)).integrableOn_Icc
    have hsub := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
      (hy_cont.mono (Set.Icc_subset_Icc_right hx.2)) (fun t ht ↦
        ((hy_deriv t (Set.Icc_subset_Icc_right hx.2 (Set.Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))).hasDerivWithinAt) hint
    rw [hy0] at hsub
    linarith
  · rintro ⟨hy_cont, hint_eq⟩
    have h0 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb.le⟩
    have hy0 : y 0 = yInit := by simpa using hint_eq 0 h0
    refine ⟨hy0, hy_cont, fun x hx ↦ ?_⟩
    have hint_all : IntervalIntegrable (fun t ↦ f t (fun i ↦ y (q i * t))) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb.le]
      exact hcont.integrableOn_Icc
    have hftc : HasDerivWithinAt (fun u ↦ yInit + ∫ t in (0 : ℝ)..u, f t (fun i ↦ y (q i * t)))
        (f x (fun i ↦ y (q i * x))) (Set.Icc 0 b) x := by
      have : Fact (x ∈ Set.Icc 0 b) := ⟨hx⟩
      refine (intervalIntegral.integral_hasDerivWithinAt_right ?_ ?_ ?_).const_add yInit
      · exact hint_all.mono_set
          (by rw [Set.uIcc_of_le hb.le, Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)
      · exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
      · exact hcont x hx
    exact hftc.congr (fun t ht ↦ hint_eq t ht) (hint_eq x hx)

end DJMDelayDefinitions

/-! ### 2. Counterexample to the Unamended Rectangle Convergence Statement -/

section Counterexample

private lemma counterexample_continuous : Continuous (Function.uncurry
    fun (_ : ℝ) (v : Fin 2 → ℝ) ↦ 256 + (v 0 + v 1) / 2 + (max (v 0 - 1) 0) ^ 2) :=
  (continuous_const.add ((((continuous_apply 0).comp continuous_snd).add
    ((continuous_apply 1).comp continuous_snd)).div_const 2)).add
    (((((continuous_apply 0).comp continuous_snd).sub continuous_const).max
      continuous_const).pow 2)

private lemma counterexample_lower_bound :
    let q : Fin 2 → ℝ := ![1, 1 / 2]
    let f : ℝ → (Fin 2 → ℝ) → ℝ :=
      fun _ v ↦ 256 + (v 0 + v 1) / 2 + (max (v 0 - 1) 0) ^ 2
    ∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      djmDelayTerm f q (1 / 2) m x ≥ (2 : ℝ) ^ (2 * 2 ^ m + m + 2) * (x - 1 / 2) ^ (2 ^ m - 1) := by
  intro q f
  let y := djmDelayTerm f q (1 / 2)
  let S := djmDelayPartialSum f q (1 / 2)
  have hS0 : ∀ s, S 0 s = 1 / 2 := djmDelayPartialSum_zero f q (1 / 2)
  have hSs : ∀ k s, S (k + 1) s = S k s + y (k + 1) s := djmDelayPartialSum_succ f q (1 / 2)
  have hSdef : ∀ r s, S r s = ∑ j ∈ Finset.range (r + 1), y j s :=
    djmDelayPartialSum_def f q (1 / 2)
  have hy0_eq : ∀ s, y 0 s = 1 / 2 := djmDelayTerm_zero f q (1 / 2)
  have hy1_eq : ∀ s, y 1 s = (513 / 2) * s := fun s ↦ by
    rw [show y 1 s = ∫ t in (0 : ℝ)..s, f t (fun _ ↦ 1 / 2) from djmDelayTerm_one f q (1 / 2) s,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]; dsimp only [f]; norm_num; ring
  have hy_ss : ∀ k s, y (k + 2) s =
      ∫ t in (0 : ℝ)..s, (f t (fun i ↦ S (k + 1) (q i * t)) - f t (fun i ↦ S k (q i * t))) :=
    djmDelayTerm_succ_succ f q (1 / 2)
  have hf_mono : ∀ t (u v : Fin 2 → ℝ), (∀ i, u i ≤ v i) → f t u ≤ f t v := fun _ u v huv ↦ by
    have hsq : (max (u 0 - 1) 0) ^ 2 ≤ (max (v 0 - 1) 0) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right (huv 0) 1) le_rfl) 2
    dsimp [f]; linarith [huv 0, huv 1]
  have hq_nn : ∀ i : Fin 2, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hmain : ∀ m : ℕ, ∀ x : ℝ, 0 ≤ x → 0 ≤ y m x ∧ (1 ≤ m → x ∈ Set.Icc (1 / 2 : ℝ) 1 →
      (2 : ℝ) ^ (2 * 2 ^ m + m + 2) * (x - 1 / 2) ^ (2 ^ m - 1) ≤ y m x) := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro x hx; rcases m with _ | _ | m
    · refine ⟨by rw [hy0_eq]; norm_num, fun h _ ↦ by omega⟩
    · rw [hy1_eq]; refine ⟨by linarith, fun _ hxI ↦ ?_⟩; norm_num; linarith [hxI.1]
    · have hint_nn : ∀ t : ℝ, 0 ≤ t →
          0 ≤ f t (fun i ↦ S (m + 1) (q i * t)) - f t (fun i ↦ S m (q i * t)) := fun t ht ↦ by
        refine sub_nonneg.mpr (hf_mono t (fun i ↦ S m (q i * t)) (fun i ↦ S (m + 1) (q i * t))
          fun i ↦ ?_)
        rw [hSs]; exact le_add_of_nonneg_right
          (ih (m + 1) (Nat.lt_succ_self _) (q i * t) (mul_nonneg (hq_nn i) ht)).1
      have hS_cont : ∀ r, Continuous (S r) := fun r ↦ continuous_finsetSum _ fun j _ ↦
        continuous_djmDelayTerm counterexample_continuous q (1 / 2) j
      have hcont_rhs : Continuous fun t : ℝ ↦
          f t (fun i ↦ S (m + 1) (q i * t)) - f t (fun i ↦ S m (q i * t)) :=
        (counterexample_continuous.comp (continuous_id.prodMk (continuous_pi fun i ↦
          (hS_cont (m + 1)).comp (continuous_const.mul continuous_id)))).sub
          (counterexample_continuous.comp (continuous_id.prodMk (continuous_pi fun i ↦
            (hS_cont m).comp (continuous_const.mul continuous_id))))
      refine ⟨by rw [hy_ss]; exact intervalIntegral.integral_nonneg hx fun t ht ↦ hint_nn t ht.1,
        fun _ hxI ↦ ?_⟩
      have hstep : ∀ t ∈ Set.Icc (1 / 2 : ℝ) x,
          (2 : ℝ) ^ (2 * (2 * 2 ^ (m + 1) + (m + 1) + 2)) * (t - 1 / 2) ^ (2 ^ (m + 2) - 2) ≤
            f t (fun i ↦ S (m + 1) (q i * t)) - f t (fun i ↦ S m (q i * t)) := by
        intro t ht
        have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1
        have hsq1 : ((2 : ℝ) ^ (2 * 2 ^ (m + 1) + (m + 1) + 2) * (t - 1 / 2) ^
            (2 ^ (m + 1) - 1)) ^ 2 ≤ (max (S (m + 1) t - 1) 0) ^ 2 - (max (S m t - 1) 0) ^ 2 := by
          rcases m with _ | k
          · rw [hS0, hSs, hS0, hy1_eq, show max ((1 / 2 : ℝ) - 1) 0 = 0 by norm_num,
              zero_pow (by norm_num), sub_zero,
              show (2 : ℝ) ^ (2 * 2 ^ (0 + 1) + (0 + 1) + 2) = 128 by norm_num,
              show 2 ^ (0 + 1) - 1 = 1 by norm_num, pow_one]
            exact pow_le_pow_left₀ (by linarith [ht.1]) (le_max_of_le_left (by linarith [ht.1])) 2
          · have hS1 : 1 ≤ S (k + 1) t := by
              rw [hSdef, Finset.sum_range_succ', Finset.sum_range_succ', hy0_eq, hy1_eq]
              linarith [ht.1, Finset.sum_nonneg fun j (hj : j ∈ Finset.range k) ↦
                (ih (j + 2) (by have := Finset.mem_range.mp hj; omega) t ht0).1]
            have hut := ih (k + 2) (Nat.lt_succ_self _) t ht0
            set a := S (k + 1) t - 1; have ha : 0 ≤ a := sub_nonneg.mpr hS1
            have hsq_s : (y (k + 2) t) ^ 2 ≤
                (max (S (k + 2) t - 1) 0) ^ 2 - (max (S (k + 1) t - 1) 0) ^ 2 := by
              rw [hSs, show S (k + 1) t + y (k + 2) t - 1 = a + y (k + 2) t by dsimp [a]; ring,
                max_eq_left (add_nonneg ha hut.1), max_eq_left ha]; nlinarith [hut.1]
            exact (pow_le_pow_left₀ (mul_nonneg (by positivity)
              (pow_nonneg (sub_nonneg.mpr ht.1) _))
              (hut.2 (Nat.succ_pos _) ⟨ht.1, ht.2.trans hxI.2⟩) 2).trans hsq_s
        have hlin : 0 ≤ f t (fun i ↦ S (m + 1) (q i * t)) - f t (fun i ↦ S m (q i * t)) -
            ((max (S (m + 1) t - 1) 0) ^ 2 - (max (S m t - 1) 0) ^ 2) := by
          simp only [f, show q 0 = 1 from rfl, show q 1 = 1 / 2 from rfl, one_mul, hSs]
          rw [show 1 / 2 * t = t / 2 by ring]
          linarith [(ih (m + 1) (Nat.lt_succ_self _) t ht0).1,
            (ih (m + 1) (Nat.lt_succ_self _) (t / 2) (by linarith)).1]
        have hexp : 2 * (2 ^ (m + 1) - 1) = 2 ^ (m + 2) - 2 := by
          have := Nat.one_le_pow (m + 1) 2 (by norm_num); rw [pow_succ' 2 (m + 1)]; omega
        have hpow : ((2 : ℝ) ^ (2 * 2 ^ (m + 1) + (m + 1) + 2) *
            (t - 1 / 2) ^ (2 ^ (m + 1) - 1)) ^ 2 = (2 : ℝ) ^ (2 * (2 * 2 ^ (m + 1) + (m + 1) + 2)) *
            (t - 1 / 2) ^ (2 ^ (m + 2) - 2) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (_ + _ + 2) 2, mul_comm (_ - 1) 2, hexp]
        linarith
      have hint_mono := intervalIntegral.integral_mono_on hxI.1
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow _)).intervalIntegrable
          (μ := volume) (1 / 2) x) (hcont_rhs.intervalIntegrable (μ := volume) (1 / 2) x) hstep
      have hge2 : 2 ≤ 2 ^ (m + 2) := Nat.le_self_pow (by omega) 2
      have hint_eval : ∫ t in (1 / 2 : ℝ)..x, (2 : ℝ) ^ (2 * (2 * 2 ^ (m + 1) + (m + 1) + 2)) *
          (t - 1 / 2) ^ (2 ^ (m + 2) - 2) = (2 : ℝ) ^ (2 * (2 * 2 ^ (m + 1) + (m + 1) + 2)) /
            ((2 ^ (m + 2) - 1 : ℕ) : ℝ) * (x - 1 / 2) ^ (2 ^ (m + 2) - 1) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
          (fun u : ℝ ↦ u ^ (2 ^ (m + 2) - 2)) (1 / 2), sub_self, integral_pow,
          zero_pow (Nat.succ_ne_zero _), sub_zero, ← Nat.cast_add_one,
          show (2 ^ (m + 2) - 2) + 1 = 2 ^ (m + 2) - 1 by omega]; ring
      have hcoeff : (2 : ℝ) ^ (2 * 2 ^ (m + 2) + (m + 2) + 2) ≤
          (2 : ℝ) ^ (2 * (2 * 2 ^ (m + 1) + (m + 1) + 2)) / ((2 ^ (m + 2) - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 ^ (m + 2) - 1)),
          show (2 : ℝ) ^ (2 * (2 * 2 ^ (m + 1) + (m + 1) + 2)) =
            (2 : ℝ) ^ (2 * 2 ^ (m + 2) + (m + 2) + 2) * (2 : ℝ) ^ (m + 2) by
              rw [← pow_add]; congr 1; rw [pow_succ' 2 (m + 1)]; omega]
        have hreal : ((2 ^ (m + 2) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
          exact_mod_cast Nat.sub_le (2 ^ (m + 2)) 1
        exact mul_le_mul_of_nonneg_left hreal (by positivity)
      refine (mul_le_mul_of_nonneg_right hcoeff
        (pow_nonneg (sub_nonneg.mpr hxI.1) _)).trans ((hint_eval ▸ hint_mono).trans ?_)
      rw [hy_ss, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_rhs.intervalIntegrable 0 (1 / 2)) (hcont_rhs.intervalIntegrable (1 / 2) x)]
      exact le_add_of_nonneg_left
        (intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ hint_nn t ht.1)
  exact fun m hm x hx ↦ (hmain m x ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1)).2 hm hx

private lemma counterexample_term_one_ge_one (m : ℕ) (hm : 1 ≤ m) :
    let q : Fin 2 → ℝ := ![1, 1 / 2]
    let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ v ↦ 256 + (v 0 + v 1) / 2 + (max (v 0 - 1) 0) ^ 2
    (1 : ℝ) ≤ djmDelayTerm f q (1 / 2) m 1 := by
  have hm_lb := counterexample_lower_bound m hm 1 ⟨by norm_num, le_rfl⟩
  rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow] at hm_lb
  exact ((le_mul_inv_iff₀ (by positivity)).mpr ((one_mul ((2 : ℝ) ^ (2 ^ m - 1))).symm ▸
    pow_le_pow_right₀ (by norm_num) (by omega))).trans hm_lb

/-- Counterexample refuting the unamended rectangle convergence claim: with `n = 1`, `b = 1`,
`q = ![1, 1 / 2]`, `yInit = 1 / 2`, `δ = ![1, 1]`, `M = 257`, `L = ![1 / 2, 1 / 2]`, and
`f _ v = 256 + (v 0 + v 1) / 2 + (max (v 0 - 1) 0) ^ 2`, `f` is continuous, bounded by `M`, and
`L`-Lipschitz on `[0, 1] × [-1, 1]^2` with `|yInit| < δ i`, yet `djmDelayTerm f q (1 / 2) m x ≥
2^(2*2^m + m + 2) * (x - 1/2)^(2^m - 1)` for `m ≥ 1` on `[1 / 2, 1]`, failing summability at `1`. -/
theorem thm_3_1_counterexample_blowup :
    let q : Fin 2 → ℝ := ![1, 1 / 2]
    let δ : Fin 2 → ℝ := ![1, 1]
    let L : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let M : ℝ := 257
    let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ v ↦ 256 + (v 0 + v 1) / 2 + (max (v 0 - 1) 0) ^ 2
    Continuous (Function.uncurry f) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v : Fin 2 → ℝ, (∀ i, |v i| ≤ δ i) → |f x v| ≤ M) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v u : Fin 2 → ℝ,
        (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i|) ∧
      (∀ i, |(1 / 2 : ℝ)| < δ i) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, djmDelayTerm f q (1 / 2) m x ≥
          (2 : ℝ) ^ (2 * 2 ^ m + m + 2) * (x - 1 / 2) ^ (2 ^ m - 1)) ∧
      ¬ Summable fun m : ℕ ↦ djmDelayTerm f q (1 / 2) m 1 := by
  intro q δ L M f
  have hf_rect : ∀ x (v : Fin 2 → ℝ), (∀ i, |v i| ≤ δ i) →
      f x v = 256 + (v 0 + v 1) / 2 := fun _ v hv ↦ by
    simp [f, max_eq_right (sub_nonpos.mpr (abs_le.mp (by simpa [δ] using hv 0)).2)]
  have hf_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v : Fin 2 → ℝ,
      (∀ i, |v i| ≤ δ i) → |f x v| ≤ M := fun x _ v hv ↦ by
    rw [hf_rect x v hv, abs_le]; dsimp [M]
    have h0 := abs_le.mp (by simpa [δ] using hv 0)
    have h1 := abs_le.mp (by simpa [δ] using hv 1); constructor <;> linarith
  have hf_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v u : Fin 2 → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i| := by
    intro x _ v u hv hu
    rw [hf_rect x v hv, hf_rect x u hu, show 256 + (v 0 + v 1) / 2 - (256 + (u 0 + u 1) / 2) =
      (v 0 - u 0) / 2 + (v 1 - u 1) / 2 by ring]
    simp only [L, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := abs_add_le ((v 0 - u 0) / 2) ((v 1 - u 1) / 2)
    rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num] at h; linarith
  refine ⟨counterexample_continuous, hf_bound, hf_lip,
    fun i ↦ by fin_cases i <;> norm_num [δ], counterexample_lower_bound, fun hs ↦ ?_⟩
  linarith [ge_of_tendsto hs.tendsto_atTop_zero
    (Filter.eventually_atTop.mpr ⟨1, counterexample_term_one_ge_one⟩)]

/-- Non-convergence corollary: the DJM partial sums for the counterexample do not converge
uniformly (or even pointwise at `x = 1`) to any function on `[0, 1]`. -/
theorem not_thm_3_1_uniform_convergence :
    let q : Fin 2 → ℝ := ![1, 1 / 2]
    let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ v ↦ 256 + (v 0 + v 1) / 2 + (max (v 0 - 1) 0) ^ 2
    ¬ ∃ y : ℝ → ℝ, TendstoUniformlyOn
      (fun N x ↦ ∑ m ∈ Finset.range N, djmDelayTerm f q (1 / 2) m x) y atTop (Set.Icc 0 1) := by
  intro q f ⟨y, hy⟩
  have ht := hy.tendsto_at (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  have hdiff : Tendsto (fun N ↦ djmDelayTerm f q (1 / 2) N 1) atTop (𝓝 0) := by
    have hsub := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
    simp only [sub_self] at hsub
    exact hsub.congr fun N ↦ by
      dsimp only [Function.comp_def]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  linarith [ge_of_tendsto hdiff (Filter.eventually_atTop.mpr ⟨1, counterexample_term_one_ge_one⟩)]

end Counterexample

/-! ### 3. Repaired Local Rectangle Theorem: Uniform Convergence, Existence, and Uniqueness -/

section LocalRectangle

/-- Explicit invariance bound `∫₀ᵇ M e^{Lsum (b - s)} ds` equal to `M * b` when `Lsum = 0` and
`(M / Lsum) * (exp(Lsum * b) - 1)` when `Lsum ≠ 0`. -/
noncomputable def rectInvarianceBound (M Lsum b : ℝ) : ℝ :=
  if Lsum = 0 then M * b else M / Lsum * (Real.exp (Lsum * b) - 1)

/-- Definitional unfolding of `rectInvarianceBound`. -/
theorem rectInvarianceBound_def (M Lsum b : ℝ) :
    rectInvarianceBound M Lsum b =
      if Lsum = 0 then M * b else M / Lsum * (Real.exp (Lsum * b) - 1) :=
  rfl

/-- Nonnegativity of `rectInvarianceBound` for nonnegative `M`, `Lsum`, and `b`. -/
theorem rectInvarianceBound_nonneg {M Lsum b : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ Lsum) (hb : 0 ≤ b) :
    0 ≤ rectInvarianceBound M Lsum b := by
  rw [rectInvarianceBound_def]
  split_ifs with h0
  · exact mul_nonneg hM hb
  · have hpos : 0 < Lsum := lt_of_le_of_ne hL (Ne.symm h0)
    have hexp : 1 ≤ Real.exp (Lsum * b) := Real.one_le_exp_iff.mpr (mul_nonneg hL hb)
    exact mul_nonneg (div_nonneg hM hpos.le) (sub_nonneg.mpr hexp)

private lemma sum_majorant_le_rectInvarianceBound {M Lsum b x : ℝ} (hM : 0 ≤ M)
    (hL : 0 ≤ Lsum) (hx : x ∈ Set.Icc 0 b) (N : ℕ) :
    ∑ m ∈ Finset.Ico 1 (N + 1), M * Lsum ^ (m - 1) * x ^ m / (m ! : ℝ) ≤
      rectInvarianceBound M Lsum b := by
  rw [rectInvarianceBound_def]
  split_ifs with h0
  · subst h0
    rcases N with _ | N
    · simp only [zero_add, le_rfl, Finset.Ico_eq_empty_of_le, Finset.sum_empty]
      exact mul_nonneg hM (hx.1.trans hx.2)
    · have hsingle :
          ∑ m ∈ Finset.Ico 1 (N + 2), M * (0 : ℝ) ^ (m - 1) * x ^ m / (m ! : ℝ) = M * x := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro m hm hne
          have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
          simp [zero_pow (by omega : m - 1 ≠ 0)]
        · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) hnot
      rw [hsingle]; exact mul_le_mul_of_nonneg_left hx.2 hM
  · have hLpos : 0 < Lsum := lt_of_le_of_ne hL (Ne.symm h0)
    have hterm :
        ∑ m ∈ Finset.Ico 1 (N + 1), M * Lsum ^ (m - 1) * x ^ m / (m ! : ℝ) =
          M / Lsum * ∑ m ∈ Finset.Ico 1 (N + 1), (Lsum * x) ^ m / (m ! : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hpow : Lsum ^ (m - 1 + 1) = Lsum ^ m := by congr 1; omega
      rw [mul_pow, ← hpow, pow_succ]; field_simp [h0]
    have hexp := NormedSpace.expSeries_div_hasSum_exp (Lsum * x)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hpart : ∑ m ∈ Finset.range (N + 1), (Lsum * x) ^ m / (m ! : ℝ) ≤
        Real.exp (Lsum * x) := by
      simpa [hexp.tsum_eq] using hexp.summable.sum_le_tsum (Finset.range (N + 1)) fun m _ ↦
        div_nonneg (pow_nonneg (mul_nonneg hL hx.1) m) (Nat.cast_nonneg _)
    have hsplit : ∑ m ∈ Finset.range (N + 1), (Lsum * x) ^ m / (m ! : ℝ) =
        1 + ∑ m ∈ Finset.Ico 1 (N + 1), (Lsum * x) ^ m / (m ! : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N)]; simp
    have hsub : ∑ m ∈ Finset.Ico 1 (N + 1), (Lsum * x) ^ m / (m ! : ℝ) ≤
        Real.exp (Lsum * b) - 1 := by
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hL); linarith
    rw [hterm]; exact mul_le_mul_of_nonneg_left hsub (div_nonneg hM hLpos.le)

private lemma continuousOn_comp_delay {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b : ℝ} {δ : Fin (n + 1) → ℝ} {y : ℝ → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)))
    (hy_cont : ContinuousOn y (Set.Icc 0 b))
    (hy_bd : ∀ x ∈ Set.Icc 0 b, ∀ i, |y x| ≤ δ i) :
    ContinuousOn (fun t ↦ f t (fun i ↦ y (q i * t))) (Set.Icc 0 b) := by
  refine hf_cont.comp (continuousOn_id.prodMk (continuousOn_pi.mpr fun i ↦ ?_)) fun t ht ↦ ?_
  · exact hy_cont.comp (continuous_const.mul continuous_id).continuousOn fun s hs ↦
      delay_mem_Icc (hq i) hs
  · exact ⟨ht, fun i _ ↦ abs_le.mp (hy_bd (q i * t) (delay_mem_Icc (hq i) ht) i)⟩

private lemma intervalIntegrable_of_continuousOn_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hg.integrableOn_Icc

private lemma continuousOn_integral_Icc {g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hg : ContinuousOn g (Set.Icc 0 b)) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, g t) (Set.Icc 0 b) := by
  have hint : IntegrableOn g (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb]
    exact hg.integrableOn_Icc
  simpa [Set.uIcc_of_le hb] using
    intervalIntegral.continuousOn_primitive_interval (μ := volume) hint (a := (0 : ℝ))

private lemma prod_Lip_delay_le {n : ℕ} {q L : Fin (n + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hL : ∀ i, 0 ≤ L i) (m : ℕ) :
    ∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j ≤
      (∑ i : Fin (n + 1), L i) ^ (m - 1) := by
  calc ∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j
      ≤ ∏ _j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i := by
        refine Finset.prod_le_prod₀
          (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL i) (pow_nonneg (hq i).1 j))
          fun j _ ↦ Finset.sum_le_sum fun i _ ↦
            mul_le_of_le_one_right (hL i) (pow_le_one₀ (hq i).1 (hq i).2)
    _ = (∑ i : Fin (n + 1), L i) ^ (m - 1) := by simp [Finset.prod_const, Nat.card_Ico]

private lemma djm_rectangle_bounds_core {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit M : ℝ} {δ L : Fin (n + 1) → ℝ}
    (hb : 0 < b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hM : 0 ≤ M) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)))
    (hf_init : ∀ x ∈ Set.Icc 0 b, |f x (fun _ ↦ yInit)| ≤ M)
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i|)
    (hinv : ∀ i, |yInit| + rectInvarianceBound M (∑ j, L j) b ≤ δ i) :
    ∀ m : ℕ, ContinuousOn (djmDelayTerm f q yInit m) (Set.Icc 0 b) ∧
      (∀ x ∈ Set.Icc 0 b, ∀ i, |djmDelayPartialSum f q yInit m x| ≤ δ i) ∧
      (1 ≤ m → ∀ x ∈ Set.Icc 0 b,
        |djmDelayTerm f q yInit m x| ≤
          M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ)) := by
  let Lsum : ℝ := ∑ i : Fin (n + 1), L i
  have hLsum : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ hL i
  have hrect_nn : 0 ≤ rectInvarianceBound M Lsum b := rectInvarianceBound_nonneg hM hLsum hb.le
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hS_cont : ∀ k < m, ContinuousOn (djmDelayPartialSum f q yInit k) (Set.Icc 0 b) :=
      fun k hk ↦ continuousOn_finsetSum (Finset.range (k + 1)) fun j hj ↦
        (ih j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).1
    rcases m with _ | m
    · refine ⟨continuousOn_const.congr fun x _ ↦ djmDelayTerm_zero f q yInit x, fun x _ i ↦ ?_,
        fun h1 ↦ absurd h1 (by omega)⟩
      rw [djmDelayPartialSum_zero]; linarith [hinv i, hrect_nn]
    · rcases m with _ | k
      · have hint_cont : ContinuousOn (fun t ↦ f t (fun _ ↦ yInit)) (Set.Icc 0 b) :=
          hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, fun i _ ↦
            abs_le.mp (by linarith [hinv i, hrect_nn])⟩
        have h1_cont : ContinuousOn (djmDelayTerm f q yInit 1) (Set.Icc 0 b) :=
          (continuousOn_integral_Icc hb.le hint_cont).congr fun x _ ↦ djmDelayTerm_one f q yInit x
        have h1_bd : ∀ x ∈ Set.Icc 0 b,
            |djmDelayTerm f q yInit 1 x| ≤
              M * (∏ j ∈ Finset.Ico 1 1, ∑ i : Fin (n + 1), L i * q i ^ j) *
                x ^ 1 / ((1 : ℕ)! : ℝ) := by
          intro x hx
          rw [djmDelayTerm_one, Finset.Ico_self, Finset.prod_empty, mul_one, pow_one,
            Nat.factorial_one, Nat.cast_one, div_one, ← Real.norm_eq_abs]
          have hint_x := intervalIntegrable_of_continuousOn_Icc hx.1
            (hint_cont.mono (Set.Icc_subset_Icc_right hx.2))
          have hmono := intervalIntegral.integral_mono_on hx.1 hint_x.norm intervalIntegrable_const
            fun t ht ↦ by simpa [Real.norm_eq_abs] using hf_init t ⟨ht.1, ht.2.trans hx.2⟩
          exact (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
            (by simpa [mul_comm] using hmono)
        have hS1_bd : ∀ x ∈ Set.Icc 0 b, ∀ i, |djmDelayPartialSum f q yInit 1 x| ≤ δ i := by
          intro x hx i
          rw [djmDelayPartialSum_succ, djmDelayPartialSum_zero]
          have h1x := h1_bd x hx
          simp only [Finset.Ico_self, Finset.prod_empty, mul_one, pow_one, Nat.factorial_one,
            Nat.cast_one, div_one] at h1x
          have hmaj : M * x ≤ rectInvarianceBound M Lsum b := by
            simpa using sum_majorant_le_rectInvarianceBound hM hLsum hx 1
          calc |yInit + djmDelayTerm f q yInit 1 x|
              ≤ |yInit| + |djmDelayTerm f q yInit 1 x| := abs_add_le _ _
            _ ≤ |yInit| + M * x := by gcongr
            _ ≤ |yInit| + rectInvarianceBound M Lsum b := by gcongr
            _ ≤ δ i := hinv i
        exact ⟨h1_cont, hS1_bd, fun _ ↦ h1_bd⟩
      · have hint_cont : ContinuousOn (fun t ↦
            f t (fun i ↦ djmDelayPartialSum f q yInit (k + 1) (q i * t)) -
              f t (fun i ↦ djmDelayPartialSum f q yInit k (q i * t))) (Set.Icc 0 b) :=
          (continuousOn_comp_delay hq hf_cont (hS_cont (k + 1) (Nat.lt_succ_self _))
            (ih (k + 1) (Nat.lt_succ_self _)).2.1).sub
            (continuousOn_comp_delay hq hf_cont (hS_cont k (by omega)) (ih k (by omega)).2.1)
        have hm_cont : ContinuousOn (djmDelayTerm f q yInit (k + 2)) (Set.Icc 0 b) :=
          (continuousOn_integral_Icc hb.le hint_cont).congr fun x _ ↦
            djmDelayTerm_succ_succ f q yInit k x
        have hm_bd : ∀ x ∈ Set.Icc 0 b,
            |djmDelayTerm f q yInit (k + 2) x| ≤
              M * (∏ j ∈ Finset.Ico 1 (k + 2), ∑ i : Fin (n + 1), L i * q i ^ j) *
                x ^ (k + 2) / (((k + 2)!) : ℝ) := by
          intro x hx
          rw [djmDelayTerm_succ_succ, ← Real.norm_eq_abs]
          have hint_x := intervalIntegrable_of_continuousOn_Icc hx.1
            (hint_cont.mono (Set.Icc_subset_Icc_right hx.2))
          let P : ℝ := ∏ j ∈ Finset.Ico 1 (k + 1), ∑ i : Fin (n + 1), L i * q i ^ j
          let P' : ℝ := ∏ j ∈ Finset.Ico 1 (k + 2), ∑ i : Fin (n + 1), L i * q i ^ j
          have hP'_eq : P' = P * ∑ i : Fin (n + 1), L i * q i ^ (k + 1) := by
            simpa [P, P'] using Finset.prod_Ico_succ_top (Nat.succ_pos k)
              (fun j ↦ ∑ i : Fin (n + 1), L i * q i ^ j)
          have hpt : ∀ t ∈ Set.Icc (0 : ℝ) x,
              ‖f t (fun i ↦ djmDelayPartialSum f q yInit (k + 1) (q i * t)) -
                  f t (fun i ↦ djmDelayPartialSum f q yInit k (q i * t))‖ ≤
                (M * P' / (((k + 1)!) : ℝ)) * t ^ (k + 1) := by
            intro t ht
            have ht_b : t ∈ Set.Icc 0 b := ⟨ht.1, ht.2.trans hx.2⟩
            rw [Real.norm_eq_abs]
            refine (hf_lip t ht_b _ _
              (fun i ↦ (ih (k + 1) (Nat.lt_succ_self _)).2.1
                (q i * t) (delay_mem_Icc (hq i) ht_b) i)
              (fun i ↦ (ih k (by omega)).2.1 (q i * t) (delay_mem_Icc (hq i) ht_b) i)).trans ?_
            have hsum_bd :
                ∑ i : Fin (n + 1), L i * |djmDelayPartialSum f q yInit (k + 1) (q i * t) -
                    djmDelayPartialSum f q yInit k (q i * t)| ≤
                  ∑ i : Fin (n + 1), L i * (M * P * (q i * t) ^ (k + 1) / (((k + 1)!) : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hL i)
              rw [djmDelayPartialSum_succ, add_sub_cancel_left]
              exact (ih (k + 1) (Nat.lt_succ_self _)).2.2 (Nat.succ_pos k)
                (q i * t) (delay_mem_Icc (hq i) ht_b)
            refine hsum_bd.trans_eq ?_
            rw [hP'_eq]
            simp_rw [mul_pow]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          have hrhs_int : IntervalIntegrable
              (fun t : ℝ ↦ (M * P' / (((k + 1)!) : ℝ)) * t ^ (k + 1)) volume 0 x :=
            (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 x
          have hmono := intervalIntegral.integral_mono_on hx.1 hint_x.norm hrhs_int hpt
          have heval : ∫ t in (0 : ℝ)..x, (M * P' / (((k + 1)!) : ℝ)) * t ^ (k + 1) =
              M * P' * x ^ (k + 2) / (((k + 2)!) : ℝ) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
              sub_zero, Nat.factorial_succ (k + 1), Nat.cast_mul,
              show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
            have hk1 : (((k + 1)!) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hk2 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk1, hk2]
          exact (intervalIntegral.norm_integral_le_integral_norm hx.1).trans (hmono.trans_eq heval)
        have hSm_bd : ∀ x ∈ Set.Icc 0 b, ∀ i,
            |djmDelayPartialSum f q yInit (k + 2) x| ≤ δ i := by
          intro x hx i
          have hsplit : djmDelayPartialSum f q yInit (k + 2) x =
              yInit + ∑ j ∈ Finset.Ico 1 (k + 3), djmDelayTerm f q yInit j x := by
            rw [djmDelayPartialSum_def, Finset.range_eq_Ico,
              Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ (k + 2)), djmDelayTerm_zero]
          have hterm_bd : ∀ j ∈ Finset.Ico 1 (k + 3),
              |djmDelayTerm f q yInit j x| ≤ M * Lsum ^ (j - 1) * x ^ j / (j ! : ℝ) := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hj2 : j ≤ k + 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
            have hprod := prod_Lip_delay_le hq hL j
            have h0x : 0 ≤ x ^ j := pow_nonneg hx.1 j
            rcases eq_or_lt_of_le hj2 with rfl | hj_lt
            · refine (hm_bd x hx).trans (by gcongr)
            · refine ((ih j (by omega)).2.2 hj1 x hx).trans (by gcongr)
          rw [hsplit]
          calc |yInit + ∑ j ∈ Finset.Ico 1 (k + 3), djmDelayTerm f q yInit j x|
              ≤ |yInit| + ∑ j ∈ Finset.Ico 1 (k + 3), |djmDelayTerm f q yInit j x| :=
                (abs_add_le _ _).trans (by gcongr; exact Finset.abs_sum_le_sum_abs _ _)
            _ ≤ |yInit| + ∑ j ∈ Finset.Ico 1 (k + 3),
                  M * Lsum ^ (j - 1) * x ^ j / (j ! : ℝ) := by
                gcongr with j hj; exact hterm_bd j hj
            _ ≤ |yInit| + rectInvarianceBound M Lsum b := by
                gcongr; exact sum_majorant_le_rectInvarianceBound hM hLsum hx (k + 2)
            _ ≤ δ i := hinv i
        exact ⟨hm_cont, hSm_bd, fun _ ↦ hm_bd⟩

private lemma djm_rectangle_convergence_core {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit M : ℝ} {δ L : Fin (n + 1) → ℝ}
    (hb : 0 < b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hM : 0 ≤ M) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)))
    (hf_init : ∀ x ∈ Set.Icc 0 b, |f x (fun _ ↦ yInit)| ≤ M)
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i|)
    (hinv : ∀ i, |yInit| + rectInvarianceBound M (∑ j, L j) b ≤ δ i) :
    TendstoUniformlyOn
      (fun N x ↦ ∑ m ∈ Finset.range N, djmDelayTerm f q yInit m x)
      (fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x) atTop (Set.Icc 0 b) ∧
      (∀ x ∈ Set.Icc 0 b, ∀ i, |∑' m : ℕ, djmDelayTerm f q yInit m x| ≤ δ i) ∧
      IsProportionalDelaySol f q b yInit (fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x) := by
  have hcore := djm_rectangle_bounds_core hb hq hM hL hf_cont hf_init hf_lip hinv
  let Lsum : ℝ := ∑ i : Fin (n + 1), L i
  have hLsum : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ hL i
  let B : ℕ → ℝ := fun m ↦ if m = 0 then |yInit| else M * Lsum ^ (m - 1) * b ^ m / (m ! : ℝ)
  have hB_sum : Summable B := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun m ↦ by
      dsimp only [B]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      positivity) (fun m ↦ ?_) ((Real.summable_pow_div_factorial (Lsum * b)).mul_left (M * b))
    dsimp only [B]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hdiv : (1 : ℝ) / ((m + 1)! : ℝ) ≤ 1 / (m ! : ℝ) := one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (Nat.factorial_pos m)) (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))
    calc M * Lsum ^ m * b ^ (m + 1) / ((m + 1)! : ℝ)
        = (M * b) * (Lsum * b) ^ m * (1 / ((m + 1)! : ℝ)) := by rw [mul_pow, pow_succ]; ring
      _ ≤ (M * b) * (Lsum * b) ^ m * (1 / (m ! : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = M * b * ((Lsum * b) ^ m / (m ! : ℝ)) := by ring
  have hbound : ∀ m (x : ℝ), x ∈ Set.Icc 0 b → ‖djmDelayTerm f q yInit m x‖ ≤ B m := by
    intro m x hx
    rw [Real.norm_eq_abs]
    rcases m with _ | m
    · simp [B, djmDelayTerm_zero]
    · have h1 := (hcore (m + 1)).2.2 (Nat.succ_pos m) x hx
      have h2 : ∏ j ∈ Finset.Ico 1 (m + 1), ∑ i, L i * q i ^ j ≤ Lsum ^ m := by
        simpa using prod_Lip_delay_le hq hL (m + 1)
      have h3 : x ^ (m + 1) ≤ b ^ (m + 1) := pow_le_pow_left₀ hx.1 hx.2 (m + 1)
      have h0x : 0 ≤ x ^ (m + 1) := pow_nonneg hx.1 (m + 1)
      simpa [B] using h1.trans (by gcongr)
  have hu_unif : TendstoUniformlyOn
      (fun N x ↦ ∑ m ∈ Finset.range N, djmDelayTerm f q yInit m x)
      (fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x) atTop (Set.Icc 0 b) :=
    tendstoUniformlyOn_tsum_nat hB_sum hbound
  let y : ℝ → ℝ := fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x
  have hy_cont : ContinuousOn y (Set.Icc 0 b) := hu_unif.continuousOn (Eventually.of_forall fun N ↦
    continuousOn_finsetSum (Finset.range N) fun m _ ↦ (hcore m).1).frequently
  have hy_bd : ∀ x ∈ Set.Icc 0 b, ∀ i, |y x| ≤ δ i := fun x hx i ↦ by
    have hlim : Tendsto (fun N ↦ |djmDelayPartialSum f q yInit N x|) atTop (𝓝 |y x|) :=
      continuous_abs.continuousAt.tendsto.comp
        ((hu_unif.tendsto_at hx).comp (tendsto_add_atTop_nat 1))
    exact le_of_tendsto hlim (Eventually.of_forall fun N ↦ (hcore N).2.1 x hx i)
  have hS_cont : ∀ m, ContinuousOn (djmDelayPartialSum f q yInit m) (Set.Icc 0 b) := fun m ↦
    continuousOn_finsetSum (Finset.range (m + 1)) fun j _ ↦ (hcore j).1
  have hS_int : ∀ N : ℕ, ∀ x ∈ Set.Icc 0 b,
      djmDelayPartialSum f q yInit (N + 1) x =
        yInit + ∫ t in (0 : ℝ)..x, f t (fun i ↦ djmDelayPartialSum f q yInit N (q i * t)) := by
    intro N; induction N with
    | zero =>
      intro x _; rw [djmDelayPartialSum_succ, djmDelayPartialSum_zero, djmDelayTerm_one]; simp
    | succ k ihk =>
      intro x hx; rw [djmDelayPartialSum_succ, ihk x hx, djmDelayTerm_succ_succ]
      have hi1 := intervalIntegrable_of_continuousOn_Icc hx.1
        ((continuousOn_comp_delay hq hf_cont (hS_cont k) (hcore k).2.1).mono
          (Set.Icc_subset_Icc_right hx.2))
      have hi2 : IntervalIntegrable (fun t ↦
          f t (fun i ↦ djmDelayPartialSum f q yInit (k + 1) (q i * t)) -
            f t (fun i ↦ djmDelayPartialSum f q yInit k (q i * t))) volume 0 x :=
        intervalIntegrable_of_continuousOn_Icc hx.1 (((continuousOn_comp_delay hq hf_cont
          (hS_cont (k + 1)) (hcore (k + 1)).2.1).sub (continuousOn_comp_delay hq hf_cont
          (hS_cont k) (hcore k).2.1)).mono (Set.Icc_subset_Icc_right hx.2))
      rw [add_assoc, ← intervalIntegral.integral_add hi1 hi2]
      exact congrArg (yInit + ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  have hy_int : ∀ x ∈ Set.Icc 0 b, y x = yInit + ∫ t in (0 : ℝ)..x, f t (fun i ↦ y (q i * t)) := by
    intro x hx
    have hlhs : Tendsto (fun N ↦ djmDelayPartialSum f q yInit (N + 1) x) atTop (𝓝 (y x)) :=
      (hu_unif.tendsto_at hx).comp (tendsto_add_atTop_nat 2)
    have hrhs : Tendsto (fun N ↦ yInit +
        ∫ t in (0 : ℝ)..x, f t (fun i ↦ djmDelayPartialSum f q yInit N (q i * t)))
        atTop (𝓝 (yInit + ∫ t in (0 : ℝ)..x, f t (fun i ↦ y (q i * t)))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let ε₀ : ℝ := ε / (b * Lsum + 1)
      have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hu_unif) ε₀ hε₀)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hiN := intervalIntegrable_of_continuousOn_Icc hx.1
        ((continuousOn_comp_delay hq hf_cont (hS_cont N) (hcore N).2.1).mono
          (Set.Icc_subset_Icc_right hx.2))
      have hiy := intervalIntegrable_of_continuousOn_Icc hx.1
        ((continuousOn_comp_delay hq hf_cont hy_cont hy_bd).mono (Set.Icc_subset_Icc_right hx.2))
      rw [Real.dist_eq, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hiN hiy,
        ← Real.norm_eq_abs]
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) x,
          ‖f t (fun i ↦ djmDelayPartialSum f q yInit N (q i * t)) -
              f t (fun i ↦ y (q i * t))‖ ≤ Lsum * ε₀ := fun t ht ↦ by
        have ht_b : t ∈ Set.Icc 0 b := ⟨ht.1, ht.2.trans hx.2⟩
        rw [Real.norm_eq_abs]
        refine (hf_lip t ht_b _ _ (fun i ↦ (hcore N).2.1 (q i * t) (delay_mem_Icc (hq i) ht_b) i)
          (fun i ↦ hy_bd (q i * t) (delay_mem_Icc (hq i) ht_b) i)).trans ?_
        calc ∑ i : Fin (n + 1), L i * |djmDelayPartialSum f q yInit N (q i * t) - y (q i * t)|
            ≤ ∑ i : Fin (n + 1), L i * ε₀ := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (by
                have hdist := hN₀ (N + 1) (Nat.le_trans hN (Nat.le_succ N))
                  (q i * t) (delay_mem_Icc (hq i) ht_b)
                rw [Real.dist_eq, abs_sub_comm] at hdist; exact hdist.le) (hL i)
          _ = Lsum * ε₀ := (Finset.sum_mul _ _ _).symm
      calc ‖∫ t in (0 : ℝ)..x,
              (f t (fun i ↦ djmDelayPartialSum f q yInit N (q i * t)) -
                f t (fun i ↦ y (q i * t)))‖
          ≤ ∫ t in (0 : ℝ)..x,
              ‖f t (fun i ↦ djmDelayPartialSum f q yInit N (q i * t)) -
                f t (fun i ↦ y (q i * t))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ _ in (0 : ℝ)..x, Lsum * ε₀ :=
            intervalIntegral.integral_mono_on hx.1 (hiN.sub hiy).norm intervalIntegrable_const hpt
        _ = x * (Lsum * ε₀) := by simp; ring
        _ ≤ b * (Lsum * ε₀) := mul_le_mul_of_nonneg_right hx.2 (by positivity)
        _ < ε := by
            dsimp only [ε₀]
            rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    have heq_seq : (fun N ↦ djmDelayPartialSum f q yInit (N + 1) x) =
        fun N ↦ yInit + ∫ t in (0 : ℝ)..x, f t (fun i ↦ djmDelayPartialSum f q yInit N (q i * t)) :=
      funext fun N ↦ hS_int N x hx
    rw [heq_seq] at hlhs; exact tendsto_nhds_unique hlhs hrhs
  exact ⟨hu_unif, hy_bd, (isProportionalDelaySol_iff_integral hb
    (continuousOn_comp_delay hq hf_cont hy_cont hy_bd)).mpr ⟨hy_cont, hy_int⟩⟩

private lemma continuousOn_runningSup {h : ℝ → ℝ} {b : ℝ}
    (hh : ContinuousOn h (Set.Icc 0 b)) :
    ContinuousOn (fun t ↦ sSup (h '' Set.Icc 0 t)) (Set.Icc 0 b) := by
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hh
  rw [Metric.continuousOn_iff]; intro t ht_mem ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t' ht'_mem hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hbdd_all : BddAbove (h '' Set.Icc 0 b) := isCompact_Icc.bddAbove_image hh
  have hbdd_of : ∀ r ∈ Set.Icc 0 b, BddAbove (h '' Set.Icc 0 r) :=
    fun r hr ↦ hbdd_all.mono (Set.image_mono (Set.Icc_subset_Icc_right hr.2))
  have hne_of : ∀ r ∈ Set.Icc 0 b, (h '' Set.Icc 0 r).Nonempty :=
    fun r hr ↦ ⟨h 0, 0, ⟨le_rfl, hr.1⟩, rfl⟩
  have hstep : ∀ u v : ℝ, u ∈ Set.Icc 0 b → v ∈ Set.Icc 0 b → u ≤ v → |v - u| < δ →
      sSup (h '' Set.Icc 0 u) ≤ sSup (h '' Set.Icc 0 v) ∧
        sSup (h '' Set.Icc 0 v) ≤ sSup (h '' Set.Icc 0 u) + ε / 2 := by
    intro u v hu hv huv hduv
    refine ⟨csSup_le_csSup (hbdd_of v hv) (hne_of u hu)
        (Set.image_mono (Set.Icc_subset_Icc_right huv)), csSup_le (hne_of v hv) ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt s u with hsu | hus
    · exact (le_csSup (hbdd_of u hu) ⟨s, ⟨hs.1, hsu⟩, rfl⟩).trans (by linarith)
    · have hds : dist s u < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hus)]
        exact (sub_le_sub_right hs.2 u).trans_lt
          (by rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hduv)
      have hdiff := hδ_unif s (Set.Icc_subset_Icc_right hv.2 hs) u hu hds
      rw [Real.dist_eq] at hdiff
      have hhu := le_csSup (hbdd_of u hu) ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩
      linarith [(abs_sub_le_iff.mp hdiff.le).1]
  rcases le_total t t' with hle | hle
  · have ⟨h1, h2⟩ := hstep t t' ht_mem ht'_mem hle hdist
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  · have hdist' : |t - t'| < δ := by rwa [abs_sub_comm] at hdist
    have ⟨h1, h2⟩ := hstep t' t ht'_mem ht_mem hle hdist'
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

private lemma proportionalDelaySol_eq_on_rectangle {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit : ℝ} {δ L : Fin (n + 1) → ℝ} {y z : ℝ → ℝ}
    (hb : 0 < b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)))
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i|)
    (hy : IsProportionalDelaySol f q b yInit y) (hy_bd : ∀ x ∈ Set.Icc 0 b, ∀ i, |y x| ≤ δ i)
    (hz : IsProportionalDelaySol f q b yInit z) (hz_bd : ∀ x ∈ Set.Icc 0 b, ∀ i, |z x| ≤ δ i) :
    ∀ x ∈ Set.Icc 0 b, z x = y x := by
  have hy_int := ((isProportionalDelaySol_iff_integral hb
    (continuousOn_comp_delay hq hf_cont hy.2.1 hy_bd)).mp hy).2
  have hz_int := ((isProportionalDelaySol_iff_integral hb
    (continuousOn_comp_delay hq hf_cont hz.2.1 hz_bd)).mp hz).2
  let d : ℝ → ℝ := fun r ↦ |z r - y r|
  have hd_cont : ContinuousOn d (Set.Icc 0 b) := (hz.2.1.sub hy.2.1).abs
  let w : ℝ → ℝ := fun t ↦ sSup (d '' Set.Icc 0 t)
  have hw_cont : ContinuousOn w (Set.Icc 0 b) := continuousOn_runningSup hd_cont
  have hbdd_all : BddAbove (d '' Set.Icc 0 b) := isCompact_Icc.bddAbove_image hd_cont
  have hbdd_of : ∀ t ∈ Set.Icc 0 b, BddAbove (d '' Set.Icc 0 t) :=
    fun t ht ↦ hbdd_all.mono (Set.image_mono (Set.Icc_subset_Icc_right ht.2))
  have hne_of : ∀ t ∈ Set.Icc 0 b, (d '' Set.Icc 0 t).Nonempty :=
    fun t ht ↦ ⟨d 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩
  have hw_nn : ∀ t ∈ Set.Icc 0 b, 0 ≤ w t := fun t ht ↦
    (abs_nonneg _).trans (le_csSup (hbdd_of t ht) ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  let Lsum : ℝ := ∑ i : Fin (n + 1), L i
  have hLsum : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ hL i
  have hgron : ∀ t ∈ Set.Icc 0 b, w t ≤ 0 + Lsum * ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    refine csSup_le (hne_of t ht) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr_b : r ∈ Set.Icc 0 b := Set.Icc_subset_Icc_right ht.2 hr
    have hiz := intervalIntegrable_of_continuousOn_Icc hr.1
      ((continuousOn_comp_delay hq hf_cont hz.2.1 hz_bd).mono (Set.Icc_subset_Icc_right hr_b.2))
    have hiy := intervalIntegrable_of_continuousOn_Icc hr.1
      ((continuousOn_comp_delay hq hf_cont hy.2.1 hy_bd).mono (Set.Icc_subset_Icc_right hr_b.2))
    have hdiff_eq : z r - y r =
        ∫ s in (0 : ℝ)..r, (f s (fun i ↦ z (q i * s)) - f s (fun i ↦ y (q i * s))) := by
      rw [hz_int r hr_b, hy_int r hr_b, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hiz hiy]
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) r,
        ‖f s (fun i ↦ z (q i * s)) - f s (fun i ↦ y (q i * s))‖ ≤ Lsum * w s := by
      intro s hs
      have hs_b : s ∈ Set.Icc 0 b := ⟨hs.1, hs.2.trans hr_b.2⟩
      rw [Real.norm_eq_abs]
      refine (hf_lip s hs_b _ _ (fun i ↦ hz_bd (q i * s) (delay_mem_Icc (hq i) hs_b) i)
        (fun i ↦ hy_bd (q i * s) (delay_mem_Icc (hq i) hs_b) i)).trans ?_
      calc ∑ i : Fin (n + 1), L i * |z (q i * s) - y (q i * s)|
          ≤ ∑ i : Fin (n + 1), L i * w s := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hL i)
            exact le_csSup (hbdd_of s hs_b)
              ⟨q i * s, ⟨mul_nonneg (hq i).1 hs.1, mul_le_of_le_one_left hs.1 (hq i).2⟩, rfl⟩
        _ = Lsum * w s := (Finset.sum_mul _ _ _).symm
    have hi1 := intervalIntegrable_of_continuousOn_Icc hr.1
      (hw_cont.mono (Set.Icc_subset_Icc_right hr_b.2))
    have hiw_r := hi1.const_mul Lsum
    have hi2 := intervalIntegrable_of_continuousOn_Icc hr.2
      (hw_cont.mono (Set.Icc_subset_Icc hr.1 ht.2))
    have hint_mono : ∫ s in (0 : ℝ)..r, w s ≤ ∫ s in (0 : ℝ)..t, w s := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hnn : 0 ≤ ∫ s in r..t, w s :=
        intervalIntegral.integral_nonneg hr.2 fun s hs ↦ hw_nn s ⟨hr.1.trans hs.1, hs.2.trans ht.2⟩
      linarith
    calc d r = ‖z r - y r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in (0 : ℝ)..r, ‖f s (fun i ↦ z (q i * s)) - f s (fun i ↦ y (q i * s))‖ := by
          rw [hdiff_eq]; exact intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, Lsum * w s :=
          intervalIntegral.integral_mono_on hr.1 (hiz.sub hiy).norm hiw_r hpt
      _ = Lsum * ∫ s in (0 : ℝ)..r, w s := intervalIntegral.integral_const_mul _ _
      _ ≤ 0 + Lsum * ∫ s in (0 : ℝ)..t, w s := by
          rw [zero_add]; exact mul_le_mul_of_nonneg_left hint_mono hLsum
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hw_cont hLsum hgron
  intro x hx
  have hdx : d x ≤ w x := le_csSup (hbdd_of x hx) ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩
  have hzero : d x ≤ 0 := hdx.trans (by simpa only [zero_mul] using hle x hx)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- **Repaired local rectangle uniform convergence**: under rectangle continuity, boundedness,
Lipschitzness, and the rectangle invariance condition
`|yInit| + rectInvarianceBound M (∑ j, L j) b ≤ δ i`, every DJM partial sum remains inside
`[-δ i, δ i]` on `[0, b]`, each DJM term for `m ≥ 1` obeys the factorial-product bound and its
unweighted majorant, and the DJM series converges uniformly on `[0, b]`. -/
theorem djm_rectangle_uniform_convergence {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit M : ℝ} {δ L : Fin (n + 1) → ℝ}
    (hb : 0 < b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hM : 0 ≤ M) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)))
    (hf_bound : ∀ x ∈ Set.Icc 0 b, ∀ v : Fin (n + 1) → ℝ, (∀ i, |v i| ≤ δ i) → |f x v| ≤ M)
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i|)
    (hinv : ∀ i, |yInit| + rectInvarianceBound M (∑ j, L j) b ≤ δ i) :
    (∀ m : ℕ, ∀ x ∈ Set.Icc 0 b, ∀ i, |djmDelayPartialSum f q yInit m x| ≤ δ i) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc 0 b,
        |djmDelayTerm f q yInit m x| ≤
          M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ) ∧
        M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ) ≤
          M * (∑ i : Fin (n + 1), L i) ^ (m - 1) * x ^ m / (m ! : ℝ)) ∧
      TendstoUniformlyOn
        (fun N x ↦ ∑ m ∈ Finset.range N, djmDelayTerm f q yInit m x)
        (fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x) atTop (Set.Icc 0 b) := by
  have hrect_nn : 0 ≤ rectInvarianceBound M (∑ j, L j) b :=
    rectInvarianceBound_nonneg hM (Finset.sum_nonneg fun i _ ↦ hL i) hb.le
  have hf_init : ∀ x ∈ Set.Icc 0 b, |f x (fun _ ↦ yInit)| ≤ M := fun x hx ↦
    hf_bound x hx (fun _ ↦ yInit) fun i ↦ by linarith [hinv i, hrect_nn]
  have hbounds := djm_rectangle_bounds_core hb hq hM hL hf_cont hf_init hf_lip hinv
  have hconv := djm_rectangle_convergence_core hb hq hM hL hf_cont hf_init hf_lip hinv
  refine ⟨fun m ↦ (hbounds m).2.1, fun m hm x hx ↦ ⟨(hbounds m).2.2 hm x hx, ?_⟩, hconv.1⟩
  have hprod := prod_Lip_delay_le hq hL m
  gcongr
  exact pow_nonneg hx.1 m

private lemma zero_le_le_one_of_standing {n : ℕ} {q : Fin (n + 1) → ℝ} (hq0 : q 0 = 1)
    (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1) : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := by
  intro i; rcases eq_or_ne i 0 with rfl | hi
  · simp [hq0]
  · exact ⟨(hq i hi).1.le, (hq i hi).2.le⟩

/-- Standing-delay specialization (`q 0 = 1` and `0 < q i < 1` for `i ≠ 0`) of
`djm_rectangle_uniform_convergence`. -/
theorem djm_rectangle_uniform_convergence_standing {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit M : ℝ} {δ L : Fin (n + 1) → ℝ}
    (hb : 0 < b) (hq0 : q 0 = 1) (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1)
    (hM : 0 ≤ M) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)))
    (hf_bound : ∀ x ∈ Set.Icc 0 b, ∀ v : Fin (n + 1) → ℝ, (∀ i, |v i| ≤ δ i) → |f x v| ≤ M)
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i|)
    (hinv : ∀ i, |yInit| + rectInvarianceBound M (∑ j, L j) b ≤ δ i) :
    (∀ m : ℕ, ∀ x ∈ Set.Icc 0 b, ∀ i, |djmDelayPartialSum f q yInit m x| ≤ δ i) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc 0 b,
        |djmDelayTerm f q yInit m x| ≤
          M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ) ∧
        M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ) ≤
          M * (∑ i : Fin (n + 1), L i) ^ (m - 1) * x ^ m / (m ! : ℝ)) ∧
      TendstoUniformlyOn
        (fun N x ↦ ∑ m ∈ Finset.range N, djmDelayTerm f q yInit m x)
        (fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x) atTop (Set.Icc 0 b) :=
  djm_rectangle_uniform_convergence hb (zero_le_le_one_of_standing hq0 hq) hM hL
    hf_cont hf_bound hf_lip hinv

/-- **Repaired local rectangle existence and uniqueness**: under the rectangle invariance
hypotheses, the DJM series sum `y x := ∑' m, djmDelayTerm f q yInit m x` stays in `[-δ i, δ i]`,
solves the proportional-delay IVP on `[0, b]`, and is the unique solution remaining in
`[-δ i, δ i]` on `[0, b]`. -/
theorem existsUnique_proportionalDelaySol_on_rectangle {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit M : ℝ} {δ L : Fin (n + 1) → ℝ}
    (hb : 0 < b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hM : 0 ≤ M) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)))
    (hf_bound : ∀ x ∈ Set.Icc 0 b, ∀ v : Fin (n + 1) → ℝ, (∀ i, |v i| ≤ δ i) → |f x v| ≤ M)
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i|)
    (hinv : ∀ i, |yInit| + rectInvarianceBound M (∑ j, L j) b ≤ δ i) :
    let y : ℝ → ℝ := fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x
    (∀ x ∈ Set.Icc 0 b, ∀ i, |y x| ≤ δ i) ∧
      IsProportionalDelaySol f q b yInit y ∧
      ∀ z : ℝ → ℝ, IsProportionalDelaySol f q b yInit z →
        (∀ x ∈ Set.Icc 0 b, ∀ i, |z x| ≤ δ i) → ∀ x ∈ Set.Icc 0 b, z x = y x := by
  have hrect_nn : 0 ≤ rectInvarianceBound M (∑ j, L j) b :=
    rectInvarianceBound_nonneg hM (Finset.sum_nonneg fun i _ ↦ hL i) hb.le
  have hf_init : ∀ x ∈ Set.Icc 0 b, |f x (fun _ ↦ yInit)| ≤ M := fun x hx ↦
    hf_bound x hx (fun _ ↦ yInit) fun i ↦ by linarith [hinv i, hrect_nn]
  have hconv := djm_rectangle_convergence_core hb hq hM hL hf_cont hf_init hf_lip hinv
  refine ⟨hconv.2.1, hconv.2.2, fun z hz hz_bd ↦ ?_⟩
  exact proportionalDelaySol_eq_on_rectangle hb hq hL hf_cont hf_lip hconv.2.2 hconv.2.1 hz hz_bd

/-- Standing-delay specialization (`q 0 = 1` and `0 < q i < 1` for `i ≠ 0`) of
`existsUnique_proportionalDelaySol_on_rectangle`. -/
theorem existsUnique_proportionalDelaySol_on_rectangle_standing {n : ℕ}
    {f : ℝ → (Fin (n + 1) → ℝ) → ℝ} {q : Fin (n + 1) → ℝ} {b yInit M : ℝ}
    {δ L : Fin (n + 1) → ℝ} (hb : 0 < b) (hq0 : q 0 = 1) (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1)
    (hM : 0 ≤ M) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)))
    (hf_bound : ∀ x ∈ Set.Icc 0 b, ∀ v : Fin (n + 1) → ℝ, (∀ i, |v i| ≤ δ i) → |f x v| ≤ M)
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i|)
    (hinv : ∀ i, |yInit| + rectInvarianceBound M (∑ j, L j) b ≤ δ i) :
    let y : ℝ → ℝ := fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x
    (∀ x ∈ Set.Icc 0 b, ∀ i, |y x| ≤ δ i) ∧
      IsProportionalDelaySol f q b yInit y ∧
      ∀ z : ℝ → ℝ, IsProportionalDelaySol f q b yInit z →
        (∀ x ∈ Set.Icc 0 b, ∀ i, |z x| ≤ δ i) → ∀ x ∈ Set.Icc 0 b, z x = y x :=
  existsUnique_proportionalDelaySol_on_rectangle hb (zero_le_le_one_of_standing hq0 hq) hM hL
    hf_cont hf_bound hf_lip hinv

end LocalRectangle

/-! ### 4. Repaired Global Strip Theorem and `n = 1` Nonlinear Witness -/

section GlobalStrip

private lemma global_sup_bound {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ} {b yInit : ℝ}
    (hb : 0 < b) (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc 0 b ×ˢ Set.univ)) :
    let M : ℝ := sSup ((fun t : ℝ ↦ |f t (fun _ ↦ yInit)|) '' Set.Icc 0 b)
    0 ≤ M ∧ ∀ x ∈ Set.Icc 0 b, |f x (fun _ ↦ yInit)| ≤ M := by
  intro M
  have hg_cont : ContinuousOn (fun t : ℝ ↦ |f t (fun _ ↦ yInit)|) (Set.Icc 0 b) :=
    (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩).abs
  have hmem : ∀ x ∈ Set.Icc 0 b, |f x (fun _ ↦ yInit)| ≤ M := fun x hx ↦
    le_csSup (isCompact_Icc.bddAbove_image hg_cont) ⟨x, hx, rfl⟩
  exact ⟨(abs_nonneg _).trans (hmem 0 ⟨le_rfl, hb.le⟩), hmem⟩

/-- **Repaired global strip uniform convergence**: on `[0, b] × ℝ^{n+1}`, global continuity and
global Lipschitzness in the state vector guarantee that the DJM terms obey the factorial-product
bounds and converge uniformly on `[0, b]` without an external invariance assumption. -/
theorem djm_global_uniform_convergence {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit : ℝ} {L : Fin (n + 1) → ℝ}
    (hb : 0 < b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc 0 b ×ˢ Set.univ))
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      |f x v - f x u| ≤ ∑ i, L i * |v i - u i|) :
    let M : ℝ := sSup ((fun t : ℝ ↦ |f t (fun _ ↦ yInit)|) '' Set.Icc 0 b)
    (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc 0 b,
      |djmDelayTerm f q yInit m x| ≤
        M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ) ∧
      M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ) ≤
        M * (∑ i : Fin (n + 1), L i) ^ (m - 1) * x ^ m / (m ! : ℝ)) ∧
      TendstoUniformlyOn
        (fun N x ↦ ∑ m ∈ Finset.range N, djmDelayTerm f q yInit m x)
        (fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x) atTop (Set.Icc 0 b) := by
  obtain ⟨hM, hf_init⟩ := global_sup_bound (yInit := yInit) hb hf_cont
  let M : ℝ := sSup ((fun t : ℝ ↦ |f t (fun _ ↦ yInit)|) '' Set.Icc 0 b)
  let δ : Fin (n + 1) → ℝ := fun _ ↦ |yInit| + rectInvarianceBound M (∑ j, L j) b
  have hcont_rect : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)) :=
    hf_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _))
  have hbounds := djm_rectangle_bounds_core hb hq hM hL hcont_rect hf_init
    (fun x hx v u _ _ ↦ hf_lip x hx v u) (fun _ ↦ le_rfl)
  have hconv := djm_rectangle_convergence_core hb hq hM hL hcont_rect hf_init
    (fun x hx v u _ _ ↦ hf_lip x hx v u) (fun _ ↦ le_rfl)
  refine ⟨fun m hm x hx ↦ ⟨(hbounds m).2.2 hm x hx, ?_⟩, hconv.1⟩
  have hprod := prod_Lip_delay_le hq hL m; have h0x := pow_nonneg hx.1 m; gcongr

/-- Standing-delay specialization (`q 0 = 1` and `0 < q i < 1` for `i ≠ 0`) of
`djm_global_uniform_convergence`. -/
theorem djm_global_uniform_convergence_standing {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit : ℝ} {L : Fin (n + 1) → ℝ}
    (hb : 0 < b) (hq0 : q 0 = 1) (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc 0 b ×ˢ Set.univ))
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      |f x v - f x u| ≤ ∑ i, L i * |v i - u i|) :
    let M : ℝ := sSup ((fun t : ℝ ↦ |f t (fun _ ↦ yInit)|) '' Set.Icc 0 b)
    (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc 0 b,
      |djmDelayTerm f q yInit m x| ≤
        M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ) ∧
      M * (∏ j ∈ Finset.Ico 1 m, ∑ i : Fin (n + 1), L i * q i ^ j) * x ^ m / (m ! : ℝ) ≤
        M * (∑ i : Fin (n + 1), L i) ^ (m - 1) * x ^ m / (m ! : ℝ)) ∧
      TendstoUniformlyOn
        (fun N x ↦ ∑ m ∈ Finset.range N, djmDelayTerm f q yInit m x)
        (fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x) atTop (Set.Icc 0 b) :=
  djm_global_uniform_convergence hb (zero_le_le_one_of_standing hq0 hq) hL hf_cont hf_lip

/-- **Repaired global strip existence and uniqueness**: under global continuity and global
Lipschitzness on `[0, b] × ℝ^{n+1}`, the DJM series sum is the unique solution to the multiple
proportional-delay initial value problem on `[0, b]`. -/
theorem existsUnique_proportionalDelaySol_global {n : ℕ} {f : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {q : Fin (n + 1) → ℝ} {b yInit : ℝ} {L : Fin (n + 1) → ℝ}
    (hb : 0 < b) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hL : ∀ i, 0 ≤ L i)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc 0 b ×ˢ Set.univ))
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      |f x v - f x u| ≤ ∑ i, L i * |v i - u i|) :
    let y : ℝ → ℝ := fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x
    IsProportionalDelaySol f q b yInit y ∧
      ∀ z : ℝ → ℝ, IsProportionalDelaySol f q b yInit z → ∀ x ∈ Set.Icc 0 b, z x = y x := by
  obtain ⟨hM, hf_init⟩ := global_sup_bound (yInit := yInit) hb hf_cont
  let M : ℝ := sSup ((fun t : ℝ ↦ |f t (fun _ ↦ yInit)|) '' Set.Icc 0 b)
  let δ₀ : ℝ := |yInit| + rectInvarianceBound M (∑ j, L j) b
  have hcont_rect : ContinuousOn (Function.uncurry f)
      (Set.Icc 0 b ×ˢ Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-δ₀) δ₀) :=
    hf_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _))
  have hconv := djm_rectangle_convergence_core hb hq hM hL hcont_rect hf_init
    (fun x hx v u _ _ ↦ hf_lip x hx v u) (fun _ ↦ le_rfl)
  refine ⟨hconv.2.2, fun z hz ↦ ?_⟩
  let R : ℝ := max δ₀ (sSup ((fun t : ℝ ↦ |z t|) '' Set.Icc 0 b))
  have hz_bdd : BddAbove ((fun t : ℝ ↦ |z t|) '' Set.Icc 0 b) :=
    isCompact_Icc.bddAbove_image hz.2.1.abs
  have hy_R : ∀ x ∈ Set.Icc 0 b, ∀ _ : Fin (n + 1),
      |∑' m : ℕ, djmDelayTerm f q yInit m x| ≤ R := fun x hx i ↦
    (hconv.2.1 x hx i).trans (le_max_left _ _)
  have hz_R : ∀ x ∈ Set.Icc 0 b, ∀ _ : Fin (n + 1), |z x| ≤ R := fun x hx _ ↦
    (le_csSup hz_bdd ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  exact proportionalDelaySol_eq_on_rectangle hb hq hL
    (hf_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
    (fun x hx v u _ _ ↦ hf_lip x hx v u) hconv.2.2 hy_R hz hz_R

/-- Standing-delay specialization (`q 0 = 1` and `0 < q i < 1` for `i ≠ 0`) of
`existsUnique_proportionalDelaySol_global`. -/
theorem existsUnique_proportionalDelaySol_global_standing {n : ℕ}
    {f : ℝ → (Fin (n + 1) → ℝ) → ℝ} {q : Fin (n + 1) → ℝ} {b yInit : ℝ}
    {L : Fin (n + 1) → ℝ} (hb : 0 < b) (hq0 : q 0 = 1) (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1)
    (hL : ∀ i, 0 ≤ L i) (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc 0 b ×ˢ Set.univ))
    (hf_lip : ∀ x ∈ Set.Icc 0 b, ∀ v u : Fin (n + 1) → ℝ,
      |f x v - f x u| ≤ ∑ i, L i * |v i - u i|) :
    let y : ℝ → ℝ := fun x ↦ ∑' m : ℕ, djmDelayTerm f q yInit m x
    IsProportionalDelaySol f q b yInit y ∧
      ∀ z : ℝ → ℝ, IsProportionalDelaySol f q b yInit z → ∀ x ∈ Set.Icc 0 b, z x = y x :=
  existsUnique_proportionalDelaySol_global hb (zero_le_le_one_of_standing hq0 hq) hL hf_cont hf_lip

end GlobalStrip

section Witness

/-- Non-degenerate `n = 1` nonlinear two-delay witness satisfying all standing-delay local
rectangle hypotheses with `q = ![1, 1/2]`, `b = 1/2`, `yInit = 1`, `δ = ![2, 2]`, `M = 1`,
`L = ![1/4, 1/4]`, and `f _ v = (1/16) * (v₀² + v₁²)`. -/
theorem witness_n1_nonlinear_djm_rectangle :
    let q : Fin 2 → ℝ := ![1, (1 / 2 : ℝ)]
    let δ : Fin 2 → ℝ := ![2, 2]
    let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ v ↦ (1 / 16 : ℝ) * ((v 0) ^ 2 + (v 1) ^ 2)
    let y : ℝ → ℝ := fun x ↦ ∑' m : ℕ, djmDelayTerm f q 1 m x
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ i, |y x| ≤ δ i) ∧
      IsProportionalDelaySol f q (1 / 2) 1 y ∧
      (∀ z : ℝ → ℝ, IsProportionalDelaySol f q (1 / 2) 1 z →
        (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ i, |z x| ≤ δ i) →
        ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), z x = y x) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), djmDelayTerm f q 1 1 x = x / 8 := by
  intro q δ f y
  let L : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hcont : ContinuousOn (Function.uncurry f)
      (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.pi Set.univ fun i ↦ Set.Icc (-δ i) (δ i)) :=
    (continuous_const.mul
      ((((continuous_apply (0 : Fin 2)).comp continuous_snd).pow 2).add
        (((continuous_apply (1 : Fin 2)).comp continuous_snd).pow 2))).continuousOn
  have hbd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ v : Fin 2 → ℝ,
      (∀ i, |v i| ≤ δ i) → |f x v| ≤ 1 := by
    intro _ _ v hv
    have h0 : |v 0| ≤ 2 := by simpa [δ] using hv 0
    have h1 : |v 1| ≤ 2 := by simpa [δ] using hv 1
    have hsq0 : (v 0) ^ 2 ≤ 4 := by nlinarith [abs_le.mp h0]
    have hsq1 : (v 1) ^ 2 ≤ 4 := by nlinarith [abs_le.mp h1]
    dsimp [f]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ v u : Fin 2 → ℝ,
      (∀ i, |v i| ≤ δ i) → (∀ i, |u i| ≤ δ i) → |f x v - f x u| ≤ ∑ i, L i * |v i - u i| := by
    intro _ _ v u hv hu
    have hv0 : |v 0| ≤ 2 := by simpa [δ] using hv 0
    have hv1 : |v 1| ≤ 2 := by simpa [δ] using hv 1
    have hu0 : |u 0| ≤ 2 := by simpa [δ] using hu 0
    have hu1 : |u 1| ≤ 2 := by simpa [δ] using hu 1
    have hdiff0 : |(v 0) ^ 2 - (u 0) ^ 2| ≤ 4 * |v 0 - u 0| := by
      rw [show (v 0) ^ 2 - (u 0) ^ 2 = (v 0 + u 0) * (v 0 - u 0) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    have hdiff1 : |(v 1) ^ 2 - (u 1) ^ 2| ≤ 4 * |v 1 - u 1| := by
      rw [show (v 1) ^ 2 - (u 1) ^ 2 = (v 1 + u 1) * (v 1 - u 1) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    dsimp [f]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    calc (1 / 16 : ℝ) * |(v 0 ^ 2 + v 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2)|
        = (1 / 16 : ℝ) * |(v 0 ^ 2 - u 0 ^ 2) + (v 1 ^ 2 - u 1 ^ 2)| := by ring_nf
      _ ≤ (1 / 16 : ℝ) * (|v 0 ^ 2 - u 0 ^ 2| + |v 1 ^ 2 - u 1 ^ 2|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ (1 / 16 : ℝ) * (4 * |v 0 - u 0| + 4 * |v 1 - u 1|) := by gcongr
      _ = ∑ i, L i * |v i - u i| := by simp [L, Fin.sum_univ_two]; ring
  have hinv : ∀ i, |(1 : ℝ)| + rectInvarianceBound 1 (∑ j, L j) (1 / 2) ≤ δ i := by
    have hLsum : ∑ j, L j = (1 / 2 : ℝ) := by simp [L, Fin.sum_univ_two]; norm_num
    have hexp : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    have hrect : rectInvarianceBound 1 (∑ j, L j) (1 / 2) ≤ 1 := by
      rw [hLsum, rectInvarianceBound_def]; split_ifs with h0
      · norm_num at h0
      · linarith
    intro i
    have hδi : δ i = 2 := by fin_cases i <;> rfl
    rw [hδi, abs_one]
    linarith
  have hmain := existsUnique_proportionalDelaySol_on_rectangle_standing (q := q) (L := L)
    (by norm_num : (0 : ℝ) < 1 / 2) rfl
    (fun i hi ↦ by fin_cases i <;> [exact absurd rfl hi; norm_num [q]])
    zero_le_one (fun i ↦ by fin_cases i <;> norm_num [L])
    hcont hbd hlip hinv
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, fun x _ ↦ ?_⟩
  rw [djmDelayTerm_one]; simp [f]; ring

end Witness

end Papers.arxiv_1902_03405
