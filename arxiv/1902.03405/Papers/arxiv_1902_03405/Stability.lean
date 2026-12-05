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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_1902_03405.TimeDepDelayODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stability of Time-Dependent Delay Equations: Counterexamples and Repairs

Formalization of Section 4 (Stability of delay differential equations with time-dependent delays)
of J. Patade and S. Bhalekar, *"A new class of special functions arising from the solution of
differential equations involving multiple proportional delays"* (`arXiv:1902.03405`, in Lean with
standard axioms), built on `Papers.arxiv_1902_03405.TimeDepDelayODE`:

1. Counterexamples showing why the literal finite-time stability statement in Section 4 fails as
   written (the strict `<` perturbation hypothesis evaluates to `0 < 0` at `x = x₁ = t₀`, and even
   with `≤`, continuity and frozen Lyapunov stability do not prevent instability without a local
   Lipschitz hypothesis).
2. Two faithful repaired finite-horizon stability theorems under local Lipschitzness of `g` near
   the equilibrium `yStar`.

## Main declarations

* **Counterexamples to the unamended statement**:
  `Papers.arxiv_1902_03405.not_thm_4_1_literal_strict_lt` (strict `<` perturbation bound
  fails at `x = x₁ = t₀`), `Papers.arxiv_1902_03405.nonLipschitzG`,
  `Papers.arxiv_1902_03405.nonLipschitzTau`, `Papers.arxiv_1902_03405.nonLipschitzSol`,
  `Papers.arxiv_1902_03405.thm_4_1_counterexample_non_lipschitz` (continuous non-Lipschitz
  equation whose frozen system is Lyapunov stable while the time-dependent equation is unstable on
  every `[0, xBar)`).
* **Repaired stability theorems**:
  `Papers.arxiv_1902_03405.repaired_thm_4_1_comparison` and
  `Papers.arxiv_1902_03405.repaired_thm_4_1_fixed_horizon`.

## Source correspondence

* `main.tex` (, `arXiv:1902.03405`):
  * Definitions of delay states, solutions, and Lyapunov/asymptotic stability: imported from
    `Papers.arxiv-1902.03405.TimeDepDelayODE`.
  * Finite-time stability statement, counterexamples, and repairs:
    `not_thm_4_1_literal_strict_lt`, `thm_4_1_counterexample_non_lipschitz`,
    `repaired_thm_4_1_comparison`, `repaired_thm_4_1_fixed_horizon`.

## Formalization Notes

* The finite-time stability statement in Section 4 (`main.tex:209–221`) has two statement
  discrepancies: (1) its strict `<` perturbation bound evaluates to `0 < 0` at `x = x_i = x_0`,
  making the hypothesis vacuous (`not_thm_4_1_literal_strict_lt`); (2) even with `≤` and a
  continuous right-hand side `g`, omitting local Lipschitzness allows non-uniqueness and
  instability on every `[0, xBar)` despite Lyapunov stability of the frozen equation
  (`thm_4_1_counterexample_non_lipschitz`). Adding local Lipschitzness of `g` and `≤` in the
  perturbation bound repairs the result (`repaired_thm_4_1_comparison`,
  `repaired_thm_4_1_fixed_horizon`).
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_1902_03405

/-! ### 1. Counterexamples to the Unamended Finite-Horizon Stability Statement -/

/-- **Counterexample 2a (literal strict `<` perturbation inequality is vacuous)**: evaluating
`|g (delayState τ y x) - g (Fin.cons (y x) fun i ↦ y (x - τ i (x₁ i)))| < ∑ i, ε i * |x - x₁ i|`
at `x = t₀` and `x₁ = fun _ ↦ t₀` yields `0 < 0`, which is false for every `n`, `g`, `τ`, `y`,
`t₀`, `c > 0`, and `ε`. -/
theorem not_thm_4_1_literal_strict_lt {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ)
    (τ : Fin n → ℝ → ℝ) (y : ℝ → ℝ) (t₀ c : ℝ) (ε : Fin n → ℝ) (hc : 0 < c) :
    ¬ ∀ x ∈ Ico t₀ (t₀ + c), ∀ x₁ : Fin n → ℝ, (∀ i, x₁ i ∈ Ico t₀ (t₀ + c)) →
        |g (delayState τ y x) - g (Fin.cons (y x) fun i ↦ y (x - τ i (x₁ i)))| <
          ∑ i : Fin n, ε i * |x - x₁ i| := by
  intro h
  have h0 := h t₀ ⟨le_rfl, by linarith⟩ (fun _ ↦ t₀) (fun _ ↦ ⟨le_rfl, by linarith⟩)
  have heq : Fin.cons (y t₀) (fun i ↦ y (t₀ - τ i t₀)) = delayState τ y t₀ := rfl
  simp [heq] at h0

/-- Continuous, non-Lipschitz right-hand side `g (u₀, u₁) = √|u₀ - u₁|` for the counterexample
showing that continuity and frozen Lyapunov stability do not suffice for finite-time stability of
the time-dependent DDE. -/
noncomputable def nonLipschitzG (u : Fin 2 → ℝ) : ℝ :=
  Real.sqrt |u 0 - u 1|

/-- Definitional unfolding of `nonLipschitzG`. -/
theorem nonLipschitzG_def (u : Fin 2 → ℝ) :
    nonLipschitzG u = Real.sqrt |u 0 - u 1| :=
  rfl

/-- Time-dependent delay `τ₀(x) = x` for the non-Lipschitz counterexample. -/
def nonLipschitzTau (_ : Fin 1) (x : ℝ) : ℝ :=
  x

/-- Definitional unfolding of `nonLipschitzTau`. -/
theorem nonLipschitzTau_def (i : Fin 1) (x : ℝ) : nonLipschitzTau i x = x :=
  rfl

/-- Spontaneous nonzero solution `u(x) = (x / 2)^2` for `x > 0` (and `0` for `x ≤ 0`) of the
non-Lipschitz time-dependent DDE starting at equilibrium `y₀ = 0`. -/
noncomputable def nonLipschitzSol (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (x / 2) ^ 2

/-- Definitional unfolding of `nonLipschitzSol`. -/
theorem nonLipschitzSol_def (x : ℝ) :
    nonLipschitzSol x = if x ≤ 0 then 0 else (x / 2) ^ 2 :=
  rfl

private lemma continuous_nonLipschitzG : Continuous nonLipschitzG := by
  unfold nonLipschitzG
  fun_prop

private lemma nonLipschitzG_zero : nonLipschitzG (fun _ ↦ 0) = 0 := by
  simp [nonLipschitzG]

private lemma nonLipschitzSol_le {x : ℝ} (hx : x ≤ 0) : nonLipschitzSol x = 0 := by
  simp [nonLipschitzSol, hx]

private lemma nonLipschitzSol_nonneg (x : ℝ) : 0 ≤ nonLipschitzSol x := by
  dsimp [nonLipschitzSol]
  split_ifs <;> positivity

private lemma nonLipschitzSol_eq_sq {x : ℝ} (hx : 0 ≤ x) :
    nonLipschitzSol x = (x / 2) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [nonLipschitzSol]
  · simp [nonLipschitzSol, not_le.mpr hpos]

private lemma isLyapunovStable_frozen_nonLipschitzG :
    IsLyapunovStable nonLipschitzG (fun _ _ ↦ 0) 0 0 := by
  have hfrozen_zero : ∀ (y : ℝ → ℝ) (s : ℝ),
      nonLipschitzG (delayState (fun _ _ ↦ 0) y s) = 0 := by
    intro y s
    have h0 : delayState (n := 1) (fun _ _ ↦ 0) y s 0 = y s :=
      delayState_zero (n := 1) _ _ _
    have h1 : delayState (n := 1) (fun _ _ ↦ 0) y s 1 = y s := by
      simpa using delayState_succ (n := 1) (fun _ _ ↦ 0) y s 0
    simp [nonLipschitzG, h0, h1]
  have huniq : ∀ y₀ y, IsGlobalTimeDepDelaySol nonLipschitzG (fun _ _ ↦ 0) 0 y₀ y →
      ∀ t ≥ 0, y t = y₀ := by
    intro y₀ y hy t ht
    have hderiv_w : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y 0 (Ici 0) s := fun s hs ↦ by
      simpa [hfrozen_zero y s] using hy.hasDerivWithinAt hs
    have hderiv_int : ∀ s ∈ interior (Ici (0 : ℝ)), HasDerivAt y 0 s := fun s hs ↦ by
      rw [interior_Ici] at hs
      exact (hderiv_w s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have hdiff : DifferentiableOn ℝ y (Ici 0) :=
      fun s hs ↦ (hderiv_w s hs).differentiableWithinAt
    have hmono1 : MonotoneOn y (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hy.continuousOn (hdiff.mono interior_subset)
        fun s hs ↦ by rw [(hderiv_int s hs).deriv]
    have hmono2 : MonotoneOn (fun r ↦ -y r) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hy.continuousOn.neg
        (hdiff.neg.mono interior_subset) fun s hs ↦ by
          have hd : HasDerivAt (fun r ↦ -y r) (-0) s := (hderiv_int s hs).neg
          rw [hd.deriv]
          simp
    have hle : y 0 ≤ y t := hmono1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hge : y t ≤ y 0 := by linarith [hmono2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht]
    rw [hy.init le_rfl] at hle hge
    exact le_antisymm hge hle
  have hex : ∀ y₀ : ℝ,
      IsGlobalTimeDepDelaySol nonLipschitzG (fun _ _ ↦ 0) 0 y₀ (fun _ ↦ y₀) := by
    intro y₀
    refine ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_⟩
    rw [hfrozen_zero]
    exact hasDerivWithinAt_const t (Ici 0) y₀
  refine ⟨nonLipschitzG_zero, fun ε hε ↦ ⟨ε, hε, fun y₀ hy₀ ↦ ⟨⟨_, hex y₀⟩, fun y hy x hx ↦ ?_⟩⟩⟩
  rwa [huniq y₀ y hy x hx]

private lemma isGlobalTimeDepDelaySol_nonLipschitzSol :
    IsGlobalTimeDepDelaySol nonLipschitzG nonLipschitzTau 0 0 nonLipschitzSol := by
  refine ⟨fun t ht ↦ nonLipschitzSol_le ht, ?_, fun t ht ↦ ?_⟩
  · have hcont : ContinuousOn (fun x : ℝ ↦ (x / 2) ^ 2) (Ici 0) := by fun_prop
    exact hcont.congr fun x hx ↦ nonLipschitzSol_eq_sq hx
  · have hds : nonLipschitzG (delayState nonLipschitzTau nonLipschitzSol t) = t / 2 := by
      have htau0 : nonLipschitzSol (t - nonLipschitzTau 0 t) = 0 := by
        simp [nonLipschitzTau, nonLipschitzSol_le le_rfl]
      have h1 : delayState nonLipschitzTau nonLipschitzSol t 1 = 0 := by
        have hsucc : delayState nonLipschitzTau nonLipschitzSol t (0 : Fin 1).succ =
            nonLipschitzSol (t - nonLipschitzTau 0 t) :=
          delayState_succ nonLipschitzTau nonLipschitzSol t 0
        exact hsucc.trans htau0
      have h0 : delayState nonLipschitzTau nonLipschitzSol t 0 = (t / 2) ^ 2 := by
        rw [delayState_zero, nonLipschitzSol_eq_sq ht]
      have ht2 : 0 ≤ t / 2 := div_nonneg (mem_Ici.mp ht) zero_le_two
      rw [nonLipschitzG, h0, h1, sub_zero, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq ht2]
    have hd : HasDerivAt (fun x : ℝ ↦ (x / 2) ^ 2) (t / 2) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      convert h1.pow 2 using 1
      ring
    rw [hds]
    exact hd.hasDerivWithinAt.congr (fun x hx ↦ nonLipschitzSol_eq_sq hx)
      (nonLipschitzSol_eq_sq ht)

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ (Real.sqrt |a - b|) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (abs_nonneg _), sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hmin_le_prod : min a b ≤ Real.sqrt a * Real.sqrt b := by
      rw [← Real.sqrt_mul ha]
      exact Real.le_sqrt_of_sq_le (by
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab, sq]; exact mul_le_mul_of_nonneg_left hab ha
        · rw [min_eq_right hba, sq]; exact mul_le_mul_of_nonneg_right hba hb)
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab] at *
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba] at *
      linarith
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

private lemma nonLipschitz_solOn_sqrt_bound {y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsTimeDepDelaySolOn nonLipschitzG nonLipschitzTau 0 1 y₀ y) :
    ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ y t - y₀ ∧ Real.sqrt (y t - y₀) ≤ t / 2 := by
  let z : ℝ → ℝ := fun t ↦ y t - y₀
  have hz0 : z 0 = 0 := by
    dsimp [z]
    rw [hy.init le_rfl, sub_self]
  have hz_cont : ContinuousOn z (Ico 0 1) := hy.continuousOn.sub continuousOn_const
  have hg_ds : ∀ t ∈ Ico (0 : ℝ) 1,
      nonLipschitzG (delayState nonLipschitzTau y t) = Real.sqrt |z t| := by
    intro t _
    have h0 : delayState nonLipschitzTau y t 0 = y t := delayState_zero _ _ _
    have h1 : delayState nonLipschitzTau y t 1 = y₀ := by
      have hsucc : delayState nonLipschitzTau y t (0 : Fin 1).succ =
          y (t - nonLipschitzTau 0 t) := delayState_succ _ _ _ _
      simpa [nonLipschitzTau, hy.init le_rfl] using hsucc
    simp [nonLipschitzG, h0, h1, z]
  have hz_deriv_w : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt z (Real.sqrt |z t|) (Ico 0 1) t := fun t ht ↦ by
    have hd := (hy.hasDerivWithinAt ht).sub_const y₀
    rwa [hg_ds t ht] at hd
  have hz_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt z (Real.sqrt |z t|) t := fun t ht ↦
    (hz_deriv_w t (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have hz_nn : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ z t := by
    have hdiff : DifferentiableOn ℝ z (interior (Ico (0 : ℝ) 1)) := by
      rw [interior_Ico]
      exact fun t ht ↦ (hz_deriv t ht).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn z (Ico 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hz_cont hdiff fun t ht ↦ by
        rw [interior_Ico] at ht
        rw [(hz_deriv t ht).deriv]
        exact Real.sqrt_nonneg _
    intro t ht
    have h0t := hmono ⟨le_rfl, zero_lt_one⟩ ht ht.1
    rwa [hz0] at h0t
  have hz_sqrt_le : ∀ t ∈ Ico (0 : ℝ) 1, Real.sqrt (z t) ≤ t / 2 := by
    intro t ht
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let φ : ℝ → ℝ := fun r ↦ Real.sqrt (z r + η ^ 2)
    have hφ_cont : ContinuousOn φ (Ico 0 1) :=
      (hz_cont.add continuousOn_const).sqrt
    have hφ_deriv : ∀ r ∈ interior (Ico (0 : ℝ) 1),
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * s - φ s)
          (1 / 2 - Real.sqrt |z r| / (2 * φ r)) r := by
      intro r hr
      rw [interior_Ico] at hr
      have hr_mem : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
      have hpos : 0 < z r + η ^ 2 := by linarith [hz_nn r hr_mem, sq_pos_of_pos hη]
      have hd_add : HasDerivAt (fun s ↦ z s + η ^ 2) (Real.sqrt |z r|) r :=
        (hz_deriv r hr).add_const (η ^ 2)
      have hd_φ : HasDerivAt φ (Real.sqrt |z r| / (2 * φ r)) r :=
        hd_add.sqrt hpos.ne'
      have hd_lin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * s) (1 / 2) r := by
        simpa using (hasDerivAt_id r).const_mul (1 / 2 : ℝ)
      exact hd_lin.sub hd_φ
    have hmono : MonotoneOn (fun s ↦ (1 / 2 : ℝ) * s - φ s) (Ico 0 1) := by
      have hdiff : DifferentiableOn ℝ (fun s ↦ (1 / 2 : ℝ) * s - φ s) (interior (Ico (0 : ℝ) 1)) :=
        fun r hr ↦ (hφ_deriv r hr).differentiableAt.differentiableWithinAt
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        ((continuousOn_const.mul continuousOn_id).sub hφ_cont) hdiff fun r hr ↦ ?_
      rw [(hφ_deriv r hr).deriv]
      rw [interior_Ico] at hr
      have hr_nn : 0 ≤ z r := hz_nn r (Ioo_subset_Ico_self hr)
      have hφ_pos : 0 < φ r := Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hη])
      have hsqrt_le : Real.sqrt |z r| ≤ φ r := by
        rw [abs_of_nonneg hr_nn]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      have hdiv : Real.sqrt |z r| / (2 * φ r) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have h0t := hmono ⟨le_rfl, zero_lt_one⟩ ht ht.1
    have hφ0 : φ 0 = η := by
      dsimp [φ]
      rw [hz0, zero_add, Real.sqrt_sq hη.le]
    have hle_φ : Real.sqrt (z t) ≤ φ t :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    linarith
  exact fun t ht ↦ ⟨hz_nn t ht, hz_sqrt_le t ht⟩

/-- **Counterexample 2b (non-Lipschitz counterexample without local Lipschitzness)**:
For `nonLipschitzG u = √|u₀ - u₁|` and `nonLipschitzTau _ x = x` with `t₀ = 0`, `yStar = 0`,
`c = 1`, `ε = ![1]`:
1. `nonLipschitzG` is continuous and `nonLipschitzG 0 = 0`;
2. the frozen system (`τ = 0`) is Lyapunov stable at `0`;
3. every solution `y` on `[0, 1)` starting at any `y₀ : ℝ` satisfies the non-strict `≤`
   perturbation inequality `|g(delayState τ y x) - g(y x, y(x - τ(x₁)))| ≤ 1 * |x - x₁|`
   for all `x, x₁ ∈ [0, 1)`, and `nonLipschitzSol` is a global solution starting at `0`;
4. yet the time-dependent system is **not** Lyapunov stable on `[0, xBar)` for **any** `xBar > 0`.
-/
theorem thm_4_1_counterexample_non_lipschitz :
    Continuous nonLipschitzG ∧
      nonLipschitzG (fun _ ↦ 0) = 0 ∧
      IsLyapunovStable nonLipschitzG (fun _ _ ↦ 0) 0 0 ∧
      IsGlobalTimeDepDelaySol nonLipschitzG nonLipschitzTau 0 0 nonLipschitzSol ∧
      (∀ y₀ y, IsTimeDepDelaySolOn nonLipschitzG nonLipschitzTau 0 1 y₀ y →
        ∀ x ∈ Ico (0 : ℝ) 1, ∀ x₁ : Fin 1 → ℝ, (∀ i, x₁ i ∈ Ico (0 : ℝ) 1) →
          |nonLipschitzG (delayState nonLipschitzTau y x) -
              nonLipschitzG (Fin.cons (y x) fun i ↦ y (x - nonLipschitzTau i (x₁ i)))| ≤
            ∑ i : Fin 1, (1 : ℝ) * |x - x₁ i|) ∧
      ∀ xBar > 0, ¬ IsLyapunovStableOn nonLipschitzG nonLipschitzTau 0 xBar 0 := by
  refine ⟨continuous_nonLipschitzG, nonLipschitzG_zero, isLyapunovStable_frozen_nonLipschitzG,
    isGlobalTimeDepDelaySol_nonLipschitzSol, ?_, ?_⟩
  · intro y₀ y hy x hx x₁ hx₁
    have h0 : delayState nonLipschitzTau y x 0 = y x :=
      delayState_zero _ _ _
    have h1 : delayState nonLipschitzTau y x 1 = y₀ := by
      have : delayState nonLipschitzTau y x (0 : Fin 1).succ =
          y (x - nonLipschitzTau 0 x) := delayState_succ _ _ _ _
      simpa [nonLipschitzTau, hy.init le_rfl] using this
    have hdiff_eq :
        nonLipschitzG (delayState nonLipschitzTau y x) -
          nonLipschitzG (Fin.cons (y x) fun i ↦ y (x - nonLipschitzTau i (x₁ i))) =
        Real.sqrt |y x - y₀| - Real.sqrt |y x - y (x - x₁ 0)| := by
      simp [nonLipschitzG, h0, h1, nonLipschitzTau]
    rw [hdiff_eq]
    have hsqrt_le :
        abs (Real.sqrt |y x - y₀| - Real.sqrt |y x - y (x - x₁ 0)|) ≤
          Real.sqrt (abs (|y x - y₀| - |y x - y (x - x₁ 0)|)) :=
      abs_sqrt_sub_sqrt_le (abs_nonneg _) (abs_nonneg _)
    have htri : abs (|y x - y₀| - |y x - y (x - x₁ 0)|) ≤ |y (x - x₁ 0) - y₀| := by
      have hrev := abs_abs_sub_abs_le_abs_sub (y x - y₀) (y x - y (x - x₁ 0))
      have heq : |(y x - y₀) - (y x - y (x - x₁ 0))| = |y (x - x₁ 0) - y₀| := by
        congr 1
        ring
      exact hrev.trans_eq heq
    have hroot_le : Real.sqrt |y (x - x₁ 0) - y₀| ≤ |x - x₁ 0| := by
      rcases le_or_gt (x - x₁ 0) 0 with hle | hpos
      · rw [hy.init hle, sub_self, abs_zero, Real.sqrt_zero]
        exact abs_nonneg _
      · have hx_sub_mem : x - x₁ 0 ∈ Ico (0 : ℝ) 1 := by
          refine ⟨hpos.le, ?_⟩
          linarith [hx.2, (hx₁ 0).1]
        have hbd := nonLipschitz_solOn_sqrt_bound hy (x - x₁ 0) hx_sub_mem
        rw [abs_of_nonneg hbd.1]
        calc Real.sqrt (y (x - x₁ 0) - y₀) ≤ (x - x₁ 0) / 2 := hbd.2
          _ ≤ x - x₁ 0 := by linarith
          _ ≤ |x - x₁ 0| := le_abs_self _
    calc abs (Real.sqrt |y x - y₀| - Real.sqrt |y x - y (x - x₁ 0)|)
        ≤ Real.sqrt (abs (|y x - y₀| - |y x - y (x - x₁ 0)|)) := hsqrt_le
      _ ≤ Real.sqrt |y (x - x₁ 0) - y₀| := Real.sqrt_le_sqrt htri
      _ ≤ |x - x₁ 0| := hroot_le
      _ = ∑ i : Fin 1, (1 : ℝ) * |x - x₁ i| := by simp
  · intro xBar hxBar hstab
    let t : ℝ := min (xBar / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hxBar) zero_lt_one
    have ht_lt : t < xBar := (min_le_left _ _).trans_lt (half_lt_self hxBar)
    have hu_pos : 0 < nonLipschitzSol t := by
      rw [nonLipschitzSol_eq_sq ht_pos.le]
      positivity
    obtain ⟨δ, hδ, hstab_eps⟩ := hstab.2 (nonLipschitzSol t) hu_pos
    have hsol := hstab_eps 0 (by simpa using hδ)
    have hbd := hsol.2 nonLipschitzSol (isGlobalTimeDepDelaySol_nonLipschitzSol.toSolOn xBar)
      t ⟨ht_pos.le, ht_lt⟩
    rw [sub_zero, abs_of_nonneg (nonLipschitzSol_nonneg t)] at hbd
    exact lt_irrefl _ hbd

/-! ### 2. Repaired Finite-Horizon Stability Theorems -/

/-- **Repaired finite-horizon stability theorem (comparison with the frozen equation)**:
assuming local Lipschitzness of `g` near `yStar`, continuous nonnegative delays `τ` on
`[t₀, t₀ + c)`, Lyapunov stability of the frozen-delay equation at `yStar`, and
the non-strict `≤` delay-perturbation bound on `[t₀, xBarMax)` for `t₀ < xBarMax < t₀ + c`,
every tolerance `δ_ε > 0` admits a horizon `xBar > t₀` and radius `δ > 0` such that all solutions
starting within `δ` of `yStar` exist on `[t₀, xBar)` and remain within `δ_ε` of `yStar`. -/
theorem repaired_thm_4_1_comparison {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ c xBarMax yStar R₀ : ℝ} {L : Fin (n + 1) → ℝ}
    {ε : Fin n → ℝ} (hxBarMax_gt : t₀ < xBarMax)
    (hxBarMax_lt : xBarMax < t₀ + c) (hR₀ : 0 < R₀)
    (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, (∀ i, |u i - yStar| ≤ R₀) → (∀ i, |v i - yStar| ≤ R₀) →
      |g u - g v| ≤ ∑ i, L i * |u i - v i|)
    (hτ_nn : ∀ i, ∀ t ∈ Ico t₀ (t₀ + c), 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Ico t₀ (t₀ + c)))
    (hε : ∀ i, 0 < ε i)
    (hFrozen : IsLyapunovStable g (fun i _ ↦ τ i t₀) t₀ yStar)
    (hPerturb : ∀ y₀ y, IsTimeDepDelaySolOn g τ t₀ xBarMax y₀ y →
      (∀ x, |y x - yStar| ≤ R₀) →
      ∀ x ∈ Ico t₀ xBarMax, ∀ x₁ : Fin n → ℝ, (∀ i, x₁ i ∈ Ico t₀ (t₀ + c)) →
        |g (delayState τ y x) -
            g (Fin.cons (y x) fun i ↦ y (x - τ i (x₁ i)))| ≤
          ∑ i : Fin n, ε i * |x - x₁ i|) :
    ∀ δ_ε > 0, ∃ xBar > t₀, ∃ δ > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ →
      (∃ y, IsTimeDepDelaySolOn g τ t₀ xBar y₀ y) ∧
        ∀ y, IsTimeDepDelaySolOn g τ t₀ xBar y₀ y → ∀ x ∈ Ico t₀ xBar, |y x - yStar| < δ_ε := by
  intro δ_ε hδε
  have hg0 : g (fun _ ↦ yStar) = 0 := hFrozen.1
  let η : ℝ := min (δ_ε / 2) R₀
  have hη : 0 < η := lt_min (half_pos hδε) hR₀
  obtain ⟨δ₁, hδ₁, hfrozen_eps⟩ := hFrozen.2 η hη
  let S : ℝ := ∑ i, L i
  let K : ℝ := 2 * S + 1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hL i
  have hK : 0 < K := by positivity
  let Esum : ℝ := (∑ i : Fin n, ε i) + 1
  have hEsum_pos : 0 < Esum :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hε i).le) zero_lt_one
  let C_exp : ℝ := Real.exp (S * (xBarMax - t₀))
  have hC_exp_pos : 0 < C_exp := Real.exp_pos _
  let T : ℝ := min ((xBarMax - t₀) / 2) (δ_ε / (4 * Esum * C_exp * ((xBarMax - t₀) + 1)))
  have hT_pos : 0 < T := by
    refine lt_min (half_pos (sub_pos.mpr hxBarMax_gt)) ?_
    exact div_pos hδε (by positivity)
  let xBar : ℝ := t₀ + T
  have hxBar_gt : t₀ < xBar := by dsimp [xBar]; linarith
  have hxBar_le_max : xBar ≤ xBarMax := by
    have : T ≤ (xBarMax - t₀) / 2 := min_le_left _ _
    dsimp [xBar]; linarith
  have hxBar_lt_max : xBar < xBarMax := by
    have : T ≤ (xBarMax - t₀) / 2 := min_le_left _ _
    have hgt : 0 < xBarMax - t₀ := sub_pos.mpr hxBarMax_gt
    dsimp [xBar]; linarith
  let δ : ℝ := min δ₁ (R₀ / (2 * Real.exp (K * (xBarMax - t₀))))
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hR₀ (by positivity))
  refine ⟨xBar, hxBar_gt, δ, hδ, fun y₀ hy₀ ↦ ?_⟩
  have hy₀_lt_δ₁ : |y₀ - yStar| < δ₁ := hy₀.trans_le (min_le_left _ _)
  have hy₀_R₀_max : 2 * |y₀ - yStar| * Real.exp (K * (xBarMax - t₀)) ≤ R₀ := by
    have h1 : |y₀ - yStar| ≤ R₀ / (2 * Real.exp (K * (xBarMax - t₀))) :=
      (hy₀.trans_le (min_le_right _ _)).le
    have hpos : 0 < 2 * Real.exp (K * (xBarMax - t₀)) := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have hIcc_max_sub : Icc t₀ xBarMax ⊆ Ico t₀ (t₀ + c) :=
    Icc_subset_Ico_right hxBarMax_lt
  obtain ⟨y_full, ⟨hy_full_sol, hy_full_mem⟩, hy_full_uniq⟩ :=
    exists_unique_solIcc_of_localLipschitz hxBarMax_gt.le hR₀ hg0 hL hg_lip
      (fun i s hs ↦ hτ_nn i s (hIcc_max_sub hs))
      (fun i ↦ (hτ_cont i).mono hIcc_max_sub) hy₀_R₀_max
  refine ⟨⟨y_full, (hy_full_sol.mono hxBar_le_max).toSolOn⟩, fun y hy x hx ↦ ?_⟩
  have hy_xBar_lt : 2 * |y₀ - yStar| * Real.exp (K * (xBar - t₀)) ≤ R₀ := by
    have hexp_le : Real.exp (K * (xBar - t₀)) ≤ Real.exp (K * (xBarMax - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hxBar_le_max t₀) hK.le)
    calc 2 * |y₀ - yStar| * Real.exp (K * (xBar - t₀))
        ≤ 2 * |y₀ - yStar| * Real.exp (K * (xBarMax - t₀)) := by gcongr
      _ ≤ R₀ := hy₀_R₀_max
  obtain ⟨_, _, hy_xBar_uniq⟩ :=
    exists_unique_solOn_of_localLipschitz hxBar_gt hR₀ hg0 hL hg_lip
      (fun i s hs ↦ hτ_nn i s (hIcc_max_sub (Icc_subset_Icc_right hxBar_le_max hs)))
      (fun i ↦ (hτ_cont i).mono ((Icc_subset_Icc_right hxBar_le_max).trans hIcc_max_sub))
      hy_xBar_lt
  have hy_eq_full : y x = y_full x := by
    rw [hy_xBar_uniq y hy x hx.2,
      hy_xBar_uniq y_full (hy_full_sol.mono hxBar_le_max).toSolOn x hx.2]
  obtain ⟨z, hz_global⟩ := (hfrozen_eps y₀ hy₀_lt_δ₁).1
  have hz_mem_η : ∀ s ∈ Ici t₀, |z s - yStar| < η :=
    (hfrozen_eps y₀ hy₀_lt_δ₁).2 z hz_global
  have hz_mem_all : ∀ s ≤ xBar, |z s - yStar| ≤ R₀ := fun s hs ↦ by
    rcases le_or_gt s t₀ with hs0 | hs0
    · rw [hz_global.init hs0, ← hz_global.init (le_rfl : t₀ ≤ t₀)]
      exact (hz_mem_η t₀ le_rfl).le.trans (min_le_right _ _)
    · exact (hz_mem_η s hs0.le).le.trans (min_le_right _ _)
  have herr : ∀ s ∈ Icc t₀ xBar,
      |g (Fin.cons (y_full s) fun i ↦ y_full (s - τ i s)) -
        g (Fin.cons (y_full s) fun i ↦ y_full (s - τ i t₀))| ≤
      Esum * T := by
    intro s hs
    have hs_max : s ∈ Ico t₀ xBarMax := ⟨hs.1, hs.2.trans_lt hxBar_lt_max⟩
    have hp := hPerturb y₀ y_full hy_full_sol.toSolOn hy_full_mem s hs_max (fun _ ↦ t₀)
      (fun _ ↦ ⟨le_rfl, by linarith⟩)
    have hsum_le : ∑ i : Fin n, ε i * |s - t₀| ≤ Esum * T := by
      have hst : |s - t₀| ≤ T := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        dsimp [xBar] at hs
        linarith [hs.2]
      calc ∑ i : Fin n, ε i * |s - t₀|
          ≤ ∑ i : Fin n, ε i * T :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left hst (hε i).le
        _ = (∑ i : Fin n, ε i) * T := (Finset.sum_mul _ _ _).symm
        _ ≤ Esum * T := by
            gcongr
            dsimp [Esum]; linarith
    exact hp.trans hsum_le
  have hgr := gronwall_timeDep_diff_le (R₀ := R₀) hL hg_lip
    (fun i s hs ↦ hτ_nn i s (hIcc_max_sub (Icc_subset_Icc_right hxBar_le_max hs)))
    (fun i _ _ ↦ hτ_nn i t₀ ⟨le_rfl, by linarith⟩)
    (fun i ↦ (hτ_cont i).mono ((Icc_subset_Icc_right hxBar_le_max).trans hIcc_max_sub))
    (fun _ ↦ continuousOn_const)
    (hy_full_sol.mono hxBar_le_max) (hz_global.toSolIcc xBar)
    (fun s _ ↦ hy_full_mem s) hz_mem_all herr x ⟨hx.1, hx.2.le⟩
  rw [sub_self, abs_zero, zero_add] at hgr
  have hdiff_lt : |y_full x - z x| < δ_ε / 2 := by
    have hT_le : T ≤ δ_ε / (4 * Esum * C_exp * ((xBarMax - t₀) + 1)) := min_le_right _ _
    have hexp_le : Real.exp (S * (x - t₀)) ≤ C_exp :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hx.2.le.trans hxBar_le_max) t₀) hS_nn)
    have hT_lt1 : xBar - t₀ ≤ (xBarMax - t₀) + 1 := by linarith
    have hbound1 : Esum * T * (xBar - t₀) * Real.exp (S * (x - t₀)) ≤
        Esum * T * ((xBarMax - t₀) + 1) * C_exp := by
      have hnn : 0 ≤ Esum * T := mul_nonneg hEsum_pos.le hT_pos.le
      gcongr
    have hbound2 : Esum * T * ((xBarMax - t₀) + 1) * C_exp ≤ δ_ε / 4 := by
      have hpos : 0 < 4 * Esum * C_exp * ((xBarMax - t₀) + 1) := by positivity
      rw [le_div_iff₀ hpos] at hT_le
      linarith
    exact hgr.trans_lt (lt_of_le_of_lt (hbound1.trans hbound2) (by linarith))
  have hz_lt : |z x - yStar| < δ_ε / 2 :=
    (hz_mem_η x hx.1).trans_le (min_le_left _ _)
  rw [hy_eq_full]
  calc |y_full x - yStar| ≤ |y_full x - z x| + |z x - yStar| := abs_sub_le _ _ _
    _ < δ_ε / 2 + δ_ε / 2 := add_lt_add hdiff_lt hz_lt
    _ = δ_ε := add_halves _

/-- **Repaired finite-horizon stability theorem (fixed-horizon local Lipschitz form)**:
for any `c > 0`, fixing `xBar = t₀ + c / 2` independent of `ε`, under local Lipschitzness of `g`
near `yStar`, `g (fun _ ↦ yStar) = 0`, and continuous nonnegative delays `τ` on `[t₀, t₀ + c)`, the
time-dependent DDE is Lyapunov stable at `yStar` on `[t₀, xBar)`. -/
theorem repaired_thm_4_1_fixed_horizon {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    {τ : Fin n → ℝ → ℝ} {t₀ c yStar R₀ : ℝ} {L : Fin (n + 1) → ℝ}
    (hc : 0 < c) (hR₀ : 0 < R₀) (hg0 : g (fun _ ↦ yStar) = 0)
    (hL : ∀ i, 0 ≤ L i)
    (hg_lip : ∀ u v, (∀ i, |u i - yStar| ≤ R₀) → (∀ i, |v i - yStar| ≤ R₀) →
      |g u - g v| ≤ ∑ i, L i * |u i - v i|)
    (hτ_nn : ∀ i, ∀ t ∈ Ico t₀ (t₀ + c), 0 ≤ τ i t)
    (hτ_cont : ∀ i, ContinuousOn (τ i) (Ico t₀ (t₀ + c))) :
    ∃ xBar > t₀, IsLyapunovStableOn g τ t₀ xBar yStar := by
  let xBar : ℝ := t₀ + c / 2
  have hxBar_gt : t₀ < xBar := by dsimp [xBar]; linarith
  have hxBar_lt : xBar < t₀ + c := by dsimp [xBar]; linarith
  refine ⟨xBar, hxBar_gt, hg0, fun ε hε ↦ ?_⟩
  let S : ℝ := ∑ i, L i
  let K : ℝ := 2 * S + 1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hL i
  have hK : 0 < K := by positivity
  let R : ℝ := min ε R₀
  have hR : 0 < R := lt_min hε hR₀
  let δ : ℝ := R / (2 * Real.exp (K * (xBar - t₀)))
  have hδ : 0 < δ := div_pos hR (by positivity)
  refine ⟨δ, hδ, fun y₀ hy₀ ↦ ?_⟩
  have hIcc_sub : Icc t₀ xBar ⊆ Ico t₀ (t₀ + c) := Icc_subset_Ico_right hxBar_lt
  have hy₀_R : 2 * |y₀ - yStar| * Real.exp (K * (xBar - t₀)) < R := by
    have hpos : 0 < 2 * Real.exp (K * (xBar - t₀)) := by positivity
    rw [lt_div_iff₀ hpos] at hy₀
    linarith
  have hy₀_R₀ : 2 * |y₀ - yStar| * Real.exp (K * (xBar - t₀)) ≤ R₀ :=
    hy₀_R.le.trans (min_le_right _ _)
  obtain ⟨y_sol, ⟨hy_sol_on, _⟩, _⟩ :=
    exists_unique_solOn_of_localLipschitz hxBar_gt hR₀ hg0 hL hg_lip
      (fun i s hs ↦ hτ_nn i s (hIcc_sub hs)) (fun i ↦ (hτ_cont i).mono hIcc_sub) hy₀_R₀
  refine ⟨⟨y_sol, hy_sol_on⟩, fun y hy x hx ↦ ?_⟩
  have hy_mem_R₀ : ∀ s ≤ x, |y s - yStar| ≤ R₀ := by
    have hx_sub : Icc t₀ x ⊆ Icc t₀ xBar := Icc_subset_Icc_right hx.2.le
    have hy_Icc : IsTimeDepDelaySolIcc g τ t₀ x y₀ y :=
      ⟨hy.1, hy.2.1.mono (Icc_subset_Ico_right hx.2),
        fun s hs ↦ (hy.2.2 s (Icc_subset_Ico_right hx.2 hs)).mono (Icc_subset_Ico_right hx.2)⟩
    have hy₀_x : 2 * |y₀ - yStar| * Real.exp (S * (x - t₀)) ≤ R₀ := by
      have hexp_le : Real.exp (S * (x - t₀)) ≤ Real.exp (K * (xBar - t₀)) := by
        refine Real.exp_le_exp.mpr ?_
        calc S * (x - t₀) ≤ K * (x - t₀) :=
              mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sub_nonneg.mpr hx.1)
          _ ≤ K * (xBar - t₀) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.le t₀) hK.le
      calc 2 * |y₀ - yStar| * Real.exp (S * (x - t₀))
          ≤ 2 * |y₀ - yStar| * Real.exp (K * (xBar - t₀)) := by gcongr
        _ ≤ R₀ := hy₀_R₀
    have hlt := solIcc_mem_closedBall_of_lt hx.1 hR₀ hg0 hL hg_lip
      (fun i s hs ↦ hτ_nn i s (hIcc_sub (hx_sub hs)))
      (fun i ↦ (hτ_cont i).mono (hx_sub.trans hIcc_sub)) hy₀_x hy_Icc
    intro s hs
    rcases le_or_gt s t₀ with hs0 | hs0
    · rw [hy.init hs0]
      have hexp1 : 1 ≤ Real.exp (K * (xBar - t₀)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hK.le (sub_nonneg.mpr hxBar_gt.le))
      have : 2 * |y₀ - yStar| ≤ R₀ :=
        le_trans (le_mul_of_one_le_right (by positivity) hexp1) hy₀_R₀
      linarith [abs_nonneg (y₀ - yStar)]
    · exact (hlt s ⟨hs0.le, hs⟩).le
  have hz : IsTimeDepDelaySolIcc g τ t₀ x yStar (fun _ ↦ yStar) :=
    ⟨fun _ _ ↦ rfl, continuousOn_const, fun s _ ↦ by
      simpa [delayState_const, hg0] using hasDerivWithinAt_const s (Icc t₀ x) yStar⟩
  have hy_Icc : IsTimeDepDelaySolIcc g τ t₀ x y₀ y :=
    ⟨hy.1, hy.2.1.mono (Icc_subset_Ico_right hx.2),
      fun s hs ↦ (hy.2.2 s (Icc_subset_Ico_right hx.2 hs)).mono (Icc_subset_Ico_right hx.2)⟩
  have hgr := gronwall_timeDep_diff_le (R₀ := R₀) hL hg_lip
    (fun i s hs ↦ hτ_nn i s (hIcc_sub (Icc_subset_Icc_right hx.2.le hs)))
    (fun i s hs ↦ hτ_nn i s (hIcc_sub (Icc_subset_Icc_right hx.2.le hs)))
    (fun i ↦ (hτ_cont i).mono ((Icc_subset_Icc_right hx.2.le).trans hIcc_sub))
    (fun i ↦ (hτ_cont i).mono ((Icc_subset_Icc_right hx.2.le).trans hIcc_sub))
    hy_Icc hz hy_mem_R₀ (fun _ _ ↦ by simpa using hR₀.le)
    (fun s _ ↦ by simp only [sub_self, abs_zero]; exact le_rfl) x ⟨hx.1, le_rfl⟩
  simp only [zero_mul, add_zero] at hgr
  have hexp_le : Real.exp (S * (x - t₀)) ≤ Real.exp (K * (xBar - t₀)) := by
    refine Real.exp_le_exp.mpr ?_
    calc S * (x - t₀) ≤ K * (x - t₀) :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sub_nonneg.mpr hx.1)
      _ ≤ K * (xBar - t₀) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.le t₀) hK.le
  have h1 : |y x - yStar| ≤ 2 * |y₀ - yStar| * Real.exp (K * (xBar - t₀)) := by
    calc |y x - yStar| ≤ |y₀ - yStar| * Real.exp (S * (x - t₀)) := hgr
      _ ≤ |y₀ - yStar| * Real.exp (K * (xBar - t₀)) := by gcongr
      _ ≤ 2 * |y₀ - yStar| * Real.exp (K * (xBar - t₀)) := by
          have : 0 ≤ |y₀ - yStar| * Real.exp (K * (xBar - t₀)) := by positivity
          linarith
  exact (h1.trans_lt hy₀_R).trans_le (min_le_left _ _)

end Papers.arxiv_1902_03405
