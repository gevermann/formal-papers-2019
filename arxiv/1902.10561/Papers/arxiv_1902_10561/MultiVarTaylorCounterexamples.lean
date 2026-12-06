module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Roy, Geetanjali Panda, "Expansion
   of Generalized Hukuhara Differentiable Interval Valued Function", arXiv:1902.10561,
   https://arxiv.org/abs/1902.10561. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_10561.Preliminaries
public import Papers.arxiv_1902_10561.MultivariateCalculus
public import Papers.arxiv_1902_10561.SecondOrderHessian
public import Papers.arxiv_1902_10561.SingleVarExpansion
public import Papers.arxiv_1902_10561.MultiVarTaylor
public import PaperLib.Analysis.IntervalCalculus.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to the Unamended Multivariate Taylor Theorem (Theorem 4.5)

This module formalizes four counterexamples and sharpness witnesses for Theorem 4.5 (Eq. (19),
`main.tex:764-774`) of Priyanka Roy and Geetanjali Panda, *"Expansion of Generalized Hukuhara
Differentiable Interval Valued Function"*, `arXiv:1902.10561`, paired with the repaired
multivariate Taylor expansions in `Papers.arxiv_1902_10561.MultiVarTaylor`.

## Main declarations

* `thm4_5_counterexample_missing_factor`: refutes Eq. (19) as printed (missing $(1 - \theta)^{s-1}$
  or $1/s$ factor) even when endpoints are $C^\infty$, `HasGHErrorFunctionAt` holds everywhere,
  all iterated partials are componentwise $\mu$-increasing, $a_i \le x_i$, and $\hat{\psi}_i$ are
  $\mu$-monotonic.
* `thm4_5_counterexample_mixed_mu`: refutes Eq. (19) (literal, Cauchy, and Lagrange forms) under
  mixed componentwise $\mu$-monotonicity and `IsOsunaGHDiffAt`.
* `thm4_5_counterexample_mu_decreasing`: refutes Eq. (19) (literal, Cauchy, and Lagrange forms) when
  componentwise $\mu$-decreasingness holds instead of $\mu$-increasingness.
* `thm4_5_counterexample_order_inversion`: shows sharpness of $a_i \le x_i$ in the repaired
  theorems (`thm4_5_cauchy_repair`, `thm4_5_lagrange_repair`).

## Source correspondence

* `main.tex` (`arXiv:1902.10561`, lines 764–774):
  * Theorem 4.5 (`main.tex:764-774`) & Eq. (19) (`main.tex:767-772`) ->
    `thm4_5_counterexample_missing_factor`, `thm4_5_counterexample_mixed_mu`,
    `thm4_5_counterexample_mu_decreasing`, `thm4_5_counterexample_order_inversion`

## Formalization Notes

See `README.md#formalization-notes` for details of the four discrepancies in Theorem 4.5 and
`Papers.arxiv_1902_10561.MultiVarTaylor` for the repaired theorems.
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma affine_mem_segment_of_mem_Icc_ce {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t • (x - a) ∈ segment ℝ a x :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by
    rw [sub_smul, one_smul, smul_sub]; abel⟩

private lemma sum_fin_one_fun {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 1 → α) → M) :
    (∑ g : Fin 1 → α, f g) = ∑ a : α, f (fun _ ↦ a) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) f (fun a ↦ f (fun _ ↦ a)) fun g ↦ by
    congr 1; ext i; exact congrArg g (Subsingleton.elim i 0)

private lemma sum_fin_two_fun {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 2 → α) → M) :
    (∑ g : Fin 2 → α, f g) = ∑ a : α, ∑ b : α, f ![a, b] := by
  let e : (Fin 2 → α) ≃ α × α :=
    { toFun := fun g ↦ (g 0, g 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) fun g ↦ by
    congr 1; ext i; fin_cases i <;> rfl]
  exact Fintype.sum_prod_type _

private lemma prod_fin_one {M : Type*} [CommMonoid M] (f : Fin 1 → M) :
    (∏ i : Fin 1, f i) = f 0 :=
  Fin.prod_univ_one f

private lemma prod_fin_two {M : Type*} [CommMonoid M] (f : Fin 2 → M) :
    (∏ i : Fin 2, f i) = f 0 * f 1 :=
  Fin.prod_univ_two f

private lemma iteratedIntervalPartial_one_fun {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (α : Fin 1 → Fin n) :
    iteratedIntervalPartial 1 F α = intervalPartialDeriv F (α 0) := rfl

private lemma multiVarTaylorPoly_two_fin2
    (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
    (a x : EuclideanSpace ℝ (Fin 2)) :
    multiVarTaylorPoly F 2 a x =
      F a + ((x 0 - a 0) • intervalPartialDeriv F 0 a +
        (x 1 - a 1) • intervalPartialDeriv F 1 a) := by
  rw [multiVarTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_one,
    multiVarTaylorTerm_zero, multiVarTaylorTerm_def, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, sum_fin_one_fun]
  simp only [prod_fin_one, Fin.sum_univ_two]
  rfl

/-- **Counterexample 1 to Theorem 4.5 (`main.tex:764-774`, missing `(1 - θ)^(s-1)` / `1/s`
factor)**:
for $n = 2$, $s = 2$, $\hat{f}(x_1, x_2) = [x_1^2, x_1^2 + 1]$ on $\Omega = \mathbb{R}^2$,
$a = (0, 0)$, and $x = (1, 0)$, every endpoint is $C^\infty$, $\hat{f}$ satisfies
`HasGHErrorFunctionAt` everywhere, all iterated partials up to order $2$ exist and are
componentwise $\mu$-increasing, $a_i \le x_i$, and $\hat{\psi}_1, \hat{\psi}_2$ are
$\mu$-monotonic for every $\xi \in [0, 1]$, yet the unamended inclusion (19) fails
($[1, 1] \not\subseteq \{2\}$). -/
theorem thm4_5_counterexample_missing_factor :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (a x : EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, a i ≤ x i) ∧
      ContDiff ℝ ⊤ (fun y ↦ (F y).fst) ∧
      ContDiff ℝ ⊤ (fun y ↦ (F y).snd) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), HasGHErrorFunctionAt F y) ∧
      HasIteratedIntervalPartialOn F 2 univ ∧
      (∀ k ≤ 2, ∀ (α : Fin k → Fin 2) (i : Fin 2),
        IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i univ) ∧
      (∀ ξ ∈ Icc (0 : ℝ) 1, ∀ k < 2,
        IsMuMonotonic1D
          (fun t : ℝ ↦ ((ξ - t) ^ k / (k.factorial : ℝ)) •
            iteratedMarkovDeriv k (fun r : ℝ ↦ F (a + r • (x - a))) t)
          (Icc 0 1)) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ c ∈ segment ℝ a x,
            ((((Nat.factorial (2 - 1) : ℝ)⁻¹ •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) • iteratedIntervalPartial 2 F α c :
              NonemptyInterval ℝ) : Set ℝ))) := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun y ↦ ⟨(y 0 ^ 2, y 0 ^ 2 + 1), by linarith⟩
  let a : EuclideanSpace ℝ (Fin 2) := 0
  let x : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hp0_has : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasIntervalPartialDerivAt F (NonemptyInterval.pure (2 * y 0)) 0 y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).fst) (2 * y 0) 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).fun_pow 2
      simpa [F, coordShift_def] using hd.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).snd) (2 * y 0) 0 := by
      have hd := (((hasDerivAt_id (0 : ℝ)).const_add (y 0)).fun_pow 2).add_const 1
      simpa [F, coordShift_def] using hd.congr_deriv (by norm_num)
    simpa [unordered_self] using thm3_1_part1 h1 h2
  have hp0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      intervalPartialDeriv F 0 y = NonemptyInterval.pure (2 * y 0) :=
    fun y ↦ (hp0_has y).intervalPartialDeriv
  have hp1_has : ∀ y : EuclideanSpace ℝ (Fin 2), HasIntervalPartialDerivAt F 0 1 y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 1 t)).fst) 0 0 := by
      have hc : (fun t : ℝ ↦ (F (coordShift y 1 t)).fst) = fun _ ↦ y 0 ^ 2 :=
        funext fun t ↦ by simp [F]
      rw [hc]
      exact hasDerivAt_const 0 (y 0 ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 1 t)).snd) 0 0 := by
      have hc : (fun t : ℝ ↦ (F (coordShift y 1 t)).snd) = fun _ ↦ y 0 ^ 2 + 1 :=
        funext fun t ↦ by simp [F]
      rw [hc]
      exact hasDerivAt_const 0 (y 0 ^ 2 + 1)
    simpa [unordered_self, NonemptyInterval.pure_zero] using thm3_1_part1 h1 h2
  have hp1 : ∀ y : EuclideanSpace ℝ (Fin 2), intervalPartialDeriv F 1 y = 0 :=
    fun y ↦ (hp1_has y).intervalPartialDeriv
  have hp2_00_has : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasIntervalSecondPartialDerivAt F (NonemptyInterval.pure 2) 0 0 y := by
    intro y
    have hcongr : (fun t : ℝ ↦ intervalPartialDeriv F 0 (y + t • EuclideanSpace.single 0 1)) =
        fun t : ℝ ↦ NonemptyInterval.pure (2 * (y 0 + t)) :=
      funext fun t ↦ by simp [hp0]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * (y 0 + t)) 2 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).const_mul 2
      simpa using h.congr_deriv (by norm_num)
    rw [hasIntervalSecondPartialDerivAt_def, hasIntervalPartialDerivAt_def,
      hasMarkovLineDerivAt_def, hcongr]
    exact HasMarkovDerivAt.pure_of_hasDerivAt hd
  have hp2_val : ∀ (α : Fin 2 → Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      iteratedIntervalPartial 2 F α y =
        if α 0 = 0 ∧ α 1 = 0 then NonemptyInterval.pure 2 else 0 := by
    intro α y
    rw [iteratedIntervalPartial_two, intervalSecondPartial_def]
    rcases fin_two_cases (α 0) with h0 | h0 <;> rcases fin_two_cases (α 1) with h1 | h1
    · have hp2' := hp2_00_has y
      rw [hasIntervalSecondPartialDerivAt_def] at hp2'
      simpa [h0, h1] using hp2'.intervalPartialDeriv
    · simp [h0, h1, hp1]
    · simp only [h0, h1, one_ne_zero, false_and, ↓reduceIte]
      have hcongr : (fun t : ℝ ↦ intervalPartialDeriv F 0 (y + t • EuclideanSpace.single 1 1)) =
          fun _ ↦ NonemptyInterval.pure (2 * y 0) :=
        funext fun t ↦ by simp [hp0]
      change markovDeriv (fun t : ℝ ↦ intervalPartialDeriv F 0 (y + t • EuclideanSpace.single 1 1))
        0 = 0
      rw [hcongr, markovDeriv_const]
    · simp [h0, h1, hp1]
  have hpoly : multiVarTaylorPoly F 2 a x = ⟨(0, 1), zero_le_one⟩ := by
    rw [multiVarTaylorPoly_two_fin2, hp0, hp1, NonemptyInterval.smul_zero, add_zero]
    have hx0 : x 0 - a 0 = 1 := by simp [a, x]
    have ha0 : a 0 = 0 := by simp [a]
    rw [hx0, ha0, mul_zero, NonemptyInterval.pure_zero, NonemptyInterval.smul_zero, add_zero]
    ext <;> simp [F, a]
  have hgh : ∀ y : EuclideanSpace ℝ (Fin 2), HasGHErrorFunctionAt F y := by
    intro y
    rw [hasGHErrorFunctionAt_iff_hasMarkovFDerivAt]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [intervalGrad_apply]
      rcases fin_two_cases i with rfl | rfl
      · rw [hp0 y]; exact hp0_has y
      · rw [hp1 y]; exact hp1_has y
    have h0 : Tendsto (fun h : EuclideanSpace ℝ (Fin 2) ↦ ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using
        (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 2))).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards with h
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) dist_nonneg
    · filter_upwards [self_mem_nhdsWithin] with h (hh0 : h ≠ 0)
      have hm : markovSub (F (y + h)) (F y) =
          NonemptyInterval.pure (2 * y 0 * h 0 + h 0 ^ 2) := by
        rw [markovSub_def]
        have heq1 : (F (y + h)).fst - (F y).fst = 2 * y 0 * h 0 + h 0 ^ 2 := by
          simp only [F, PiLp.add_apply]; ring
        have heq2 : (F (y + h)).snd - (F y).snd = 2 * y 0 * h 0 + h 0 ^ 2 := by
          simp only [F, PiLp.add_apply]; ring
        rw [heq1, heq2, unordered_self]
      have hgrad : ∑ i : Fin 2, h i • intervalGrad F y i =
          NonemptyInterval.pure (2 * y 0 * h 0) := by
        rw [Fin.sum_univ_two, intervalGrad_apply, intervalGrad_apply, hp0, hp1,
          NonemptyInterval.smul_zero, add_zero, NonemptyInterval.smul_pure, mul_comm (h 0)]
      rw [hm, hgrad, dist_pure, show 2 * y 0 * h 0 + h 0 ^ 2 - 2 * y 0 * h 0 = h 0 ^ 2 by ring,
        abs_pow]
      have hle : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
      calc ‖h‖⁻¹ * |h 0| ^ 2 ≤ ‖h‖⁻¹ * ‖h‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle 2)
              (inv_nonneg.mpr (norm_nonneg h))
        _ = ‖h‖ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh0), one_mul]
  have hiter_diff : HasIteratedIntervalPartialOn F 2 univ := by
    rw [hasIteratedIntervalPartialOn_iff]
    intro k hk α y _
    interval_cases k
    · change IntervalPartialDifferentiableAt F (α 0) y
      rcases fin_two_cases (α 0) with h0 | h0 <;> rw [h0]
      · exact ⟨_, hp0_has y⟩
      · exact ⟨_, hp1_has y⟩
    · rcases fin_two_cases (α 0) with h0 | h0 <;>
        rcases fin_two_cases ((Fin.tail α) 0) with h1 | h1
      · refine ⟨NonemptyInterval.pure 2, ?_⟩
        have hp2' := hp2_00_has y
        rw [hasIntervalSecondPartialDerivAt_def] at hp2'
        have hfn : (fun z ↦ iteratedIntervalPartial 1 F (Fin.tail α) z) =
            fun z ↦ intervalPartialDeriv F 0 z :=
          funext fun z ↦ by rw [iteratedIntervalPartial_one_fun, h1]
        change HasIntervalPartialDerivAt
            (fun z ↦ iteratedIntervalPartial 1 F (Fin.tail α) z) _ (α 0) y
        rw [hfn, h0]
        exact hp2'
      · refine ⟨0, ?_⟩
        have hcongr : (fun z ↦ iteratedIntervalPartial 1 F (Fin.tail α) z) = fun _ ↦ 0 :=
          funext fun z ↦ by rw [iteratedIntervalPartial_one_fun, h1, hp1]
        change HasIntervalPartialDerivAt
            (fun z ↦ iteratedIntervalPartial 1 F (Fin.tail α) z) 0 (α 0) y
        rw [hcongr, hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def]
        exact hasMarkovDerivAt_const 0 0
      · refine ⟨0, ?_⟩
        have hcongr : (fun z ↦ iteratedIntervalPartial 1 F (Fin.tail α) z) =
            fun z ↦ NonemptyInterval.pure (2 * z 0) :=
          funext fun z ↦ by rw [iteratedIntervalPartial_one_fun, h1, hp0]
        change HasIntervalPartialDerivAt
            (fun z ↦ iteratedIntervalPartial 1 F (Fin.tail α) z) 0 (α 0) y
        rw [hcongr, hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def]
        have hc : (fun t : ℝ ↦ NonemptyInterval.pure (2 * (coordShift y 1 t) 0)) =
            fun _ ↦ NonemptyInterval.pure (2 * y 0) :=
          funext fun t ↦ by simp
        change HasMarkovDerivAt (fun t : ℝ ↦ NonemptyInterval.pure (2 * (coordShift y (α 0) t) 0))
            _ 0
        rw [h0, hc]
        exact hasMarkovDerivAt_const _ 0
      · refine ⟨0, ?_⟩
        have hcongr : (fun z ↦ iteratedIntervalPartial 1 F (Fin.tail α) z) = fun _ ↦ 0 :=
          funext fun z ↦ by rw [iteratedIntervalPartial_one_fun, h1, hp1]
        change HasIntervalPartialDerivAt
            (fun z ↦ iteratedIntervalPartial 1 F (Fin.tail α) z) 0 (α 0) y
        rw [hcongr, hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def]
        exact hasMarkovDerivAt_const 0 0
  have hcomp_inc : ∀ k ≤ 2, ∀ (α : Fin k → Fin 2) (i : Fin 2),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i univ := by
    intro k hk α i
    rw [isCompMuIncreasingOn_iff]
    intro y₁ h _ _ _
    interval_cases k
    · simp [F, intervalSpread_def]
    · rcases fin_two_cases (α 0) with h0 | h0
      · rw [iteratedIntervalPartial_one_fun, h0, hp0, hp0]; simp
      · rw [iteratedIntervalPartial_one_fun, h0, hp1, hp1]
    · simp only [hp2_val]; exact le_rfl
  have hline_mon : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ k < 2,
      IsMuMonotonic1D
        (fun t : ℝ ↦ ((ξ - t) ^ k / (k.factorial : ℝ)) •
          iteratedMarkovDeriv k (fun r : ℝ ↦ F (a + r • (x - a))) t)
        (Icc 0 1) := by
    have hline_eq : ∀ r : ℝ, F (a + r • (x - a)) = ⟨(r ^ 2, r ^ 2 + 1), by linarith⟩ := by
      intro r
      ext <;> simp [F, a, x]
    have hline_deriv : ∀ r : ℝ,
        iteratedMarkovDeriv 1 (fun s : ℝ ↦ F (a + s • (x - a))) r =
          NonemptyInterval.pure (2 * r) := by
      intro r
      have h1 : HasDerivAt (fun s : ℝ ↦ (F (a + s • (x - a))).fst) (2 * r) r := by
        simpa [hline_eq] using ((hasDerivAt_id r).fun_pow 2).congr_deriv (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ (F (a + s • (x - a))).snd) (2 * r) r := by
        have hc : (fun s : ℝ ↦ (F (a + s • (x - a))).snd) = fun s ↦ s ^ 2 + 1 :=
          funext fun s ↦ by rw [hline_eq]
        rw [hc]
        simpa using (((hasDerivAt_id r).fun_pow 2).add_const 1).congr_deriv (by simp)
      rw [iteratedMarkovDeriv_one, (HasMarkovDerivAt.of_endpoints h1 h2).markovDeriv,
        unordered_self]
    intro ξ _ k hk
    rw [isMuMonotonic1D_iff]
    left
    rw [isMuIncreasing1D_iff]
    intro t₁ t₂ _ _ _
    interval_cases k
    · simp [hline_eq, intervalSpread_def]
    · simp [hline_deriv, NonemptyInterval.smul_pure]
  refine ⟨F, a, x, fun i ↦ by fin_cases i <;> simp [a, x], ?_, ?_, hgh, hiter_diff,
    hcomp_inc, hline_mon, ?_⟩
  · exact ContDiff.pow ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)) 2
  · exact (ContDiff.pow ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)) 2).add
      contDiff_const
  · intro hsub
    have hfx : F x = ⟨(1, 2), by norm_num⟩ := by ext <;> norm_num [F, x]
    have hmem : (1 : ℝ) ∈ (markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) := by
      rw [hfx, hpoly, markovSub_def, show (1 : ℝ) - 0 = 1 by ring, show (2 : ℝ) - 1 = 1 by ring,
        unordered_self]
      exact mem_pure.mpr rfl
    obtain ⟨c, _, hc⟩ := mem_iUnion₂.mp (hsub hmem)
    have hrhs : (Nat.factorial (2 - 1) : ℝ)⁻¹ •
        ∑ α : Fin 2 → Fin 2,
          (∏ r : Fin 2, (x (α r) - a (α r))) • iteratedIntervalPartial 2 F α c =
        NonemptyInterval.pure 2 := by
      simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
      rw [sum_fin_two_fun]
      simp only [Fin.sum_univ_two, prod_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hp2_val ![0, 0] c, hp2_val ![0, 1] c, hp2_val ![1, 0] c, hp2_val ![1, 1] c]
      have hx0 : x 0 - a 0 = 1 := by simp [a, x]
      have hx1 : x 1 - a 1 = 0 := by simp [a, x]
      simp [hx0, hx1]
    rw [hrhs, coe_pure, mem_singleton_iff] at hc
    norm_num at hc

/-- **Counterexample 2 to Theorem 4.5 (`main.tex:764-774`, mixed componentwise
$\mu$-monotonicity)**:
for $n = 2$, $s = 2$, $\hat{f}(x_1, x_2) = [0 \vee (x_1 - x_2)]$ on the open convex half-plane
$\Omega = \{x \in \mathbb{R}^2 \mid x_2 < x_1\}$, $a = (1, 0)$, and $x = (2, 1)$, endpoints are
$C^\infty$ on $\Omega$, $\hat{f}$ is Osuna-G\'omez gH-differentiable everywhere on $\Omega$,
$\hat{f}$ is $\mu$-increasing wrt $x_1$ and $\mu$-decreasing wrt $x_2$, all higher partials exist
and are componentwise $\mu$-monotonic on $\Omega$, $a_i \le x_i$, and $\hat{\psi}_1, \hat{\psi}_2$
are $\mu$-monotonic for every $\xi \in [0, 1]$, yet the Taylor inclusion fails in its literal,
Cauchy, and Lagrange forms ($[-1, 1] \not\subseteq \{0\}$). -/
theorem thm4_5_counterexample_mixed_mu :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) (a x : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ Convex ℝ Ω ∧ a ∈ Ω ∧ x ∈ Ω ∧ (∀ i : Fin 2, a i ≤ x i) ∧
      ContDiffOn ℝ ⊤ (fun y ↦ (F y).fst) Ω ∧
      ContDiffOn ℝ ⊤ (fun y ↦ (F y).snd) Ω ∧
      (∀ y ∈ Ω, IsOsunaGHDiffAt F y) ∧
      HasIteratedIntervalPartialOn F 2 Ω ∧
      IsCompMuIncreasingOn F 0 Ω ∧
      IsCompMuDecreasingOn F 1 Ω ∧
      (∀ k ≤ 2, ∀ (α : Fin k → Fin 2) (i : Fin 2),
        IsCompMuMonotonicOn (iteratedIntervalPartial k F α) i Ω) ∧
      (∀ ξ ∈ Icc (0 : ℝ) 1, ∀ k < 2,
        IsMuMonotonic1D
          (fun t : ℝ ↦ ((ξ - t) ^ k / (k.factorial : ℝ)) •
            iteratedMarkovDeriv k (fun r : ℝ ↦ F (a + r • (x - a))) t)
          (Icc 0 1)) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ c ∈ segment ℝ a x,
            ((((Nat.factorial (2 - 1) : ℝ)⁻¹ •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) • iteratedIntervalPartial 2 F α c :
              NonemptyInterval ℝ) : Set ℝ))) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ θ ∈ Icc (0 : ℝ) 1,
            (((((1 - θ) ^ (2 - 1) / ((2 - 1).factorial : ℝ)) •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) •
                  iteratedIntervalPartial 2 F α (a + θ • (x - a)) :
              NonemptyInterval ℝ) : Set ℝ))) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ c ∈ segment ℝ a x,
            ((((2 : ℕ).factorial : ℝ)⁻¹ •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) • iteratedIntervalPartial 2 F α c :
              NonemptyInterval ℝ) : Set ℝ)) := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun y ↦ unordered 0 (y 0 - y 1)
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 < y 0}
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 1]
  have hΩ_open : IsOpen Ω :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hΩ_conv : Convex ℝ Ω := by
    intro y hy z hz u v hu hv huv
    have hy' : y 1 < y 0 := hy
    have hz' : z 1 < z 0 := hz
    change (u • y + v • z) 1 < (u • y + v • z) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hu.eq_or_lt with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp [hz']
    · have h1 : u * y 1 < u * y 0 := mul_lt_mul_of_pos_left hy' hu_pos
      have h2 : v * z 1 ≤ v * z 0 := mul_le_mul_of_nonneg_left hz'.le hv
      linarith
  have hF_Ω : ∀ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ Ω),
      F y = ⟨(0, y 0 - y 1), sub_nonneg.mpr (le_of_lt hy)⟩ :=
    fun _ hy ↦ unordered_of_le (sub_nonneg.mpr (le_of_lt hy))
  have hp0 : ∀ y ∈ Ω, intervalPartialDeriv F 0 y = ⟨(0, 1), zero_le_one⟩ := by
    intro y hy
    have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 1 < y 0 + t :=
      ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _)) (Ioi_mem_nhds hy)
    have h1 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).fst) 0 0 := by
      refine (hasDerivAt_const 0 0).congr_of_eventuallyEq ?_
      filter_upwards [hlt] with t ht
      rw [hF_Ω (coordShift y 0 t) (by simpa [Ω, coordShift_def] using ht)]
    have h2 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).snd) 1 0 := by
      refine ((hasDerivAt_id (0 : ℝ)).const_add (y 0 - y 1)).congr_of_eventuallyEq ?_
      filter_upwards [hlt] with t ht
      rw [hF_Ω (coordShift y 0 t) (by simpa [Ω, coordShift_def] using ht)]
      simp [coordShift_def]; ring
    rw [thm3_1_part1_eq h1 h2, unordered_of_le zero_le_one]
  have hp1 : ∀ y ∈ Ω, intervalPartialDeriv F 1 y = ⟨(-1, 0), by norm_num⟩ := by
    intro y hy
    have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 1 + t < y 0 :=
      ((continuous_const.add continuous_id).tendsto' 0 (y 1) (add_zero _)) (Iio_mem_nhds hy)
    have h1 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 1 t)).fst) 0 0 := by
      refine (hasDerivAt_const 0 0).congr_of_eventuallyEq ?_
      filter_upwards [hlt] with t ht
      rw [hF_Ω (coordShift y 1 t) (by simpa [Ω, coordShift_def] using ht)]
    have h2 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 1 t)).snd) (-1) 0 := by
      have hd := ((hasDerivAt_const (0 : ℝ) (y 0 - y 1)).sub (hasDerivAt_id 0)).congr_deriv
        (by norm_num : (0 : ℝ) - 1 = -1)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hlt] with t ht
      rw [hF_Ω (coordShift y 1 t) (by simpa [Ω, coordShift_def] using ht)]
      simp [coordShift_def]; ring
    rw [thm3_1_part1_eq h1 h2, unordered_of_ge (by norm_num)]
  have hp_diff : ∀ y ∈ Ω, ∀ i : Fin 2, IntervalPartialDifferentiableAt F i y := by
    intro y hy i
    fin_cases i
    · refine ⟨⟨(0, 1), zero_le_one⟩, ?_⟩
      rw [← hp0 y hy]
      have h1 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).fst) 0 0 := by
        have hev : ∀ᶠ t : ℝ in 𝓝 0, (F (coordShift y 0 t)).fst = 0 := by
          have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 1 < y 0 + t :=
            ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _))
              (Ioi_mem_nhds hy)
          filter_upwards [hlt] with t ht
          rw [hF_Ω (coordShift y 0 t) (by simpa [Ω, coordShift_def] using ht)]
        exact (hasDerivAt_const 0 0).congr_of_eventuallyEq hev
      have h2 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 0 t)).snd) 1 0 := by
        have hev : ∀ᶠ t : ℝ in 𝓝 0, (F (coordShift y 0 t)).snd = y 0 - y 1 + t := by
          have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 1 < y 0 + t :=
            ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _))
              (Ioi_mem_nhds hy)
          filter_upwards [hlt] with t ht
          rw [hF_Ω (coordShift y 0 t) (by simpa [Ω, coordShift_def] using ht)]
          simp [coordShift_def]; ring
        exact ((hasDerivAt_id (0 : ℝ)).const_add (y 0 - y 1)).congr_of_eventuallyEq hev
      rw [hp0 y hy, ← unordered_of_le zero_le_one]
      exact thm3_1_part1 h1 h2
    · refine ⟨⟨(-1, 0), by norm_num⟩, ?_⟩
      rw [← hp1 y hy]
      have h1 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 1 t)).fst) 0 0 := by
        have hev : ∀ᶠ t : ℝ in 𝓝 0, (F (coordShift y 1 t)).fst = 0 := by
          have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 1 + t < y 0 :=
            ((continuous_const.add continuous_id).tendsto' 0 (y 1) (add_zero _))
              (Iio_mem_nhds hy)
          filter_upwards [hlt] with t ht
          rw [hF_Ω (coordShift y 1 t) (by simpa [Ω, coordShift_def] using ht)]
        exact (hasDerivAt_const 0 0).congr_of_eventuallyEq hev
      have h2 : HasDerivAt (fun t : ℝ ↦ (F (coordShift y 1 t)).snd) (-1) 0 := by
        have hev : ∀ᶠ t : ℝ in 𝓝 0, (F (coordShift y 1 t)).snd = y 0 - y 1 - t := by
          have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 1 + t < y 0 :=
            ((continuous_const.add continuous_id).tendsto' 0 (y 1) (add_zero _))
              (Iio_mem_nhds hy)
          filter_upwards [hlt] with t ht
          rw [hF_Ω (coordShift y 1 t) (by simpa [Ω, coordShift_def] using ht)]
          simp [coordShift_def]; ring
        have hd := (hasDerivAt_const (0 : ℝ) (y 0 - y 1)).sub (hasDerivAt_id 0)
        exact (hd.congr_deriv (by norm_num)).congr_of_eventuallyEq hev
      rw [hp1 y hy, ← unordered_of_ge (by norm_num)]
      exact thm3_1_part1 h1 h2
  have hp2_zero : ∀ y ∈ Ω, ∀ α : Fin 2 → Fin 2, iteratedIntervalPartial 2 F α y = 0 := by
    intro y hy α
    rw [iteratedIntervalPartial_two, intervalSecondPartial_def]
    have hcont : Continuous (fun t : ℝ ↦ coordShift y (α 0) t) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnh : ∀ᶠ t : ℝ in 𝓝 0, coordShift y (α 0) t ∈ Ω :=
      (hcont.tendsto' 0 y (coordShift_zero y _)) (hΩ_open.mem_nhds hy)
    rcases fin_two_cases (α 1) with h1 | h1 <;> rw [h1]
    · have hev :
          (fun t : ℝ ↦ intervalPartialDeriv F 0 (y + t • EuclideanSpace.single (α 0) 1)) =ᶠ[𝓝 0]
            fun _ ↦ ⟨(0, 1), zero_le_one⟩ := by
        filter_upwards [hnh] with t ht
        exact hp0 _ ht
      have hm := (hasMarkovDerivAt_const ⟨(0, 1), zero_le_one⟩ 0).congr_of_eventuallyEq hev.symm
      exact hm.markovDeriv
    · have hev :
          (fun t : ℝ ↦ intervalPartialDeriv F 1 (y + t • EuclideanSpace.single (α 0) 1)) =ᶠ[𝓝 0]
            fun _ ↦ ⟨(-1, 0), by norm_num⟩ := by
        filter_upwards [hnh] with t ht
        exact hp1 _ ht
      have hm := (hasMarkovDerivAt_const ⟨(-1, 0), by norm_num⟩ 0).congr_of_eventuallyEq hev.symm
      exact hm.markovDeriv
  have ha_mem : a ∈ Ω := by simp [Ω, a]
  have hx_mem : x ∈ Ω := by simp [Ω, x]
  have hpoly : multiVarTaylorPoly F 2 a x = ⟨(-1, 2), by norm_num⟩ := by
    rw [multiVarTaylorPoly_two_fin2, hp0 a ha_mem, hp1 a ha_mem, hF_Ω a ha_mem]
    have hx0 : x 0 - a 0 = 1 := by norm_num [a, x]
    have hx1 : x 1 - a 1 = 1 := by norm_num [a, x]
    rw [hx0, hx1, one_smul, one_smul]
    ext <;> norm_num [a]
  have hsp_inc0 : IsCompMuIncreasingOn F 0 Ω := by
    rw [isCompMuIncreasingOn_iff]
    intro y h hy hyh hh
    rw [hF_Ω y hy, hF_Ω _ hyh]
    simp only [intervalSpread_def, coordShift_apply_same,
      coordShift_apply_of_ne y (by decide : (1 : Fin 2) ≠ 0)]
    linarith
  have hsp_dec1 : IsCompMuDecreasingOn F 1 Ω := by
    rw [isCompMuDecreasingOn_iff]
    intro y h hy hyh hh
    rw [hF_Ω y hy, hF_Ω _ hyh]
    simp only [intervalSpread_def, coordShift_apply_same,
      coordShift_apply_of_ne y (by decide : (0 : Fin 2) ≠ 1)]
    linarith
  have hline_const : (fun r : ℝ ↦ F (a + r • (x - a))) = fun _ ↦ ⟨(0, 1), zero_le_one⟩ := by
    ext r
    · have hr : a + r • (x - a) ∈ Ω := by
        change (a + r • (x - a)) 1 < (a + r • (x - a)) 0
        simp [a, x]; linarith
      rw [hF_Ω _ hr]
    · have hr : a + r • (x - a) ∈ Ω := by
        change (a + r • (x - a)) 1 < (a + r • (x - a)) 0
        simp [a, x]; linarith
      rw [hF_Ω _ hr]
      simp [a, x]; ring
  have h1_mem : (1 : ℝ) ∈ (markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) := by
    rw [hF_Ω x hx_mem, hpoly, markovSub_def]
    have heq : unordered ((0 : ℝ) - -1) ((x 0 - x 1) - 2) = ⟨(-1, 1), by norm_num⟩ := by
      have hx01 : x 0 - x 1 = 1 := by norm_num [x]
      rw [hx01, unordered_of_ge (by norm_num : (1 : ℝ) - 2 ≤ (0 : ℝ) - -1)]
      ext <;> norm_num
    rw [heq]
    exact ⟨by norm_num, le_rfl⟩
  refine ⟨F, Ω, a, x, hΩ_open, hΩ_conv, ha_mem, hx_mem,
    fun i ↦ by fin_cases i <;> simp [a, x], ?_, ?_, ?_, ?_, hsp_inc0, hsp_dec1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ by rw [hF_Ω y hy]
  · have hd : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1) :=
      ContDiff.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤))
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ⊤))
    exact hd.contDiffOn.congr fun y hy ↦ by rw [hF_Ω y hy]
  · intro y hy
    rw [isOsunaGHDiffAt_iff]
    refine ⟨Ω, hΩ_open.mem_nhds hy, fun i ↦ ⟨fun z hz ↦ hp_diff z hz i, ?_⟩⟩
    rcases fin_two_cases i with rfl | rfl
    · exact continuousOn_const.congr fun z hz ↦ hp0 z hz
    · exact continuousOn_const.congr fun z hz ↦ hp1 z hz
  · rw [hasIteratedIntervalPartialOn_iff]
    intro k hk α y hy
    interval_cases k
    · exact hp_diff y hy (α 0)
    · refine ⟨0, ?_⟩
      have hcont : Continuous (fun t : ℝ ↦ coordShift y (α 0) t) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnh : ∀ᶠ t : ℝ in 𝓝 0, coordShift y (α 0) t ∈ Ω :=
        (hcont.tendsto' 0 y (coordShift_zero y _)) (hΩ_open.mem_nhds hy)
      rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def]
      rcases fin_two_cases ((Fin.tail α) 0) with h1 | h1
      · refine (hasMarkovDerivAt_const ⟨(0, 1), zero_le_one⟩ 0).congr_of_eventuallyEq ?_
        filter_upwards [hnh] with t ht
        rw [iteratedIntervalPartial_one_fun, h1]
        exact (hp0 _ ht).symm
      · refine (hasMarkovDerivAt_const ⟨(-1, 0), by norm_num⟩ 0).congr_of_eventuallyEq ?_
        filter_upwards [hnh] with t ht
        rw [iteratedIntervalPartial_one_fun, h1]
        exact (hp1 _ ht).symm
  · intro k hk α i
    rw [isCompMuMonotonicOn_iff]
    interval_cases k
    · fin_cases i
      · exact Or.inl hsp_inc0
      · exact Or.inr hsp_dec1
    · left
      rw [isCompMuIncreasingOn_iff]
      intro y₁ h hy₁ hyh _
      rcases fin_two_cases (α 0) with h0 | h0
      · rw [iteratedIntervalPartial_one_fun, h0, hp0 y₁ hy₁, hp0 _ hyh]
      · rw [iteratedIntervalPartial_one_fun, h0, hp1 y₁ hy₁, hp1 _ hyh]
    · left
      rw [isCompMuIncreasingOn_iff]
      intro y₁ h hy₁ hyh _
      rw [hp2_zero y₁ hy₁ α, hp2_zero _ hyh α]
  · intro ξ _ k hk
    rw [isMuMonotonic1D_iff]
    left
    rw [isMuIncreasing1D_iff]
    intro t₁ t₂ _ _ _
    interval_cases k
    · simp [hline_const]
    · simp [hline_const]
  · intro hsub
    obtain ⟨c, hc_seg, hc⟩ := mem_iUnion₂.mp (hsub h1_mem)
    have hcΩ : c ∈ Ω := hΩ_conv.segment_subset ha_mem hx_mem hc_seg
    simp only [hp2_zero c hcΩ, NonemptyInterval.smul_zero, Finset.sum_const_zero, coe_zero,
      Set.mem_zero] at hc
    norm_num at hc
  · intro hsub
    obtain ⟨θ, hθ, hmem⟩ := mem_iUnion₂.mp (hsub h1_mem)
    have hcΩ : a + θ • (x - a) ∈ Ω :=
      hΩ_conv.segment_subset ha_mem hx_mem (affine_mem_segment_of_mem_Icc_ce hθ)
    simp only [hp2_zero _ hcΩ, NonemptyInterval.smul_zero, Finset.sum_const_zero, coe_zero,
      Set.mem_zero] at hmem
    norm_num at hmem
  · intro hsub
    obtain ⟨c, hc_seg, hc⟩ := mem_iUnion₂.mp (hsub h1_mem)
    have hcΩ : c ∈ Ω := hΩ_conv.segment_subset ha_mem hx_mem hc_seg
    simp only [hp2_zero c hcΩ, NonemptyInterval.smul_zero, Finset.sum_const_zero, coe_zero,
      Set.mem_zero] at hc
    norm_num at hc

/-- **Counterexample 3 to Theorem 4.5 (`main.tex:764-774`, componentwise $\mu$-decreasing
fails)**:
for $n = 2$, $s = 2$, $\hat{f}(x_1, x_2) = [x_1 \vee (4 - x_1)]$ on
$\Omega = \{x \in \mathbb{R}^2 \mid x_1 < 2\}$, $a = (0, 0)$, and $x = (1, 0)$, endpoints are
$C^\infty$ on $\Omega$, $\hat{f}$ satisfies `HasGHErrorFunctionAt` everywhere on $\Omega$,
$\hat{f}$ is $\mu$-decreasing wrt $x_1$ and all higher partials are componentwise $\mu$-monotonic
on $\Omega$, $a_i \le x_i$, and $\hat{\psi}_1, \hat{\psi}_2$ are $\mu$-decreasing at $\xi = 1$,
yet the Taylor inclusion fails in its literal, Cauchy, and Lagrange forms
($[-2, 2] \not\subseteq \{0\}$). -/
theorem thm4_5_counterexample_mu_decreasing :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) (a x : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ Convex ℝ Ω ∧ a ∈ Ω ∧ x ∈ Ω ∧ (∀ i : Fin 2, a i ≤ x i) ∧
      ContDiffOn ℝ ⊤ (fun y ↦ (F y).fst) Ω ∧
      ContDiffOn ℝ ⊤ (fun y ↦ (F y).snd) Ω ∧
      (∀ y ∈ Ω, HasGHErrorFunctionAt F y) ∧
      HasIteratedIntervalPartialOn F 2 Ω ∧
      IsCompMuDecreasingOn F 0 Ω ∧
      (∀ k ≤ 2, ∀ (α : Fin k → Fin 2) (i : Fin 2),
        IsCompMuMonotonicOn (iteratedIntervalPartial k F α) i Ω) ∧
      (∀ k < 2,
        IsMuMonotonic1D
          (fun t : ℝ ↦ ((1 - t) ^ k / (k.factorial : ℝ)) •
            iteratedMarkovDeriv k (fun r : ℝ ↦ F (a + r • (x - a))) t)
          (Icc 0 1)) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ c ∈ segment ℝ a x,
            ((((Nat.factorial (2 - 1) : ℝ)⁻¹ •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) • iteratedIntervalPartial 2 F α c :
              NonemptyInterval ℝ) : Set ℝ))) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ θ ∈ Icc (0 : ℝ) 1,
            (((((1 - θ) ^ (2 - 1) / ((2 - 1).factorial : ℝ)) •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) •
                  iteratedIntervalPartial 2 F α (a + θ • (x - a)) :
              NonemptyInterval ℝ) : Set ℝ))) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ c ∈ segment ℝ a x,
            ((((2 : ℕ).factorial : ℝ)⁻¹ •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) • iteratedIntervalPartial 2 F α c :
              NonemptyInterval ℝ) : Set ℝ)) := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun y ↦ unordered (y 0) (4 - y 0)
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 < 2}
  let a : EuclideanSpace ℝ (Fin 2) := 0
  let x : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hΩ_open : IsOpen Ω :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
  have hΩ_conv : Convex ℝ Ω := by
    intro y hy z hz u v hu hv huv
    have hy' : y 0 < 2 := hy
    have hz' : z 0 < 2 := hz
    change (u • y + v • z) 0 < 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hu.eq_or_lt with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp [hz']
    · have h1 : u * y 0 < u * 2 := mul_lt_mul_of_pos_left hy' hu_pos
      have h2 : v * z 0 ≤ v * 2 := mul_le_mul_of_nonneg_left hz'.le hv
      linarith
  have hF_Ω : ∀ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ Ω),
      F y = ⟨(y 0, 4 - y 0), by linarith [show y 0 < 2 from hy]⟩ :=
    fun y hy ↦ unordered_of_le (by linarith [show y 0 < 2 from hy])
  have hp0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      intervalPartialDeriv F 0 y = ⟨(-1, 1), by norm_num⟩ := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ (coordShift y 0 t) 0) 1 0 := by
      simpa [coordShift_def] using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 - (coordShift y 0 t) 0) (-1) 0 := by
      have hd := ((hasDerivAt_const (0 : ℝ) (4 - y 0)).sub (hasDerivAt_id 0)).congr_deriv
        (by norm_num : (0 : ℝ) - 1 = -1)
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [coordShift_def]; ring)
    have hm := HasMarkovDerivAt.of_unordered_endpoints h1 h2
    change markovDeriv (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 0 1)) 0 = _
    simpa [F, coordShift_def, unordered_of_ge (by norm_num : (-1 : ℝ) ≤ 1)] using hm.markovDeriv
  have hp1 : ∀ y : EuclideanSpace ℝ (Fin 2), intervalPartialDeriv F 1 y = 0 := by
    intro y
    have hc : (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 1 1)) = fun _ ↦ F y :=
      funext fun t ↦ by simp [F]
    change markovDeriv (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 1 1)) 0 = 0
    rw [hc, markovDeriv_const]
  have hp2_zero : ∀ y : EuclideanSpace ℝ (Fin 2), ∀ α : Fin 2 → Fin 2,
      iteratedIntervalPartial 2 F α y = 0 := by
    intro y α
    rw [iteratedIntervalPartial_two, intervalSecondPartial_def]
    rcases fin_two_cases (α 1) with h1 | h1 <;> rw [h1]
    · have hcongr : (fun t : ℝ ↦ intervalPartialDeriv F 0 (y + t • EuclideanSpace.single (α 0) 1)) =
          fun _ ↦ ⟨(-1, 1), by norm_num⟩ := funext fun t ↦ hp0 _
      change markovDeriv
          (fun t : ℝ ↦ intervalPartialDeriv F 0 (y + t • EuclideanSpace.single (α 0) 1)) 0 = 0
      rw [hcongr, markovDeriv_const]
    · have hcongr : (fun t : ℝ ↦ intervalPartialDeriv F 1 (y + t • EuclideanSpace.single (α 0) 1)) =
          fun _ ↦ 0 := funext fun t ↦ hp1 _
      change markovDeriv
          (fun t : ℝ ↦ intervalPartialDeriv F 1 (y + t • EuclideanSpace.single (α 0) 1)) 0 = 0
      rw [hcongr, markovDeriv_const]
  have ha_mem : a ∈ Ω := by simp [Ω, a]
  have hx_mem : x ∈ Ω := by simp [Ω, x]
  have hpoly : multiVarTaylorPoly F 2 a x = ⟨(-1, 5), by norm_num⟩ := by
    rw [multiVarTaylorPoly_two_fin2, hp0 a, hp1 a, hF_Ω a ha_mem]
    have hx0 : x 0 - a 0 = 1 := by simp [a, x]
    rw [hx0, one_smul, NonemptyInterval.smul_zero]
    ext <;> norm_num [a]
  have h2_mem : (2 : ℝ) ∈ (markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) := by
    rw [hF_Ω x hx_mem, hpoly, markovSub_def]
    have heq : unordered (x 0 - (-1)) ((4 - x 0) - 5) = ⟨(-2, 2), by norm_num⟩ := by
      have hx0 : x 0 = 1 := by simp [x]
      rw [hx0, unordered_of_ge (by norm_num : (4 : ℝ) - 1 - 5 ≤ 1 - -1)]
      ext <;> norm_num
    rw [heq]
    exact ⟨by norm_num, le_rfl⟩
  have hdec0 : IsCompMuDecreasingOn F 0 Ω := by
    rw [isCompMuDecreasingOn_iff]
    intro y h hy hyh hh
    rw [hF_Ω y hy, hF_Ω _ hyh]
    simp only [intervalSpread_def, coordShift_apply_same]
    linarith
  have hline_eq : ∀ r : ℝ, F (a + r • (x - a)) = unordered r (4 - r) := by
    intro r
    simp [F, a, x]
  have hline_deriv : ∀ r : ℝ,
      iteratedMarkovDeriv 1 (fun s : ℝ ↦ F (a + s • (x - a))) r = ⟨(-1, 1), by norm_num⟩ := by
    intro r
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 r := hasDerivAt_id r
    have h2 : HasDerivAt (fun s : ℝ ↦ (4 : ℝ) - s) (-1) r :=
      ((hasDerivAt_const r 4).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
    have hm := HasMarkovDerivAt.of_unordered_endpoints h1 h2
    rw [unordered_of_ge (by norm_num : (-1 : ℝ) ≤ 1)] at hm
    change markovDeriv (fun s : ℝ ↦ F (a + s • (x - a))) r = _
    rw [show (fun s : ℝ ↦ F (a + s • (x - a))) = fun s ↦ unordered s (4 - s) from
      funext hline_eq]
    exact hm.markovDeriv
  refine ⟨F, Ω, a, x, hΩ_open, hΩ_conv, ha_mem, hx_mem,
    fun i ↦ by fin_cases i <;> simp [a, x], ?_, ?_, ?_, ?_, hdec0, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)).contDiffOn.congr
      fun y hy ↦ by rw [hF_Ω y hy]; rfl
  · exact (ContDiffOn.sub (contDiffOn_const (c := (4 : ℝ)))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)).contDiffOn).congr
      fun y hy ↦ by rw [hF_Ω y hy]; rfl
  · intro y hy
    rw [hasGHErrorFunctionAt_iff_hasMarkovFDerivAt]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [intervalGrad_apply]
      rcases fin_two_cases i with rfl | rfl
      · rw [hp0 y]
        have h1 : HasDerivAt (fun t : ℝ ↦ (F (y + t • EuclideanSpace.single 0 1)).fst) 1 0 := by
          have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 0 + t < 2 :=
            ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _))
              (Iio_mem_nhds hy)
          refine ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).congr_of_eventuallyEq ?_
          filter_upwards [hlt] with t ht
          rw [hF_Ω _ (by simpa [Ω] using ht)]
          simp
        have h2 : HasDerivAt (fun t : ℝ ↦ (F (y + t • EuclideanSpace.single 0 1)).snd) (-1) 0 := by
          have hlt : ∀ᶠ t : ℝ in 𝓝 0, y 0 + t < 2 :=
            ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _))
              (Iio_mem_nhds hy)
          refine (((hasDerivAt_const 0 (4 - y 0)).sub (hasDerivAt_id 0)).congr_deriv
            (by norm_num : (0 : ℝ) - 1 = -1)).congr_of_eventuallyEq ?_
          filter_upwards [hlt] with t ht
          rw [hF_Ω _ (by simpa [Ω] using ht)]
          simp; ring
        rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def,
          ← unordered_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
        exact HasMarkovDerivAt.of_endpoints h1 h2
      · rw [hp1 y]
        have hc : (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 1 1)) = fun _ ↦ F y :=
          funext fun t ↦ by simp [F]
        rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def, hc]
        exact hasMarkovDerivAt_const _ 0
    · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      have hU : ∀ᶠ h : EuclideanSpace ℝ (Fin 2) in 𝓝 0, y + h ∈ Ω :=
        (continuous_const.add continuous_id).tendsto' 0 y (add_zero y) (hΩ_open.mem_nhds hy)
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with h hyh _
      have hsub : markovSub (F (y + h)) (F y) = h 0 • ⟨(-1, 1), by norm_num⟩ := by
        rw [hF_Ω (y + h) hyh, hF_Ω y hy, markovSub_def]
        ext
        · simp only [PiLp.add_apply, fst_unordered]
          rcases le_total 0 (h 0) with hh | hh
          · rw [smul_of_nonneg hh, min_eq_right (by linarith)]; ring
          · rw [smul_of_nonpos hh, min_eq_left (by linarith)]; ring
        · simp only [PiLp.add_apply, snd_unordered]
          rcases le_total 0 (h 0) with hh | hh
          · rw [smul_of_nonneg hh, max_eq_left (by linarith)]; ring
          · rw [smul_of_nonpos hh, max_eq_right (by linarith)]; ring
      have hgrad : ∑ i : Fin 2, h i • intervalGrad F y i = h 0 • ⟨(-1, 1), by norm_num⟩ := by
        rw [Fin.sum_univ_two, intervalGrad_apply, intervalGrad_apply, hp0 y, hp1 y,
          NonemptyInterval.smul_zero, add_zero]
      rw [hsub, hgrad, dist_self, mul_zero]
  · rw [hasIteratedIntervalPartialOn_iff]
    intro k hk α y _
    interval_cases k
    · rcases fin_two_cases (α 0) with h0 | h0
      · refine ⟨⟨(-1, 1), by norm_num⟩, ?_⟩
        have h1 : HasDerivAt (fun t : ℝ ↦ (coordShift y 0 t) 0) 1 0 := by
          simpa [coordShift_def] using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
        have h2 : HasDerivAt (fun t : ℝ ↦ 4 - (coordShift y 0 t) 0) (-1) 0 := by
          have hd := ((hasDerivAt_const (0 : ℝ) (4 - y 0)).sub (hasDerivAt_id 0)).congr_deriv
            (by norm_num : (0 : ℝ) - 1 = -1)
          exact hd.congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by simp [coordShift_def]; ring)
        rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def,
          ← unordered_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
        change HasMarkovDerivAt (fun t : ℝ ↦ F (coordShift y (α 0) t)) _ 0
        rw [h0]
        exact HasMarkovDerivAt.of_unordered_endpoints h1 h2
      · refine ⟨0, ?_⟩
        have hc : (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 1 1)) = fun _ ↦ F y :=
          funext fun t ↦ by simp [F]
        change HasIntervalPartialDerivAt F 0 (α 0) y
        rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def, h0, hc]
        exact hasMarkovDerivAt_const _ 0
    · refine ⟨0, ?_⟩
      rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def]
      rcases fin_two_cases ((Fin.tail α) 0) with h1 | h1
      · have hcongr : (fun t : ℝ ↦ iteratedIntervalPartial 1 F (Fin.tail α)
            (y + t • EuclideanSpace.single (α 0) 1)) = fun _ ↦ ⟨(-1, 1), by norm_num⟩ :=
          funext fun t ↦ by rw [iteratedIntervalPartial_one_fun, h1, hp0]
        rw [hcongr]; exact hasMarkovDerivAt_const _ 0
      · have hcongr : (fun t : ℝ ↦ iteratedIntervalPartial 1 F (Fin.tail α)
            (y + t • EuclideanSpace.single (α 0) 1)) = fun _ ↦ 0 :=
          funext fun t ↦ by rw [iteratedIntervalPartial_one_fun, h1, hp1]
        rw [hcongr]; exact hasMarkovDerivAt_const _ 0
  · intro k hk α i
    rw [isCompMuMonotonicOn_iff]
    interval_cases k
    · fin_cases i
      · exact Or.inr hdec0
      · left
        rw [isCompMuIncreasingOn_iff]
        intro y₁ h hy₁ hyh _
        simp [F]
    · left
      rw [isCompMuIncreasingOn_iff]
      intro y₁ h _ _ _
      rcases fin_two_cases (α 0) with h0 | h0
      · rw [iteratedIntervalPartial_one_fun, h0, hp0, hp0]
      · rw [iteratedIntervalPartial_one_fun, h0, hp1, hp1]
    · left
      rw [isCompMuIncreasingOn_iff]
      intro y₁ h _ _ _
      rw [hp2_zero, hp2_zero]
  · intro k hk
    rw [isMuMonotonic1D_iff]
    right
    rw [isMuDecreasing1D_iff]
    intro t₁ t₂ ht₁ ht₂ hlt
    interval_cases k
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
        iteratedMarkovDeriv_zero, hline_eq, intervalSpread_unordered]
      rw [abs_of_nonneg (by linarith [ht₂.2]), abs_of_nonneg (by linarith [ht₁.2])]
      linarith
    · simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, hline_deriv,
        intervalSpread_smul, abs_of_nonneg (sub_nonneg.mpr ht₁.2),
        abs_of_nonneg (sub_nonneg.mpr ht₂.2)]
      have hsp : intervalSpread (⟨(-1, 1), by norm_num⟩ : NonemptyInterval ℝ) = 2 := by
        norm_num [intervalSpread_def]
      rw [hsp]
      linarith
  · intro hsub
    obtain ⟨c, _, hc⟩ := mem_iUnion₂.mp (hsub h2_mem)
    simp only [hp2_zero c, NonemptyInterval.smul_zero, Finset.sum_const_zero, coe_zero,
      Set.mem_zero] at hc
    norm_num at hc
  · intro hsub
    obtain ⟨θ, _, hmem⟩ := mem_iUnion₂.mp (hsub h2_mem)
    simp only [hp2_zero, NonemptyInterval.smul_zero, Finset.sum_const_zero, coe_zero,
      Set.mem_zero] at hmem
    norm_num at hmem
  · intro hsub
    obtain ⟨c, _, hc⟩ := mem_iUnion₂.mp (hsub h2_mem)
    simp only [hp2_zero c, NonemptyInterval.smul_zero, Finset.sum_const_zero, coe_zero,
      Set.mem_zero] at hc
    norm_num at hc

/-- **Counterexample 4 to Theorem 4.5 (sharpness of $a_i \le x_i$)**:
for $n = 2$, $s = 2$, $\hat{f}(x_1, x_2) = [0 \vee x_1]$ on
$\Omega = \{x \in \mathbb{R}^2 \mid 0 < x_1\}$, $a = (2, 0)$, and $x = (1, 0)$ (so $x_1 < a_1$),
all repaired regularity, `HasGHErrorFunctionAt`, and componentwise $\mu$-increasingness hypotheses
hold on $\Omega$, yet the Taylor inclusion fails in its Cauchy and Lagrange forms
($[-1, 1] \not\subseteq \{0\}$). -/
theorem thm4_5_counterexample_order_inversion :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) (a x : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ Convex ℝ Ω ∧ a ∈ Ω ∧ x ∈ Ω ∧ ¬ (∀ i : Fin 2, a i ≤ x i) ∧
      ContDiffOn ℝ ⊤ (fun y ↦ (F y).fst) Ω ∧
      ContDiffOn ℝ ⊤ (fun y ↦ (F y).snd) Ω ∧
      (∀ y ∈ Ω, HasGHErrorFunctionAt F y) ∧
      (∀ k ≤ 2, ∀ (α : Fin k → Fin 2) (i : Fin 2),
        IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ θ ∈ Icc (0 : ℝ) 1,
            (((((1 - θ) ^ (2 - 1) / ((2 - 1).factorial : ℝ)) •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) •
                  iteratedIntervalPartial 2 F α (a + θ • (x - a)) :
              NonemptyInterval ℝ) : Set ℝ))) ∧
      ¬ (((markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
          ⋃ c ∈ segment ℝ a x,
            ((((2 : ℕ).factorial : ℝ)⁻¹ •
              ∑ α : Fin 2 → Fin 2,
                (∏ r : Fin 2, (x (α r) - a (α r))) • iteratedIntervalPartial 2 F α c :
              NonemptyInterval ℝ) : Set ℝ)) := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun y ↦ unordered 0 (y 0)
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0}
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hΩ_open : IsOpen Ω :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hΩ_conv : Convex ℝ Ω := by
    intro y hy z hz u v hu hv huv
    have hy' : 0 < y 0 := hy
    have hz' : 0 < z 0 := hz
    change 0 < (u • y + v • z) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hu.eq_or_lt with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp [hz']
    · have h1 : 0 < u * y 0 := mul_pos hu_pos hy'
      have h2 : 0 ≤ v * z 0 := mul_nonneg hv hz'.le
      linarith
  have hF_Ω : ∀ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ Ω),
      F y = ⟨(0, y 0), (show (0 : ℝ) < y 0 from hy).le⟩ :=
    fun _ hy ↦ unordered_of_le (show (0 : ℝ) < _ from hy).le
  have hp0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      intervalPartialDeriv F 0 y = ⟨(0, 1), zero_le_one⟩ := by
    intro y
    have h1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
    have h2 : HasDerivAt (fun t : ℝ ↦ (coordShift y 0 t) 0) 1 0 := by
      simpa [coordShift_def] using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have hm := HasMarkovDerivAt.of_unordered_endpoints h1 h2
    rw [unordered_of_le zero_le_one] at hm
    change markovDeriv (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 0 1)) 0 = _
    simpa [F, coordShift_def] using hm.markovDeriv
  have hp1 : ∀ y : EuclideanSpace ℝ (Fin 2), intervalPartialDeriv F 1 y = 0 := by
    intro y
    have hc : (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 1 1)) = fun _ ↦ F y :=
      funext fun t ↦ by simp [F]
    change markovDeriv (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 1 1)) 0 = 0
    rw [hc, markovDeriv_const]
  have hp2_zero : ∀ y : EuclideanSpace ℝ (Fin 2), ∀ α : Fin 2 → Fin 2,
      iteratedIntervalPartial 2 F α y = 0 := by
    intro y α
    rw [iteratedIntervalPartial_two, intervalSecondPartial_def]
    rcases fin_two_cases (α 1) with h1 | h1 <;> rw [h1]
    · have hcongr : (fun t : ℝ ↦ intervalPartialDeriv F 0 (y + t • EuclideanSpace.single (α 0) 1)) =
          fun _ ↦ ⟨(0, 1), zero_le_one⟩ := funext fun t ↦ hp0 _
      change markovDeriv
          (fun t : ℝ ↦ intervalPartialDeriv F 0 (y + t • EuclideanSpace.single (α 0) 1)) 0 = 0
      rw [hcongr, markovDeriv_const]
    · have hcongr : (fun t : ℝ ↦ intervalPartialDeriv F 1 (y + t • EuclideanSpace.single (α 0) 1)) =
          fun _ ↦ 0 := funext fun t ↦ hp1 _
      change markovDeriv
          (fun t : ℝ ↦ intervalPartialDeriv F 1 (y + t • EuclideanSpace.single (α 0) 1)) 0 = 0
      rw [hcongr, markovDeriv_const]
  have ha_mem : a ∈ Ω := by simp [Ω, a]
  have hx_mem : x ∈ Ω := by simp [Ω, x]
  have hpoly : multiVarTaylorPoly F 2 a x = ⟨(-1, 2), by norm_num⟩ := by
    rw [multiVarTaylorPoly_two_fin2, hp0 a, hp1 a, hF_Ω a ha_mem]
    have hx0 : x 0 - a 0 = -1 := by norm_num [a, x]
    rw [hx0, NonemptyInterval.smul_zero, add_zero, smul_of_nonpos (by norm_num)]
    ext <;> norm_num [a]
  have h1_mem : (1 : ℝ) ∈ (markovSub (F x) (multiVarTaylorPoly F 2 a x) : NonemptyInterval ℝ) := by
    rw [hF_Ω x hx_mem, hpoly, markovSub_def]
    have heq : unordered ((0 : ℝ) - -1) (x 0 - 2) = ⟨(-1, 1), by norm_num⟩ := by
      have hx0 : x 0 = 1 := by simp [x]
      rw [hx0, unordered_of_ge (by norm_num : (1 : ℝ) - 2 ≤ (0 : ℝ) - -1)]
      ext <;> norm_num
    rw [heq]
    exact ⟨by norm_num, le_rfl⟩
  refine ⟨F, Ω, a, x, hΩ_open, hΩ_conv, ha_mem, hx_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := h 0; simp [a, x] at h0
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ by rw [hF_Ω y hy]
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)).contDiffOn.congr
      fun y hy ↦ by rw [hF_Ω y hy]; rfl
  · intro y hy
    rw [hasGHErrorFunctionAt_iff_hasMarkovFDerivAt]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [intervalGrad_apply]
      rcases fin_two_cases i with rfl | rfl
      · rw [hp0 y]
        have h1 : HasDerivAt (fun t : ℝ ↦ (F (y + t • EuclideanSpace.single 0 1)).fst) 0 0 := by
          have hgt : ∀ᶠ t : ℝ in 𝓝 0, 0 < y 0 + t :=
            ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _))
              (Ioi_mem_nhds hy)
          refine (hasDerivAt_const 0 0).congr_of_eventuallyEq ?_
          filter_upwards [hgt] with t ht
          rw [hF_Ω _ (by simpa [Ω] using ht)]
        have h2 : HasDerivAt (fun t : ℝ ↦ (F (y + t • EuclideanSpace.single 0 1)).snd) 1 0 := by
          have hgt : ∀ᶠ t : ℝ in 𝓝 0, 0 < y 0 + t :=
            ((continuous_const.add continuous_id).tendsto' 0 (y 0) (add_zero _))
              (Ioi_mem_nhds hy)
          refine ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).congr_of_eventuallyEq ?_
          filter_upwards [hgt] with t ht
          rw [hF_Ω _ (by simpa [Ω] using ht)]
          simp
        rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def,
          ← unordered_of_le zero_le_one]
        exact HasMarkovDerivAt.of_endpoints h1 h2
      · rw [hp1 y]
        have hc : (fun t : ℝ ↦ F (y + t • EuclideanSpace.single 1 1)) = fun _ ↦ F y :=
          funext fun t ↦ by simp [F]
        rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def, hc]
        exact hasMarkovDerivAt_const _ 0
    · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      have hU : ∀ᶠ h : EuclideanSpace ℝ (Fin 2) in 𝓝 0, y + h ∈ Ω :=
        (continuous_const.add continuous_id).tendsto' 0 y (add_zero y) (hΩ_open.mem_nhds hy)
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with h hyh _
      have hsub : markovSub (F (y + h)) (F y) = h 0 • ⟨(0, 1), zero_le_one⟩ := by
        rw [hF_Ω (y + h) hyh, hF_Ω y hy, markovSub_def]
        ext
        · simp only [PiLp.add_apply, fst_unordered, sub_self]
          rcases le_total 0 (h 0) with hh | hh
          · rw [smul_of_nonneg hh, min_eq_left (by linarith)]; ring
          · rw [smul_of_nonpos hh, min_eq_right (by linarith)]; ring
        · simp only [PiLp.add_apply, snd_unordered, sub_self]
          rcases le_total 0 (h 0) with hh | hh
          · rw [smul_of_nonneg hh, max_eq_right (by linarith)]; ring
          · rw [smul_of_nonpos hh, max_eq_left (by linarith)]; ring
      have hgrad : ∑ i : Fin 2, h i • intervalGrad F y i = h 0 • ⟨(0, 1), zero_le_one⟩ := by
        rw [Fin.sum_univ_two, intervalGrad_apply, intervalGrad_apply, hp0 y, hp1 y,
          NonemptyInterval.smul_zero, add_zero]
      rw [hsub, hgrad, dist_self, mul_zero]
  · intro k hk α i
    rw [isCompMuIncreasingOn_iff]
    intro y₁ h hy₁ hyh hh
    interval_cases k
    · rw [iteratedIntervalPartial_zero, iteratedIntervalPartial_zero, hF_Ω y₁ hy₁, hF_Ω _ hyh]
      simp only [intervalSpread_def, sub_zero]
      rcases fin_two_cases i with rfl | rfl
      · simp only [coordShift_apply_same]; linarith
      · simp
    · rcases fin_two_cases (α 0) with h0 | h0
      · rw [iteratedIntervalPartial_one_fun, h0, hp0, hp0]
      · rw [iteratedIntervalPartial_one_fun, h0, hp1, hp1]
    · rw [hp2_zero, hp2_zero]
  · intro hsub
    obtain ⟨θ, _, hmem⟩ := mem_iUnion₂.mp (hsub h1_mem)
    simp only [hp2_zero, NonemptyInterval.smul_zero, Finset.sum_const_zero, coe_zero,
      Set.mem_zero] at hmem
    norm_num at hmem
  · intro hsub
    obtain ⟨c, _, hc⟩ := mem_iUnion₂.mp (hsub h1_mem)
    simp only [hp2_zero c, NonemptyInterval.smul_zero, Finset.sum_const_zero, coe_zero,
      Set.mem_zero] at hc
    norm_num at hc

end Papers.arxiv_1902_10561
