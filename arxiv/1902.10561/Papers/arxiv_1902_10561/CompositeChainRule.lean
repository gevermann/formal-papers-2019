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
public import PaperLib.Analysis.IntervalCalculus.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composite Interval Differentiation, Chain Rule, and Note 2

This module formalizes Theorem 3.2, Corollary 3.3, and
Note 2 (`main.tex`, lines 402–478) of Priyanka Roy and Geetanjali Panda, *"Expansion of
Generalized Hukuhara Differentiable Interval Valued Function"*, `arXiv:1902.10561`.

## Main declarations

* `thm3_2_counterexample`: refutes preservation of `HasGHErrorFunctionAt` under composition
  $\hat{f} \circ u$ with $m \ge 2$ when linear combinations have mixed-sign coefficients.
* `thm3_2_partial_chain_rule`, `thm3_2_repaired`: sharp $m, n$-dimensional chain rules — the
  partial derivative identity $\nabla(\hat{f} \circ u)(a) = Du(a)^T \nabla\hat{f}(u(a))$ holds
  unconditionally, and `HasGHErrorFunctionAt (F ∘ u) a` holds whenever every coordinate
  $i$ has either $\mu(\partial_i \hat{f}(u(a))) = 0$ or at most one nonzero entry in row $i$
  of $Du(a)$.
* `osuna_chain_rule_gradient_counterexample`: shows that even for $m = 1$ with smooth $u$,
  `IsOsunaGHDiffAt` does not yield $(\hat{f} \circ u)'(0) = \nabla \hat{f}(u(0))^T u'(0)$.
* `corollary3_3_repaired`: sharp chain rule for $m = 1$ assuming `HasGHErrorFunctionAt`
  (equivalently `HasMarkovFDerivAt`).
* `endpoint_chain_rule_1d`, `note2_part1_increasing`, `note2_part1_decreasing`,
  `note2_part2_dec_inc`, `note2_part2_inc_dec`: endpoint chain rule and the four signed cases of
  Note 2.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`):
  * Theorem 3.2 (`main.tex:402-408`) -> `thm3_2_counterexample`, `thm3_2_partial_chain_rule`,
    `thm3_2_repaired`, `osuna_chain_rule_gradient_counterexample`
  * Corollary 3.3 (`main.tex:465-469`) -> `corollary3_3_repaired`, `endpoint_chain_rule_1d`
  * Note 2 (`main.tex:471-477`) -> `note2_part1_increasing`, `note2_part1_decreasing`,
    `note2_part2_dec_inc`, `note2_part2_inc_dec`

## Formalization Notes

* Theorem 3.2 (`main.tex`, lines 402–464) asserts that `HasGHErrorFunctionAt` is preserved under
  composition $\hat{f} \circ u$ with $\nabla(\hat{f} \circ u)(a) = Du(a)^T \nabla \hat{f}(u(a))$
  for general $m \ge 2$, which fails due to subdistributivity of scalar multiplication over
  opposite-sign linear combinations; see `thm3_2_counterexample`, `thm3_2_partial_chain_rule`,
  `thm3_2_repaired`, and `corollary3_3_repaired`.
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

private lemma fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma snd_finset_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma dist_smul_left_le (c₁ c₂ : ℝ) (b : NonemptyInterval ℝ) :
    dist (c₁ • b) (c₂ • b) ≤ |c₁ - c₂| * ‖b‖ := by
  rw [smul_def, smul_def]
  refine le_trans (dist_unordered_le (c₁ * b.fst) (c₁ * b.snd) (c₂ * b.fst) (c₂ * b.snd)) ?_
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _), norm_eq]

private lemma dist_sum_le {ι : Type*} (s : Finset ι) (f₁ f₂ : ι → NonemptyInterval ℝ) :
    dist (∑ i ∈ s, f₁ i) (∑ i ∈ s, f₂ i) ≤ ∑ i ∈ s, dist (f₁ i) (f₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    have hadd : dist (f₁ i + ∑ j ∈ s, f₁ j) (f₂ i + ∑ j ∈ s, f₂ j) ≤
        dist (f₁ i) (f₂ i) + dist (∑ j ∈ s, f₁ j) (∑ j ∈ s, f₂ j) := by
      simp only [dist_eq, fst_add, snd_add]
      refine max_le ?_ ?_
      · calc |(f₁ i).fst + (∑ j ∈ s, f₁ j).fst - ((f₂ i).fst + (∑ j ∈ s, f₂ j).fst)|
            = |((f₁ i).fst - (f₂ i).fst) + ((∑ j ∈ s, f₁ j).fst - (∑ j ∈ s, f₂ j).fst)| := by
              ring_nf
          _ ≤ |(f₁ i).fst - (f₂ i).fst| + |(∑ j ∈ s, f₁ j).fst - (∑ j ∈ s, f₂ j).fst| :=
              abs_add_le _ _
          _ ≤ dist (f₁ i) (f₂ i) + dist (∑ j ∈ s, f₁ j) (∑ j ∈ s, f₂ j) :=
              add_le_add (le_max_left _ _) (le_max_left _ _)
      · calc |(f₁ i).snd + (∑ j ∈ s, f₁ j).snd - ((f₂ i).snd + (∑ j ∈ s, f₂ j).snd)|
            = |((f₁ i).snd - (f₂ i).snd) + ((∑ j ∈ s, f₁ j).snd - (∑ j ∈ s, f₂ j).snd)| := by
              ring_nf
          _ ≤ |(f₁ i).snd - (f₂ i).snd| + |(∑ j ∈ s, f₁ j).snd - (∑ j ∈ s, f₂ j).snd| :=
              abs_add_le _ _
          _ ≤ dist (f₁ i) (f₂ i) + dist (∑ j ∈ s, f₁ j) (∑ j ∈ s, f₂ j) :=
              add_le_add (le_max_right _ _) (le_max_right _ _)
    exact hadd.trans (add_le_add le_rfl ih)

private lemma tendsto_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa using h1.add h2

/-- **Counterexample to Theorem 3.2 (`main.tex`, lines 402–464)**:
for $\hat{f}(x_1, x_2) = [0, (x_1 + 1)^2]$ and $u(t_1, t_2) = (t_1 + t_2, 0)$,
$\hat{f}$ is globally endpoint-$C^1$ (hence satisfies `IsOsunaGHDiffAt` everywhere) and
satisfies `HasGHErrorFunctionAt` at $(0, 0)$, and $u$ is linear ($C^\infty$), yet
$\hat{G} = \hat{f} \circ u$ fails `HasGHErrorFunctionAt` at $(0, 0)$ (along $v = (1, -1)$,
$(\hat{G}(t v))'(0) = \hat{0} \ne [-2, 2] = \sum_j v_j \partial_j \hat{G}(0)$). -/
theorem thm3_2_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsEndpointC1On F univ ∧
      IsOsunaGHDiffAt F 0 ∧
      HasGHErrorFunctionAt F 0 ∧
      Differentiable ℝ u ∧
      u 0 = 0 ∧
      ¬ HasGHErrorFunctionAt (F ∘ u) 0 := by
  let a₀ : NonemptyInterval ℝ := ⟨(0, 2), by norm_num⟩
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun y ↦ ⟨(0, (y 0 + 1) ^ 2), sq_nonneg _⟩
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ !₂[t 0 + t 1, 0]
  have hf_fst_fderiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (F z).fst)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
    fun y ↦ hasFDerivAt_const (0 : ℝ) y
  have hf_snd_fderiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (F z).snd)
        ((2 * (y 0 + 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := by
    intro y
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).add_const (1 : ℝ)
    have hq := hp.pow 2
    rw [show ((2 : ℕ) • (y 0 + 1) ^ (2 - 1)) = 2 * (y 0 + 1) by simp [nsmul_eq_mul]; ring] at hq
    exact hq
  have hC1 : IsEndpointC1On F univ := by
    refine ⟨fun y _ ↦ ⟨(hf_fst_fderiv y).differentiableAt, (hf_snd_fderiv y).differentiableAt⟩,
      ?_, ?_⟩
    · have h0 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (F z).fst) = fun _ ↦ 0 :=
        funext fun y ↦ (hf_fst_fderiv y).fderiv
      rw [h0]
      exact continuousOn_const
    · have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (F z).snd) =
          fun y ↦ (2 * (y 0 + 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
        funext fun y ↦ (hf_snd_fderiv y).fderiv
      rw [h1]
      exact ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.add continuous_const)).smul continuous_const).continuousOn
  have hOsuna : IsOsunaGHDiffAt F 0 := IsEndpointC1On.isOsunaGHDiffAt hC1 0
  have hpF0 : HasIntervalPartialDerivAt F a₀ 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (F (coordShift 0 0 t)).fst) 0 0 := hasDerivAt_const 0 0
    have h2 : HasDerivAt (fun t : ℝ ↦ (F (coordShift 0 0 t)).snd) 2 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).fun_pow 2
      simpa [F, coordShift_def] using hd.congr_deriv (by norm_num)
    have ha0 : unordered (0 : ℝ) 2 = a₀ := unordered_of_le (by norm_num)
    rw [← ha0]
    exact thm3_1_part1 h1 h2
  have hpF1 : HasIntervalPartialDerivAt F 0 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (F (coordShift 0 1 t)).fst) 0 0 := hasDerivAt_const 0 0
    have h2 : HasDerivAt (fun t : ℝ ↦ (F (coordShift 0 1 t)).snd) 0 0 := by
      simpa [F, coordShift_def] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    have h0_eq : unordered (0 : ℝ) 0 = 0 := unordered_self 0
    rw [← h0_eq]
    exact thm3_1_part1 h1 h2
  have herrF : HasGHErrorFunctionAt F 0 := by
    rw [hasGHErrorFunctionAt_iff_hasMarkovFDerivAt]
    refine ⟨(by
      intro i
      fin_cases i
      · change HasIntervalPartialDerivAt F (intervalGrad F 0 0) 0 0
        rw [intervalGrad_apply, hpF0.intervalPartialDeriv]; exact hpF0
      · change HasIntervalPartialDerivAt F (intervalGrad F 0 1) 1 0
        rw [intervalGrad_apply, hpF1.intervalPartialDeriv]; exact hpF1), ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_norm_zero.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards with h
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) dist_nonneg
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      have hsub : markovSub (F (0 + h)) (F 0) = unordered 0 (h 0 ^ 2 + 2 * h 0) := by
        rw [zero_add, markovSub_def]
        congr 1
        · simp [F]
        · simp [F]; ring
      have hlin : ∑ i : Fin 2, h i • intervalGrad F 0 i = unordered 0 (2 * h 0) := by
        rw [Fin.sum_univ_two, intervalGrad_apply, intervalGrad_apply, hpF0.intervalPartialDeriv,
          hpF1.intervalPartialDeriv, NonemptyInterval.smul_zero, add_zero]
        rcases le_total 0 (h 0) with h0 | h0
        · rw [smul_of_nonneg h0, unordered_of_le (by linarith)]
          ext
          · simp [a₀]
          · simp [a₀]; ring
        · rw [smul_of_nonpos h0, unordered_of_ge (by linarith)]
          ext
          · simp [a₀]; ring
          · simp [a₀]
      have hdist : dist (markovSub (F (0 + h)) (F 0)) (∑ i : Fin 2, h i • intervalGrad F 0 i) ≤
          ‖h‖ ^ 2 := by
        rw [hsub, hlin]
        refine (dist_unordered_le 0 (h 0 ^ 2 + 2 * h 0) 0 (2 * h 0)).trans ?_
        have hle : |h 0| ≤ ‖h‖ := PiLp.norm_apply_le h 0
        have hsq : |h 0 ^ 2| = |h 0| ^ 2 := by rw [abs_pow]
        rw [sub_self, abs_zero, add_sub_cancel_right, max_eq_right (abs_nonneg _), hsq]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      calc ‖h‖⁻¹ * dist (markovSub (F (0 + h)) (F 0)) (∑ i : Fin 2, h i • intervalGrad F 0 i)
          ≤ ‖h‖⁻¹ * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hnorm_pos.le)
        _ = ‖h‖ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
  have hu_diff : Differentiable ℝ u := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight !₂[(1 : ℝ), 0]
    have h_eq : u = L := by
      ext t i
      fin_cases i <;> simp [L, u]
    rw [h_eq]
    exact L.differentiable
  have hu0 : u 0 = 0 := by ext i; fin_cases i <;> simp [u]
  let G := F ∘ u
  have hpG0 : intervalPartialDeriv G 0 0 = a₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (G (coordShift 0 0 t)).fst) 0 0 := hasDerivAt_const 0 0
    have h2 : HasDerivAt (fun t : ℝ ↦ (G (coordShift 0 0 t)).snd) 2 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).fun_pow 2
      simpa [G, Function.comp_def, F, u, coordShift_def] using hd.congr_deriv (by norm_num)
    exact (thm3_1_part1_eq h1 h2).trans (unordered_of_le (by norm_num))
  have hpG1 : intervalPartialDeriv G 1 0 = a₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (G (coordShift 0 1 t)).fst) 0 0 := hasDerivAt_const 0 0
    have h2 : HasDerivAt (fun t : ℝ ↦ (G (coordShift 0 1 t)).snd) 2 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).fun_pow 2
      simpa [G, Function.comp_def, F, u, coordShift_def] using hd.congr_deriv (by norm_num)
    exact (thm3_1_part1_eq h1 h2).trans (unordered_of_le (by norm_num))
  refine ⟨F, u, hC1, hOsuna, herrF, hu_diff, hu0, fun herrG ↦ ?_⟩
  have hfderivG := (hasGHErrorFunctionAt_iff_hasMarkovFDerivAt G 0).mp herrG
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
  have hline_fderiv := hfderivG.hasMarkovLineDerivAt v
  have hline_const : HasMarkovLineDerivAt G 0 0 v := by
    rw [hasMarkovLineDerivAt_def]
    have hconst : (fun t : ℝ ↦ G (0 + t • v)) = fun _ ↦ F 0 := by
      ext1 t
      simp only [G, Function.comp_def, F, u, zero_add, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, v]
      ext <;> simp
    rw [hconst]
    exact hasMarkovDerivAt_const (F 0) 0
  have huniq := hline_const.unique hline_fderiv
  have hL : ∑ i : Fin 2, v i • intervalGrad G 0 i = ⟨(-2, 2), by norm_num⟩ := by
    rw [Fin.sum_univ_two, intervalGrad_apply, intervalGrad_apply, hpG0, hpG1]
    have hv0 : v 0 = 1 := by simp [v]
    have hv1 : v 1 = -1 := by simp [v]
    rw [hv0, hv1, one_smul]
    ext <;> norm_num [a₀, smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  rw [hL] at huniq
  have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) huniq
  norm_num at hfst

/-- **Counterexample to the gradient chain rule under `IsOsunaGHDiffAt`**: even for $m = 1$,
$\hat{f}(x_1, x_2) = [0, (x_1 - x_2)^2 + 1]$ satisfies `IsOsunaGHDiffAt F x₀` at $x_0 = (1, 0)$ and
$u(t) = (1 + t, t)$ is smooth with $u(0) = x_0$ and $u'(0) = (1, 1)$, yet
$(\hat{f} \circ u)'(0) = 0 \ne [-2, 2] =
\sum_i u'_i(0) \frac{\partial \hat{f}(x_0)}{\partial x_i}$. -/
theorem osuna_chain_rule_gradient_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 2)) (u' : EuclideanSpace ℝ (Fin 2)),
      IsOsunaGHDiffAt F (u 0) ∧
      HasDerivAt u u' 0 ∧
      HasMarkovDerivAt (F ∘ u) 0 0 ∧
      (0 : NonemptyInterval ℝ) ≠ ∑ i : Fin 2, u' i • intervalPartialDeriv F i (u 0) := by
  obtain ⟨F, x₀, v, hC1, hline0, hlt, _⟩ := not_hasMarkovFDerivAt_quadraticGap
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₀ + t • v
  have hu0 : u 0 = x₀ := by simp [u]
  have hud : HasDerivAt u v 0 := by
    have hs : HasFDerivAt u (ContinuousLinearMap.toSpanSingleton ℝ v) 0 :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add x₀
    simpa [u] using hs.hasDerivAt
  have hcomp : HasMarkovDerivAt (F ∘ u) 0 0 := by
    rw [hasMarkovLineDerivAt_def] at hline0
    simpa [Function.comp_def, u] using hline0
  refine ⟨F, u, v, hu0 ▸ IsEndpointC1On.isOsunaGHDiffAt hC1 x₀, hud, hcomp, ?_⟩
  rw [hu0]; exact hlt.ne

/-- **Repaired Corollary 3.3 (`main.tex`, lines 465–469)**: when $\hat{f}$ satisfies
`HasGHErrorFunctionAt F (u a)` (equivalently `HasMarkovFDerivAt F (intervalGrad F (u a)) (u a)`)
and $u : \mathbb{R} \to \mathbb{R}^n$ is differentiable at $a$ with derivative $u'(a)$, the
one-dimensional composite function $\hat{g} = \hat{f} \circ u$ is Markov differentiable at $a$ with
$\hat{g}'(a) = \sum_{i=1}^n u'_i(a) \frac{\partial \hat{f}(u(a))}{\partial x_i}$. -/
theorem corollary3_3_repaired {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hF : HasGHErrorFunctionAt F (u a)) (hu : HasDerivAt u u' a) :
    HasMarkovDerivAt (F ∘ u) (∑ i : Fin n, u' i • intervalPartialDeriv F i (u a)) a := by
  have hg : HasMarkovFDerivAt F (intervalGrad F (u a)) (u a) :=
    (hasGHErrorFunctionAt_iff_hasMarkovFDerivAt F (u a)).mp hF
  let x₀ := u a
  let g := intervalGrad F x₀
  let L := ∑ i : Fin n, u' i • g i
  change HasMarkovDerivAt (F ∘ u) L a
  rw [hasMarkovDerivAt_iff_tendsto_dist, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let C : ℝ := ‖u'‖ + 1
  have hC : 0 < C := by positivity
  have hF_dist := Metric.tendsto_nhds.mp hg.2 (ε / (2 * C)) (div_pos hε (mul_pos two_pos hC))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hF_dist
  rcases hF_dist with ⟨δ₁, hδ₁, hball₁⟩
  have hu_lim : Tendsto (fun h : ℝ ↦ h⁻¹ • (u (a + h) - x₀)) (𝓝[≠] 0) (𝓝 u') := by
    have hu0 : HasDerivAt u u' (a + 0) := by simpa [add_zero] using hu
    have hadd : HasDerivAt (fun h : ℝ ↦ a + h) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add a).congr_deriv rfl
    have hd0 : HasDerivAt (fun h : ℝ ↦ u (a + h)) u' 0 :=
      (hu0.scomp 0 hadd).congr_deriv (by simp)
    have hslope := hd0.tendsto_slope
    have hmap : 𝓝[≠] (0 : ℝ) = Filter.map (fun h : ℝ ↦ (0 : ℝ) + h) (𝓝[≠] 0) := by simp
    rw [hmap, Filter.tendsto_map'_iff] at hslope
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (_ : h ≠ 0)
    simp [slope_def_module, x₀]
  have hu_norm_ev : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖u (a + h) - x₀‖ ≤ C * |h| := by
    have hlim_n : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (u (a + h) - x₀)‖) (𝓝[≠] 0) (𝓝 ‖u'‖) :=
      (continuous_norm.tendsto u').comp hu_lim
    have hev1 := hlim_n (gt_mem_nhds (lt_add_of_pos_right ‖u'‖ zero_lt_one))
    filter_upwards [hev1, self_mem_nhdsWithin] with h hh1 (hh0 : h ≠ 0)
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hh1
    rw [_root_.norm_smul, Real.norm_eq_abs, abs_inv] at hh1
    have hmul := mul_le_mul_of_nonneg_right hh1.le (abs_nonneg h)
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ (abs_ne_zero.mpr hh0)] at hmul
  have hu_v_small : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖u (a + h) - x₀‖ < δ₁ := by
    have hmul0 : Tendsto (fun h : ℝ ↦ C * |h|) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ ↦ C * |h|) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero, abs_zero] using
          (tendsto_const_nhds (x := C)).mul (continuous_abs.tendsto (0 : ℝ))
      exact h0.mono_left nhdsWithin_le_nhds
    filter_upwards [hu_norm_ev, hmul0 (gt_mem_nhds hδ₁)] with h hle hlt
    exact hle.trans_lt hlt
  have hsum_tend : Tendsto
      (fun h : ℝ ↦ ∑ i : Fin n, |h|⁻¹ * |(u (a + h) i - x₀ i) - h * u' i| * ‖g i‖)
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_sum_zero Finset.univ _ fun i _ ↦ ?_
    have hcoord : Tendsto (fun h : ℝ ↦ h⁻¹ * (u (a + h) i - x₀ i) - u' i) (𝓝[≠] 0) (𝓝 0) := by
      have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto u').comp hu_lim
      simpa [sub_self] using hproj.sub_const (u' i)
    have habs_coord : Tendsto (fun h : ℝ ↦ |h⁻¹ * (u (a + h) i - x₀ i) - u' i|)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hcoord
    have hmul_g := habs_coord.mul_const ‖g i‖
    rw [zero_mul] at hmul_g
    refine hmul_g.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh0 : h ≠ 0)
    congr 1
    calc |h⁻¹ * (u (a + h) i - x₀ i) - u' i|
        = |h⁻¹ * ((u (a + h) i - x₀ i) - h * u' i)| := by congr 1; field_simp
      _ = |h|⁻¹ * |(u (a + h) i - x₀ i) - h * u' i| := by rw [abs_mul, abs_inv]
  filter_upwards [hu_norm_ev, hu_v_small, hsum_tend (gt_mem_nhds hε2),
    self_mem_nhdsWithin] with h hnorm_le hv_lt hsum_lt (hh0 : h ≠ 0)
  have hnonneg : 0 ≤ |h|⁻¹ * dist (markovSub ((F ∘ u) (a + h)) ((F ∘ u) a)) (h • L) :=
    mul_nonneg (inv_nonneg.mpr (abs_nonneg h)) dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  change |h|⁻¹ * dist (markovSub (F (u (a + h))) (F x₀)) (h • L) < ε
  set v := u (a + h) - x₀
  have hxv : x₀ + v = u (a + h) := add_sub_cancel x₀ (u (a + h))
  have hL_smul : h • L = ∑ i : Fin n, (h * u' i) • g i := by
    dsimp only [L]
    rw [smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul_real h (u' i) (g i)).symm
  have htri : dist (markovSub (F (u (a + h))) (F x₀)) (h • L) ≤
      dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) +
      dist (∑ i : Fin n, v i • g i) (∑ i : Fin n, (h * u' i) • g i) := by
    rw [hxv, hL_smul]
    exact dist_triangle _ _ _
  have hterm1 : dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) ≤
      (ε / (2 * C)) * ‖v‖ := by
    by_cases hv0 : v = 0
    · rw [hv0]; simp
    · have hdist_v : dist v 0 < δ₁ := by simpa [dist_zero_right] using hv_lt
      have hlt1 := hball₁ hdist_v hv0
      have hnn : 0 ≤ ‖v‖⁻¹ * dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) :=
        mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) dist_nonneg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt1
      have hmul := mul_le_mul_of_nonneg_left hlt1.le (norm_nonneg v)
      rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_mul, mul_comm] at hmul
  have hterm2 : dist (∑ i : Fin n, v i • g i) (∑ i : Fin n, (h * u' i) • g i) ≤
      ∑ i : Fin n, |v i - h * u' i| * ‖g i‖ :=
    (dist_sum_le Finset.univ _ _).trans
      (Finset.sum_le_sum fun i _ ↦ dist_smul_left_le (v i) (h * u' i) (g i))
  have h1_scaled : |h|⁻¹ * ((ε / (2 * C)) * ‖v‖) ≤ ε / 2 := by
    calc |h|⁻¹ * ((ε / (2 * C)) * ‖v‖)
        ≤ |h|⁻¹ * ((ε / (2 * C)) * (C * |h|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
            (inv_nonneg.mpr (abs_nonneg h))
      _ = (ε / 2) * (|h|⁻¹ * |h|) := by
          have hCne : C ≠ 0 := hC.ne'
          field_simp [hCne]
      _ = ε / 2 := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hh0), mul_one]
  have h2_scaled : |h|⁻¹ * (∑ i : Fin n, |v i - h * u' i| * ‖g i‖) < ε / 2 := by
    rw [Finset.mul_sum]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ ↦ ?_) hsum_lt
    simp only [v, PiLp.sub_apply]
    ring
  calc |h|⁻¹ * dist (markovSub (F (u (a + h))) (F x₀)) (h • L)
      ≤ |h|⁻¹ * (dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) +
          dist (∑ i : Fin n, v i • g i) (∑ i : Fin n, (h * u' i) • g i)) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (abs_nonneg h))
    _ = |h|⁻¹ * dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) +
          |h|⁻¹ * dist (∑ i : Fin n, v i • g i) (∑ i : Fin n, (h * u' i) • g i) := mul_add _ _ _
    _ ≤ |h|⁻¹ * ((ε / (2 * C)) * ‖v‖) +
          |h|⁻¹ * (∑ i : Fin n, |v i - h * u' i| * ‖g i‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 (inv_nonneg.mpr (abs_nonneg h)))
          (mul_le_mul_of_nonneg_left hterm2 (inv_nonneg.mpr (abs_nonneg h)))
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1_scaled h2_scaled
    _ = ε := add_halves ε

/-- **Endpoint chain rule (`m = 1`)**: if $\hat{f}$ is endpoint differentiable at $u(a)$ and
$u : \mathbb{R} \to \mathbb{R}^n$ has derivative $u'(a)$, then $\hat{g} = \hat{f} \circ u$ is
Markov differentiable at $a$ with
$\hat{g}'(a) = [Du(a)^T \nabla \underline{f}(u(a)) \vee Du(a)^T \nabla \overline{f}(u(a))]$. -/
theorem endpoint_chain_rule_1d {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hF : IsEndpointDiffAt F (u a)) (hu : HasDerivAt u u' a) :
    HasMarkovDerivAt (F ∘ u)
      (unordered
        (∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1))
        (∑ i : Fin n,
          u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1))) a := by
  have hu_eq : u' = ∑ i : Fin n, u' i • EuclideanSpace.single i (1 : ℝ) := by
    have hrep := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u'
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using hrep.symm
  have hcomp_deriv : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, DifferentiableAt ℝ φ (u a) →
      HasDerivAt (fun t : ℝ ↦ φ (u t))
        (∑ i : Fin n, u' i * fderiv ℝ φ (u a) (EuclideanSpace.single i 1)) a := by
    intro φ hφ
    have hc : HasDerivAt (fun t : ℝ ↦ φ (u t)) (fderiv ℝ φ (u a) u') a :=
      hφ.hasFDerivAt.comp_hasDerivAt a hu
    convert hc using 1
    conv_rhs => rw [hu_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  exact HasMarkovDerivAt.of_endpoints (hcomp_deriv _ hF.1) (hcomp_deriv _ hF.2)

private lemma hasDerivAt_coordShift_of_fderiv {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x₀) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ φ (coordShift x₀ i t))
      (fderiv ℝ φ x₀ (EuclideanSpace.single i 1)) 0 := by
  have hline : HasFDerivAt (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i 1)
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)).hasFDerivAt.const_add _
  have hxa : x₀ + (0 : ℝ) • EuclideanSpace.single i 1 = x₀ := by simp
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • EuclideanSpace.single i 1) := by
    rw [hxa]; exact hφ.hasFDerivAt
  simpa [Function.comp_def, coordShift_def] using
    (HasFDerivAt.comp (0 : ℝ) hφ' hline).hasDerivAt

private lemma fderiv_coord_le_of_muInc {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsEndpointDiffAt F x₀)
    (hinc : ∀ i : Fin n, ∃ Ω ∈ 𝓝 x₀, IsCompMuIncreasingOn F i Ω) (i : Fin n) :
    fderiv ℝ (fun y ↦ (F y).fst) x₀ (EuclideanSpace.single i 1) ≤
      fderiv ℝ (fun y ↦ (F y).snd) x₀ (EuclideanSpace.single i 1) ∧
    intervalPartialDeriv F i x₀ =
      unordered (fderiv ℝ (fun y ↦ (F y).fst) x₀ (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y ↦ (F y).snd) x₀ (EuclideanSpace.single i 1)) := by
  obtain ⟨Ω, hΩ, hi⟩ := hinc i
  have hp := hF.hasIntervalPartialDerivAt i
  obtain ⟨hd1, hd2⟩ := thm3_1_part2b_increasing hΩ hp hi
  have heq1 := hd1.unique (hasDerivAt_coordShift_of_fderiv hF.1 i)
  have heq2 := hd2.unique (hasDerivAt_coordShift_of_fderiv hF.2 i)
  have hle : (unordered (fderiv ℝ (fun y ↦ (F y).fst) x₀ (EuclideanSpace.single i 1))
      (fderiv ℝ (fun y ↦ (F y).snd) x₀ (EuclideanSpace.single i 1))).fst ≤
      (unordered (fderiv ℝ (fun y ↦ (F y).fst) x₀ (EuclideanSpace.single i 1))
      (fderiv ℝ (fun y ↦ (F y).snd) x₀ (EuclideanSpace.single i 1))).snd :=
    NonemptyInterval.fst_le_snd _
  rw [heq1, heq2] at hle
  exact ⟨hle, hF.intervalPartialDeriv_eq i⟩

private lemma fderiv_coord_le_of_muDec {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsEndpointDiffAt F x₀)
    (hdec : ∀ i : Fin n, ∃ Ω ∈ 𝓝 x₀, IsCompMuDecreasingOn F i Ω) (i : Fin n) :
    fderiv ℝ (fun y ↦ (F y).snd) x₀ (EuclideanSpace.single i 1) ≤
      fderiv ℝ (fun y ↦ (F y).fst) x₀ (EuclideanSpace.single i 1) ∧
    intervalPartialDeriv F i x₀ =
      unordered (fderiv ℝ (fun y ↦ (F y).fst) x₀ (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y ↦ (F y).snd) x₀ (EuclideanSpace.single i 1)) := by
  obtain ⟨Ω, hΩ, hi⟩ := hdec i
  have hp := hF.hasIntervalPartialDerivAt i
  obtain ⟨hd1, hd2⟩ := thm3_1_part2b_decreasing hΩ hp hi
  have heq1 := hd1.unique (hasDerivAt_coordShift_of_fderiv hF.1 i)
  have heq2 := hd2.unique (hasDerivAt_coordShift_of_fderiv hF.2 i)
  have hle : (unordered (fderiv ℝ (fun y ↦ (F y).fst) x₀ (EuclideanSpace.single i 1))
      (fderiv ℝ (fun y ↦ (F y).snd) x₀ (EuclideanSpace.single i 1))).fst ≤
      (unordered (fderiv ℝ (fun y ↦ (F y).fst) x₀ (EuclideanSpace.single i 1))
      (fderiv ℝ (fun y ↦ (F y).snd) x₀ (EuclideanSpace.single i 1))).snd :=
    NonemptyInterval.fst_le_snd _
  rw [heq2, heq1] at hle
  exact ⟨hle, hF.intervalPartialDeriv_eq i⟩

/-- **Note 2(1) ($\mu$-increasing / nondecreasing case, line 474)**. -/
theorem note2_part1_increasing {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hF : IsEndpointDiffAt F (u a)) (hu : HasDerivAt u u' a)
    (hinc : ∀ i : Fin n, ∃ Ω ∈ 𝓝 (u a), IsCompMuIncreasingOn F i Ω)
    (hu_nonneg : ∀ i : Fin n, 0 ≤ u' i) :
    markovDeriv (F ∘ u) a = ∑ i : Fin n, u' i • intervalPartialDeriv F i (u a) ∧
      (markovDeriv (F ∘ u) a).fst =
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1) ∧
      (markovDeriv (F ∘ u) a).snd =
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1) := by
  have hc := (endpoint_chain_rule_1d hF hu).markovDeriv
  have hcoord := fderiv_coord_le_of_muInc hF hinc
  have hsum_le :
      ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1) ≤
      ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i).1 (hu_nonneg i)
  have hord : markovDeriv (F ∘ u) a =
      ⟨(∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1),
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1)),
        hsum_le⟩ := hc.trans (unordered_of_le hsum_le)
  have hbox : ∑ i : Fin n, u' i • intervalPartialDeriv F i (u a) =
      ⟨(∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1),
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1)),
        hsum_le⟩ := by
    ext
    · simp only [fst_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcoord i).2, unordered_of_le (hcoord i).1, smul_of_nonneg (hu_nonneg i)]
    · simp only [snd_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcoord i).2, unordered_of_le (hcoord i).1, smul_of_nonneg (hu_nonneg i)]
  refine ⟨hord.trans hbox.symm, ?_, ?_⟩ <;> simp [hord]

/-- **Note 2(1) ($\mu$-decreasing / nonincreasing case, line 474)**. -/
theorem note2_part1_decreasing {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hF : IsEndpointDiffAt F (u a)) (hu : HasDerivAt u u' a)
    (hdec : ∀ i : Fin n, ∃ Ω ∈ 𝓝 (u a), IsCompMuDecreasingOn F i Ω)
    (hu_nonpos : ∀ i : Fin n, u' i ≤ 0) :
    markovDeriv (F ∘ u) a = ∑ i : Fin n, u' i • intervalPartialDeriv F i (u a) ∧
      (markovDeriv (F ∘ u) a).fst =
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1) ∧
      (markovDeriv (F ∘ u) a).snd =
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1) := by
  have hc := (endpoint_chain_rule_1d hF hu).markovDeriv
  have hcoord := fderiv_coord_le_of_muDec hF hdec
  have hsum_le :
      ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1) ≤
      ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_left (hcoord i).1 (hu_nonpos i)
  have hord : markovDeriv (F ∘ u) a =
      ⟨(∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1),
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1)),
        hsum_le⟩ := hc.trans (unordered_of_le hsum_le)
  have hbox : ∑ i : Fin n, u' i • intervalPartialDeriv F i (u a) =
      ⟨(∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1),
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1)),
        hsum_le⟩ := by
    ext
    · simp only [fst_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcoord i).2, unordered_of_ge (hcoord i).1, smul_of_nonpos (hu_nonpos i)]
    · simp only [snd_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcoord i).2, unordered_of_ge (hcoord i).1, smul_of_nonpos (hu_nonpos i)]
  refine ⟨hord.trans hbox.symm, ?_, ?_⟩ <;> simp [hord]

/-- **Note 2(2) ($\mu$-decreasing / nondecreasing case, line 475)**. -/
theorem note2_part2_dec_inc {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hF : IsEndpointDiffAt F (u a)) (hu : HasDerivAt u u' a)
    (hdec : ∀ i : Fin n, ∃ Ω ∈ 𝓝 (u a), IsCompMuDecreasingOn F i Ω)
    (hu_nonneg : ∀ i : Fin n, 0 ≤ u' i) :
    markovDeriv (F ∘ u) a = ∑ i : Fin n, u' i • intervalPartialDeriv F i (u a) ∧
      (markovDeriv (F ∘ u) a).fst =
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1) ∧
      (markovDeriv (F ∘ u) a).snd =
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1) := by
  have hc := (endpoint_chain_rule_1d hF hu).markovDeriv
  have hcoord := fderiv_coord_le_of_muDec hF hdec
  have hsum_le :
      ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1) ≤
      ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i).1 (hu_nonneg i)
  have hord : markovDeriv (F ∘ u) a =
      ⟨(∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1),
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1)),
        hsum_le⟩ := hc.trans (unordered_of_ge hsum_le)
  have hbox : ∑ i : Fin n, u' i • intervalPartialDeriv F i (u a) =
      ⟨(∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1),
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1)),
        hsum_le⟩ := by
    ext
    · simp only [fst_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcoord i).2, unordered_of_ge (hcoord i).1, smul_of_nonneg (hu_nonneg i)]
    · simp only [snd_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcoord i).2, unordered_of_ge (hcoord i).1, smul_of_nonneg (hu_nonneg i)]
  refine ⟨hord.trans hbox.symm, ?_, ?_⟩ <;> simp [hord]

/-- **Note 2(2) ($\mu$-increasing / nonincreasing case, line 475)**. -/
theorem note2_part2_inc_dec {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hF : IsEndpointDiffAt F (u a)) (hu : HasDerivAt u u' a)
    (hinc : ∀ i : Fin n, ∃ Ω ∈ 𝓝 (u a), IsCompMuIncreasingOn F i Ω)
    (hu_nonpos : ∀ i : Fin n, u' i ≤ 0) :
    markovDeriv (F ∘ u) a = ∑ i : Fin n, u' i • intervalPartialDeriv F i (u a) ∧
      (markovDeriv (F ∘ u) a).fst =
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1) ∧
      (markovDeriv (F ∘ u) a).snd =
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1) := by
  have hc := (endpoint_chain_rule_1d hF hu).markovDeriv
  have hcoord := fderiv_coord_le_of_muInc hF hinc
  have hsum_le :
      ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1) ≤
      ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_left (hcoord i).1 (hu_nonpos i)
  have hord : markovDeriv (F ∘ u) a =
      ⟨(∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1),
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1)),
        hsum_le⟩ := hc.trans (unordered_of_ge hsum_le)
  have hbox : ∑ i : Fin n, u' i • intervalPartialDeriv F i (u a) =
      ⟨(∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).snd) (u a) (EuclideanSpace.single i 1),
        ∑ i : Fin n, u' i * fderiv ℝ (fun y ↦ (F y).fst) (u a) (EuclideanSpace.single i 1)),
        hsum_le⟩ := by
    ext
    · simp only [fst_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcoord i).2, unordered_of_le (hcoord i).1, smul_of_nonpos (hu_nonpos i)]
    · simp only [snd_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcoord i).2, unordered_of_le (hcoord i).1, smul_of_nonpos (hu_nonpos i)]
  refine ⟨hord.trans hbox.symm, ?_, ?_⟩ <;> simp [hord]

/-- **Theorem 3.2 (partial derivative chain rule, `main.tex:402-408`)**:
if $\hat{f} : \mathbb{R}^n \to I(\mathbb{R})$ satisfies `HasGHErrorFunctionAt` at $u(a)$ and
$u : \mathbb{R}^m \to \mathbb{R}^n$ is differentiable at $a$ with derivative $D$, then all partial
gH-derivatives of $\hat{f} \circ u$ exist at $a$ and satisfy
$\nabla(\hat{f} \circ u)(a) = Du(a)^T \nabla\hat{f}(u(a))$. -/
theorem thm3_2_partial_chain_rule {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {D : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin m)}
    (hF : HasGHErrorFunctionAt F (u a)) (hu : HasFDerivAt u D a) :
    ∀ j : Fin m,
      HasIntervalPartialDerivAt (F ∘ u)
        (matrixTransposeMulIntervalVec
          (Matrix.of fun i k ↦ D (EuclideanSpace.single k 1) i) (intervalGrad F (u a)) j)
        j a := by
  intro j
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ a + t • EuclideanSpace.single j (1 : ℝ)
  have hγ : HasDerivAt γ (EuclideanSpace.single j (1 : ℝ)) 0 := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))
    have hs : HasFDerivAt γ L 0 := L.hasFDerivAt.const_add a
    simpa [γ, L] using hs.hasDerivAt
  have hcomp : HasDerivAt (u ∘ γ) (D (EuclideanSpace.single j 1)) 0 := by
    have hu0 : HasFDerivAt u D (γ 0) := by simpa [γ] using hu
    exact hu0.comp_hasDerivAt 0 hγ
  have hF0 : HasGHErrorFunctionAt F ((u ∘ γ) 0) := by simpa [γ] using hF
  have hc := corollary3_3_repaired hF0 hcomp
  rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def, matrixTransposeMulIntervalVec_apply]
  simpa [γ, Function.comp_def, intervalGrad_apply] using hc

private lemma sum_pure_mv {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, NonemptyInterval.pure (f i) = NonemptyInterval.pure (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NonemptyInterval.pure_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    ext <;> simp

private lemma sum_smul_eq_smul_sum_of_spread_zero {m : ℕ} (c : Fin m → ℝ)
    {g : NonemptyInterval ℝ} (hsp : intervalSpread g = 0) :
    (∑ j : Fin m, c j) • g = ∑ j : Fin m, c j • g := by
  have hfst : g.snd = g.fst := by rw [intervalSpread_def] at hsp; linarith
  have hg : g = NonemptyInterval.pure g.fst := by ext <;> simp [hfst]
  rw [hg, NonemptyInterval.smul_pure, Finset.sum_mul]
  simp only [NonemptyInterval.smul_pure]
  exact (sum_pure_mv Finset.univ fun j ↦ c j * g.fst).symm

private lemma sum_smul_eq_smul_sum_of_at_most_one {m : ℕ} (c : Fin m → ℝ)
    (g : NonemptyInterval ℝ)
    (hat : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → c j₁ = 0 ∨ c j₂ = 0) :
    (∑ j : Fin m, c j) • g = ∑ j : Fin m, c j • g := by
  by_cases hall : ∀ j : Fin m, c j = 0
  · simp [hall]
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hother : ∀ j : Fin m, j ≠ j₀ → c j = 0 := fun j hj ↦
      (hat j j₀ hj).resolve_right hj₀
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ hother j hj)
        (fun h ↦ absurd (Finset.mem_univ j₀) h),
      Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hother j hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]

/-- **Repaired Theorem 3.2**:
if $\hat{f} : \mathbb{R}^n \to I(\mathbb{R})$ satisfies `HasGHErrorFunctionAt` at $u(a)$,
$u : \mathbb{R}^m \to \mathbb{R}^n$ is Fr\'echet differentiable at $a$ with derivative $D$, and
for every $i \in \{1, \dots, n\}$ either $\mu(\partial_i \hat{f}(u(a))) = 0$ or row $i$ of
$Du(a)$ has at most one nonzero entry, then $\hat{f} \circ u$ satisfies `HasGHErrorFunctionAt`
at $a$ (with gradient $Du(a)^T \nabla\hat{f}(u(a))$). -/
theorem thm3_2_repaired {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {D : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin m)}
    (hF : HasGHErrorFunctionAt F (u a)) (hu : HasFDerivAt u D a)
    (hrow : ∀ i : Fin n,
      intervalSpread (intervalPartialDeriv F i (u a)) = 0 ∨
      ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        D (EuclideanSpace.single j₁ 1) i = 0 ∨ D (EuclideanSpace.single j₂ 1) i = 0) :
    HasGHErrorFunctionAt (F ∘ u) a := by
  have hg : HasMarkovFDerivAt F (intervalGrad F (u a)) (u a) :=
    (hasGHErrorFunctionAt_iff_hasMarkovFDerivAt F (u a)).mp hF
  have hpart := thm3_2_partial_chain_rule hF hu
  rw [hasGHErrorFunctionAt_iff_hasMarkovFDerivAt]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [intervalGrad_apply, (hpart j).intervalPartialDeriv]
    exact hpart j
  let x₀ := u a
  let g := intervalGrad F x₀
  have hgrad_sum : ∀ h : EuclideanSpace ℝ (Fin m),
      ∑ j : Fin m, h j • intervalGrad (F ∘ u) a j = ∑ i : Fin n, (D h) i • g i := by
    intro h
    have hD_coord : ∀ i : Fin n,
        (D h) i = ∑ j : Fin m, h j * D (EuclideanSpace.single j 1) i := by
      intro i
      have hh_eq : h = ∑ j : Fin m, h j • EuclideanSpace.single j (1 : ℝ) := by
        have hrep := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr h
        simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using hrep.symm
      calc (D h) i
          = (EuclideanSpace.proj (𝕜 := ℝ) i)
              (D (∑ j : Fin m, h j • EuclideanSpace.single j (1 : ℝ))) := by
            rw [← hh_eq]; rfl
        _ = ∑ j : Fin m, h j * D (EuclideanSpace.single j 1) i := by
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, map_smul, smul_eq_mul]
            rfl
    have hrow_i : ∀ i : Fin n,
        (D h) i • g i = ∑ j : Fin m, (h j * D (EuclideanSpace.single j 1) i) • g i := by
      intro i
      rw [hD_coord i]
      rcases hrow i with hsp | hat
      · exact sum_smul_eq_smul_sum_of_spread_zero _ hsp
      · exact sum_smul_eq_smul_sum_of_at_most_one _ (g i) fun j₁ j₂ hne ↦ by
          rcases hat j₁ j₂ hne with h0 | h0 <;> simp [h0]
    calc ∑ j : Fin m, h j • intervalGrad (F ∘ u) a j
        = ∑ j : Fin m, h j • ∑ i : Fin n, D (EuclideanSpace.single j 1) i • g i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalGrad_apply, (hpart j).intervalPartialDeriv,
            matrixTransposeMulIntervalVec_apply]
          rfl
      _ = ∑ j : Fin m, ∑ i : Fin n, (h j * D (EuclideanSpace.single j 1) i) • g i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_smul_real]
      _ = ∑ i : Fin n, ∑ j : Fin m, (h j * D (EuclideanSpace.single j 1) i) • g i :=
          Finset.sum_comm
      _ = ∑ i : Fin n, (D h) i • g i :=
          Finset.sum_congr rfl fun i _ ↦ (hrow_i i).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let C : ℝ := ‖D‖ + 1
  have hC : 0 < C := by positivity
  have hF_dist := Metric.tendsto_nhds.mp hg.2 (ε / (2 * C)) (div_pos hε (mul_pos two_pos hC))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hF_dist
  rcases hF_dist with ⟨δ₁, hδ₁, hball₁⟩
  have hu_lim : Tendsto
      (fun h : EuclideanSpace ℝ (Fin m) ↦ ‖h‖⁻¹ * ‖u (a + h) - x₀ - D h‖)
      (𝓝[≠] 0) (𝓝 0) := by
    have hu_t := hasFDerivAt_iff_tendsto.mp hu
    have hmap : Tendsto (fun h : EuclideanSpace ℝ (Fin m) ↦ a + h) (𝓝[≠] 0) (𝓝 a) :=
      ((continuous_const.add continuous_id).tendsto' 0 a (add_zero a)).mono_left
        nhdsWithin_le_nhds
    refine (hu_t.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [x₀]
  have hu_norm_ev : ∀ᶠ h : EuclideanSpace ℝ (Fin m) in 𝓝[≠] 0, ‖u (a + h) - x₀‖ ≤ C * ‖h‖ := by
    have hev1 := hu_lim (gt_mem_nhds zero_lt_one)
    filter_upwards [hev1, self_mem_nhdsWithin] with h hh1 (hh0 : h ≠ 0)
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hh1
    have hmul : ‖u (a + h) - x₀ - D h‖ ≤ ‖h‖ := by
      have h1 := mul_le_mul_of_nonneg_left hh1.le (norm_nonneg h)
      rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh0), one_mul, mul_one] at h1
    calc ‖u (a + h) - x₀‖
        = ‖(u (a + h) - x₀ - D h) + D h‖ := by congr 1; abel
      _ ≤ ‖u (a + h) - x₀ - D h‖ + ‖D h‖ := norm_add_le _ _
      _ ≤ ‖h‖ + ‖D‖ * ‖h‖ := add_le_add hmul (D.le_opNorm h)
      _ = C * ‖h‖ := by simp only [C]; ring
  have hu_v_small : ∀ᶠ h : EuclideanSpace ℝ (Fin m) in 𝓝[≠] 0, ‖u (a + h) - x₀‖ < δ₁ := by
    have hmul0 : Tendsto (fun h : EuclideanSpace ℝ (Fin m) ↦ C * ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h : EuclideanSpace ℝ (Fin m) ↦ C * ‖h‖)
          (𝓝 (0 : EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
        simpa only [mul_zero, _root_.norm_zero] using
          (tendsto_const_nhds (x := C)).mul
            (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin m)))
      exact h0.mono_left nhdsWithin_le_nhds
    filter_upwards [hu_norm_ev, hmul0 (gt_mem_nhds hδ₁)] with h hle hlt
    exact hle.trans_lt hlt
  have hsum_tend : Tendsto
      (fun h : EuclideanSpace ℝ (Fin m) ↦
        (‖h‖⁻¹ * ‖u (a + h) - x₀ - D h‖) * ∑ i : Fin n, ‖g i‖)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using hu_lim.mul_const (∑ i : Fin n, ‖g i‖)
  filter_upwards [hu_norm_ev, hu_v_small, hsum_tend (gt_mem_nhds hε2),
    self_mem_nhdsWithin] with h hnorm_le hv_lt hsum_lt (hh0 : h ≠ 0)
  have hnonneg : 0 ≤ ‖h‖⁻¹ *
      dist (markovSub ((F ∘ u) (a + h)) ((F ∘ u) a))
        (∑ j : Fin m, h j • intervalGrad (F ∘ u) a j) :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hgrad_sum h]
  change ‖h‖⁻¹ * dist (markovSub (F (u (a + h))) (F x₀)) (∑ i : Fin n, (D h) i • g i) < ε
  set v := u (a + h) - x₀
  have hxv : x₀ + v = u (a + h) := add_sub_cancel x₀ (u (a + h))
  have htri : dist (markovSub (F (u (a + h))) (F x₀)) (∑ i : Fin n, (D h) i • g i) ≤
      dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) +
      dist (∑ i : Fin n, v i • g i) (∑ i : Fin n, (D h) i • g i) := by
    rw [hxv]
    exact dist_triangle _ _ _
  have hterm1 : dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) ≤
      (ε / (2 * C)) * ‖v‖ := by
    by_cases hv0 : v = 0
    · rw [hv0]; simp
    · have hdist_v : dist v 0 < δ₁ := by simpa [dist_zero_right] using hv_lt
      have hlt1 := hball₁ hdist_v hv0
      have hnn : 0 ≤ ‖v‖⁻¹ * dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) :=
        mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) dist_nonneg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt1
      have hmul := mul_le_mul_of_nonneg_left hlt1.le (norm_nonneg v)
      rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_mul, mul_comm] at hmul
  have hterm2 : dist (∑ i : Fin n, v i • g i) (∑ i : Fin n, (D h) i • g i) ≤
      ‖v - D h‖ * ∑ i : Fin n, ‖g i‖ := by
    refine (dist_sum_le Finset.univ _ _).trans ?_
    calc ∑ i : Fin n, dist (v i • g i) ((D h) i • g i)
        ≤ ∑ i : Fin n, |v i - (D h) i| * ‖g i‖ :=
          Finset.sum_le_sum fun i _ ↦ dist_smul_left_le (v i) ((D h) i) (g i)
      _ ≤ ∑ i : Fin n, ‖v - D h‖ * ‖g i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (v - D h) i
      _ = ‖v - D h‖ * ∑ i : Fin n, ‖g i‖ := (Finset.mul_sum _ _ _).symm
  have h1_scaled : ‖h‖⁻¹ * ((ε / (2 * C)) * ‖v‖) ≤ ε / 2 := by
    calc ‖h‖⁻¹ * ((ε / (2 * C)) * ‖v‖)
        ≤ ‖h‖⁻¹ * ((ε / (2 * C)) * (C * ‖h‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
            (inv_nonneg.mpr (norm_nonneg h))
      _ = (ε / 2) * (‖h‖⁻¹ * ‖h‖) := by
          have hCne : C ≠ 0 := hC.ne'
          field_simp [hCne]
      _ = ε / 2 := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh0), mul_one]
  have h2_scaled : ‖h‖⁻¹ * (‖v - D h‖ * ∑ i : Fin n, ‖g i‖) < ε / 2 := by
    simpa [v, mul_assoc] using hsum_lt
  calc ‖h‖⁻¹ * dist (markovSub (F (u (a + h))) (F x₀)) (∑ i : Fin n, (D h) i • g i)
      ≤ ‖h‖⁻¹ * (dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) +
          dist (∑ i : Fin n, v i • g i) (∑ i : Fin n, (D h) i • g i)) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (norm_nonneg h))
    _ = ‖h‖⁻¹ * dist (markovSub (F (x₀ + v)) (F x₀)) (∑ i : Fin n, v i • g i) +
          ‖h‖⁻¹ * dist (∑ i : Fin n, v i • g i) (∑ i : Fin n, (D h) i • g i) := mul_add _ _ _
    _ ≤ ‖h‖⁻¹ * ((ε / (2 * C)) * ‖v‖) + ‖h‖⁻¹ * (‖v - D h‖ * ∑ i : Fin n, ‖g i‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 (inv_nonneg.mpr (norm_nonneg h)))
          (mul_le_mul_of_nonneg_left hterm2 (inv_nonneg.mpr (norm_nonneg h)))
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1_scaled h2_scaled
    _ = ε := add_halves ε

end Papers.arxiv_1902_10561
