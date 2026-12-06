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
public import Papers.arxiv_1902_10561.MultiVarTaylor
public import PaperLib.Analysis.IntervalCalculus.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Taylor Convergence, Corollary 4.6, Equation (22), and Example 3

This module formalizes Corollary 4.6, Equation (22), and
Example 3 of Section 4.2 of Priyanka Roy and Geetanjali Panda, *"Expansion of
Generalized Hukuhara Differentiable Interval Valued Function"*, `arXiv:1902.10561` (`main.tex`,
lines 800–886).

## Main declarations

* `cor4_6_remainder_norm_le`, `cor4_6_remainder_cauchy_norm_le`,
  `cor4_6_remainder_tendsto_zero`, `cor4_6_unfactored_tendsto_zero`: Corollary 4.6,
  multivariate remainder norm bounds and uniform convergence to $\hat{0}$ as $s \to \infty$.
* `eq22_taylor_markovSub_tendsto`, `eq22_taylor_tendsto`: Equation (22),
  convergence of $\hat{f}(x) \ominus_{gH} T_{s-1}(\hat{f}; a, x)$ to $\hat{0}$ and convergence of
  the multivariate interval Taylor series to $\hat{f}(x)$.
* `example3Base₁`, `example3Base₂`, `example3Fun`, `example3_quadrant_I`–`IV`,
  `example3_iteratedIntervalPartial_quadrant_I`, `example3_mu_increasing_first_quadrant`,
  `example3_quadratic_taylor_at_two`, `example3_taylor_tendsto`: Example 3,
  quadrant formulas, $\mu$-increasingness, explicit quadratic Taylor expansion about $(2, 2)$, and
  series convergence for $\hat{f}(x_1, x_2) = [-2, 3] x_1 e^{[-1, 2] x_2}$.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`, lines 800–886):
  * Corollary 4.6 (`main.tex:800-812`) -> `cor4_6_remainder_norm_le`,
    `cor4_6_remainder_cauchy_norm_le`, `cor4_6_remainder_tendsto_zero`,
    `cor4_6_unfactored_tendsto_zero`
  * Eq. (22) (`main.tex:814-818`) -> `eq22_taylor_markovSub_tendsto`, `eq22_taylor_tendsto`
  * Example 3 (`main.tex:823-886`) -> `example3Base₁`, `example3Base₂`, `example3Fun`,
    `example3_quadrant_I`, `example3_quadrant_II`, `example3_quadrant_III`, `example3_quadrant_IV`,
    `example3_iteratedIntervalPartial_quadrant_I`, `example3_mu_increasing_first_quadrant`,
    `example3_quadratic_taylor_at_two`, `example3_taylor_tendsto`

## Formalization Notes

See `README.md#formalization-notes` for Theorem 4.5 underlying Corollary 4.6 and Eq. (22).
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

/-! ### Corollary 4.6 and Equation (22) (`main.tex:800-818`) -/

private lemma norm_add_le_interval (a b : NonemptyInterval ℝ) :
    ‖a + b‖ ≤ ‖a‖ + ‖b‖ := by
  rw [norm_eq, fst_add, snd_add]
  exact max_le
    ((abs_add_le _ _).trans (add_le_add (abs_fst_le_norm a) (abs_fst_le_norm b)))
    ((abs_add_le _ _).trans (add_le_add (abs_snd_le_norm a) (abs_snd_le_norm b)))

private lemma norm_sum_le_interval {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (norm_add_le_interval _ _).trans (add_le_add le_rfl ih)

private lemma norm_remainder_sum_le {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {a x c : EuclideanSpace ℝ (Fin n)} {k M : ℝ}
    (hbound : ∀ α : Fin s → Fin n, ‖iteratedIntervalPartial s F α c‖ ≤ k * M ^ s) :
    ‖∑ α : Fin s → Fin n,
        (∏ r : Fin s, (x (α r) - a (α r))) • iteratedIntervalPartial s F α c‖ ≤
      k * (M * ∑ i : Fin n, |x i - a i|) ^ s := by
  have hsum_pow : (∑ α : Fin s → Fin n, ∏ r : Fin s, |x (α r) - a (α r)|) =
      (∑ i : Fin n, |x i - a i|) ^ s :=
    (Fintype.sum_pow (fun i : Fin n ↦ |x i - a i|) s).symm
  calc
    ‖∑ α : Fin s → Fin n,
        (∏ r : Fin s, (x (α r) - a (α r))) • iteratedIntervalPartial s F α c‖
      ≤ ∑ α : Fin s → Fin n,
          ‖(∏ r : Fin s, (x (α r) - a (α r))) • iteratedIntervalPartial s F α c‖ :=
        norm_sum_le_interval _ _
    _ = ∑ α : Fin s → Fin n,
          (∏ r : Fin s, |x (α r) - a (α r)|) * ‖iteratedIntervalPartial s F α c‖ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [NonemptyInterval.norm_smul, Finset.abs_prod]
    _ ≤ ∑ α : Fin s → Fin n, (∏ r : Fin s, |x (α r) - a (α r)|) * (k * M ^ s) := by
        refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hbound α) ?_
        exact Finset.prod_nonneg fun r _ ↦ abs_nonneg _
    _ = (∑ α : Fin s → Fin n, ∏ r : Fin s, |x (α r) - a (α r)|) * (k * M ^ s) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin n, |x i - a i|) ^ s * (k * M ^ s) := by rw [hsum_pow]
    _ = k * (M * ∑ i : Fin n, |x i - a i|) ^ s := by rw [mul_pow]; ring

private lemma unfactored_bound_eq_factored {n s : ℕ}
    (hs : 1 ≤ s) (a x : EuclideanSpace ℝ (Fin n)) (k M : ℝ) :
    ((s - 1).factorial : ℝ)⁻¹ * (k * (M * ∑ i : Fin n, |x i - a i|) ^ s) =
      k * M * (∑ i : Fin n, |x i - a i|) *
        ((M * ∑ i : Fin n, |x i - a i|) ^ (s - 1) / ((s - 1).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  simp only [Nat.succ_sub_one, pow_succ']
  ring

/-- **Corollary 4.6 (`main.tex:800-812`, remainder norm bound)**:
if $\|\partial^\alpha \hat{f}(c)\| \le k M^s$ for all multi-indices $\alpha : \mathrm{Fin}\,s \to
\mathrm{Fin}\,n$, then
$$\|((s - 1)!)^{-1} \sum_{\alpha} \prod_{r} (x_{\alpha_r} - a_{\alpha_r})
\partial^\alpha \hat{f}(c)\| \le k M \|x - a\|_1 \frac{(M \|x - a\|_1)^{s-1}}{(s - 1)!}.$$ -/
theorem cor4_6_remainder_norm_le {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {a x c : EuclideanSpace ℝ (Fin n)} {k M : ℝ} (hs : 1 ≤ s)
    (hbound : ∀ α : Fin s → Fin n, ‖iteratedIntervalPartial s F α c‖ ≤ k * M ^ s) :
    ‖((s - 1).factorial : ℝ)⁻¹ •
        ∑ α : Fin s → Fin n,
          (∏ r : Fin s, (x (α r) - a (α r))) • iteratedIntervalPartial s F α c‖ ≤
      k * M * (∑ i : Fin n, |x i - a i|) *
        ((M * ∑ i : Fin n, |x i - a i|) ^ (s - 1) / ((s - 1).factorial : ℝ)) := by
  rw [NonemptyInterval.norm_smul, abs_inv, Nat.abs_cast,
    ← unfactored_bound_eq_factored hs a x k M]
  exact mul_le_mul_of_nonneg_left (norm_remainder_sum_le hbound)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Corollary 4.6 (`main.tex:800-812`, Cauchy remainder norm bound for $\theta \in [0, 1]$)**:
the $(1 - \theta)^{s-1}/(s-1)!$ Cauchy remainder enjoys the same $L^1$ factorial bound uniformly
in $\theta \in [0, 1]$. -/
theorem cor4_6_remainder_cauchy_norm_le {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {a x c : EuclideanSpace ℝ (Fin n)} {k M θ : ℝ}
    (hs : 1 ≤ s) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hbound : ∀ α : Fin s → Fin n, ‖iteratedIntervalPartial s F α c‖ ≤ k * M ^ s) :
    ‖((1 - θ) ^ (s - 1) / ((s - 1).factorial : ℝ)) •
        ∑ α : Fin s → Fin n,
          (∏ r : Fin s, (x (α r) - a (α r))) • iteratedIntervalPartial s F α c‖ ≤
      k * M * (∑ i : Fin n, |x i - a i|) *
        ((M * ∑ i : Fin n, |x i - a i|) ^ (s - 1) / ((s - 1).factorial : ℝ)) := by
  have h1θ : |(1 - θ) ^ (s - 1)| ≤ 1 := by
    rw [abs_pow, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
    exact pow_le_one₀ (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
  have hfac_le : |(1 - θ) ^ (s - 1) / ((s - 1).factorial : ℝ)| ≤
      ((s - 1).factorial : ℝ)⁻¹ := by
    calc |(1 - θ) ^ (s - 1) / ((s - 1).factorial : ℝ)|
        = ((s - 1).factorial : ℝ)⁻¹ * |(1 - θ) ^ (s - 1)| := by
          rw [abs_div, Nat.abs_cast, div_eq_mul_inv, mul_comm]
      _ ≤ ((s - 1).factorial : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h1θ (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((s - 1).factorial : ℝ)⁻¹ := mul_one _
  rw [NonemptyInterval.norm_smul, ← unfactored_bound_eq_factored hs a x k M]
  exact mul_le_mul hfac_le (norm_remainder_sum_le hbound) (norm_nonneg _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma factorial_bound_eventually_lt {n : ℕ}
    (a x : EuclideanSpace ℝ (Fin n)) {k M : ℝ} (hk : 0 < k) (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      k * M * (∑ i : Fin n, |x i - a i|) *
        ((M * ∑ i : Fin n, |x i - a i|) ^ (s - 1) / ((s - 1).factorial : ℝ)) < ε := by
  set L : ℝ := ∑ i : Fin n, |x i - a i|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rcases hL.eq_or_lt with hL0 | hLpos
  · filter_upwards with s
    rw [← hL0, mul_zero, zero_mul]
    exact hε
  · have hc_pos : 0 < k * M * L := mul_pos (mul_pos hk hM) hLpos
    have hlim : Tendsto (fun s : ℕ ↦ (M * L) ^ (s - 1) / ((s - 1).factorial : ℝ))
        atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial (M * L)).tendsto_atTop_zero.comp
        (tendsto_sub_atTop_nat 1)
    filter_upwards [hlim (gt_mem_nhds (div_pos hε hc_pos))] with s hlt
    calc
      k * M * L * ((M * L) ^ (s - 1) / ((s - 1).factorial : ℝ))
        < k * M * L * (ε / (k * M * L)) := mul_lt_mul_of_pos_left hlt hc_pos
      _ = ε := mul_div_cancel₀ _ hc_pos.ne'

/-- **Corollary 4.6 (`main.tex:800-812`, uniform convergence of Cauchy remainder)**:
if there exist $k > 0$ and $M > 0$ such that for sufficiently large $s$,
$\|\partial^\alpha \hat{f}(c)\| < k M^s$ for all $c \in \mathrm{segment}\,\mathbb{R}\,a\,x$ and
$\alpha : \mathrm{Fin}\,s \to \mathrm{Fin}\,n$, then the Cauchy remainder tends uniformly to
$\hat{0}$ as $s \to \infty$. -/
theorem cor4_6_remainder_tendsto_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {a x : EuclideanSpace ℝ (Fin n)} {k M : ℝ} (hk : 0 < k) (hM : 0 < M)
    (hbound : ∀ᶠ s in atTop, ∀ c ∈ segment ℝ a x, ∀ α : Fin s → Fin n,
      ‖iteratedIntervalPartial s F α c‖ < k * M ^ s) :
    ∀ ε > 0, ∀ᶠ s in atTop, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ c ∈ segment ℝ a x,
      ‖((1 - θ) ^ (s - 1) / ((s - 1).factorial : ℝ)) •
        ∑ α : Fin s → Fin n,
          (∏ r : Fin s, (x (α r) - a (α r))) • iteratedIntervalPartial s F α c‖ < ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hbound,
    factorial_bound_eventually_lt a x hk hM hε] with s hs hbnd hlt θ hθ c hc
  exact lt_of_le_of_lt
    (cor4_6_remainder_cauchy_norm_le hs hθ fun α ↦ (hbnd c hc α).le) hlt

/-- **Corollary 4.6 (`main.tex:800-812`, convergence of the unfactored $((s-1)!)^{-1}$ remainder)**:
under the hypotheses of `cor4_6_remainder_tendsto_zero`, the unfactored remainder expression in
Corollary 4.6 converges uniformly in $c \in \mathrm{segment}\,\mathbb{R}\,a\,x$ to $\hat{0}$ as
$s \to \infty$. -/
theorem cor4_6_unfactored_tendsto_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {a x : EuclideanSpace ℝ (Fin n)} {k M : ℝ} (hk : 0 < k) (hM : 0 < M)
    (hbound : ∀ᶠ s in atTop, ∀ c ∈ segment ℝ a x, ∀ α : Fin s → Fin n,
      ‖iteratedIntervalPartial s F α c‖ < k * M ^ s) :
    ∀ ε > 0, ∀ᶠ s in atTop, ∀ c ∈ segment ℝ a x,
      ‖((s - 1).factorial : ℝ)⁻¹ •
        ∑ α : Fin s → Fin n,
          (∏ r : Fin s, (x (α r) - a (α r))) • iteratedIntervalPartial s F α c‖ < ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hbound,
    factorial_bound_eventually_lt a x hk hM hε] with s hs hbnd hlt c hc
  exact lt_of_le_of_lt
    (cor4_6_remainder_norm_le hs fun α ↦ (hbnd c hc α).le) hlt

private lemma affine_mem_segment_mv {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t • (x - a) ∈ segment ℝ a x :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by
    rw [sub_smul, one_smul, smul_sub]; abel⟩

/-- **Equation (22) (`main.tex:814-818`, gH-difference convergence)**:
under the repaired multivariate Taylor hypotheses on an open set $\Omega \supseteq
\mathrm{segment}\,\mathbb{R}\,a\,x$ with $a_i \le x_i$ and the bound of Corollary 4.6,
$\hat{f}(x) \ominus_{gH} T_{s-1}(\hat{f}; a, x) \to \hat{0}$ as $s \to \infty$. -/
theorem eq22_taylor_markovSub_tendsto {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a x : EuclideanSpace ℝ (Fin n)} {k M : ℝ}
    (hΩ : IsOpen Ω) (hseg : segment ℝ a x ⊆ Ω)
    (hfst : ∀ s : ℕ, ContDiffOn ℝ s (fun y ↦ (F y).fst) Ω)
    (hsnd : ∀ s : ℕ, ContDiffOn ℝ s (fun y ↦ (F y).snd) Ω)
    (hinc : ∀ k : ℕ, ∀ (α : Fin k → Fin n) (i : Fin n),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω)
    (hax : ∀ i : Fin n, a i ≤ x i) (hk : 0 < k) (hM : 0 < M)
    (hbound : ∀ᶠ s in atTop, ∀ c ∈ segment ℝ a x, ∀ α : Fin s → Fin n,
      ‖iteratedIntervalPartial s F α c‖ < k * M ^ s) :
    Tendsto (fun s : ℕ ↦ markovSub (F x) (multiVarTaylorPoly F s a x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hrem := cor4_6_remainder_tendsto_zero hk hM hbound ε hε
  filter_upwards [eventually_ge_atTop 1, hrem] with s hs hrem_s
  have hsub := thm4_5_cauchy_repair hs hΩ hseg (hfst s) (hsnd s)
    (fun j _ α i ↦ hinc j α i) hax
  rw [← norm_eq_dist_zero, norm_eq]
  have hmem_fst : (markovSub (F x) (multiVarTaylorPoly F s a x)).fst ∈
      ((markovSub (F x) (multiVarTaylorPoly F s a x) : NonemptyInterval ℝ) : Set ℝ) :=
    left_mem_Icc.mpr (NonemptyInterval.fst_le_snd _)
  have hmem_snd : (markovSub (F x) (multiVarTaylorPoly F s a x)).snd ∈
      ((markovSub (F x) (multiVarTaylorPoly F s a x) : NonemptyInterval ℝ) : Set ℝ) :=
    right_mem_Icc.mpr (NonemptyInterval.fst_le_snd _)
  obtain ⟨θ₁, hθ₁, hmem₁⟩ := mem_iUnion₂.mp (hsub hmem_fst)
  obtain ⟨θ₂, hθ₂, hmem₂⟩ := mem_iUnion₂.mp (hsub hmem_snd)
  exact max_lt
    (lt_of_le_of_lt (abs_mem_le_norm hmem₁) (hrem_s θ₁ hθ₁ _ (affine_mem_segment_mv hθ₁)))
    (lt_of_le_of_lt (abs_mem_le_norm hmem₂) (hrem_s θ₂ hθ₂ _ (affine_mem_segment_mv hθ₂)))

/-- **Equation (22) (`main.tex:814-818`, multivariate interval Taylor series convergence)**:
under the hypotheses of `eq22_taylor_markovSub_tendsto`, the degree-$(s-1)$ Taylor polynomial
$T_{s-1}(\hat{f}; a, x)$ converges to $\hat{f}(x)$ in `NonemptyInterval ℝ`. -/
theorem eq22_taylor_tendsto {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a x : EuclideanSpace ℝ (Fin n)} {k M : ℝ}
    (hΩ : IsOpen Ω) (hseg : segment ℝ a x ⊆ Ω)
    (hfst : ∀ s : ℕ, ContDiffOn ℝ s (fun y ↦ (F y).fst) Ω)
    (hsnd : ∀ s : ℕ, ContDiffOn ℝ s (fun y ↦ (F y).snd) Ω)
    (hinc : ∀ k : ℕ, ∀ (α : Fin k → Fin n) (i : Fin n),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω)
    (hax : ∀ i : Fin n, a i ≤ x i) (hk : 0 < k) (hM : 0 < M)
    (hbound : ∀ᶠ s in atTop, ∀ c ∈ segment ℝ a x, ∀ α : Fin s → Fin n,
      ‖iteratedIntervalPartial s F α c‖ < k * M ^ s) :
    Tendsto (fun s : ℕ ↦ multiVarTaylorPoly F s a x) atTop (𝓝 (F x)) := by
  have hsub := eq22_taylor_markovSub_tendsto hΩ hseg hfst hsnd hinc hax hk hM hbound
  rw [Metric.tendsto_nhds] at hsub ⊢
  intro ε hε
  filter_upwards [hsub ε hε] with s hs
  rw [dist_comm, ← norm_markovSub, norm_eq_dist_zero]
  exact hs

/-! ### Example 3 (`main.tex:823-886`) -/

/-- First base interval $[-2, 3]$ in Example 3. -/
@[expose] def example3Base₁ : NonemptyInterval ℝ :=
  ⟨(-2, 3), by norm_num⟩

/-- Second base interval $[-1, 2]$ in Example 3. -/
@[expose] def example3Base₂ : NonemptyInterval ℝ :=
  ⟨(-1, 2), by norm_num⟩

/-- Function $\hat{f}(x_1, x_2) = [-2, 3] x_1 e^{[-1, 2] x_2}$ of Example 3. -/
@[expose] noncomputable def example3Fun (x : EuclideanSpace ℝ (Fin 2)) : NonemptyInterval ℝ :=
  ((x 0) • example3Base₁) * intervalExp example3Base₂ (x 1)

theorem example3Fun_def (x : EuclideanSpace ℝ (Fin 2)) :
    example3Fun x = ((x 0) • example3Base₁) * intervalExp example3Base₂ (x 1) := rfl

private lemma mul_sign_split_endpoints {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≤ 0) (ha₂ : 0 ≤ a₂) (hb₀ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    (⟨(a₁, a₂), ha₁.trans ha₂⟩ : NonemptyInterval ℝ) * ⟨(b₁, b₂), hb⟩ =
      ⟨(a₁ * b₂, a₂ * b₂),
        (mul_nonpos_of_nonpos_of_nonneg ha₁ (hb₀.trans hb)).trans
          (mul_nonneg ha₂ (hb₀.trans hb))⟩ := by
  ext
  · simp only [fst_mul_eq]
    have h1 : a₁ * b₂ ≤ a₁ * b₁ := mul_le_mul_of_nonpos_left hb ha₁
    have h2 : a₂ * b₁ ≤ a₂ * b₂ := mul_le_mul_of_nonneg_left hb ha₂
    have h12 : a₁ * b₂ ≤ a₂ * b₁ :=
      (mul_nonpos_of_nonpos_of_nonneg ha₁ (hb₀.trans hb)).trans (mul_nonneg ha₂ hb₀)
    rw [min_eq_right h1, min_eq_left h2, min_eq_left h12]
  · simp only [snd_mul_eq]
    have h1 : a₁ * b₂ ≤ a₁ * b₁ := mul_le_mul_of_nonpos_left hb ha₁
    have h2 : a₂ * b₁ ≤ a₂ * b₂ := mul_le_mul_of_nonneg_left hb ha₂
    have h12 : a₁ * b₁ ≤ a₂ * b₂ :=
      (mul_nonpos_of_nonpos_of_nonneg ha₁ hb₀).trans
        (mul_nonneg ha₂ (hb₀.trans hb))
    rw [max_eq_left h1, max_eq_right h2, max_eq_right h12]

private lemma ex3_left_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t • example3Base₁ = ⟨(-2 * t, 3 * t), by linarith⟩ := by
  rw [smul_of_nonneg ht]
  ext <;> (simp [example3Base₁]; ring)

private lemma ex3_left_nonpos {t : ℝ} (ht : t ≤ 0) :
    t • example3Base₁ = ⟨(3 * t, -2 * t), by linarith⟩ := by
  rw [smul_of_nonpos ht]
  ext <;> (simp [example3Base₁]; ring)

private lemma ex3_exp_nonneg {t : ℝ} (ht : 0 ≤ t) :
    intervalExp example3Base₂ t =
      ⟨(Real.exp (-t), Real.exp (2 * t)), Real.exp_le_exp.mpr (by linarith)⟩ := by
  rw [intervalExp_of_nonneg _ ht]
  ext <;> simp [example3Base₂, mul_comm]

private lemma ex3_exp_nonpos {t : ℝ} (ht : t ≤ 0) :
    intervalExp example3Base₂ t =
      ⟨(Real.exp (2 * t), Real.exp (-t)), Real.exp_le_exp.mpr (by linarith)⟩ := by
  rw [intervalExp_of_nonpos _ ht]
  ext <;> simp [example3Base₂, mul_comm]

/-- **Example 3, Quadrant I ($x_1 \ge 0, x_2 \ge 0$, line 826)**:
$\hat{f}(x_1, x_2) = [-2 x_1 e^{2 x_2}, 3 x_1 e^{2 x_2}]$. -/
theorem example3_quadrant_I {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    example3Fun x =
      ⟨(-2 * x 0 * Real.exp (2 * x 1), 3 * x 0 * Real.exp (2 * x 1)), by
        nlinarith [Real.exp_pos (2 * x 1)]⟩ := by
  rw [example3Fun_def, ex3_left_nonneg hx0, ex3_exp_nonneg hx1]
  exact mul_sign_split_endpoints (by linarith) (by linarith) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (by linarith))

/-- **Example 3, Quadrant II ($x_1 \le 0, x_2 \ge 0$, line 827)**:
$\hat{f}(x_1, x_2) = [3 x_1 e^{2 x_2}, -2 x_1 e^{2 x_2}]$. -/
theorem example3_quadrant_II {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≤ 0) (hx1 : 0 ≤ x 1) :
    example3Fun x =
      ⟨(3 * x 0 * Real.exp (2 * x 1), -2 * x 0 * Real.exp (2 * x 1)), by
        nlinarith [Real.exp_pos (2 * x 1)]⟩ := by
  rw [example3Fun_def, ex3_left_nonpos hx0, ex3_exp_nonneg hx1]
  exact mul_sign_split_endpoints (by linarith) (by linarith) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (by linarith))

/-- **Example 3, Quadrant III ($x_1 \le 0, x_2 \le 0$, line 828)**:
$\hat{f}(x_1, x_2) = [3 x_1 e^{-x_2}, -2 x_1 e^{-x_2}]$. -/
theorem example3_quadrant_III {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≤ 0) (hx1 : x 1 ≤ 0) :
    example3Fun x =
      ⟨(3 * x 0 * Real.exp (-x 1), -2 * x 0 * Real.exp (-x 1)), by
        nlinarith [Real.exp_pos (-x 1)]⟩ := by
  rw [example3Fun_def, ex3_left_nonpos hx0, ex3_exp_nonpos hx1]
  exact mul_sign_split_endpoints (by linarith) (by linarith) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (by linarith))

/-- **Example 3, Quadrant IV ($x_1 \ge 0, x_2 \le 0$, line 829)**:
$\hat{f}(x_1, x_2) = [-2 x_1 e^{-x_2}, 3 x_1 e^{-x_2}]$. -/
theorem example3_quadrant_IV {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : x 1 ≤ 0) :
    example3Fun x =
      ⟨(-2 * x 0 * Real.exp (-x 1), 3 * x 0 * Real.exp (-x 1)), by
        nlinarith [Real.exp_pos (-x 1)]⟩ := by
  rw [example3Fun_def, ex3_left_nonneg hx0, ex3_exp_nonpos hx1]
  exact mul_sign_split_endpoints (by linarith) (by linarith) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (by linarith))

private def ex3Count0 : (k : ℕ) → (Fin k → Fin 2) → ℕ
  | 0, _ => 0
  | k + 1, α => (if α 0 = 0 then 1 else 0) + ex3Count0 k (Fin.tail α)

private def ex3Count1 : (k : ℕ) → (Fin k → Fin 2) → ℕ
  | 0, _ => 0
  | k + 1, α => (if α 0 = 1 then 1 else 0) + ex3Count1 k (Fin.tail α)

private lemma ex3Count0_eq_card {k : ℕ} (α : Fin k → Fin 2) :
    ex3Count0 k α = (Finset.univ.filter fun r : Fin k ↦ α r = 0).card := by
  induction k with
  | zero => simp [ex3Count0]
  | succ k ih =>
    rw [Finset.card_filter, Fin.sum_univ_succ, ex3Count0, ih (Fin.tail α), Finset.card_filter]
    rfl

private lemma ex3Count1_eq_card {k : ℕ} (α : Fin k → Fin 2) :
    ex3Count1 k α = (Finset.univ.filter fun r : Fin k ↦ α r = 1).card := by
  induction k with
  | zero => simp [ex3Count1]
  | succ k ih =>
    rw [Finset.card_filter, Fin.sum_univ_succ, ex3Count1, ih (Fin.tail α), Finset.card_filter]
    rfl

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma ex3Count_add {k : ℕ} (α : Fin k → Fin 2) :
    ex3Count0 k α + ex3Count1 k α = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ex3Count0, ex3Count1]
    rcases fin_two_eq_zero_or_one (α 0) with h0 | h1
    · have := ih (Fin.tail α); simp [h0]; omega
    · have := ih (Fin.tail α); simp [h1]; omega

private noncomputable def ex3Factor (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (k : ℕ) (α : Fin k → Fin 2) : ℝ :=
  if ex3Count0 k α = 0 then c * (2 : ℝ) ^ (ex3Count1 k α) * y 0 * Real.exp (2 * y 1)
  else if ex3Count0 k α = 1 then c * (2 : ℝ) ^ (ex3Count1 k α) * Real.exp (2 * y 1)
  else 0

private lemma ex3Factor_le {y : EuclideanSpace ℝ (Fin 2)} (hy0 : 0 ≤ y 0) (k : ℕ)
    (α : Fin k → Fin 2) :
    ex3Factor y (-2) k α ≤ ex3Factor y 3 k α := by
  simp only [ex3Factor]
  split_ifs
  · have hnn : 0 ≤ (2 : ℝ) ^ ex3Count1 k α * (y 0 * Real.exp (2 * y 1)) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (by norm_num : (-2 : ℝ) ≤ 3) hnn
  · have hnn : 0 ≤ (2 : ℝ) ^ ex3Count1 k α * Real.exp (2 * y 1) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (by norm_num : (-2 : ℝ) ≤ 3) hnn
  · exact le_rfl

private lemma hasDerivAt_ex3Factor_coordShift (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (k : ℕ) (α : Fin (k + 1) → Fin 2) :
    HasDerivAt
      (fun t : ℝ ↦ ex3Factor (coordShift y (α 0) t) c k (Fin.tail α))
      (ex3Factor y c (k + 1) α) 0 := by
  let β := Fin.tail α
  rcases fin_two_eq_zero_or_one (α 0) with h0 | h1
  · have hc0 : ex3Count0 (k + 1) α = 1 + ex3Count0 k β := by simp [ex3Count0, h0, β]
    have hc1 : ex3Count1 (k + 1) α = ex3Count1 k β := by simp [ex3Count1, h0, β]
    by_cases hk0 : ex3Count0 k β = 0
    · have hfn : (fun t : ℝ ↦ ex3Factor (coordShift y (α 0) t) c k β) =
          fun t ↦ c * (2 : ℝ) ^ (ex3Count1 k β) * (y 0 + t) * Real.exp (2 * y 1) := by
        ext t
        simp [ex3Factor, hk0, h0]
      have hd : HasDerivAt
          (fun t : ℝ ↦ c * (2 : ℝ) ^ (ex3Count1 k β) * (y 0 + t) * Real.exp (2 * y 1))
          (c * (2 : ℝ) ^ (ex3Count1 k β) * Real.exp (2 * y 1)) 0 := by
        have hlin := ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).const_mul
          (c * (2 : ℝ) ^ (ex3Count1 k β))
        simpa using (hlin.mul_const (Real.exp (2 * y 1))).congr_deriv (by ring)
      rw [hfn, ex3Factor]
      have hne0 : ex3Count0 (k + 1) α ≠ 0 := by omega
      have heq1 : ex3Count0 (k + 1) α = 1 := by omega
      simpa [hne0, heq1, hc1] using hd
    · by_cases hk1 : ex3Count0 k β = 1
      · have hfn : (fun t : ℝ ↦ ex3Factor (coordShift y (α 0) t) c k β) =
            fun _ ↦ c * (2 : ℝ) ^ (ex3Count1 k β) * Real.exp (2 * y 1) := by
          ext t
          simp [ex3Factor, hk1, h0]
        have hne0 : ex3Count0 (k + 1) α ≠ 0 := by omega
        have hne1 : ex3Count0 (k + 1) α ≠ 1 := by omega
        rw [hfn, ex3Factor]
        simp only [hne0, ↓reduceIte, hne1]
        exact hasDerivAt_const 0 _
      · have hfn : (fun t : ℝ ↦ ex3Factor (coordShift y (α 0) t) c k β) = fun _ ↦ 0 := by
          ext t; simp [ex3Factor, hk0, hk1]
        have hne0 : ex3Count0 (k + 1) α ≠ 0 := by omega
        have hne1 : ex3Count0 (k + 1) α ≠ 1 := by omega
        rw [hfn, ex3Factor]
        simp only [hne0, ↓reduceIte, hne1]
        exact hasDerivAt_const 0 0
  · have hc0 : ex3Count0 (k + 1) α = ex3Count0 k β := by simp [ex3Count0, h1, β]
    have hc1 : ex3Count1 (k + 1) α = ex3Count1 k β + 1 := by
      simp [ex3Count1, h1, β, Nat.add_comm]
    by_cases hk0 : ex3Count0 k β = 0
    · have hfn : (fun t : ℝ ↦ ex3Factor (coordShift y (α 0) t) c k β) =
          fun t ↦ c * (2 : ℝ) ^ (ex3Count1 k β) * y 0 * Real.exp (2 * (y 1 + t)) := by
        ext t
        simp [ex3Factor, hk0, h1]
      have hd : HasDerivAt
          (fun t : ℝ ↦ c * (2 : ℝ) ^ (ex3Count1 k β) * y 0 * Real.exp (2 * (y 1 + t)))
          (c * (2 : ℝ) ^ (ex3Count1 k β + 1) * y 0 * Real.exp (2 * y 1)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (y 1 + t)) 2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).const_mul (2 : ℝ)
        refine ((hlin.exp.const_mul (c * (2 : ℝ) ^ (ex3Count1 k β) * y 0)).congr_deriv ?_)
        rw [pow_succ]; ring
      rw [hfn, ex3Factor]
      have heq0 : ex3Count0 (k + 1) α = 0 := by omega
      simpa [heq0, hc1] using hd
    · by_cases hk1 : ex3Count0 k β = 1
      · have hfn : (fun t : ℝ ↦ ex3Factor (coordShift y (α 0) t) c k β) =
            fun t ↦ c * (2 : ℝ) ^ (ex3Count1 k β) * Real.exp (2 * (y 1 + t)) := by
          ext t
          simp [ex3Factor, hk1, h1]
        have hd : HasDerivAt
            (fun t : ℝ ↦ c * (2 : ℝ) ^ (ex3Count1 k β) * Real.exp (2 * (y 1 + t)))
            (c * (2 : ℝ) ^ (ex3Count1 k β + 1) * Real.exp (2 * y 1)) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (y 1 + t)) 2 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).const_mul (2 : ℝ)
          refine ((hlin.exp.const_mul (c * (2 : ℝ) ^ (ex3Count1 k β))).congr_deriv ?_)
          rw [pow_succ]; ring
        rw [hfn, ex3Factor]
        have hne0 : ex3Count0 (k + 1) α ≠ 0 := by omega
        have heq1 : ex3Count0 (k + 1) α = 1 := by omega
        simpa [hne0, heq1, hc1] using hd
      · have hfn : (fun t : ℝ ↦ ex3Factor (coordShift y (α 0) t) c k β) = fun _ ↦ 0 := by
          ext t; simp [ex3Factor, hk0, hk1]
        have hne0 : ex3Count0 (k + 1) α ≠ 0 := by omega
        have hne1 : ex3Count0 (k + 1) α ≠ 1 := by omega
        rw [hfn, ex3Factor]
        simp only [hne0, ↓reduceIte, hne1]
        exact hasDerivAt_const 0 0

private lemma example3_iteratedIntervalPartial_eq_factor (k : ℕ) (α : Fin k → Fin 2)
    {y : EuclideanSpace ℝ (Fin 2)} (hy0 : 0 < y 0) (hy1 : 0 < y 1) :
    iteratedIntervalPartial k example3Fun α y =
      ⟨(ex3Factor y (-2) k α, ex3Factor y 3 k α), ex3Factor_le hy0.le k α⟩ := by
  induction k generalizing y with
  | zero =>
    rw [iteratedIntervalPartial_zero, example3_quadrant_I hy0.le hy1.le]
    have hc0 : ex3Count0 0 α = 0 := rfl
    have hc1 : ex3Count1 0 α = 0 := rfl
    ext <;> simp [ex3Factor, hc0, hc1]
  | succ k ih =>
    let Q₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1}
    have hQ₁ : IsOpen Q₁ :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have hcont : Continuous (fun t : ℝ ↦ coordShift y (α 0) t) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnh : ∀ᶠ t : ℝ in 𝓝 0, coordShift y (α 0) t ∈ Q₁ :=
      (hcont.tendsto' 0 y (coordShift_zero y _)) (hQ₁.mem_nhds ⟨hy0, hy1⟩)
    have hd1 : HasDerivAt
        (fun t : ℝ ↦
          (iteratedIntervalPartial k example3Fun (Fin.tail α) (coordShift y (α 0) t)).fst)
        (ex3Factor y (-2) (k + 1) α) 0 := by
      refine (hasDerivAt_ex3Factor_coordShift y (-2) k α).congr_of_eventuallyEq ?_
      filter_upwards [hnh] with t ht
      rw [ih (Fin.tail α) ht.1 ht.2]
    have hd2 : HasDerivAt
        (fun t : ℝ ↦
          (iteratedIntervalPartial k example3Fun (Fin.tail α) (coordShift y (α 0) t)).snd)
        (ex3Factor y 3 (k + 1) α) 0 := by
      refine (hasDerivAt_ex3Factor_coordShift y 3 k α).congr_of_eventuallyEq ?_
      filter_upwards [hnh] with t ht
      rw [ih (Fin.tail α) ht.1 ht.2]
    rw [iteratedIntervalPartial_succ, thm3_1_part1_eq hd1 hd2,
      unordered_of_le (ex3Factor_le hy0.le (k + 1) α)]

/-- Exact higher-order partial gH-derivatives of `example3Fun` on the open first quadrant
$\{y \in \mathbb{R}^2 \mid 0 < y_1 \land 0 < y_2\}$. -/
theorem example3_iteratedIntervalPartial_quadrant_I (k : ℕ) (α : Fin k → Fin 2)
    {y : EuclideanSpace ℝ (Fin 2)} (hy0 : 0 < y 0) (hy1 : 0 < y 1) :
    let c0 := (Finset.univ.filter fun r : Fin k ↦ α r = 0).card
    let c1 := (Finset.univ.filter fun r : Fin k ↦ α r = 1).card
    iteratedIntervalPartial k example3Fun α y =
      if c0 = 0 then
        ⟨(-2 * (2 : ℝ) ^ c1 * y 0 * Real.exp (2 * y 1),
          3 * (2 : ℝ) ^ c1 * y 0 * Real.exp (2 * y 1)), by
            have hnn : 0 ≤ (2 : ℝ) ^ c1 * (y 0 * Real.exp (2 * y 1)) := by positivity
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right (by norm_num : (-2 : ℝ) ≤ 3) hnn⟩
      else if c0 = 1 then
        ⟨(-2 * (2 : ℝ) ^ c1 * Real.exp (2 * y 1),
          3 * (2 : ℝ) ^ c1 * Real.exp (2 * y 1)), by
            have hnn : 0 ≤ (2 : ℝ) ^ c1 * Real.exp (2 * y 1) := by positivity
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right (by norm_num : (-2 : ℝ) ≤ 3) hnn⟩
      else 0 := by
  dsimp only
  rw [example3_iteratedIntervalPartial_eq_factor k α hy0 hy1]
  have hc0 : ex3Count0 k α = (Finset.univ.filter fun r : Fin k ↦ α r = 0).card :=
    ex3Count0_eq_card α
  have hc1 : ex3Count1 k α = (Finset.univ.filter fun r : Fin k ↦ α r = 1).card :=
    ex3Count1_eq_card α
  split_ifs with h0 h1
  · ext <;> simp [ex3Factor, hc0, hc1, h0]
  · ext <;> simp [ex3Factor, hc0, hc1, h1]
  · ext <;> simp [ex3Factor, hc0, h0, h1]

/-- **Example 3 (`main.tex:836-837`, items (i)–(ii) and all higher orders)**:
on the open first quadrant $\{y \in \mathbb{R}^2 \mid 0 < y_1 \land 0 < y_2\}$, $\hat{f}$ and
every iterated partial gH-derivative $\partial^\alpha \hat{f}$ of every order are componentwise
$\mu$-increasing wrt both $x_1$ and $x_2$. -/
theorem example3_mu_increasing_first_quadrant :
    let Q₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0 ∧ 0 < y 1}
    (∀ k : ℕ, ∀ (α : Fin k → Fin 2) (i : Fin 2),
      IsCompMuIncreasingOn (iteratedIntervalPartial k example3Fun α) i Q₁) ∧
    (IsCompMuIncreasingOn example3Fun 0 Q₁ ∧ IsCompMuIncreasingOn example3Fun 1 Q₁) ∧
    (IsCompMuIncreasingOn (intervalPartialDeriv example3Fun 0) 1 Q₁ ∧
      IsCompMuIncreasingOn (intervalPartialDeriv example3Fun 1) 0 Q₁ ∧
      IsCompMuIncreasingOn (intervalPartialDeriv example3Fun 1) 1 Q₁) := by
  intro Q₁
  have hall : ∀ k : ℕ, ∀ (α : Fin k → Fin 2) (i : Fin 2),
      IsCompMuIncreasingOn (iteratedIntervalPartial k example3Fun α) i Q₁ := by
    intro k α i
    rw [isCompMuIncreasingOn_iff]
    intro y h hy hyh hh
    rw [example3_iteratedIntervalPartial_eq_factor k α hy.1 hy.2,
      example3_iteratedIntervalPartial_eq_factor k α hyh.1 hyh.2]
    simp only [intervalSpread_def, ex3Factor]
    have hyh0 : y 0 ≤ coordShift y i h 0 := by
      fin_cases i
      · simp [coordShift_apply_same, hh.le]
      · simp
    have hyh1 : y 1 ≤ coordShift y i h 1 := by
      fin_cases i
      · simp
      · simp [coordShift_apply_same, hh.le]
    have hexp : Real.exp (2 * y 1) ≤ Real.exp (2 * coordShift y i h 1) :=
      Real.exp_le_exp.mpr (by linarith)
    split_ifs
    · have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ ex3Count1 k α := by positivity
      have hmul : y 0 * Real.exp (2 * y 1) ≤
          coordShift y i h 0 * Real.exp (2 * coordShift y i h 1) :=
        mul_le_mul hyh0 hexp (Real.exp_pos _).le hyh.1.le
      have hsub : 0 ≤ (coordShift y i h 0 * Real.exp (2 * coordShift y i h 1) -
          y 0 * Real.exp (2 * y 1)) := sub_nonneg.mpr hmul
      have hprod := mul_le_mul_of_nonneg_left (mul_nonneg h2p hsub) (by norm_num : (0 : ℝ) ≤ 5)
      linarith
    · have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ ex3Count1 k α := by positivity
      have hsub : 0 ≤ Real.exp (2 * coordShift y i h 1) - Real.exp (2 * y 1) :=
        sub_nonneg.mpr hexp
      have hprod := mul_le_mul_of_nonneg_left (mul_nonneg h2p hsub) (by norm_num : (0 : ℝ) ≤ 5)
      linarith
    · exact le_rfl
  refine ⟨hall, ⟨hall 0 ![] 0, hall 0 ![] 1⟩, ?_, ?_, ?_⟩
  · rw [isCompMuIncreasingOn_iff]
    intro y h hy hyh hh
    exact (isCompMuIncreasingOn_iff _ _ _).mp (hall 1 ![0] 1) hy hyh hh
  · rw [isCompMuIncreasingOn_iff]
    intro y h hy hyh hh
    exact (isCompMuIncreasingOn_iff _ _ _).mp (hall 1 ![1] 0) hy hyh hh
  · rw [isCompMuIncreasingOn_iff]
    intro y h hy hyh hh
    exact (isCompMuIncreasingOn_iff _ _ _).mp (hall 1 ![1] 1) hy hyh hh

private lemma two_smul_half_cancel (a : NonemptyInterval ℝ) :
    ((2 : ℝ)⁻¹) • (a + a) = a := by
  have h2 : a + a = (2 : ℝ) • a := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num,
      add_smul_of_mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 * 1) a, one_smul]
  rw [h2, ← mul_smul_real]
  norm_num

/-- **Example 3 (`main.tex:840-843`, explicit quadratic Taylor polynomial at $a = (2, 2)$)**:
$$T_2(\hat{f}; (2, 2), x) = [-4 e^4, 6 e^4] \oplus \bigl\{(x_1 - 2)[-2 e^4, 3 e^4] \oplus
(x_2 - 2)[-8 e^4, 12 e^4]\bigr\} \oplus \bigl\{(x_1 - 2)(x_2 - 2)[-4 e^4, 6 e^4] \oplus
\tfrac{(x_2 - 2)^2}{2}[-16 e^4, 24 e^4]\bigr\}.$$ -/
theorem example3_quadratic_taylor_at_two (x : EuclideanSpace ℝ (Fin 2)) :
    multiVarTaylorPoly example3Fun 3 !₂[(2 : ℝ), 2] x =
      ⟨(-4 * Real.exp 4, 6 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ +
        ((x 0 - 2) • ⟨(-2 * Real.exp 4, 3 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ +
          (x 1 - 2) • ⟨(-8 * Real.exp 4, 12 * Real.exp 4), by linarith [Real.exp_pos 4]⟩) +
        (((x 0 - 2) * (x 1 - 2)) •
            ⟨(-4 * Real.exp 4, 6 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ +
          ((x 1 - 2) ^ 2 / 2) •
            ⟨(-16 * Real.exp 4, 24 * Real.exp 4), by linarith [Real.exp_pos 4]⟩) := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
  have ha0_eq : a 0 = 2 := rfl
  have ha1_eq : a 1 = 2 := rfl
  have ha0 : (0 : ℝ) < a 0 := by rw [ha0_eq]; norm_num
  have ha1 : (0 : ℝ) < a 1 := by rw [ha1_eq]; norm_num
  have h0 : example3Fun a =
      ⟨(-4 * Real.exp 4, 6 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ := by
    rw [example3_quadrant_I ha0.le ha1.le]
    ext <;> (dsimp only; rw [ha0_eq, ha1_eq]; norm_num)
  have h10 : iteratedIntervalPartial 1 example3Fun ![0] a =
      ⟨(-2 * Real.exp 4, 3 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ := by
    rw [example3_iteratedIntervalPartial_eq_factor 1 ![0] ha0 ha1]
    have hc0 : ex3Count0 1 ![0] = 1 := by decide
    have hc1 : ex3Count1 1 ![0] = 0 := by decide
    ext <;> (dsimp only [ex3Factor]; simp only [hc0, hc1, ha1_eq]; norm_num)
  have h11 : iteratedIntervalPartial 1 example3Fun ![1] a =
      ⟨(-8 * Real.exp 4, 12 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ := by
    rw [example3_iteratedIntervalPartial_eq_factor 1 ![1] ha0 ha1]
    have hc0 : ex3Count0 1 ![1] = 0 := by decide
    have hc1 : ex3Count1 1 ![1] = 1 := by decide
    ext <;> (dsimp only [ex3Factor]; simp only [hc0, hc1, ha0_eq, ha1_eq]; norm_num)
  have h200 : iteratedIntervalPartial 2 example3Fun ![0, 0] a = 0 := by
    rw [example3_iteratedIntervalPartial_eq_factor 2 ![0, 0] ha0 ha1]
    have hc0 : ex3Count0 2 ![0, 0] = 2 := by decide
    ext <;> (dsimp only [ex3Factor]; simp [hc0])
  have h201 : iteratedIntervalPartial 2 example3Fun ![0, 1] a =
      ⟨(-4 * Real.exp 4, 6 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ := by
    rw [example3_iteratedIntervalPartial_eq_factor 2 ![0, 1] ha0 ha1]
    have hc0 : ex3Count0 2 ![0, 1] = 1 := by decide
    have hc1 : ex3Count1 2 ![0, 1] = 1 := by decide
    ext <;> (dsimp only [ex3Factor]; simp only [hc0, hc1, ha1_eq]; norm_num)
  have h210 : iteratedIntervalPartial 2 example3Fun ![1, 0] a =
      ⟨(-4 * Real.exp 4, 6 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ := by
    rw [example3_iteratedIntervalPartial_eq_factor 2 ![1, 0] ha0 ha1]
    have hc0 : ex3Count0 2 ![1, 0] = 1 := by decide
    have hc1 : ex3Count1 2 ![1, 0] = 1 := by decide
    ext <;> (dsimp only [ex3Factor]; simp only [hc0, hc1, ha1_eq]; norm_num)
  have h211 : iteratedIntervalPartial 2 example3Fun ![1, 1] a =
      ⟨(-16 * Real.exp 4, 24 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ := by
    rw [example3_iteratedIntervalPartial_eq_factor 2 ![1, 1] ha0 ha1]
    have hc0 : ex3Count0 2 ![1, 1] = 0 := by decide
    have hc1 : ex3Count1 2 ![1, 1] = 2 := by decide
    ext <;> (dsimp only [ex3Factor]; simp only [hc0, hc1, ha0_eq, ha1_eq]; norm_num)
  have ht1 : multiVarTaylorTerm example3Fun 1 a x =
      (x 0 - 2) • ⟨(-2 * Real.exp 4, 3 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ +
        (x 1 - 2) • ⟨(-8 * Real.exp 4, 12 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ := by
    rw [multiVarTaylorTerm_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    let e1 : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
    rw [Fintype.sum_equiv e1 _ (fun i : Fin 2 ↦ (x i - a i) •
        iteratedIntervalPartial 1 example3Fun ![i] a) fun α ↦ by
      have hα : α = ![α 0] := by ext r; fin_cases r; rfl
      rw [hα, Fin.prod_univ_one]; rfl]
    rw [Fin.sum_univ_two, h10, h11, ha0_eq, ha1_eq]
  have ht2 : multiVarTaylorTerm example3Fun 2 a x =
      ((x 0 - 2) * (x 1 - 2)) •
          ⟨(-4 * Real.exp 4, 6 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ +
        ((x 1 - 2) ^ 2 / 2) •
          ⟨(-16 * Real.exp 4, 24 * Real.exp 4), by linarith [Real.exp_pos 4]⟩ := by
    rw [multiVarTaylorTerm_def, Nat.factorial_two, Nat.cast_ofNat]
    let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun g ↦ (g 0, g 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e2 _ (fun p : Fin 2 × Fin 2 ↦
        ((x p.1 - a p.1) * (x p.2 - a p.2)) •
          iteratedIntervalPartial 2 example3Fun ![p.1, p.2] a) fun α ↦ by
      have hα : α = ![α 0, α 1] := by ext i; fin_cases i <;> rfl
      rw [hα, Fin.prod_univ_two]; rfl]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [h200, h201, h210, h211, NonemptyInterval.smul_zero, zero_add, ← add_assoc]
    rw [smul_add_real, mul_comm (x 1 - a 1) (x 0 - a 0), two_smul_half_cancel,
      ← mul_smul_real, mul_comm ((2 : ℝ)⁻¹), ← sq, div_eq_mul_inv, ha0_eq, ha1_eq]
  rw [multiVarTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, multiVarTaylorTerm_zero]
  change example3Fun a + multiVarTaylorTerm example3Fun 1 a x +
    multiVarTaylorTerm example3Fun 2 a x = _
  rw [h0, ht1, ht2]

/-- **Example 3 (`main.tex:844-886`, Taylor series convergence on $[2, \infty)^2$)**:
for $x_1 \ge 2, x_2 \ge 2$, the multivariate interval Taylor polynomials of `example3Fun` about
$(2, 2)$ converge to $\hat{f}(x_1, x_2)$. -/
theorem example3_taylor_tendsto {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 2 ≤ x 0) (hx1 : 2 ≤ x 1) :
    Tendsto (fun s : ℕ ↦ multiVarTaylorPoly example3Fun s !₂[(2 : ℝ), 2] x)
      atTop (𝓝 (example3Fun x)) := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
  let Q₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0 ∧ 0 < y 1}
  have hQ₁_open : IsOpen Q₁ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hQ₁_conv : Convex ℝ Q₁ := by
    intro y hy z hz u v hu hv huv
    refine ⟨?_, ?_⟩
    · calc
        0 < min (y 0) (z 0) := lt_min hy.1 hz.1
        _ = (u + v) * min (y 0) (z 0) := by rw [huv, one_mul]
        _ = u * min (y 0) (z 0) + v * min (y 0) (z 0) := add_mul _ _ _
        _ ≤ u * y 0 + v * z 0 := add_le_add
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
    · calc
        0 < min (y 1) (z 1) := lt_min hy.2 hz.2
        _ = (u + v) * min (y 1) (z 1) := by rw [huv, one_mul]
        _ = u * min (y 1) (z 1) + v * min (y 1) (z 1) := add_mul _ _ _
        _ ≤ u * y 1 + v * z 1 := add_le_add
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
  have ha_mem : a ∈ Q₁ := by simp [Q₁, a]
  have hx_mem : x ∈ Q₁ := ⟨by linarith, by linarith⟩
  have hseg : segment ℝ a x ⊆ Q₁ := hQ₁_conv.segment_subset ha_mem hx_mem
  have hfst : ∀ s : ℕ, ContDiffOn ℝ s (fun y ↦ (example3Fun y).fst) Q₁ := by
    intro s
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (s : WithTop ℕ∞))
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (s : WithTop ℕ∞))
    have hexp : ContDiff ℝ s (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * y 1)) :=
      Real.contDiff_exp.comp (contDiff_const.mul hp1)
    have hcd : ContDiff ℝ s (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -2 * y 0 * Real.exp (2 * y 1)) :=
      ((contDiff_const.mul hp0).mul hexp)
    exact hcd.contDiffOn.congr fun y hy ↦ by
      rw [example3_quadrant_I hy.1.le hy.2.le]
  have hsnd : ∀ s : ℕ, ContDiffOn ℝ s (fun y ↦ (example3Fun y).snd) Q₁ := by
    intro s
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (s : WithTop ℕ∞))
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (s : WithTop ℕ∞))
    have hexp : ContDiff ℝ s (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * y 1)) :=
      Real.contDiff_exp.comp (contDiff_const.mul hp1)
    have hcd : ContDiff ℝ s (fun y : EuclideanSpace ℝ (Fin 2) ↦
        3 * y 0 * Real.exp (2 * y 1)) :=
      ((contDiff_const.mul hp0).mul hexp)
    exact hcd.contDiffOn.congr fun y hy ↦ by
      rw [example3_quadrant_I hy.1.le hy.2.le]
  let K : ℝ := 3 * (x 0 + 1) * Real.exp (2 * x 1) + 1
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hx0p : 0 ≤ x 0 := by linarith
    positivity
  refine eq22_taylor_tendsto hQ₁_open hseg hfst hsnd example3_mu_increasing_first_quadrant.1
    (fun i ↦ by fin_cases i <;> [exact hx0; exact hx1]) (k := K) (M := 2)
    hK_pos (by norm_num) ?_
  filter_upwards with s c hc α
  have hc0_pos : 0 < c 0 := (hseg hc).1
  have hc1_pos : 0 < c 1 := (hseg hc).2
  obtain ⟨u, v, hu, hv, huv, hceq⟩ := hc
  have hc0_le : c 0 ≤ x 0 := by
    have : c 0 = u * 2 + v * x 0 := by
      rw [← hceq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hc1_le : c 1 ≤ x 1 := by
    have : c 1 = u * 2 + v * x 1 := by
      rw [← hceq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hexp_le : Real.exp (2 * c 1) ≤ Real.exp (2 * x 1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_le : (2 : ℝ) ^ ex3Count1 s α ≤ 2 ^ s := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have := ex3Count_add α
    omega
  rw [example3_iteratedIntervalPartial_eq_factor s α hc0_pos hc1_pos, norm_eq]
  have hbd : ∀ d : ℝ, |d| ≤ 3 → |ex3Factor c d s α| < K * 2 ^ s := by
    intro d hd
    simp only [ex3Factor]
    split_ifs
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ _),
        abs_of_pos hc0_pos, abs_of_pos (Real.exp_pos _)]
      have hm1 : |d| * (2 : ℝ) ^ ex3Count1 s α * c 0 * Real.exp (2 * c 1) ≤
          3 * 2 ^ s * x 0 * Real.exp (2 * x 1) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hd hpow_le (by positivity) (by norm_num))
          hc0_le hc0_pos.le (by positivity)) hexp_le (Real.exp_pos _).le (by positivity)
      have hK_lt : 3 * 2 ^ s * x 0 * Real.exp (2 * x 1) < K * 2 ^ s := by
        dsimp only [K]
        have hpos : 0 < 3 * Real.exp (2 * x 1) + 1 := by positivity
        have hlt : 3 * x 0 * Real.exp (2 * x 1) < 3 * (x 0 + 1) * Real.exp (2 * x 1) + 1 := by
          linarith
        calc 3 * 2 ^ s * x 0 * Real.exp (2 * x 1)
            = (3 * x 0 * Real.exp (2 * x 1)) * 2 ^ s := by ring
          _ < (3 * (x 0 + 1) * Real.exp (2 * x 1) + 1) * 2 ^ s :=
              mul_lt_mul_of_pos_right hlt (by positivity)
      exact lt_of_le_of_lt hm1 hK_lt
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ _),
        abs_of_pos (Real.exp_pos _)]
      have hm1 : |d| * (2 : ℝ) ^ ex3Count1 s α * Real.exp (2 * c 1) ≤
          3 * 2 ^ s * Real.exp (2 * x 1) := by
        exact mul_le_mul (mul_le_mul hd hpow_le (by positivity) (by norm_num))
          hexp_le (Real.exp_pos _).le (by positivity)
      have hK_lt : 3 * 2 ^ s * Real.exp (2 * x 1) < K * 2 ^ s := by
        dsimp only [K]
        have hx0p : 0 ≤ x 0 := by linarith
        have hterm : 0 ≤ 3 * x 0 * Real.exp (2 * x 1) := by positivity
        have hlt : 3 * Real.exp (2 * x 1) < 3 * (x 0 + 1) * Real.exp (2 * x 1) + 1 := by
          linarith
        calc 3 * 2 ^ s * Real.exp (2 * x 1)
            = (3 * Real.exp (2 * x 1)) * 2 ^ s := by ring
          _ < (3 * (x 0 + 1) * Real.exp (2 * x 1) + 1) * 2 ^ s :=
              mul_lt_mul_of_pos_right hlt (by positivity)
      exact lt_of_le_of_lt hm1 hK_lt
    · rw [abs_zero]
      positivity
  exact max_lt (hbd (-2) (by norm_num)) (hbd 3 (by norm_num))

end Papers.arxiv_1902_10561
