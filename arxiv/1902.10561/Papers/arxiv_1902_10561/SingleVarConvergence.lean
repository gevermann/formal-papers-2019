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
public import Papers.arxiv_1902_10561.SingleVarExpansion
public import Papers.arxiv_1902_10561.SingleVarTaylor
public import PaperLib.Analysis.IntervalCalculus.MarkovDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Variable Taylor Convergence, Corollary 4.4, Equation (18), and Example 2

This module formalizes Corollary 4.4, Equation (18), and
Example 2 of Section 4.1 of Priyanka Roy and Geetanjali Panda, *"Expansion of
Generalized Hukuhara Differentiable Interval Valued Function"*, `arXiv:1902.10561` (`main.tex`,
lines 722–762).

## Main declarations

* `cor4_4_remainder_norm_le`, `cor4_4_remainder_tendsto_zero`: Corollary 4.4,
  pointwise interval-norm bound and uniform vanishing of the Cauchy remainder.
* `eq18_taylor_markovSub_tendsto`, `eq18_taylor_tendsto`: Equation (18),
  convergence of $\hat{f}(x) \ominus_{gH} \sum_{j=0}^{n-1} \frac{(x-a)^j}{j!} \hat{f}^{(j)}(a)$
  to $\hat{0}$ and convergence of the interval Taylor series to $\hat{f}(x)$.
* `example2Base`, `example2Fun`, `example2_piecewise`, `example2_endpoints_le`,
  `example2_iteratedMarkovDeriv_Ioi`, `example2_hasIteratedMarkovDerivOn_Ioi`,
  `example2_isMuIncreasing1D_Ioi`, `example2_taylor_inclusion_n3`, `example2_taylor_tendsto`:
  Example 2, the expansion and convergence of $\hat{f}(x) = e^{[-1, 2] x}$ about
  $a = 1$.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`, lines 722–762):
  * Corollary 4.4 (`main.tex:722-739`) -> `cor4_4_remainder_norm_le`,
    `cor4_4_remainder_tendsto_zero`
  * Eq. (18) (`main.tex:746-748`) -> `eq18_taylor_markovSub_tendsto`, `eq18_taylor_tendsto`
  * Example 2 (`main.tex:749-762`) -> `example2Base`, `example2Fun`, `example2_piecewise`,
    `example2_endpoints_le`, `example2_iteratedMarkovDeriv_Ioi`,
    `example2_hasIteratedMarkovDerivOn_Ioi`, `example2_isMuIncreasing1D_Ioi`,
    `example2_taylor_inclusion_n3`, `example2_taylor_tendsto`

## Formalization Notes

See `README.md#formalization-notes` for Theorem 4.3 underlying Corollary 4.4 and Eq. (18).
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

/-! ### Corollary 4.4 and Equation (18) (`main.tex:722-748`) -/

/-- **Corollary 4.4 (`main.tex:722-739`, pointwise norm bound)**:
if $\|\hat{f}^{(n)}(\xi)\| \le k M^n$ on $[a, x]$ (for $a \le x$), then every element of the
Cauchy remainder term at $\theta \in [0, 1]$ has interval norm bounded by
$k M |x - a| \frac{(M |x - a|)^{n-1}}{(n-1)!}$. -/
theorem cor4_4_remainder_norm_le {f : ℝ → NonemptyInterval ℝ} {a x k M : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hax : a ≤ x)
    (hbound : ∀ ξ ∈ Icc a x, ‖iteratedMarkovDeriv n f ξ‖ ≤ k * M ^ n)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖((x - a) ^ n * (1 - θ) ^ (n - 1) / ((n - 1).factorial : ℝ)) •
        iteratedMarkovDeriv n f (a + θ * (x - a))‖ ≤
      k * M * |x - a| * ((M * |x - a|) ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
  have hξ : a + θ * (x - a) ∈ Icc a x := ⟨by nlinarith [hθ.1, hax], by nlinarith [hθ.2, hax]⟩
  have h1θ : |(1 - θ) ^ (n - 1)| ≤ 1 := by
    rw [abs_pow, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
    exact pow_le_one₀ (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
  have hnorm_fn : ‖iteratedMarkovDeriv n f (a + θ * (x - a))‖ ≤ k * M ^ n := hbound _ hξ
  rw [norm_smul, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have hpow : M ^ n * |x - a| ^ n = M * |x - a| * (M * |x - a|) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [Nat.succ_sub_one, pow_succ', mul_pow]; ring
  calc
    (|x - a| ^ n * |(1 - θ) ^ (n - 1)| / ((n - 1).factorial : ℝ)) *
        ‖iteratedMarkovDeriv n f (a + θ * (x - a))‖
      ≤ (|x - a| ^ n * 1 / ((n - 1).factorial : ℝ)) * (k * M ^ n) := by
          refine mul_le_mul ?_ hnorm_fn (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1θ (pow_nonneg (abs_nonneg _) _)) (Nat.cast_nonneg _)
    _ = k * (M ^ n * |x - a| ^ n) / ((n - 1).factorial : ℝ) := by ring
    _ = k * M * |x - a| * ((M * |x - a|) ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
          rw [hpow]; ring

/-- **Corollary 4.4 (`main.tex:722-739`, convergence of the Cauchy remainder)**:
if there exist $k > 0$ and $M > 0$ such that for sufficiently large $n$,
$\|\hat{f}^{(n)}(\xi)\| < k M^n$ for all $\xi \in [a, x]$, then the Cauchy remainder union
tends to $\hat{0}$ in the interval metric as $n \to \infty$ (uniformly in $\theta \in [0, 1]$). -/
theorem cor4_4_remainder_tendsto_zero {f : ℝ → NonemptyInterval ℝ} {a x k M : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hax : a ≤ x)
    (hbound : ∀ᶠ n in atTop, ∀ ξ ∈ Icc a x, ‖iteratedMarkovDeriv n f ξ‖ < k * M ^ n) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖((x - a) ^ n * (1 - θ) ^ (n - 1) / ((n - 1).factorial : ℝ)) •
        iteratedMarkovDeriv n f (a + θ * (x - a))‖ < ε := by
  intro ε hε
  rcases hax.eq_or_lt with rfl | hax_lt
  · filter_upwards [eventually_ge_atTop 1] with n hn θ _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simpa [sub_self, zero_pow (Nat.succ_ne_zero m)] using hε
  · have hc_pos : 0 < k * M * |x - a| :=
      mul_pos (mul_pos hk hM) (abs_pos.mpr (sub_ne_zero.mpr hax_lt.ne'))
    have hlim : Tendsto (fun n : ℕ ↦ (M * |x - a|) ^ (n - 1) / ((n - 1).factorial : ℝ))
        atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial (M * |x - a|)).tendsto_atTop_zero.comp
        (tendsto_sub_atTop_nat 1)
    filter_upwards [eventually_ge_atTop 1, hbound, hlim (gt_mem_nhds (div_pos hε hc_pos))] with
      n hn hbnd hlt θ hθ
    calc
      ‖((x - a) ^ n * (1 - θ) ^ (n - 1) / ((n - 1).factorial : ℝ)) •
          iteratedMarkovDeriv n f (a + θ * (x - a))‖
        ≤ k * M * |x - a| * ((M * |x - a|) ^ (n - 1) / ((n - 1).factorial : ℝ)) :=
          cor4_4_remainder_norm_le hn hax (fun ξ hξ ↦ (hbnd ξ hξ).le) hθ
      _ < k * M * |x - a| * (ε / (k * M * |x - a|)) := mul_lt_mul_of_pos_left hlt hc_pos
      _ = ε := mul_div_cancel₀ _ hc_pos.ne'

/-- **Equation (18) (`main.tex:746-748`, gH-difference convergence)**:
under the hypotheses of Theorem 4.3 and Corollary 4.4 on an open neighborhood $\Omega \supseteq
[a, x]$, the gH-difference between $\hat{f}(x)$ and its $n$-th Taylor polynomial tends to
$\hat{0}$ as $n \to \infty$. -/
theorem eq18_taylor_markovSub_tendsto {f : ℝ → NonemptyInterval ℝ} {a x k M : ℝ} {Ω : Set ℝ}
    (hax : a ≤ x) (hΩ : IsOpen Ω) (hΔ : Icc a x ⊆ Ω)
    (hf_diff : ∀ n : ℕ, HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ n : ℕ, IsMuIncreasing1D (iteratedMarkovDeriv n f) Ω)
    (hk : 0 < k) (hM : 0 < M)
    (hbound : ∀ᶠ n in atTop, ∀ ξ ∈ Icc a x, ‖iteratedMarkovDeriv n f ξ‖ < k * M ^ n) :
    Tendsto (fun n : ℕ ↦ markovSub (f x)
      (∑ j ∈ Finset.range n,
        ((x - a) ^ j / (j.factorial : ℝ)) • iteratedMarkovDeriv j f a)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hrem := cor4_4_remainder_tendsto_zero hk hM hax hbound ε hε
  filter_upwards [eventually_ge_atTop 1, hrem] with n hn hrem_n
  have hsub := thm4_3_cauchy_repair hn hax hΩ hΔ (hf_diff n) (fun j _ ↦ hf_inc j)
  rw [← norm_eq_dist_zero, norm_eq]
  have hmem_fst : (markovSub (f x) (∑ j ∈ Finset.range n,
      ((x - a) ^ j / (j.factorial : ℝ)) • iteratedMarkovDeriv j f a)).fst ∈
      ((markovSub (f x) (∑ j ∈ Finset.range n,
        ((x - a) ^ j / (j.factorial : ℝ)) • iteratedMarkovDeriv j f a) :
        NonemptyInterval ℝ) : Set ℝ) :=
    left_mem_Icc.mpr (NonemptyInterval.fst_le_snd _)
  have hmem_snd : (markovSub (f x) (∑ j ∈ Finset.range n,
      ((x - a) ^ j / (j.factorial : ℝ)) • iteratedMarkovDeriv j f a)).snd ∈
      ((markovSub (f x) (∑ j ∈ Finset.range n,
        ((x - a) ^ j / (j.factorial : ℝ)) • iteratedMarkovDeriv j f a) :
        NonemptyInterval ℝ) : Set ℝ) :=
    right_mem_Icc.mpr (NonemptyInterval.fst_le_snd _)
  obtain ⟨θ₁, hθ₁, hmem₁⟩ := mem_iUnion₂.mp (hsub hmem_fst)
  obtain ⟨θ₂, hθ₂, hmem₂⟩ := mem_iUnion₂.mp (hsub hmem_snd)
  exact max_lt
    (lt_of_le_of_lt (abs_mem_le_norm hmem₁) (hrem_n θ₁ hθ₁))
    (lt_of_le_of_lt (abs_mem_le_norm hmem₂) (hrem_n θ₂ hθ₂))

/-- **Equation (18) (`main.tex:746-748`, interval Taylor series convergence)**:
under the hypotheses of `eq18_taylor_markovSub_tendsto`, the $n$-th Taylor polynomial
converges to $\hat{f}(x)$ in `NonemptyInterval ℝ`. -/
theorem eq18_taylor_tendsto {f : ℝ → NonemptyInterval ℝ} {a x k M : ℝ} {Ω : Set ℝ}
    (hax : a ≤ x) (hΩ : IsOpen Ω) (hΔ : Icc a x ⊆ Ω)
    (hf_diff : ∀ n : ℕ, HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ n : ℕ, IsMuIncreasing1D (iteratedMarkovDeriv n f) Ω)
    (hk : 0 < k) (hM : 0 < M)
    (hbound : ∀ᶠ n in atTop, ∀ ξ ∈ Icc a x, ‖iteratedMarkovDeriv n f ξ‖ < k * M ^ n) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
      ((x - a) ^ j / (j.factorial : ℝ)) • iteratedMarkovDeriv j f a) atTop (𝓝 (f x)) := by
  have hsub := eq18_taylor_markovSub_tendsto hax hΩ hΔ hf_diff hf_inc hk hM hbound
  rw [Metric.tendsto_nhds] at hsub ⊢
  intro ε hε
  filter_upwards [hsub ε hε] with n hn
  rw [dist_comm, ← norm_markovSub, norm_eq_dist_zero]
  exact hn

/-! ### Example 2 (`main.tex:749-762`) -/

/-- The base interval $[-1, 2]$ in Example 2. -/
@[expose] def example2Base : NonemptyInterval ℝ :=
  ⟨(-1, 2), by norm_num⟩

/-- The interval exponential $\hat{f}(x) = e^{[-1, 2] x}$ in Example 2. -/
@[expose] noncomputable def example2Fun (x : ℝ) : NonemptyInterval ℝ :=
  intervalExp example2Base x

/-- Definitional expansion of `example2Fun`. -/
theorem example2Fun_def (x : ℝ) :
    example2Fun x = intervalExp example2Base x := rfl

/-- Piecewise endpoint representation of `example2Fun` on $x \ge 0$ and $x < 0$. -/
theorem example2_piecewise (x : ℝ) :
    (∀ (_ : 0 ≤ x), example2Fun x =
      unordered (Real.exp (-x)) (Real.exp (2 * x))) ∧
    (∀ (_ : x < 0), example2Fun x =
      unordered (Real.exp (2 * x)) (Real.exp (-x))) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h := intervalExp_of_nonneg example2Base hx
    rw [example2Fun_def, h, unordered_of_le (Real.exp_le_exp.mpr (by linarith))]
    ext <;> simp [example2Base, mul_comm]
  · have h := intervalExp_of_nonpos example2Base hx.le
    rw [example2Fun_def, h, unordered_of_le (Real.exp_le_exp.mpr (by linarith))]
    ext <;> simp [example2Base, mul_comm]

/-- Endpoint ordering $(-1)^n e^{-x} \le 2^n e^{2x}$ for $x \ge 0$. -/
theorem example2_endpoints_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (-1 : ℝ) ^ n * Real.exp (-x) ≤ (2 : ℝ) ^ n * Real.exp (2 * x) := by
  have h1 : (-1 : ℝ) ^ n * Real.exp (-x) ≤ Real.exp (-x) := by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h]
    · simp
    · linarith [Real.exp_pos (-x)]
  have h2 : Real.exp (-x) ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (2 * x) ≤ (2 : ℝ) ^ n * Real.exp (2 * x) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num))
  linarith

/-- For $x \in (0, \infty)$, every higher-order derivative of $\hat{f}(x) = e^{[-1, 2] x}$ is
given by $\hat{f}^{(n)}(x) = [(-1)^n e^{-x}, 2^n e^{2x}]$. -/
theorem example2_iteratedMarkovDeriv_Ioi (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedMarkovDeriv n example2Fun x =
      ⟨((-1 : ℝ) ^ n * Real.exp (-x), (2 : ℝ) ^ n * Real.exp (2 * x)),
        example2_endpoints_le n hx.le⟩ := by
  induction n generalizing x with
  | zero =>
    have h0 := (example2_piecewise x).1 hx.le
    rw [iteratedMarkovDeriv_zero, h0, unordered_of_le (Real.exp_le_exp.mpr (by linarith))]
    ext <;> simp
  | succ n ih =>
    have hev_fst : (fun t ↦ (iteratedMarkovDeriv n example2Fun t).fst) =ᶠ[𝓝 x]
        fun t ↦ (-1 : ℝ) ^ n * Real.exp (-t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; rw [ih ht]
    have hev_snd : (fun t ↦ (iteratedMarkovDeriv n example2Fun t).snd) =ᶠ[𝓝 x]
        fun t ↦ (2 : ℝ) ^ n * Real.exp (2 * t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; rw [ih ht]
    have hd1 : HasDerivAt (fun t ↦ (iteratedMarkovDeriv n example2Fun t).fst)
        ((-1 : ℝ) ^ (n + 1) * Real.exp (-x)) x := by
      have hexp := ((hasDerivAt_neg x).exp).const_mul ((-1 : ℝ) ^ n)
      refine (hexp.congr_of_eventuallyEq hev_fst).congr_deriv ?_
      rw [pow_succ]; ring
    have hd2 : HasDerivAt (fun t ↦ (iteratedMarkovDeriv n example2Fun t).snd)
        ((2 : ℝ) ^ (n + 1) * Real.exp (2 * x)) x := by
      have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      refine ((h2x.exp.const_mul ((2 : ℝ) ^ n)).congr_of_eventuallyEq hev_snd).congr_deriv ?_
      rw [pow_succ]; ring
    have hm := HasMarkovDerivAt.of_endpoints hd1 hd2
    rw [iteratedMarkovDeriv_succ, hm.markovDeriv, unordered_of_le (example2_endpoints_le _ hx.le)]

/-- Example 2's function is $n$-times gH-differentiable on $(0, \infty)$ for every $n$. -/
theorem example2_hasIteratedMarkovDerivOn_Ioi (n : ℕ) :
    HasIteratedMarkovDerivOn example2Fun n (Ioi 0) := by
  rw [hasIteratedMarkovDerivOn_iff]
  intro k _ t ht
  refine ⟨iteratedMarkovDeriv (k + 1) example2Fun t, ?_⟩
  have hev_fst : (fun s ↦ (iteratedMarkovDeriv k example2Fun s).fst) =ᶠ[𝓝 t]
      fun s ↦ (-1 : ℝ) ^ k * Real.exp (-s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; rw [example2_iteratedMarkovDeriv_Ioi k hs]
  have hev_snd : (fun s ↦ (iteratedMarkovDeriv k example2Fun s).snd) =ᶠ[𝓝 t]
      fun s ↦ (2 : ℝ) ^ k * Real.exp (2 * s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; rw [example2_iteratedMarkovDeriv_Ioi k hs]
  have hd1 : HasDerivAt (fun s ↦ (iteratedMarkovDeriv k example2Fun s).fst)
      ((-1 : ℝ) ^ (k + 1) * Real.exp (-t)) t := by
    refine ((((hasDerivAt_neg t).exp).const_mul ((-1 : ℝ) ^ k)).congr_of_eventuallyEq
      hev_fst).congr_deriv (by rw [pow_succ]; ring)
  have hd2 : HasDerivAt (fun s ↦ (iteratedMarkovDeriv k example2Fun s).snd)
      ((2 : ℝ) ^ (k + 1) * Real.exp (2 * t)) t := by
    have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    refine ((h2s.exp.const_mul ((2 : ℝ) ^ k)).congr_of_eventuallyEq hev_snd).congr_deriv
      (by rw [pow_succ]; ring)
  have hm := HasMarkovDerivAt.of_endpoints hd1 hd2
  rw [unordered_of_le (example2_endpoints_le _ ht.le)] at hm
  rwa [example2_iteratedMarkovDeriv_Ioi (k + 1) ht]

/-- Every derivative $\hat{f}^{(n)}$ of Example 2 is $\mu$-increasing on
$(0, \infty)$. -/
theorem example2_isMuIncreasing1D_Ioi (n : ℕ) :
    IsMuIncreasing1D (iteratedMarkovDeriv n example2Fun) (Ioi 0) := by
  rw [isMuIncreasing1D_iff]
  intro t₁ t₂ ht₁ ht₂ hlt
  rw [example2_iteratedMarkovDeriv_Ioi n ht₁, example2_iteratedMarkovDeriv_Ioi n ht₂]
  simp only [intervalSpread_def]
  have hexp1 : Real.exp (2 * t₁) < Real.exp (2 * t₂) := Real.exp_lt_exp.mpr (by linarith)
  have hexp2 : Real.exp (-t₂) < Real.exp (-t₁) := Real.exp_lt_exp.mpr (by linarith)
  have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (Real.exp (2 * t₂) - Real.exp (2 * t₁)) :=
    mul_pos (by positivity) (sub_pos.mpr hexp1)
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h]
  · linarith
  · have hg : StrictMonoOn (fun t : ℝ ↦ Real.exp (2 * t) + Real.exp (-t)) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
          (Real.continuous_exp.comp continuous_neg)).continuousOn
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
        have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s) + Real.exp (-s))
            (2 * Real.exp (2 * t) - Real.exp (-t)) t :=
          (h2t.exp.add (hasDerivAt_neg t).exp).congr_deriv (by ring)
        rw [hd.deriv]
        have he1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
        have he2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
    have hgt := hg ht₁.le ht₂.le hlt
    have hmul : Real.exp (2 * t₂) - Real.exp (2 * t₁) ≤
        (2 : ℝ) ^ n * (Real.exp (2 * t₂) - Real.exp (2 * t₁)) :=
      le_mul_of_one_le_left (sub_nonneg.mpr hexp1.le) h2n
    linarith

/-- Explicit degree-2 ($n = 3$) Taylor inclusion for Example 2 about $a = 1$
for $1 \le x$. -/
theorem example2_taylor_inclusion_n3 {x : ℝ} (hx : 1 ≤ x) :
    ((markovSub (unordered (Real.exp (-x)) (Real.exp (2 * x)))
        (unordered (Real.exp (-1)) (Real.exp 2) +
          (x - 1) • unordered (-Real.exp (-1)) (2 * Real.exp 2) +
          ((x - 1) ^ 2 / 2) • unordered (Real.exp (-1)) (4 * Real.exp 2)) :
        NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ θ ∈ Icc (0 : ℝ) 1,
        ((((x - 1) ^ 3 * (1 - θ) ^ 2 / 2) •
          iteratedMarkovDeriv 3 example2Fun (1 + θ * (x - 1)) : NonemptyInterval ℝ) : Set ℝ) := by
  have hΔ : Icc (1 : ℝ) x ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le zero_lt_one ht.1
  have hrep := thm4_3_cauchy_repair (n := 3) (by norm_num) hx isOpen_Ioi hΔ
    (example2_hasIteratedMarkovDerivOn_Ioi 3) fun k _ ↦ example2_isMuIncreasing1D_Ioi k
  have hfx : example2Fun x = unordered (Real.exp (-x)) (Real.exp (2 * x)) :=
    (example2_piecewise x).1 (by linarith)
  have hexp12 : Real.exp (-1) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have he1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hpoly : (∑ k ∈ Finset.range 3,
      ((x - 1) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k example2Fun 1) =
      unordered (Real.exp (-1)) (Real.exp 2) +
        (x - 1) • unordered (-Real.exp (-1)) (2 * Real.exp 2) +
        ((x - 1) ^ 2 / 2) • unordered (Real.exp (-1)) (4 * Real.exp 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      example2_iteratedMarkovDeriv_Ioi 0 zero_lt_one,
      example2_iteratedMarkovDeriv_Ioi 1 zero_lt_one,
      example2_iteratedMarkovDeriv_Ioi 2 zero_lt_one,
      unordered_of_le hexp12,
      unordered_of_le (show -Real.exp (-1) ≤ 2 * Real.exp 2 by linarith),
      unordered_of_le (show Real.exp (-1) ≤ 4 * Real.exp 2 by linarith)]
    have h0_eq : (⟨((-1 : ℝ) ^ 0 * Real.exp (-1), (2 : ℝ) ^ 0 * Real.exp (2 * 1)),
        example2_endpoints_le 0 zero_le_one⟩ : NonemptyInterval ℝ) =
        ⟨(Real.exp (-1), Real.exp 2), hexp12⟩ := by ext <;> norm_num
    have h1_eq : (⟨((-1 : ℝ) ^ 1 * Real.exp (-1), (2 : ℝ) ^ 1 * Real.exp (2 * 1)),
        example2_endpoints_le 1 zero_le_one⟩ : NonemptyInterval ℝ) =
        ⟨(-Real.exp (-1), 2 * Real.exp 2), by linarith⟩ := by ext <;> norm_num
    have h2_eq : (⟨((-1 : ℝ) ^ 2 * Real.exp (-1), (2 : ℝ) ^ 2 * Real.exp (2 * 1)),
        example2_endpoints_le 2 zero_le_one⟩ : NonemptyInterval ℝ) =
        ⟨(Real.exp (-1), 4 * Real.exp 2), by linarith⟩ := by ext <;> norm_num
    rw [h0_eq, h1_eq, h2_eq]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      pow_one, Nat.factorial_one, pow_two, Nat.factorial_two, Nat.cast_ofNat]
  simpa only [hfx, hpoly, Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat] using hrep

/-- Convergence of the Taylor expansion in Example 2 about $a = 1$ for $1 \le x$. -/
theorem example2_taylor_tendsto {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
      ((x - 1) ^ j / (j.factorial : ℝ)) • iteratedMarkovDeriv j example2Fun 1)
      atTop (𝓝 (example2Fun x)) := by
  have hΔ : Icc (1 : ℝ) x ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le zero_lt_one ht.1
  refine eq18_taylor_tendsto hx isOpen_Ioi hΔ example2_hasIteratedMarkovDerivOn_Ioi
    example2_isMuIncreasing1D_Ioi (k := Real.exp (2 * x) + 1) (M := 2) (by positivity)
    (by norm_num) ?_
  filter_upwards with n ξ hξ
  have hξ_pos : 0 < ξ := lt_of_lt_of_le zero_lt_one hξ.1
  rw [example2_iteratedMarkovDeriv_Ioi n hξ_pos, norm_eq]
  have h1 : |(-1 : ℝ) ^ n * Real.exp (-ξ)| ≤ Real.exp (2 * x) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [hξ.1, hξ.2])
  have h2 : |(2 : ℝ) ^ n * Real.exp (2 * ξ)| ≤ Real.exp (2 * x) * 2 ^ n := by
    rw [abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), mul_comm ((2 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hξ.2])) (by positivity)
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h3 : Real.exp (2 * x) ≤ Real.exp (2 * x) * 2 ^ n :=
    le_mul_of_one_le_right (Real.exp_pos _).le hp
  have hlt : Real.exp (2 * x) * 2 ^ n < (Real.exp (2 * x) + 1) * 2 ^ n := by
    nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
  exact max_lt (lt_of_le_of_lt h1 (lt_of_le_of_lt h3 hlt)) (lt_of_le_of_lt h2 hlt)

end Papers.arxiv_1902_10561
