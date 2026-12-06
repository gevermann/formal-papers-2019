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
public import PaperLib.Analysis.IntervalCalculus.MarkovDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Single-Variable gH-Differentiation Rules and Taylor Counterexample

This module formalizes the foundational single-variable gH-calculus rules of Section 4.1 of
Priyanka Roy and Geetanjali Panda, *"Expansion of Generalized Hukuhara Differentiable Interval
Valued Function"*, `arXiv:1902.10561` (`main.tex`, lines 600–721), built on
`PaperLib.Analysis.IntervalCalculus.MarkovDeriv` and
`Papers.arxiv_1902_10561.Preliminaries` under standard Lean axioms. The repaired Taylor theorems
and convergence / Example 2 appear in `SingleVarTaylor` and `SingleVarConvergence`.

## Main declarations

* `iteratedMarkovDeriv`, `HasIteratedMarkovDerivOn`: higher-order generalized Hukuhara (Markov)
  derivatives $\hat{f}^{(n)}$ and $n$-times gH-differentiability on $\Omega \subseteq \mathbb{R}$.
* `fst_finset_sum`, `snd_finset_sum`, `endpoints_hasDerivAt_of_isMuIncreasing1D`,
  `endpoints_hasDerivAt_of_isMuDecreasing1D`: endpoint extraction for finite sums and
  $\mu$-monotonic gH-differentiable functions.
* `prop2_smul_hasMarkovDerivAt`, `prop2_smul_markovDeriv`: Proposition 2, the
  product rule $(g \hat{f})'(x) = [(g \underline{f})'(x) \vee (g \overline{f})'(x)]$ for a
  differentiable scalar function $g$ and a $\mu$-monotonic gH-differentiable interval function
  $\hat{f}$.
* `thm4_1_equally_monotonic`, `thm4_1_differently_monotonic`, `thm4_1_equally_monotonic_on`,
  `thm4_1_differently_monotonic_on`: Theorem 4.1 (`main.tex:631-638`, Markov 1979 Theorem 7),
  gH-derivatives of $\hat{f} \oplus \hat{g}$ and $\hat{f} \ominus_{gH} \hat{g}$ for equally and
  differently $\mu$-monotonic functions.
* `thm4_2_meanValue_Ioo`, `thm4_2_meanValue_Icc`: Theorem 4.2
  (`main.tex:642-645`, Markov 1979 Theorem 9), the interval
  mean-value inclusion $\hat{f}(\beta) \ominus_{gH} \hat{f}(\alpha) \subseteq
  \bigcup_{\xi \in \Delta} (\beta - \alpha)\hat{f}'(\xi)$.
* `thm4_3_counterexample`: counterexample to the stated hypotheses of Theorem 4.3
  when $\hat{f}$ is $\mu$-decreasing.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`, lines 600–721):
  * Line 600 -> `iteratedMarkovDeriv`, `HasIteratedMarkovDerivOn`
  * Proposition 2 (`main.tex:602-604`) -> `prop2_smul_hasMarkovDerivAt`, `prop2_smul_markovDeriv`
  * Theorem 4.1 (`main.tex:631-638`) -> `thm4_1_equally_monotonic`,
    `thm4_1_differently_monotonic`, `thm4_1_equally_monotonic_on`,
    `thm4_1_differently_monotonic_on`
  * Theorem 4.2 (`main.tex:642-645`) -> `thm4_2_meanValue_Ioo`, `thm4_2_meanValue_Icc`
  * Theorem 4.3 (`main.tex:650-661`) & Eq. (15) (`main.tex:656-660`) -> `thm4_3_counterexample`
    (repairs in `SingleVarTaylor`)

## Formalization Notes

Theorem 4.3 (`main.tex:650-661`, Eq. (15) at `main.tex:656-660`) claims the Cauchy Taylor
inclusion assuming only that $\hat{f}, \hat{f}', \dots, \hat{f}^{(n)}$ and
$\hat{\phi}_i(t) = \frac{(x-t)^{i-1}}{(i-1)!}\hat{f}^{(i-1)}(t)$ are $\mu$-monotonic on $[a, x]$.
For $\hat{f}(t) = [t, 2 - t]$ on $[0, 1]$ with $n = 2$, $\hat{f}, \hat{f}', \hat{f}''$ and
$\hat{\phi}_1, \hat{\phi}_2$ are all $\mu$-monotonic (indeed $\hat{\phi}_1, \hat{\phi}_2$ are
both $\mu$-decreasing), yet
$\hat{f}(1) \ominus_{gH} (\hat{f}(0) \oplus \hat{f}'(0)) = [-2, 2] \not\subseteq \{0\}$
(`thm4_3_counterexample`). Requiring $\hat{f}, \hat{f}', \dots, \hat{f}^{(n-2)}$ to be
$\mu$-increasing restores Eq. (15) (`SingleVarTaylor.thm4_3_cauchy_repair`, with
$\mu$-monotonicity of $\hat{f}^{(n-1)}$ additionally assumed for the Lagrange form). See
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

/-! ### Higher-order gH-derivatives (Section 4.1, line 600) -/

/-- The $n$-th order generalized Hukuhara (Markov) derivative $\hat{f}^{(n)}$ of
$\hat{f} : \mathbb{R} \to I(\mathbb{R})$, defined recursively by $\hat{f}^{(0)} = \hat{f}$ and
$\hat{f}^{(n+1)} = (\hat{f}^{(n)})'$. -/
@[expose] noncomputable def iteratedMarkovDeriv (n : ℕ) (f : ℝ → NonemptyInterval ℝ) :
    ℝ → NonemptyInterval ℝ :=
  Nat.rec f (fun _ rec ↦ markovDeriv rec) n

theorem iteratedMarkovDeriv_def (n : ℕ) (f : ℝ → NonemptyInterval ℝ) :
    iteratedMarkovDeriv n f =
      Nat.rec f (fun _ rec ↦ markovDeriv rec) n := rfl

@[simp]
theorem iteratedMarkovDeriv_zero (f : ℝ → NonemptyInterval ℝ) :
    iteratedMarkovDeriv 0 f = f := rfl

@[simp]
theorem iteratedMarkovDeriv_succ (n : ℕ) (f : ℝ → NonemptyInterval ℝ) :
    iteratedMarkovDeriv (n + 1) f = markovDeriv (iteratedMarkovDeriv n f) := rfl

@[simp]
theorem iteratedMarkovDeriv_one (f : ℝ → NonemptyInterval ℝ) :
    iteratedMarkovDeriv 1 f = markovDeriv f := rfl

/-- $\hat{f} : \mathbb{R} \to I(\mathbb{R})$ is $n$ times gH-differentiable on
$\Omega \subseteq \mathbb{R}$ if for every $k < n$ and $x \in \Omega$, $\hat{f}^{(k)}$ is Markov
differentiable at $x$. -/
def HasIteratedMarkovDerivOn (f : ℝ → NonemptyInterval ℝ) (n : ℕ) (Ω : Set ℝ) : Prop :=
  ∀ k < n, ∀ x ∈ Ω, MarkovDifferentiableAt (iteratedMarkovDeriv k f) x

/-- Definitional characterization of `HasIteratedMarkovDerivOn`. -/
theorem hasIteratedMarkovDerivOn_iff (f : ℝ → NonemptyInterval ℝ) (n : ℕ) (Ω : Set ℝ) :
    HasIteratedMarkovDerivOn f n Ω ↔
      ∀ k < n, ∀ x ∈ Ω, MarkovDifferentiableAt (iteratedMarkovDeriv k f) x := Iff.rfl

@[simp]
theorem hasIteratedMarkovDerivOn_zero (f : ℝ → NonemptyInterval ℝ) (Ω : Set ℝ) :
    HasIteratedMarkovDerivOn f 0 Ω :=
  fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

theorem HasIteratedMarkovDerivOn.mono {f : ℝ → NonemptyInterval ℝ} {n : ℕ} {Ω₁ Ω₂ : Set ℝ}
    (hf : HasIteratedMarkovDerivOn f n Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    HasIteratedMarkovDerivOn f n Ω₁ :=
  fun k hk x hx ↦ hf k hk x (hsub hx)

theorem HasIteratedMarkovDerivOn.of_le {f : ℝ → NonemptyInterval ℝ} {m n : ℕ} {Ω : Set ℝ}
    (hf : HasIteratedMarkovDerivOn f n Ω) (hmn : m ≤ n) :
    HasIteratedMarkovDerivOn f m Ω :=
  fun k hk x hx ↦ hf k (lt_of_lt_of_le hk hmn) x hx

theorem HasIteratedMarkovDerivOn.hasMarkovDerivAt {f : ℝ → NonemptyInterval ℝ} {n : ℕ}
    {Ω : Set ℝ} (hf : HasIteratedMarkovDerivOn f n Ω) {k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Ω) :
    HasMarkovDerivAt (iteratedMarkovDeriv k f) (iteratedMarkovDeriv (k + 1) f x) x := by
  rw [iteratedMarkovDeriv_succ]
  exact (hf k hk x hx).hasMarkovDerivAt

theorem HasIteratedMarkovDerivOn.continuousOn {f : ℝ → NonemptyInterval ℝ} {n : ℕ}
    {Ω : Set ℝ} (hf : HasIteratedMarkovDerivOn f n Ω) {k : ℕ} (hk : k < n) :
    ContinuousOn (iteratedMarkovDeriv k f) Ω :=
  fun _ hx ↦ (hf.hasMarkovDerivAt hk hx).continuousAt.continuousWithinAt

/-! ### Endpoint differentiability under $\mu$-monotonicity -/

/-- Lower endpoint of a finite sum of nonempty intervals. -/
theorem fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Upper endpoint of a finite sum of nonempty intervals. -/
theorem snd_finset_sum {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Endpoint derivatives of a $\mu$-increasing gH-differentiable function. -/
theorem endpoints_hasDerivAt_of_isMuIncreasing1D
    {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hinc : IsMuIncreasing1D f Ω) :
    HasDerivAt (fun t ↦ (f t).fst) f'.fst x ∧ HasDerivAt (fun t ↦ (f t).snd) f'.snd x := by
  rw [isMuIncreasing1D_iff] at hinc
  have hxΩ : x ∈ Ω := mem_of_mem_nhds hΩ
  have hlim := hasMarkovDerivAt_iff_tendsto_nhdsNE.mp hf
  have h1 : Tendsto (fun y ↦ ((y - x)⁻¹ • markovSub (f y) (f x)).fst)
      (𝓝[≠] x) (𝓝 f'.fst) :=
    (continuous_fst.tendsto f').comp hlim
  have h2 : Tendsto (fun y ↦ ((y - x)⁻¹ • markovSub (f y) (f x)).snd)
      (𝓝[≠] x) (𝓝 f'.snd) :=
    (continuous_snd.tendsto f').comp hlim
  have hev : ∀ᶠ y in 𝓝[≠] x, y ∈ Ω := nhdsWithin_le_nhds hΩ
  rw [hasDerivAt_iff_tendsto_slope, hasDerivAt_iff_tendsto_slope]
  refine ⟨h1.congr' ?_, h2.congr' ?_⟩
  · filter_upwards [hev, self_mem_nhdsWithin] with y hyΩ (hyx : y ≠ x)
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · have hsp := hinc hyΩ hxΩ hlt
      simp only [intervalSpread_def] at hsp
      have hsub : (f y).snd - (f x).snd ≤ (f y).fst - (f x).fst := by linarith
      have hinv : (y - x)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hlt.le)
      rw [markovSub_def, unordered_of_ge hsub, smul_of_nonpos hinv, slope_def_field, div_eq_inv_mul]
    · have hsp := hinc hxΩ hyΩ hgt
      simp only [intervalSpread_def] at hsp
      have hsub : (f y).fst - (f x).fst ≤ (f y).snd - (f x).snd := by linarith
      have hinv : 0 ≤ (y - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hgt.le)
      rw [markovSub_def, unordered_of_le hsub, smul_of_nonneg hinv, slope_def_field, div_eq_inv_mul]
  · filter_upwards [hev, self_mem_nhdsWithin] with y hyΩ (hyx : y ≠ x)
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · have hsp := hinc hyΩ hxΩ hlt
      simp only [intervalSpread_def] at hsp
      have hsub : (f y).snd - (f x).snd ≤ (f y).fst - (f x).fst := by linarith
      have hinv : (y - x)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hlt.le)
      rw [markovSub_def, unordered_of_ge hsub, smul_of_nonpos hinv, slope_def_field, div_eq_inv_mul]
    · have hsp := hinc hxΩ hyΩ hgt
      simp only [intervalSpread_def] at hsp
      have hsub : (f y).fst - (f x).fst ≤ (f y).snd - (f x).snd := by linarith
      have hinv : 0 ≤ (y - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hgt.le)
      rw [markovSub_def, unordered_of_le hsub, smul_of_nonneg hinv, slope_def_field, div_eq_inv_mul]

/-- Endpoint derivatives of a $\mu$-decreasing gH-differentiable function. -/
theorem endpoints_hasDerivAt_of_isMuDecreasing1D
    {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hdec : IsMuDecreasing1D f Ω) :
    HasDerivAt (fun t ↦ (f t).fst) f'.snd x ∧ HasDerivAt (fun t ↦ (f t).snd) f'.fst x := by
  rw [isMuDecreasing1D_iff] at hdec
  have hxΩ : x ∈ Ω := mem_of_mem_nhds hΩ
  have hlim := hasMarkovDerivAt_iff_tendsto_nhdsNE.mp hf
  have h1 : Tendsto (fun y ↦ ((y - x)⁻¹ • markovSub (f y) (f x)).fst)
      (𝓝[≠] x) (𝓝 f'.fst) :=
    (continuous_fst.tendsto f').comp hlim
  have h2 : Tendsto (fun y ↦ ((y - x)⁻¹ • markovSub (f y) (f x)).snd)
      (𝓝[≠] x) (𝓝 f'.snd) :=
    (continuous_snd.tendsto f').comp hlim
  have hev : ∀ᶠ y in 𝓝[≠] x, y ∈ Ω := nhdsWithin_le_nhds hΩ
  rw [hasDerivAt_iff_tendsto_slope, hasDerivAt_iff_tendsto_slope]
  refine ⟨h2.congr' ?_, h1.congr' ?_⟩
  · filter_upwards [hev, self_mem_nhdsWithin] with y hyΩ (hyx : y ≠ x)
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · have hsp := hdec hyΩ hxΩ hlt
      simp only [intervalSpread_def] at hsp
      have hsub : (f y).fst - (f x).fst ≤ (f y).snd - (f x).snd := by linarith
      have hinv : (y - x)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hlt.le)
      rw [markovSub_def, unordered_of_le hsub, smul_of_nonpos hinv, slope_def_field, div_eq_inv_mul]
    · have hsp := hdec hxΩ hyΩ hgt
      simp only [intervalSpread_def] at hsp
      have hsub : (f y).snd - (f x).snd ≤ (f y).fst - (f x).fst := by linarith
      have hinv : 0 ≤ (y - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hgt.le)
      rw [markovSub_def, unordered_of_ge hsub, smul_of_nonneg hinv, slope_def_field, div_eq_inv_mul]
  · filter_upwards [hev, self_mem_nhdsWithin] with y hyΩ (hyx : y ≠ x)
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · have hsp := hdec hyΩ hxΩ hlt
      simp only [intervalSpread_def] at hsp
      have hsub : (f y).fst - (f x).fst ≤ (f y).snd - (f x).snd := by linarith
      have hinv : (y - x)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hlt.le)
      rw [markovSub_def, unordered_of_le hsub, smul_of_nonpos hinv, slope_def_field, div_eq_inv_mul]
    · have hsp := hdec hxΩ hyΩ hgt
      simp only [intervalSpread_def] at hsp
      have hsub : (f y).snd - (f x).snd ≤ (f y).fst - (f x).fst := by linarith
      have hinv : 0 ≤ (y - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hgt.le)
      rw [markovSub_def, unordered_of_ge hsub, smul_of_nonneg hinv, slope_def_field, div_eq_inv_mul]

private lemma endpoints_differentiableAt_of_isMuMonotonic1D
    {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hmon : IsMuMonotonic1D f Ω) :
    DifferentiableAt ℝ (fun t ↦ (f t).fst) x ∧ DifferentiableAt ℝ (fun t ↦ (f t).snd) x := by
  rw [isMuMonotonic1D_iff] at hmon
  rcases hmon with hinc | hdec
  · obtain ⟨h1, h2⟩ := endpoints_hasDerivAt_of_isMuIncreasing1D hΩ hf hinc
    exact ⟨h1.differentiableAt, h2.differentiableAt⟩
  · obtain ⟨h1, h2⟩ := endpoints_hasDerivAt_of_isMuDecreasing1D hΩ hf hdec
    exact ⟨h1.differentiableAt, h2.differentiableAt⟩

/-! ### Proposition 2 (`main.tex:602-628`) -/

/-- **Proposition 2 (`main.tex:602-604`)**: if $g : \mathbb{R} \to \mathbb{R}$ is differentiable at
$x$ and $\hat{f} : \mathbb{R} \to I(\mathbb{R})$ is gH-differentiable at $x$ and $\mu$-monotonic on
a neighborhood $\Omega \in \mathcal{N}(x)$, then $g \hat{f}$ is gH-differentiable at $x$ with
$(g \hat{f})'(x) = [(g \underline{f})'(x) \vee (g \overline{f})'(x)]$. -/
theorem prop2_smul_hasMarkovDerivAt {g : ℝ → ℝ} {g' : ℝ}
    {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x)
    (hmon : IsMuMonotonic1D f Ω) :
    HasMarkovDerivAt (fun t ↦ g t • f t)
      (unordered (deriv (fun t ↦ g t * (f t).fst) x) (deriv (fun t ↦ g t * (f t).snd) x)) x := by
  obtain ⟨hfst, hsnd⟩ := endpoints_differentiableAt_of_isMuMonotonic1D hΩ hf hmon
  have h1 : HasDerivAt (fun t ↦ g t * (f t).fst) (deriv (fun t ↦ g t * (f t).fst) x) x :=
    (hg.mul hfst.hasDerivAt).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun t ↦ g t * (f t).snd) (deriv (fun t ↦ g t * (f t).snd) x) x :=
    (hg.mul hsnd.hasDerivAt).differentiableAt.hasDerivAt
  simpa only [smul_def] using HasMarkovDerivAt.of_unordered_endpoints h1 h2

/-- Derivative value form of Proposition 2 (`main.tex:602-604`). -/
theorem prop2_smul_markovDeriv {g : ℝ → ℝ} {g' : ℝ}
    {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x)
    (hmon : IsMuMonotonic1D f Ω) :
    markovDeriv (fun t ↦ g t • f t) x =
      unordered (deriv (fun t ↦ g t * (f t).fst) x) (deriv (fun t ↦ g t * (f t).snd) x) :=
  (prop2_smul_hasMarkovDerivAt hg hΩ hf hmon).markovDeriv

/-! ### Theorem 4.1 (`main.tex:631-638`, Markov 1979 Theorem 7) -/

private lemma thm4_1_both_inc {f g : ℝ → NonemptyInterval ℝ}
    {f' g' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hg : HasMarkovDerivAt g g' x)
    (hf_inc : IsMuIncreasing1D f Ω) (hg_inc : IsMuIncreasing1D g Ω) :
    HasMarkovDerivAt (fun t ↦ f t + g t) (f' + g') x ∧
      HasMarkovDerivAt (fun t ↦ markovSub (f t) (g t)) (markovSub f' g') x := by
  obtain ⟨hf1, hf2⟩ := endpoints_hasDerivAt_of_isMuIncreasing1D hΩ hf hf_inc
  obtain ⟨hg1, hg2⟩ := endpoints_hasDerivAt_of_isMuIncreasing1D hΩ hg hg_inc
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t ↦ (f t + g t).fst) (f'.fst + g'.fst) x := by
      have ha := hf1.add hg1
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (fst_add _ _).symm)
    have h2 : HasDerivAt (fun t ↦ (f t + g t).snd) (f'.snd + g'.snd) x := by
      have ha := hf2.add hg2
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (snd_add _ _).symm)
    have hsum := HasMarkovDerivAt.of_endpoints h1 h2
    rwa [unordered_of_le (add_le_add f'.fst_le_snd g'.fst_le_snd)] at hsum
  · have h1 : HasDerivAt (fun t ↦ (f t).fst - (g t).fst) (f'.fst - g'.fst) x :=
      (hf1.sub hg1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun t ↦ (f t).snd - (g t).snd) (f'.snd - g'.snd) x :=
      (hf2.sub hg2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simpa only [markovSub_def] using HasMarkovDerivAt.of_unordered_endpoints h1 h2

private lemma thm4_1_both_dec {f g : ℝ → NonemptyInterval ℝ}
    {f' g' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hg : HasMarkovDerivAt g g' x)
    (hf_dec : IsMuDecreasing1D f Ω) (hg_dec : IsMuDecreasing1D g Ω) :
    HasMarkovDerivAt (fun t ↦ f t + g t) (f' + g') x ∧
      HasMarkovDerivAt (fun t ↦ markovSub (f t) (g t)) (markovSub f' g') x := by
  obtain ⟨hf1, hf2⟩ := endpoints_hasDerivAt_of_isMuDecreasing1D hΩ hf hf_dec
  obtain ⟨hg1, hg2⟩ := endpoints_hasDerivAt_of_isMuDecreasing1D hΩ hg hg_dec
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t ↦ (f t + g t).fst) (f'.snd + g'.snd) x := by
      have ha := hf1.add hg1
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (fst_add _ _).symm)
    have h2 : HasDerivAt (fun t ↦ (f t + g t).snd) (f'.fst + g'.fst) x := by
      have ha := hf2.add hg2
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (snd_add _ _).symm)
    have hsum := HasMarkovDerivAt.of_endpoints h1 h2
    rw [unordered_of_ge (add_le_add f'.fst_le_snd g'.fst_le_snd)] at hsum
    exact hsum
  · have h1 : HasDerivAt (fun t ↦ (f t).fst - (g t).fst) (f'.snd - g'.snd) x :=
      (hf1.sub hg1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun t ↦ (f t).snd - (g t).snd) (f'.fst - g'.fst) x :=
      (hf2.sub hg2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hsub := HasMarkovDerivAt.of_unordered_endpoints h1 h2
    rw [unordered_comm] at hsub
    simpa only [markovSub_def] using hsub

private lemma thm4_1_inc_dec {f g : ℝ → NonemptyInterval ℝ}
    {f' g' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hg : HasMarkovDerivAt g g' x)
    (hf_inc : IsMuIncreasing1D f Ω) (hg_dec : IsMuDecreasing1D g Ω) :
    HasMarkovDerivAt (fun t ↦ f t + g t) (markovSub f' (markovSub 0 g')) x ∧
      HasMarkovDerivAt (fun t ↦ markovSub (f t) (g t)) (f' + markovSub 0 g') x := by
  obtain ⟨hf1, hf2⟩ := endpoints_hasDerivAt_of_isMuIncreasing1D hΩ hf hf_inc
  obtain ⟨hg1, hg2⟩ := endpoints_hasDerivAt_of_isMuDecreasing1D hΩ hg hg_dec
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t ↦ (f t + g t).fst) (f'.fst + g'.snd) x := by
      have ha := hf1.add hg1
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (fst_add _ _).symm)
    have h2 : HasDerivAt (fun t ↦ (f t + g t).snd) (f'.snd + g'.fst) x := by
      have ha := hf2.add hg2
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (snd_add _ _).symm)
    have hsum := HasMarkovDerivAt.of_endpoints h1 h2
    have heq : unordered (f'.fst + g'.snd) (f'.snd + g'.fst) = markovSub f' (markovSub 0 g') := by
      rw [markovSub_def, zero_markovSub_eq_neg, fst_neg, snd_neg]
      ring_nf
    rwa [heq] at hsum
  · have h1 : HasDerivAt (fun t ↦ (f t).fst - (g t).fst) (f'.fst - g'.snd) x :=
      (hf1.sub hg1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun t ↦ (f t).snd - (g t).snd) (f'.snd - g'.fst) x :=
      (hf2.sub hg2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hsub := HasMarkovDerivAt.of_unordered_endpoints h1 h2
    have hle : f'.fst - g'.snd ≤ f'.snd - g'.fst := by
      linarith [f'.fst_le_snd, g'.fst_le_snd]
    rw [unordered_of_le hle] at hsub
    have heq : (⟨(f'.fst - g'.snd, f'.snd - g'.fst), hle⟩ : NonemptyInterval ℝ) =
        f' + markovSub 0 g' := by
      ext <;> simp [sub_eq_add_neg]
    rw [heq] at hsub
    simpa only [markovSub_def] using hsub

private lemma thm4_1_dec_inc {f g : ℝ → NonemptyInterval ℝ}
    {f' g' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hg : HasMarkovDerivAt g g' x)
    (hf_dec : IsMuDecreasing1D f Ω) (hg_inc : IsMuIncreasing1D g Ω) :
    HasMarkovDerivAt (fun t ↦ f t + g t) (markovSub f' (markovSub 0 g')) x ∧
      HasMarkovDerivAt (fun t ↦ markovSub (f t) (g t)) (f' + markovSub 0 g') x := by
  obtain ⟨hf1, hf2⟩ := endpoints_hasDerivAt_of_isMuDecreasing1D hΩ hf hf_dec
  obtain ⟨hg1, hg2⟩ := endpoints_hasDerivAt_of_isMuIncreasing1D hΩ hg hg_inc
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t ↦ (f t + g t).fst) (f'.snd + g'.fst) x := by
      have ha := hf1.add hg1
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (fst_add _ _).symm)
    have h2 : HasDerivAt (fun t ↦ (f t + g t).snd) (f'.fst + g'.snd) x := by
      have ha := hf2.add hg2
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (snd_add _ _).symm)
    have hsum := HasMarkovDerivAt.of_endpoints h1 h2
    have heq : unordered (f'.snd + g'.fst) (f'.fst + g'.snd) = markovSub f' (markovSub 0 g') := by
      rw [unordered_comm, markovSub_def, zero_markovSub_eq_neg, fst_neg, snd_neg]
      ring_nf
    rwa [heq] at hsum
  · have h1 : HasDerivAt (fun t ↦ (f t).fst - (g t).fst) (f'.snd - g'.fst) x :=
      (hf1.sub hg1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun t ↦ (f t).snd - (g t).snd) (f'.fst - g'.snd) x :=
      (hf2.sub hg2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hsub := HasMarkovDerivAt.of_unordered_endpoints h1 h2
    have hle : f'.fst - g'.snd ≤ f'.snd - g'.fst := by
      linarith [f'.fst_le_snd, g'.fst_le_snd]
    rw [unordered_of_ge hle] at hsub
    have heq : (⟨(f'.fst - g'.snd, f'.snd - g'.fst), hle⟩ : NonemptyInterval ℝ) =
        f' + markovSub 0 g' := by
      ext <;> simp [sub_eq_add_neg]
    rw [heq] at hsub
    simpa only [markovSub_def] using hsub

/-- **Theorem 4.1(i) (`main.tex:631-638`, pointwise)**: if $\hat{f}, \hat{g}$ are gH-differentiable
at $x$ and equally $\mu$-monotonic on a neighborhood $\Omega \in \mathcal{N}(x)$ (both
$\mu$-increasing or both $\mu$-decreasing), then
$(\hat{f} \oplus \hat{g})'(x) = \hat{f}'(x) \oplus \hat{g}'(x)$ and
$(\hat{f} \ominus_{gH} \hat{g})'(x) = \hat{f}'(x) \ominus_{gH} \hat{g}'(x)$. -/
theorem thm4_1_equally_monotonic {f g : ℝ → NonemptyInterval ℝ}
    {f' g' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hg : HasMarkovDerivAt g g' x)
    (heq : (IsMuIncreasing1D f Ω ∧ IsMuIncreasing1D g Ω) ∨
      (IsMuDecreasing1D f Ω ∧ IsMuDecreasing1D g Ω)) :
    HasMarkovDerivAt (fun t ↦ f t + g t) (f' + g') x ∧
      HasMarkovDerivAt (fun t ↦ markovSub (f t) (g t)) (markovSub f' g') x := by
  rcases heq with ⟨hf_inc, hg_inc⟩ | ⟨hf_dec, hg_dec⟩
  · exact thm4_1_both_inc hΩ hf hg hf_inc hg_inc
  · exact thm4_1_both_dec hΩ hf hg hf_dec hg_dec

/-- **Theorem 4.1(ii) (`main.tex:631-638`, pointwise)**: if $\hat{f}, \hat{g}$ are
gH-differentiable at $x$ and differently $\mu$-monotonic on a neighborhood $\Omega \in
\mathcal{N}(x)$, then
$(\hat{f} \oplus \hat{g})'(x) = \hat{f}'(x) \ominus_{gH} (\ominus_{gH} \hat{g}'(x))$ and
$(\hat{f} \ominus_{gH} \hat{g})'(x) = \hat{f}'(x) \oplus (\ominus_{gH} \hat{g}'(x))$. -/
theorem thm4_1_differently_monotonic {f g : ℝ → NonemptyInterval ℝ}
    {f' g' : NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hf : HasMarkovDerivAt f f' x) (hg : HasMarkovDerivAt g g' x)
    (hdiff : (IsMuIncreasing1D f Ω ∧ IsMuDecreasing1D g Ω) ∨
      (IsMuDecreasing1D f Ω ∧ IsMuIncreasing1D g Ω)) :
    HasMarkovDerivAt (fun t ↦ f t + g t) (markovSub f' (markovSub 0 g')) x ∧
      HasMarkovDerivAt (fun t ↦ markovSub (f t) (g t)) (f' + markovSub 0 g') x := by
  rcases hdiff with ⟨hf_inc, hg_dec⟩ | ⟨hf_dec, hg_inc⟩
  · exact thm4_1_inc_dec hΩ hf hg hf_inc hg_dec
  · exact thm4_1_dec_inc hΩ hf hg hf_dec hg_inc

/-- **Theorem 4.1(i) on an open set $\Omega$ (`main.tex:631-638`)**: `markovDeriv` identities on an
open domain $\Omega \subseteq \mathbb{R}$ where $\hat{f}, \hat{g}$ are equally $\mu$-monotonic. -/
theorem thm4_1_equally_monotonic_on {f g : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hf : ∀ x ∈ Ω, MarkovDifferentiableAt f x)
    (hg : ∀ x ∈ Ω, MarkovDifferentiableAt g x)
    (heq : (IsMuIncreasing1D f Ω ∧ IsMuIncreasing1D g Ω) ∨
      (IsMuDecreasing1D f Ω ∧ IsMuDecreasing1D g Ω)) :
    ∀ x ∈ Ω,
      markovDeriv (fun t ↦ f t + g t) x = markovDeriv f x + markovDeriv g x ∧
      markovDeriv (fun t ↦ markovSub (f t) (g t)) x =
        markovSub (markovDeriv f x) (markovDeriv g x) := by
  intro x hx
  obtain ⟨h1, h2⟩ := thm4_1_equally_monotonic (hΩ.mem_nhds hx)
    (hf x hx).hasMarkovDerivAt (hg x hx).hasMarkovDerivAt heq
  exact ⟨h1.markovDeriv, h2.markovDeriv⟩

/-- **Theorem 4.1(ii) on an open set $\Omega$ (`main.tex:631-638`)**: `markovDeriv` identities on
an open domain $\Omega \subseteq \mathbb{R}$ where $\hat{f}, \hat{g}$ are differently
$\mu$-monotonic. -/
theorem thm4_1_differently_monotonic_on {f g : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hf : ∀ x ∈ Ω, MarkovDifferentiableAt f x)
    (hg : ∀ x ∈ Ω, MarkovDifferentiableAt g x)
    (hdiff : (IsMuIncreasing1D f Ω ∧ IsMuDecreasing1D g Ω) ∨
      (IsMuDecreasing1D f Ω ∧ IsMuIncreasing1D g Ω)) :
    ∀ x ∈ Ω,
      markovDeriv (fun t ↦ f t + g t) x =
        markovSub (markovDeriv f x) (markovSub 0 (markovDeriv g x)) ∧
      markovDeriv (fun t ↦ markovSub (f t) (g t)) x =
        markovDeriv f x + markovSub 0 (markovDeriv g x) := by
  intro x hx
  obtain ⟨h1, h2⟩ := thm4_1_differently_monotonic (hΩ.mem_nhds hx)
    (hf x hx).hasMarkovDerivAt (hg x hx).hasMarkovDerivAt hdiff
  exact ⟨h1.markovDeriv, h2.markovDeriv⟩

/-! ### Theorem 4.2 (`main.tex:642-645`, Markov 1979 Theorem 9) -/

/-- **Theorem 4.2 (`main.tex:642-645`, open interior)**:
if $\alpha < \beta$, $\hat{f}$ is continuous on $[\alpha, \beta]$, and $\hat{f}$ is
gH-differentiable on $(\alpha, \beta)$, then
$\hat{f}(\beta) \ominus_{gH} \hat{f}(\alpha) \subseteq
\bigcup_{\xi \in (\alpha, \beta)} (\beta - \alpha)\hat{f}'(\xi)$. -/
theorem thm4_2_meanValue_Ioo {f : ℝ → NonemptyInterval ℝ} {α β : ℝ}
    (hαβ : α < β) (hc : ContinuousOn f (Icc α β))
    (hd : ∀ ξ ∈ Ioo α β, MarkovDifferentiableAt f ξ) :
    ((markovSub (f β) (f α) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ ξ ∈ Ioo α β, (((β - α) • markovDeriv f ξ : NonemptyInterval ℝ) : Set ℝ) :=
  markovSub_subset_iUnion_smul_markovDeriv_Ioo hαβ hc fun ξ hξ ↦ (hd ξ hξ).hasMarkovDerivAt

/-- **Theorem 4.2 (`main.tex:642-645`, closed interval)**:
if $\alpha \le \beta$, $\hat{f}$ is continuous on $\Delta = [\alpha, \beta]$, and $\hat{f}$ is
gH-differentiable on $(\alpha, \beta)$, then
$\hat{f}(\beta) \ominus_{gH} \hat{f}(\alpha) \subseteq
\bigcup_{\xi \in \Delta} (\beta - \alpha)\hat{f}'(\xi)$. -/
theorem thm4_2_meanValue_Icc {f : ℝ → NonemptyInterval ℝ} {α β : ℝ}
    (hαβ : α ≤ β) (hc : ContinuousOn f (Icc α β))
    (hd : ∀ ξ ∈ Ioo α β, MarkovDifferentiableAt f ξ) :
    ((markovSub (f β) (f α) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ ξ ∈ Icc α β, (((β - α) • markovDeriv f ξ : NonemptyInterval ℝ) : Set ℝ) := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · intro z hz
    simp only [markovSub_self, coe_zero, Set.mem_zero] at hz
    subst hz
    refine mem_iUnion₂.mpr ⟨α, left_mem_Icc.mpr le_rfl, ?_⟩
    simp
  · intro z hz
    obtain ⟨ξ, hξ, hzξ⟩ := mem_iUnion₂.mp (thm4_2_meanValue_Ioo hlt hc hd hz)
    exact mem_iUnion₂.mpr ⟨ξ, Ioo_subset_Icc_self hξ, hzξ⟩

/-! ### Theorem 4.3: Counterexample and Cauchy/Lagrange Repairs -/

/-- **Counterexample to Theorem 4.3**:
for $\hat{f}(t) = [t \vee (2 - t)]$ on $\Delta = [0, 1]$ with $a = 0$, $x = 1$, and $n = 2$,
$\hat{f}, \hat{f}', \hat{f}''$ exist and are $\mu$-monotonic on $[0, 1]$ (with $\hat{f}$
$\mu$-decreasing), and both $\hat{\phi}_1(t) = \hat{f}(t)$ and
$\hat{\phi}_2(t) = (1 - t)\hat{f}'(t)$ are $\mu$-decreasing on $[0, 1]$, yet
$\hat{f}(1) \ominus_{gH} (\hat{f}(0) \oplus \hat{f}'(0)) = [-2, 2] \not\subseteq \{0\}$. -/
theorem thm4_3_counterexample :
    ∃ (f : ℝ → NonemptyInterval ℝ) (a x : ℝ) (n : ℕ),
      1 ≤ n ∧ a < x ∧
      HasIteratedMarkovDerivOn f n (Icc a x) ∧
      (∀ k ≤ n, IsMuMonotonic1D (iteratedMarkovDeriv k f) (Icc a x)) ∧
      (∀ k < n, IsMuMonotonic1D
        (fun t ↦ ((x - t) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f t) (Icc a x)) ∧
      ¬ (((markovSub (f x)
          (∑ k ∈ Finset.range n,
            ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a) :
          NonemptyInterval ℝ) : Set ℝ) ⊆
        ⋃ θ ∈ Icc (0 : ℝ) 1,
          ((((x - a) ^ n * (1 - θ) ^ (n - 1) / ((n - 1).factorial : ℝ)) •
            iteratedMarkovDeriv n f (a + θ * (x - a)) : NonemptyInterval ℝ) : Set ℝ)) := by
  let f : ℝ → NonemptyInterval ℝ := fun t ↦ unordered t (2 - t)
  let c₁ : NonemptyInterval ℝ := ⟨(-1, 1), by norm_num⟩
  have hf1 : ∀ t : ℝ, HasMarkovDerivAt f c₁ t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) - s) (-1) t := by
      have h := (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
      exact h.congr_deriv (by norm_num)
    have hd := HasMarkovDerivAt.of_unordered_endpoints h1 h2
    have hc1 : unordered (1 : ℝ) (-1) = c₁ := by ext <;> norm_num [c₁]
    rwa [hc1] at hd
  have hiter1 : iteratedMarkovDeriv 1 f = fun _ ↦ c₁ := by
    ext t
    · exact congrArg (fun q : NonemptyInterval ℝ ↦ q.fst) (hf1 t).markovDeriv
    · exact congrArg (fun q : NonemptyInterval ℝ ↦ q.snd) (hf1 t).markovDeriv
  have hiter2 : iteratedMarkovDeriv 2 f = fun _ ↦ 0 := by
    ext t
    · rw [iteratedMarkovDeriv_succ, hiter1, markovDeriv_const]
    · rw [iteratedMarkovDeriv_succ, hiter1, markovDeriv_const]
  refine ⟨f, 0, 1, 2, by norm_num, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro k hk t _
    interval_cases k
    · exact ⟨c₁, hf1 t⟩
    · refine ⟨0, ?_⟩
      rw [hiter1]
      exact hasMarkovDerivAt_const c₁ t
  · intro k hk
    rw [isMuMonotonic1D_iff]
    interval_cases k
    · refine Or.inr ?_
      rw [isMuDecreasing1D_iff]
      intro t₁ t₂ ht₁ ht₂ hlt
      have hs1 : intervalSpread (f t₁) = 2 - 2 * t₁ := by
        simp only [f, intervalSpread_unordered]
        rw [abs_of_nonneg (by linarith [ht₁.2])]
        ring
      have hs2 : intervalSpread (f t₂) = 2 - 2 * t₂ := by
        simp only [f, intervalSpread_unordered]
        rw [abs_of_nonneg (by linarith [ht₂.2])]
        ring
      rw [iteratedMarkovDeriv_zero, hs1, hs2]
      linarith
    · refine Or.inl ?_
      rw [isMuIncreasing1D_iff]
      intro t₁ t₂ _ _ _
      rw [hiter1]
    · refine Or.inl ?_
      rw [isMuIncreasing1D_iff]
      intro t₁ t₂ _ _ _
      rw [hiter2]
  · intro k hk
    rw [isMuMonotonic1D_iff]
    interval_cases k
    · refine Or.inr ?_
      rw [isMuDecreasing1D_iff]
      intro t₁ t₂ ht₁ ht₂ _
      have hs1 : intervalSpread (((1 - t₁) ^ 0 / (Nat.factorial 0 : ℝ)) •
          iteratedMarkovDeriv 0 f t₁) = 2 - 2 * t₁ := by
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
          iteratedMarkovDeriv_zero, f, intervalSpread_unordered]
        rw [abs_of_nonneg (by linarith [ht₁.2])]
        ring
      have hs2 : intervalSpread (((1 - t₂) ^ 0 / (Nat.factorial 0 : ℝ)) •
          iteratedMarkovDeriv 0 f t₂) = 2 - 2 * t₂ := by
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
          iteratedMarkovDeriv_zero, f, intervalSpread_unordered]
        rw [abs_of_nonneg (by linarith [ht₂.2])]
        ring
      rw [hs1, hs2]
      linarith
    · refine Or.inr ?_
      rw [isMuDecreasing1D_iff]
      intro t₁ t₂ ht₁ ht₂ _
      have hc1 : intervalSpread c₁ = 2 := by norm_num [intervalSpread_def, c₁]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, hiter1, intervalSpread_smul,
        hc1, abs_of_nonneg (sub_nonneg.mpr ht₁.2), abs_of_nonneg (sub_nonneg.mpr ht₂.2)]
      linarith
  · intro hsub
    have hf0 : f 0 = ⟨(0, 2), by norm_num⟩ := by ext <;> norm_num [f]
    have hf1_val : f 1 = NonemptyInterval.pure 1 := by ext <;> norm_num [f]
    have hsum : (∑ k ∈ Finset.range 2,
        ((1 - (0 : ℝ)) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f 0) =
        ⟨(-1, 3), by norm_num⟩ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
        iteratedMarkovDeriv_zero, hf0, pow_one, Nat.factorial_one, hiter1]
      ext <;> norm_num [c₁]
    have hmem : (2 : ℝ) ∈ (markovSub (f 1)
        (∑ k ∈ Finset.range 2,
          ((1 - (0 : ℝ)) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f 0) :
        NonemptyInterval ℝ) := by
      rw [hsum, hf1_val, markovSub_def]
      have heq : unordered ((NonemptyInterval.pure (1 : ℝ)).fst - (-1))
          ((NonemptyInterval.pure (1 : ℝ)).snd - 3) = ⟨(-2, 2), by norm_num⟩ := by
        ext <;> norm_num
      rw [heq]
      exact ⟨by norm_num, le_rfl⟩
    have hmem_rhs := hsub hmem
    simp only [mem_iUnion] at hmem_rhs
    rcases hmem_rhs with ⟨_, _, h20⟩
    rw [hiter2, NonemptyInterval.smul_zero, coe_zero, Set.mem_zero] at h20
    norm_num at h20

end Papers.arxiv_1902_10561
