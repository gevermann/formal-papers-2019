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
public import PaperLib.Analysis.IntervalCalculus.MarkovDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Single-Variable Interval Taylor Theorems (Cauchy and Lagrange Forms)

This module formalizes the repaired Cauchy and Lagrange Taylor expansion theorems of Section 4.1
of Priyanka Roy and Geetanjali Panda, *"Expansion of Generalized Hukuhara Differentiable Interval
Valued Function"*, `arXiv:1902.10561` (`main.tex`, Theorem 4.3 ), built on
`Papers.arxiv_1902_10561.SingleVarExpansion`.

## Main declarations

* `iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D`: endpoint characterization of higher-order
  gH-derivatives when $\hat{f}, \hat{f}', \dots, \hat{f}^{(n-1)}$ are $\mu$-increasing on an open
  set $\Omega \subseteq \mathbb{R}$.
* `thm4_3_cauchy_repair_Ioo`, `thm4_3_cauchy_repair`: repaired Cauchy-remainder interval Taylor
  expansion (Theorem 4.3, Equation (15) ) requiring $\hat{f}, \dots, \hat{f}^{(n-1)}$
  to be $\mu$-increasing on $\Omega$.
* `thm4_3_lagrange_repair`: repaired Lagrange-remainder interval Taylor expansion requiring
  continuity of $\hat{f}^{(n)}$ on $[a, x]$.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`, lines 646–721):
  * Theorem 4.3  &
    Eq. (15)  -> `thm4_3_cauchy_repair_Ioo`, `thm4_3_cauchy_repair`,
    `thm4_3_lagrange_repair`

## Formalization Notes

Theorem 4.3 assumes only $\mu$-monotonicity rather than $\mu$-increasingness of
$\hat{f}, \hat{f}', \dots, \hat{f}^{(n-1)}$ (`SingleVarExpansion.thm4_3_counterexample`). The
theorems here formalize the sharp repaired statements under $\mu$-increasingness.
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

/-- Endpoint iterated-derivative identification when $\hat{f}, \dots, \hat{f}^{(n-1)}$ are
$\mu$-increasing on an open set $\Omega \subseteq \mathbb{R}$. -/
theorem iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D
    {f : ℝ → NonemptyInterval ℝ} {n : ℕ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hf_diff : HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ k < n, IsMuIncreasing1D (iteratedMarkovDeriv k f) Ω) :
    ∀ k ≤ n, ∀ t ∈ Ω,
      (iteratedMarkovDeriv k f t).fst = iteratedDeriv k (fun s ↦ (f s).fst) t ∧
      (iteratedMarkovDeriv k f t).snd = iteratedDeriv k (fun s ↦ (f s).snd) t ∧
      (k < n →
        HasDerivAt (iteratedDeriv k (fun s ↦ (f s).fst))
          ((iteratedMarkovDeriv (k + 1) f t).fst) t ∧
        HasDerivAt (iteratedDeriv k (fun s ↦ (f s).snd))
          ((iteratedMarkovDeriv (k + 1) f t).snd) t) := by
  intro k
  induction k with
  | zero =>
    intro _ t ht
    refine ⟨rfl, rfl, fun h0 ↦ ?_⟩
    exact endpoints_hasDerivAt_of_isMuIncreasing1D (hΩ.mem_nhds ht)
      (hf_diff.hasMarkovDerivAt h0 ht) (hf_inc 0 h0)
  | succ k ih =>
    intro hk1 t ht
    have hk : k < n := Nat.lt_of_succ_le hk1
    obtain ⟨_, _, hderiv_k⟩ := ih hk.le t ht
    obtain ⟨hdfst_k, hdsnd_k⟩ := hderiv_k hk
    have hfst_eq : (iteratedMarkovDeriv (k + 1) f t).fst =
        iteratedDeriv (k + 1) (fun s ↦ (f s).fst) t := by
      rw [iteratedDeriv_succ, hdfst_k.deriv]
    have hsnd_eq : (iteratedMarkovDeriv (k + 1) f t).snd =
        iteratedDeriv (k + 1) (fun s ↦ (f s).snd) t := by
      rw [iteratedDeriv_succ, hdsnd_k.deriv]
    refine ⟨hfst_eq, hsnd_eq, fun hk1_lt ↦ ?_⟩
    obtain ⟨hdfst_next, hdsnd_next⟩ := endpoints_hasDerivAt_of_isMuIncreasing1D (hΩ.mem_nhds ht)
      (hf_diff.hasMarkovDerivAt hk1_lt ht) (hf_inc (k + 1) hk1_lt)
    have hev_fst : (fun s ↦ (iteratedMarkovDeriv (k + 1) f s).fst) =ᶠ[𝓝 t]
        iteratedDeriv (k + 1) (fun s ↦ (f s).fst) := by
      filter_upwards [hΩ.mem_nhds ht] with s hs
      have hks := ((ih hk.le s hs).2.2 hk).1
      rw [iteratedDeriv_succ, hks.deriv]
    have hev_snd : (fun s ↦ (iteratedMarkovDeriv (k + 1) f s).snd) =ᶠ[𝓝 t]
        iteratedDeriv (k + 1) (fun s ↦ (f s).snd) := by
      filter_upwards [hΩ.mem_nhds ht] with s hs
      have hks := ((ih hk.le s hs).2.2 hk).2
      rw [iteratedDeriv_succ, hks.deriv]
    exact ⟨hdfst_next.congr_of_eventuallyEq hev_fst.symm,
      hdsnd_next.congr_of_eventuallyEq hev_snd.symm⟩

private lemma hasDerivAt_taylor_coeff_mul {g : ℕ → ℝ → ℝ} {x t : ℝ} {k : ℕ}
    (hg : HasDerivAt (g k) (g (k + 1) t) t) :
    HasDerivAt (fun s ↦ ((x - s) ^ k / (k.factorial : ℝ)) * g k s)
      (((x - t) ^ k / (k.factorial : ℝ)) * g (k + 1) t -
        if k = 0 then 0 else ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * g k t) t := by
  cases k with
  | zero =>
    simpa using hg
  | succ m =>
    have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
      have h := (hasDerivAt_const t x).sub (hasDerivAt_id t)
      exact h.congr_deriv (by norm_num)
    have hpow : HasDerivAt (fun s : ℝ ↦ (x - s) ^ (m + 1))
        ((m + 1 : ℝ) * (x - t) ^ m * (-1)) t := by
      refine (hsub.pow (m + 1)).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hdiv : HasDerivAt (fun s : ℝ ↦ (x - s) ^ (m + 1) / ((m + 1).factorial : ℝ))
        (-((x - t) ^ m / (m.factorial : ℝ))) t := by
      have hdiv0 := hpow.div_const (((m + 1).factorial : ℝ))
      refine hdiv0.congr_deriv ?_
      have hfac : (((m + 1).factorial : ℝ)) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp
    have hmul := hdiv.mul hg
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine hmul.congr_deriv ?_
    ring

private lemma hasDerivAt_taylor_aux_sum (g : ℕ → ℝ → ℝ) (x t : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hg : ∀ k < n, HasDerivAt (g k) (g (k + 1) t) t) :
    HasDerivAt (fun s ↦ ∑ k ∈ Finset.range n, ((x - s) ^ k / (k.factorial : ℝ)) * g k s)
      (((x - t) ^ (n - 1) / ((n - 1).factorial : ℝ)) * g n t) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.range n, ((x - s) ^ k / (k.factorial : ℝ)) * g k s)
      (∑ k ∈ Finset.range n, (((x - t) ^ k / (k.factorial : ℝ)) * g (k + 1) t -
        if k = 0 then 0 else ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * g k t)) t := by
    have h := HasDerivAt.sum (u := Finset.range n)
      (A := fun k s ↦ ((x - s) ^ k / (k.factorial : ℝ)) * g k s)
      (A' := fun k ↦ ((x - t) ^ k / (k.factorial : ℝ)) * g (k + 1) t -
        if k = 0 then 0 else ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * g k t)
      fun k hk ↦ hasDerivAt_taylor_coeff_mul (hg k (Finset.mem_range.mp hk))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    change (∑ k ∈ Finset.range n, ((x - s) ^ k / (k.factorial : ℝ)) * g k s) =
      (∑ i ∈ Finset.range n, fun r ↦ ((x - r) ^ i / (i.factorial : ℝ)) * g i r) s
    rw [Finset.sum_apply]
  refine hsum.congr_deriv ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one]
  clear hn hg hsum
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- **Repaired Theorem 4.3 (Cauchy form on `(0, 1)`)**:
if $n \ge 1$, $a < x$, $[a, x] \subseteq \Omega$ with $\Omega$ open, $\hat{f}$ is $n$ times
gH-differentiable on $\Omega$, and $\hat{f}, \hat{f}', \dots, \hat{f}^{(n-1)}$ are
$\mu$-increasing on $\Omega$, then
$$\hat{f}(x) \ominus_{gH} \sum_{k=0}^{n-1} \frac{(x-a)^k}{k!}\hat{f}^{(k)}(a)
\subseteq \bigcup_{\theta \in (0, 1)} \frac{(x-a)^n (1-\theta)^{n-1}}{(n-1)!}
\hat{f}^{(n)}(a + \theta(x-a)).$$ -/
theorem thm4_3_cauchy_repair_Ioo {f : ℝ → NonemptyInterval ℝ} {a x : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hn : 1 ≤ n) (hax : a < x) (hΩ : IsOpen Ω) (hΔ : Icc a x ⊆ Ω)
    (hf_diff : HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ k < n, IsMuIncreasing1D (iteratedMarkovDeriv k f) Ω) :
    ((markovSub (f x)
        (∑ k ∈ Finset.range n,
          ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a) :
        NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ θ ∈ Ioo (0 : ℝ) 1,
        ((((x - a) ^ n * (1 - θ) ^ (n - 1) / ((n - 1).factorial : ℝ)) •
          iteratedMarkovDeriv n f (a + θ * (x - a)) : NonemptyInterval ℝ) : Set ℝ) := by
  let Φ : ℝ → NonemptyInterval ℝ := fun t ↦
    ∑ k ∈ Finset.range n, ((x - t) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f t
  let u : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range n,
      ((x - t) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ (f s).fst) t
  let v : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range n,
      ((x - t) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ (f s).snd) t
  have hend := iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D hΩ hf_diff hf_inc
  have hΦ_fst : ∀ t ∈ Icc a x, (Φ t).fst = u t := by
    intro t ht
    have htΩ : t ∈ Ω := hΔ ht
    have hnonneg : ∀ k : ℕ, 0 ≤ (x - t) ^ k / (k.factorial : ℝ) :=
      fun k ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (Nat.cast_nonneg _)
    simp only [Φ, u, fst_finset_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    rw [smul_of_nonneg (hnonneg k)]
    change ((x - t) ^ k / (k.factorial : ℝ)) * (iteratedMarkovDeriv k f t).fst = _
    rw [(hend k hkn t htΩ).1]
  have hΦ_snd : ∀ t ∈ Icc a x, (Φ t).snd = v t := by
    intro t ht
    have htΩ : t ∈ Ω := hΔ ht
    have hnonneg : ∀ k : ℕ, 0 ≤ (x - t) ^ k / (k.factorial : ℝ) :=
      fun k ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (Nat.cast_nonneg _)
    simp only [Φ, v, snd_finset_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    rw [smul_of_nonneg (hnonneg k)]
    change ((x - t) ^ k / (k.factorial : ℝ)) * (iteratedMarkovDeriv k f t).snd = _
    rw [(hend k hkn t htΩ).2.1]
  have hu_deriv : ∀ t ∈ Ω, HasDerivAt u
      (((x - t) ^ (n - 1) / ((n - 1).factorial : ℝ)) * (iteratedMarkovDeriv n f t).fst) t := by
    intro t ht
    let gf : ℕ → ℝ → ℝ := fun k s ↦
      if k < n then iteratedDeriv k (fun r ↦ (f r).fst) s
      else if k = n then (iteratedMarkovDeriv n f s).fst else 0
    have hu_eq : u = fun s ↦ ∑ k ∈ Finset.range n,
        ((x - s) ^ k / (k.factorial : ℝ)) * gf k s := by
      ext s
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [gf, Finset.mem_range.mp hk]
    rw [hu_eq]
    have hgf : ∀ k < n, HasDerivAt (gf k) (gf (k + 1) t) t := by
      intro k hk
      have hcongr : gf k = iteratedDeriv k (fun r ↦ (f r).fst) := by
        ext s; simp [gf, hk]
      rw [hcongr]
      have hderiv := ((hend k hk.le t ht).2.2 hk).1
      by_cases hk1 : k + 1 < n
      · have hval : gf (k + 1) t = (iteratedMarkovDeriv (k + 1) f t).fst := by
          simp only [gf, hk1, ↓reduceIte]
          exact ((hend (k + 1) hk1.le t ht).1).symm
        rwa [hval]
      · have hkeq : k + 1 = n := by omega
        have hval : gf (k + 1) t = (iteratedMarkovDeriv (k + 1) f t).fst := by
          simp only [gf, hkeq, lt_self_iff_false, ↓reduceIte]
        rwa [hval]
    have hsum := hasDerivAt_taylor_aux_sum gf x t hn hgf
    have hgfn : gf n t = (iteratedMarkovDeriv n f t).fst := by
      simp [gf]
    rwa [hgfn] at hsum
  have hv_deriv : ∀ t ∈ Ω, HasDerivAt v
      (((x - t) ^ (n - 1) / ((n - 1).factorial : ℝ)) * (iteratedMarkovDeriv n f t).snd) t := by
    intro t ht
    let gs : ℕ → ℝ → ℝ := fun k s ↦
      if k < n then iteratedDeriv k (fun r ↦ (f r).snd) s
      else if k = n then (iteratedMarkovDeriv n f s).snd else 0
    have hv_eq : v = fun s ↦ ∑ k ∈ Finset.range n,
        ((x - s) ^ k / (k.factorial : ℝ)) * gs k s := by
      ext s
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [gs, Finset.mem_range.mp hk]
    rw [hv_eq]
    have hgs : ∀ k < n, HasDerivAt (gs k) (gs (k + 1) t) t := by
      intro k hk
      have hcongr : gs k = iteratedDeriv k (fun r ↦ (f r).snd) := by
        ext s; simp [gs, hk]
      rw [hcongr]
      have hderiv := ((hend k hk.le t ht).2.2 hk).2
      by_cases hk1 : k + 1 < n
      · have hval : gs (k + 1) t = (iteratedMarkovDeriv (k + 1) f t).snd := by
          simp only [gs, hk1, ↓reduceIte]
          exact ((hend (k + 1) hk1.le t ht).2.1).symm
        rwa [hval]
      · have hkeq : k + 1 = n := by omega
        have hval : gs (k + 1) t = (iteratedMarkovDeriv (k + 1) f t).snd := by
          simp only [gs, hkeq, lt_self_iff_false, ↓reduceIte]
        rwa [hval]
    have hsum := hasDerivAt_taylor_aux_sum gs x t hn hgs
    have hgsn : gs n t = (iteratedMarkovDeriv n f t).snd := by
      simp [gs]
    rwa [hgsn] at hsum
  have hΦ_cont : ContinuousOn Φ (Icc a x) := by
    have huc : ContinuousOn u (Icc a x) :=
      fun t ht ↦ (hu_deriv t (hΔ ht)).continuousAt.continuousWithinAt
    have hvc : ContinuousOn v (Icc a x) :=
      fun t ht ↦ (hv_deriv t (hΔ ht)).continuousAt.continuousWithinAt
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    refine Continuous.prodMk ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict] at huc
      exact huc.congr fun ⟨t, ht⟩ ↦ (hΦ_fst t ht).symm
    · rw [continuousOn_iff_continuous_domRestrict] at hvc
      exact hvc.congr fun ⟨t, ht⟩ ↦ (hΦ_snd t ht).symm
  have hΦ_deriv : ∀ ξ ∈ Ioo a x, HasMarkovDerivAt Φ
      (((x - ξ) ^ (n - 1) / ((n - 1).factorial : ℝ)) • iteratedMarkovDeriv n f ξ) ξ := by
    intro ξ hξ
    have hIoo_nhds : Ioo a x ∈ 𝓝 ξ := isOpen_Ioo.mem_nhds hξ
    have hsub_Icc : Ioo a x ⊆ Icc a x := Ioo_subset_Icc_self
    have hev_fst : (fun t ↦ (Φ t).fst) =ᶠ[𝓝 ξ] u := by
      filter_upwards [hIoo_nhds] with t ht
      exact hΦ_fst t (hsub_Icc ht)
    have hev_snd : (fun t ↦ (Φ t).snd) =ᶠ[𝓝 ξ] v := by
      filter_upwards [hIoo_nhds] with t ht
      exact hΦ_snd t (hsub_Icc ht)
    have h1 : HasDerivAt (fun t ↦ (Φ t).fst)
        (((x - ξ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * (iteratedMarkovDeriv n f ξ).fst) ξ :=
      (hu_deriv ξ (hΔ (hsub_Icc hξ))).congr_of_eventuallyEq hev_fst
    have h2 : HasDerivAt (fun t ↦ (Φ t).snd)
        (((x - ξ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * (iteratedMarkovDeriv n f ξ).snd) ξ :=
      (hv_deriv ξ (hΔ (hsub_Icc hξ))).congr_of_eventuallyEq hev_snd
    have hd := HasMarkovDerivAt.of_endpoints h1 h2
    have hc_nonneg : 0 ≤ (x - ξ) ^ (n - 1) / ((n - 1).factorial : ℝ) :=
      div_nonneg (pow_nonneg (sub_nonneg.mpr hξ.2.le) _) (Nat.cast_nonneg _)
    have hle : ((x - ξ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * (iteratedMarkovDeriv n f ξ).fst ≤
        ((x - ξ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * (iteratedMarkovDeriv n f ξ).snd :=
      mul_le_mul_of_nonneg_left (iteratedMarkovDeriv n f ξ).fst_le_snd hc_nonneg
    rwa [unordered_of_le hle, ← smul_of_nonneg hc_nonneg] at hd
  have hmvt := markovSub_subset_iUnion_smul_markovDeriv_Ioo hax hΦ_cont hΦ_deriv
  have hΦx : Φ x = f x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [Φ, Finset.sum_range_succ']
    have htail : (∑ k ∈ Finset.range m,
        ((x - x) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
          iteratedMarkovDeriv (k + 1) f x) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [sub_self, zero_pow (Nat.succ_ne_zero k)]
    rw [htail, zero_add, sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      iteratedMarkovDeriv_zero]
  have hΦa : Φ a = ∑ k ∈ Finset.range n,
      ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a := rfl
  rw [hΦx, hΦa] at hmvt
  intro z hz
  obtain ⟨ξ, hξ, hzξ⟩ := mem_iUnion₂.mp (hmvt hz)
  have hxa : 0 < x - a := sub_pos.mpr hax
  let θ := (ξ - a) / (x - a)
  have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (sub_pos.mpr hξ.1) hxa, (div_lt_one hxa).mpr (by linarith [hξ.2])⟩
  have hξ_eq : a + θ * (x - a) = ξ := by
    dsimp [θ]
    rw [div_mul_cancel₀ _ hxa.ne']
    ring
  have hxξ_eq : x - ξ = (1 - θ) * (x - a) := by
    dsimp [θ]
    field_simp [hxa.ne']
    ring
  have hscale : (x - a) * ((x - ξ) ^ (n - 1) / ((n - 1).factorial : ℝ)) =
      (x - a) ^ n * (1 - θ) ^ (n - 1) / ((n - 1).factorial : ℝ) := by
    rw [hxξ_eq, mul_pow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [Nat.succ_sub_one, pow_succ]
    ring
  refine mem_iUnion₂.mpr ⟨θ, hθ_mem, ?_⟩
  rw [hξ_eq]
  rwa [← mul_smul_real, hscale] at hzξ

/-- **Repaired Theorem 4.3 (, Cauchy form on `[0, 1]`)**:
closed-interval version of `thm4_3_cauchy_repair_Ioo` allowing $a \le x$. -/
theorem thm4_3_cauchy_repair {f : ℝ → NonemptyInterval ℝ} {a x : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hn : 1 ≤ n) (hax : a ≤ x) (hΩ : IsOpen Ω) (hΔ : Icc a x ⊆ Ω)
    (hf_diff : HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ k < n, IsMuIncreasing1D (iteratedMarkovDeriv k f) Ω) :
    ((markovSub (f x)
        (∑ k ∈ Finset.range n,
          ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a) :
        NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ θ ∈ Icc (0 : ℝ) 1,
        ((((x - a) ^ n * (1 - θ) ^ (n - 1) / ((n - 1).factorial : ℝ)) •
          iteratedMarkovDeriv n f (a + θ * (x - a)) : NonemptyInterval ℝ) : Set ℝ) := by
  rcases hax.eq_or_lt with rfl | hlt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    intro z hz
    have hpoly : (∑ k ∈ Finset.range (m + 1),
        ((a - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a) = f a := by
      rw [Finset.sum_range_succ']
      have htail : (∑ k ∈ Finset.range m,
          ((a - a) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
            iteratedMarkovDeriv (k + 1) f a) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [sub_self, zero_pow (Nat.succ_ne_zero k)]
      rw [htail, zero_add, sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_smul, iteratedMarkovDeriv_zero]
    rw [hpoly, markovSub_self, coe_zero, Set.mem_zero] at hz
    subst hz
    refine mem_iUnion₂.mpr ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
    simp [sub_self, zero_pow (Nat.succ_ne_zero m)]
  · intro z hz
    obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.mp (thm4_3_cauchy_repair_Ioo hn hlt hΩ hΔ hf_diff hf_inc hz)
    exact mem_iUnion₂.mpr ⟨θ, Ioo_subset_Icc_self hθ, hzθ⟩

private lemma contDiffOn_Icc_of_hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {a x : ℝ} {n : ℕ}
    {Ω : Set ℝ} (hax : a < x) (hΔ : Icc a x ⊆ Ω)
    (hf : ∀ k < n, ∀ t ∈ Ω, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont_top : ContinuousOn (iteratedDeriv n f) (Icc a x)) :
    ContDiffOn ℝ n f (Icc a x) := by
  induction n generalizing f with
  | zero =>
    simpa only [Nat.cast_zero, contDiffOn_zero, iteratedDeriv_zero] using hcont_top
  | succ n ih =>
    have hf_diff : DifferentiableOn ℝ f (Icc a x) := fun t ht ↦
      (hf 0 n.succ_pos t (hΔ ht)).differentiableAt.differentiableWithinAt
    have hderiv_within : EqOn (derivWithin f (Icc a x)) (deriv f) (Icc a x) := fun t ht ↦ by
      simpa only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] using
        (hf 0 n.succ_pos t (hΔ ht)).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hax) t ht)
    have hcont_deriv : ContDiffOn ℝ n (deriv f) (Icc a x) := by
      refine ih ?_ ?_
      · intro k hk t ht
        have h1 := hf (k + 1) (Nat.succ_lt_succ hk) t ht
        rwa [iteratedDeriv_succ', iteratedDeriv_succ'] at h1
      · simpa only [← iteratedDeriv_succ'] using hcont_top
    exact (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hax)).mpr
      ⟨hf_diff, fun h ↦ absurd h (by simp), hcont_deriv.congr hderiv_within⟩

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → ℝ} {a x : ℝ} {k : ℕ}
    {Ω : Set ℝ} (hax : a < x) (hΔ : Icc a x ⊆ Ω)
    (hf : ∀ j < k, ∀ t ∈ Ω, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t) :
    ∀ t ∈ Icc a x, iteratedDerivWithin k f (Icc a x) t = iteratedDeriv k f t := by
  induction k generalizing f with
  | zero => intro t _; rw [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | succ k ih =>
    intro t ht
    rw [iteratedDerivWithin_succ', iteratedDeriv_succ']
    have h1 : ∀ j < k, ∀ s ∈ Ω,
        HasDerivAt (iteratedDeriv j (deriv f)) (iteratedDeriv (j + 1) (deriv f) s) s := by
      intro j hj s hs
      have h := hf (j + 1) (Nat.succ_lt_succ hj) s hs
      rwa [iteratedDeriv_succ', iteratedDeriv_succ'] at h
    have hdw_eq : EqOn (derivWithin f (Icc a x)) (deriv f) (Icc a x) := fun s hs ↦ by
      simpa only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] using
        (hf 0 k.succ_pos s (hΔ hs)).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hax) s hs)
    rw [iteratedDerivWithin_congr hdw_eq ht]
    exact ih h1 t ht

/-- **Repaired Theorem 4.3 (Lagrange remainder form)**:
if $n \ge 1$, $a \le x$, $[a, x] \subseteq \Omega$ with $\Omega$ open, $\hat{f}$ is $n$ times
gH-differentiable on $\Omega$, $\hat{f}, \hat{f}', \dots, \hat{f}^{(n-1)}$ are $\mu$-increasing
on $\Omega$, and $\hat{f}^{(n)}$ is continuous on $[a, x]$, then
$$\hat{f}(x) \ominus_{gH} \sum_{k=0}^{n-1} \frac{(x-a)^k}{k!}\hat{f}^{(k)}(a)
\subseteq \bigcup_{\xi \in [a, x]} \frac{(x-a)^n}{n!} \hat{f}^{(n)}(\xi).$$ -/
theorem thm4_3_lagrange_repair {f : ℝ → NonemptyInterval ℝ} {a x : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hn : 1 ≤ n) (hax : a ≤ x) (hΩ : IsOpen Ω) (hΔ : Icc a x ⊆ Ω)
    (hf_diff : HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ k < n, IsMuIncreasing1D (iteratedMarkovDeriv k f) Ω)
    (hc : ContinuousOn (iteratedMarkovDeriv n f) (Icc a x)) :
    ((markovSub (f x)
        (∑ k ∈ Finset.range n,
          ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a) :
        NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ ξ ∈ Icc a x,
        ((((x - a) ^ n / (n.factorial : ℝ)) • iteratedMarkovDeriv n f ξ :
          NonemptyInterval ℝ) : Set ℝ) := by
  rcases hax.eq_or_lt with rfl | hlt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    intro z hz
    have hpoly : (∑ k ∈ Finset.range (m + 1),
        ((a - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a) = f a := by
      rw [Finset.sum_range_succ']
      have htail : (∑ k ∈ Finset.range m,
          ((a - a) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
            iteratedMarkovDeriv (k + 1) f a) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [sub_self, zero_pow (Nat.succ_ne_zero k)]
      rw [htail, zero_add, sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_smul, iteratedMarkovDeriv_zero]
    rw [hpoly, markovSub_self, coe_zero, Set.mem_zero] at hz
    subst hz
    refine mem_iUnion₂.mpr ⟨a, left_mem_Icc.mpr le_rfl, ?_⟩
    simp [sub_self, zero_pow (Nat.succ_ne_zero m)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hend := iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D hΩ hf_diff hf_inc
    have hderiv_fst : ∀ k < m + 1, ∀ t ∈ Ω,
        HasDerivAt (iteratedDeriv k (fun s ↦ (f s).fst))
          (iteratedDeriv (k + 1) (fun s ↦ (f s).fst) t) t := by
      intro k hk t ht
      have h1 := ((hend k hk.le t ht).2.2 hk).1
      rwa [(hend (k + 1) hk t ht).1] at h1
    have hderiv_snd : ∀ k < m + 1, ∀ t ∈ Ω,
        HasDerivAt (iteratedDeriv k (fun s ↦ (f s).snd))
          (iteratedDeriv (k + 1) (fun s ↦ (f s).snd) t) t := by
      intro k hk t ht
      have h1 := ((hend k hk.le t ht).2.2 hk).2
      rwa [(hend (k + 1) hk t ht).2.1] at h1
    have htop_fst : ContinuousOn (iteratedDeriv (m + 1) (fun s ↦ (f s).fst)) (Icc a x) :=
      (continuous_fst.comp_continuousOn hc).congr fun t ht ↦
        ((hend (m + 1) le_rfl t (hΔ ht)).1).symm
    have htop_snd : ContinuousOn (iteratedDeriv (m + 1) (fun s ↦ (f s).snd)) (Icc a x) :=
      (continuous_snd.comp_continuousOn hc).congr fun t ht ↦
        ((hend (m + 1) le_rfl t (hΔ ht)).2.1).symm
    have hcd_fst := contDiffOn_Icc_of_hasDerivAt_iteratedDeriv hlt hΔ hderiv_fst htop_fst
    have hcd_snd := contDiffOn_Icc_of_hasDerivAt_iteratedDeriv hlt hΔ hderiv_snd htop_snd
    have huIcc : uIcc a x = Icc a x := Set.uIcc_of_le hlt.le
    have hlag_fst : ∃ ξ₁ ∈ Ioo a x,
        (f x).fst - taylorWithinEval (fun s ↦ (f s).fst) m (Icc a x) a x =
          iteratedDeriv (m + 1) (fun s ↦ (f s).fst) ξ₁ *
            (x - a) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hcd' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (fun s ↦ (f s).fst) (uIcc a x) := by
        simpa only [huIcc, Nat.cast_add, Nat.cast_one] using hcd_fst
      obtain ⟨ξ₁, hξ₁, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hlt.ne hcd'
      refine ⟨ξ₁, by simpa only [uIoo_of_le hlt.le] using hξ₁, ?_⟩
      simpa only [huIcc] using heq
    have hlag_snd : ∃ ξ₂ ∈ Ioo a x,
        (f x).snd - taylorWithinEval (fun s ↦ (f s).snd) m (Icc a x) a x =
          iteratedDeriv (m + 1) (fun s ↦ (f s).snd) ξ₂ *
            (x - a) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hcd' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (fun s ↦ (f s).snd) (uIcc a x) := by
        simpa only [huIcc, Nat.cast_add, Nat.cast_one] using hcd_snd
      obtain ⟨ξ₂, hξ₂, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hlt.ne hcd'
      refine ⟨ξ₂, by simpa only [uIoo_of_le hlt.le] using hξ₂, ?_⟩
      simpa only [huIcc] using heq
    have hpoly_fst : (∑ k ∈ Finset.range (m + 1),
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a).fst =
        taylorWithinEval (fun s ↦ (f s).fst) m (Icc a x) a x := by
      rw [fst_finset_sum, taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hid := iteratedDerivWithin_Icc_eq_iteratedDeriv (k := k) hlt hΔ
        fun j hj t ht ↦ hderiv_fst j (Nat.lt_of_lt_of_le hj (Nat.le_succ_of_le hkm)) t ht
      rw [smul_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hlt.le) k) (Nat.cast_nonneg _))]
      change ((x - a) ^ k / (k.factorial : ℝ)) * (iteratedMarkovDeriv k f a).fst =
        ((k.factorial : ℝ)⁻¹ * (x - a) ^ k) *
          iteratedDerivWithin k (fun s ↦ (f s).fst) (Icc a x) a
      rw [(hend k (Nat.le_succ_of_le hkm) a (hΔ (left_mem_Icc.mpr hlt.le))).1,
        hid a (left_mem_Icc.mpr hlt.le)]
      ring
    have hpoly_snd : (∑ k ∈ Finset.range (m + 1),
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a).snd =
        taylorWithinEval (fun s ↦ (f s).snd) m (Icc a x) a x := by
      rw [snd_finset_sum, taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hid := iteratedDerivWithin_Icc_eq_iteratedDeriv (k := k) hlt hΔ
        fun j hj t ht ↦ hderiv_snd j (Nat.lt_of_lt_of_le hj (Nat.le_succ_of_le hkm)) t ht
      rw [smul_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hlt.le) k) (Nat.cast_nonneg _))]
      change ((x - a) ^ k / (k.factorial : ℝ)) * (iteratedMarkovDeriv k f a).snd =
        ((k.factorial : ℝ)⁻¹ * (x - a) ^ k) *
          iteratedDerivWithin k (fun s ↦ (f s).snd) (Icc a x) a
      rw [(hend k (Nat.le_succ_of_le hkm) a (hΔ (left_mem_Icc.mpr hlt.le))).2.1,
        hid a (left_mem_Icc.mpr hlt.le)]
      ring
    rcases hlag_fst with ⟨ξ₁, hξ₁, heq₁⟩
    rcases hlag_snd with ⟨ξ₂, hξ₂, heq₂⟩
    let c := (x - a) ^ (m + 1) / ((m + 1).factorial : ℝ)
    let U : Set ℝ := ⋃ ξ ∈ Icc a x,
      ((c • iteratedMarkovDeriv (m + 1) f ξ : NonemptyInterval ℝ) : Set ℝ)
    have hmem1 : (f x).fst - (∑ k ∈ Finset.range (m + 1),
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a).fst ∈ U := by
      rw [hpoly_fst, heq₁]
      refine mem_iUnion₂.mpr ⟨ξ₁, Ioo_subset_Icc_self hξ₁, ?_⟩
      have heq_mul : iteratedDeriv (m + 1) (fun s ↦ (f s).fst) ξ₁ *
          (x - a) ^ (m + 1) / ((m + 1).factorial : ℝ) =
          c * (iteratedMarkovDeriv (m + 1) f ξ₁).fst := by
        rw [(hend (m + 1) le_rfl ξ₁ (hΔ (Ioo_subset_Icc_self hξ₁))).1]; dsimp [c]; ring
      rw [heq_mul]
      exact smul_mem_smul (left_mem_Icc.mpr (iteratedMarkovDeriv (m + 1) f ξ₁).fst_le_snd)
    have hmem2 : (f x).snd - (∑ k ∈ Finset.range (m + 1),
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a).snd ∈ U := by
      rw [hpoly_snd, heq₂]
      refine mem_iUnion₂.mpr ⟨ξ₂, Ioo_subset_Icc_self hξ₂, ?_⟩
      have heq_mul : iteratedDeriv (m + 1) (fun s ↦ (f s).snd) ξ₂ *
          (x - a) ^ (m + 1) / ((m + 1).factorial : ℝ) =
          c * (iteratedMarkovDeriv (m + 1) f ξ₂).snd := by
        rw [(hend (m + 1) le_rfl ξ₂ (hΔ (Ioo_subset_Icc_self hξ₂))).2.1]; dsimp [c]; ring
      rw [heq_mul]
      exact smul_mem_smul (right_mem_Icc.mpr (iteratedMarkovDeriv (m + 1) f ξ₂).fst_le_snd)
    have hordU : OrdConnected U := by
      rw [ordConnected_iff]
      intro y₁ hy₁ y₂ hy₂ hy_le z hz
      obtain ⟨t₁, ht₁, hzy₁⟩ := mem_iUnion₂.mp hy₁
      obtain ⟨t₂, ht₂, hzy₂⟩ := mem_iUnion₂.mp hy₂
      by_cases h1 : z ∈ (c • iteratedMarkovDeriv (m + 1) f t₁ : NonemptyInterval ℝ)
      · exact mem_iUnion₂.mpr ⟨t₁, ht₁, h1⟩
      by_cases h2 : z ∈ (c • iteratedMarkovDeriv (m + 1) f t₂ : NonemptyInterval ℝ)
      · exact mem_iUnion₂.mpr ⟨t₂, ht₂, h2⟩
      have hcont_smul : Continuous (fun a : NonemptyInterval ℝ ↦ c • a) :=
        NonemptyInterval.continuous_smul.comp (continuous_const.prodMk continuous_id)
      have hcont_fst : ContinuousOn (fun ξ ↦ (c • iteratedMarkovDeriv (m + 1) f ξ).fst)
          (uIcc t₁ t₂) :=
        ((NonemptyInterval.continuous_fst.comp hcont_smul).comp_continuousOn hc).mono
          (uIcc_subset_Icc ht₁ ht₂)
      have hz_fst1 : (c • iteratedMarkovDeriv (m + 1) f t₁).fst ≤ z :=
        hzy₁.1.trans hz.1
      have hz_snd2 : z ≤ (c • iteratedMarkovDeriv (m + 1) f t₂).snd :=
        hz.2.trans hzy₂.2
      have h_lower2 : z < (c • iteratedMarkovDeriv (m + 1) f t₂).fst := by
        by_contra hle
        exact h2 ⟨not_lt.mp hle, hz_snd2⟩
      have h_iv : z ∈ uIcc (c • iteratedMarkovDeriv (m + 1) f t₁).fst
          (c • iteratedMarkovDeriv (m + 1) f t₂).fst :=
        Icc_subset_uIcc ⟨hz_fst1, h_lower2.le⟩
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_uIcc hcont_fst h_iv
      refine mem_iUnion₂.mpr ⟨ξ, uIcc_subset_Icc ht₁ ht₂ hξ_mem, ?_⟩
      rw [← hξ_eq]
      exact left_mem_Icc.mpr (c • iteratedMarkovDeriv (m + 1) f ξ).fst_le_snd
    intro z hz
    rw [markovSub_def, coe_unordered] at hz
    exact hordU.uIcc_subset hmem1 hmem2 hz

end Papers.arxiv_1902_10561
