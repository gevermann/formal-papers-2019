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
Valued Function"*, `arXiv:1902.10561` (`main.tex`, Theorem 4.3, lines 650–721), built on
`Papers.arxiv_1902_10561.SingleVarExpansion`.

## Main declarations

* `iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D`: endpoint characterization of higher-order
  gH-derivatives when $\hat{f}, \hat{f}', \dots, \hat{f}^{(m-1)}$ are $\mu$-increasing on an open
  set $\Omega \subseteq \mathbb{R}$.
* `thm4_3_cauchy_repair_Ioo`, `thm4_3_cauchy_repair`: repaired Cauchy-remainder interval Taylor
  expansion (Theorem 4.3, Eq. (15), `main.tex:650-660`) requiring $\hat{f}, \dots, \hat{f}^{(n-2)}$
  to be $\mu$-increasing on $\Omega$ (with no $\mu$-monotonicity needed on $\hat{f}^{(n-1)}$).
* `thm4_3_lagrange_repair`: repaired Lagrange-remainder interval Taylor expansion requiring
  $\hat{f}, \dots, \hat{f}^{(n-2)}$ to be $\mu$-increasing on $\Omega$, $\hat{f}^{(n-1)}$ to be
  $\mu$-monotonic on $\Omega$, and continuity of $\hat{f}^{(n)}$ on $[a, x]$.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`, lines 650–721):
  * Theorem 4.3 (`main.tex:650-661`) & Eq. (15) (`main.tex:656-660`) -> `thm4_3_cauchy_repair_Ioo`,
    `thm4_3_cauchy_repair`, `thm4_3_lagrange_repair`

## Formalization Notes

Theorem 4.3 (`main.tex:650-661`) assumes only $\mu$-monotonicity rather than $\mu$-increasingness
of $\hat{f}, \hat{f}', \dots, \hat{f}^{(n-2)}$ (`SingleVarExpansion.thm4_3_counterexample`). The
theorems here formalize the sharp repaired statements: `thm4_3_cauchy_repair_Ioo` and
`thm4_3_cauchy_repair` require $\mu$-increasingness for $k < n - 1$, and `thm4_3_lagrange_repair`
additionally requires only $\mu$-monotonicity at order $k = n - 1$ (avoiding separate endpoint
$C^n$ assumptions).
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

private lemma dist_unordered_add_le (a₁ a₂ b₁ b₂ : ℝ) :
    dist (unordered (a₁ + b₁) (a₂ + b₂)) (unordered b₁ b₂) ≤ max |a₁| |a₂| := by
  rw [dist_eq, fst_unordered, snd_unordered, fst_unordered, snd_unordered]
  have ha₁ : -max |a₁| |a₂| ≤ a₁ ∧ a₁ ≤ max |a₁| |a₂| := abs_le.mp (le_max_left _ _)
  have ha₂ : -max |a₁| |a₂| ≤ a₂ ∧ a₂ ≤ max |a₁| |a₂| := abs_le.mp (le_max_right _ _)
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
  · have hmin : min b₁ b₂ - max |a₁| |a₂| ≤ min (a₁ + b₁) (a₂ + b₂) :=
      le_min (by linarith [min_le_left b₁ b₂]) (by linarith [min_le_right b₁ b₂])
    linarith
  · rcases le_total b₁ b₂ with h | h
    · have := min_le_left (a₁ + b₁) (a₂ + b₂)
      rw [min_eq_left h]
      linarith
    · have := min_le_right (a₁ + b₁) (a₂ + b₂)
      rw [min_eq_right h]
      linarith
  · rcases le_total b₁ b₂ with h | h
    · have := le_max_right (a₁ + b₁) (a₂ + b₂)
      rw [max_eq_right h]
      linarith
    · have := le_max_left (a₁ + b₁) (a₂ + b₂)
      rw [max_eq_left h]
      linarith
  · have hmax : max (a₁ + b₁) (a₂ + b₂) ≤ max b₁ b₂ + max |a₁| |a₂| :=
      max_le (by linarith [le_max_left b₁ b₂]) (by linarith [le_max_right b₁ b₂])
    linarith

private lemma continuousOn_sum_interval_1d {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → NonemptyInterval ℝ) (t : Set ℝ) (hg : ∀ i ∈ s, ContinuousOn (g i) t) :
    ContinuousOn (fun r ↦ ∑ i ∈ s, g i r) t := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  refine Continuous.prodMk ?_ ?_
  · have hfst : (fun r : t ↦ (∑ i ∈ s, g i r).fst) = fun r : t ↦ ∑ i ∈ s, (g i r).fst := by
      ext r; exact fst_finset_sum s (fun i ↦ g i r)
    change Continuous fun r : t ↦ (∑ i ∈ s, g i r).fst
    rw [hfst]
    clear hfst
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (NonemptyInterval.continuous_fst.comp
        (continuousOn_iff_continuous_domRestrict.mp (hg i (Finset.mem_insert_self _ _)))).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  · have hsnd : (fun r : t ↦ (∑ i ∈ s, g i r).snd) = fun r : t ↦ ∑ i ∈ s, (g i r).snd := by
      ext r; exact snd_finset_sum s (fun i ↦ g i r)
    change Continuous fun r : t ↦ (∑ i ∈ s, g i r).snd
    rw [hsnd]
    clear hsnd
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (NonemptyInterval.continuous_snd.comp
        (continuousOn_iff_continuous_domRestrict.mp (hg i (Finset.mem_insert_self _ _)))).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- **Repaired Theorem 4.3 (Cauchy form on `(0, 1)`, `main.tex:650-660`)**:
if $n \ge 1$, $a < x$, $[a, x] \subseteq \Omega$ with $\Omega$ open, $\hat{f}$ is $n$ times
gH-differentiable on $\Omega$, and $\hat{f}, \hat{f}', \dots, \hat{f}^{(n-2)}$ are
$\mu$-increasing on $\Omega$, then
$$\hat{f}(x) \ominus_{gH} \sum_{k=0}^{n-1} \frac{(x-a)^k}{k!}\hat{f}^{(k)}(a)
\subseteq \bigcup_{\theta \in (0, 1)} \frac{(x-a)^n (1-\theta)^{n-1}}{(n-1)!}
\hat{f}^{(n)}(a + \theta(x-a)).$$ -/
theorem thm4_3_cauchy_repair_Ioo {f : ℝ → NonemptyInterval ℝ} {a x : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hn : 1 ≤ n) (hax : a < x) (hΩ : IsOpen Ω) (hΔ : Icc a x ⊆ Ω)
    (hf_diff : HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ k < n - 1, IsMuIncreasing1D (iteratedMarkovDeriv k f) Ω) :
    ((markovSub (f x)
        (∑ k ∈ Finset.range n,
          ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a) :
        NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ θ ∈ Ioo (0 : ℝ) 1,
        ((((x - a) ^ n * (1 - θ) ^ (n - 1) / ((n - 1).factorial : ℝ)) •
          iteratedMarkovDeriv n f (a + θ * (x - a)) : NonemptyInterval ℝ) : Set ℝ) := by
  let Φ : ℝ → NonemptyInterval ℝ := fun t ↦
    ∑ k ∈ Finset.range n, ((x - t) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f t
  have hΦ_cont : ContinuousOn Φ (Icc a x) := by
    refine continuousOn_sum_interval_1d (Finset.range n) _ (Icc a x) fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hcoeff : Continuous (fun t : ℝ ↦ (x - t) ^ k / (k.factorial : ℝ)) :=
      ((continuous_const.sub continuous_id).pow k).div_const _
    have hderiv_cont : ContinuousOn (iteratedMarkovDeriv k f) (Icc a x) :=
      (hf_diff.continuousOn hk_lt).mono hΔ
    exact (NonemptyInterval.continuous_smul.comp_continuousOn
      (hcoeff.continuousOn.prodMk hderiv_cont))
  have hΦ_deriv : ∀ ξ ∈ Ioo a x, HasMarkovDerivAt Φ
      (((x - ξ) ^ (n - 1) / ((n - 1).factorial : ℝ)) • iteratedMarkovDeriv n f ξ) ξ := by
    intro ξ hξ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    cases m with
    | zero =>
      have hΦ_eq : Φ = f := by
        ext1 t
        simp [Φ]
      rw [hΦ_eq]
      simpa using hf_diff.hasMarkovDerivAt Nat.zero_lt_one (hΔ (Ioo_subset_Icc_self hξ))
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hf_diff_m : HasIteratedMarkovDerivOn f (m + 1) Ω := hf_diff.of_le (Nat.le_succ _)
      have hend := iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D hΩ hf_diff_m
        (fun k hk ↦ hf_inc k (by omega))
      let Ψ : ℝ → NonemptyInterval ℝ := fun t ↦
        ∑ k ∈ Finset.range (m + 1), ((x - t) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f t
      let c : ℝ → ℝ := fun t ↦ (x - t) ^ (m + 1) / ((m + 1).factorial : ℝ)
      let g : ℝ → NonemptyInterval ℝ := iteratedMarkovDeriv (m + 1) f
      let u : ℝ → ℝ := fun t ↦
        ∑ k ∈ Finset.range (m + 1),
          ((x - t) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ (f s).fst) t
      let v : ℝ → ℝ := fun t ↦
        ∑ k ∈ Finset.range (m + 1),
          ((x - t) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ (f s).snd) t
      have hΨ_fst : ∀ t ∈ Icc a x, (Ψ t).fst = u t := by
        intro t ht
        have htΩ : t ∈ Ω := hΔ ht
        have hnonneg : ∀ k : ℕ, 0 ≤ (x - t) ^ k / (k.factorial : ℝ) :=
          fun k ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (Nat.cast_nonneg _)
        simp only [Ψ, u, fst_finset_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [smul_of_nonneg (hnonneg k)]
        change ((x - t) ^ k / (k.factorial : ℝ)) * (iteratedMarkovDeriv k f t).fst = _
        rw [(hend k (Finset.mem_range.mp hk).le t htΩ).1]
      have hΨ_snd : ∀ t ∈ Icc a x, (Ψ t).snd = v t := by
        intro t ht
        have htΩ : t ∈ Ω := hΔ ht
        have hnonneg : ∀ k : ℕ, 0 ≤ (x - t) ^ k / (k.factorial : ℝ) :=
          fun k ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (Nat.cast_nonneg _)
        simp only [Ψ, v, snd_finset_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [smul_of_nonneg (hnonneg k)]
        change ((x - t) ^ k / (k.factorial : ℝ)) * (iteratedMarkovDeriv k f t).snd = _
        rw [(hend k (Finset.mem_range.mp hk).le t htΩ).2.1]
      have hu_deriv : HasDerivAt u (((x - ξ) ^ m / (m.factorial : ℝ)) * (g ξ).fst) ξ := by
        have hξΩ : ξ ∈ Ω := hΔ (Ioo_subset_Icc_self hξ)
        let gf : ℕ → ℝ → ℝ := fun k s ↦
          if k < m + 1 then iteratedDeriv k (fun r ↦ (f r).fst) s
          else if k = m + 1 then (g s).fst else 0
        have hu_eq : u = fun s ↦ ∑ k ∈ Finset.range (m + 1),
            ((x - s) ^ k / (k.factorial : ℝ)) * gf k s := by
          ext s
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          dsimp only [gf]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h]
        rw [hu_eq]
        have hgf : ∀ k < m + 1, HasDerivAt (gf k) (gf (k + 1) ξ) ξ := by
          intro k hk
          have hcongr : gf k = iteratedDeriv k (fun r ↦ (f r).fst) := by
            ext s; dsimp only [gf]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
          rw [hcongr]
          have hderiv := ((hend k hk.le ξ hξΩ).2.2 hk).1
          by_cases hk1 : k + 1 < m + 1
          · have hval : gf (k + 1) ξ = (iteratedMarkovDeriv (k + 1) f ξ).fst := by
              simp only [gf, hk1, ↓reduceIte]
              exact ((hend (k + 1) hk1.le ξ hξΩ).1).symm
            rwa [hval]
          · have hkeq : k + 1 = m + 1 := by omega
            have hval : gf (k + 1) ξ = (iteratedMarkovDeriv (k + 1) f ξ).fst := by
              simp only [gf, g, hkeq, lt_self_iff_false, ↓reduceIte]
            rwa [hval]
        have hsum := hasDerivAt_taylor_aux_sum gf x ξ hm1 hgf
        have hgfn : gf (m + 1) ξ = (g ξ).fst := by simp [gf]
        simpa only [Nat.add_sub_cancel, hgfn] using hsum
      have hv_deriv : HasDerivAt v (((x - ξ) ^ m / (m.factorial : ℝ)) * (g ξ).snd) ξ := by
        have hξΩ : ξ ∈ Ω := hΔ (Ioo_subset_Icc_self hξ)
        let gs : ℕ → ℝ → ℝ := fun k s ↦
          if k < m + 1 then iteratedDeriv k (fun r ↦ (f r).snd) s
          else if k = m + 1 then (g s).snd else 0
        have hv_eq : v = fun s ↦ ∑ k ∈ Finset.range (m + 1),
            ((x - s) ^ k / (k.factorial : ℝ)) * gs k s := by
          ext s
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          dsimp only [gs]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h]
        rw [hv_eq]
        have hgs : ∀ k < m + 1, HasDerivAt (gs k) (gs (k + 1) ξ) ξ := by
          intro k hk
          have hcongr : gs k = iteratedDeriv k (fun r ↦ (f r).snd) := by
            ext s; dsimp only [gs]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
          rw [hcongr]
          have hderiv := ((hend k hk.le ξ hξΩ).2.2 hk).2
          by_cases hk1 : k + 1 < m + 1
          · have hval : gs (k + 1) ξ = (iteratedMarkovDeriv (k + 1) f ξ).snd := by
              simp only [gs, hk1, ↓reduceIte]
              exact ((hend (k + 1) hk1.le ξ hξΩ).2.1).symm
            rwa [hval]
          · have hkeq : k + 1 = m + 1 := by omega
            have hval : gs (k + 1) ξ = (iteratedMarkovDeriv (k + 1) f ξ).snd := by
              simp only [gs, g, hkeq, lt_self_iff_false, ↓reduceIte]
            rwa [hval]
        have hsum := hasDerivAt_taylor_aux_sum gs x ξ hm1 hgs
        have hgsn : gs (m + 1) ξ = (g ξ).snd := by simp [gs]
        simpa only [Nat.add_sub_cancel, hgsn] using hsum
      have hIoo_nhds : Ioo a x ∈ 𝓝 ξ := isOpen_Ioo.mem_nhds hξ
      have hΨ_deriv_fst : HasDerivAt (fun s ↦ (Ψ s).fst)
          (((x - ξ) ^ m / (m.factorial : ℝ)) * (g ξ).fst) ξ :=
        hu_deriv.congr_of_eventuallyEq (by
          filter_upwards [hIoo_nhds] with s hs
          exact hΨ_fst s (Ioo_subset_Icc_self hs))
      have hΨ_deriv_snd : HasDerivAt (fun s ↦ (Ψ s).snd)
          (((x - ξ) ^ m / (m.factorial : ℝ)) * (g ξ).snd) ξ :=
        hv_deriv.congr_of_eventuallyEq (by
          filter_upwards [hIoo_nhds] with s hs
          exact hΨ_snd s (Ioo_subset_Icc_self hs))
      have hc_deriv : HasDerivAt c (-((x - ξ) ^ m / (m.factorial : ℝ))) ξ := by
        have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) ξ := by
          have h := (hasDerivAt_const ξ x).sub (hasDerivAt_id ξ)
          exact h.congr_deriv (by norm_num)
        have hpow : HasDerivAt (fun s : ℝ ↦ (x - s) ^ (m + 1))
            ((m + 1 : ℝ) * (x - ξ) ^ m * (-1)) ξ := by
          refine (hsub.pow (m + 1)).congr_deriv ?_
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        refine (hpow.div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
        have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
        rw [hfac]
        field_simp
      have hg_deriv : HasMarkovDerivAt g (iteratedMarkovDeriv (m + 2) f ξ) ξ := by
        simpa [g] using hf_diff.hasMarkovDerivAt (Nat.lt_succ_self (m + 1))
          (hΔ (Ioo_subset_Icc_self hξ))
      have hg_cont : ContinuousAt g ξ := hg_deriv.continuousAt
      have hcξ_pos : 0 < c ξ :=
        div_pos (pow_pos (sub_pos.mpr hξ.2) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
      have hΦ_eq : ∀ t, Φ t = Ψ t + c t • g t := fun t ↦ by
        simp [Φ, Ψ, c, g, Finset.sum_range_succ]
      rw [hasMarkovDerivAt_iff_tendsto_add_zero]
      have hadd0 : Tendsto (fun h : ℝ ↦ ξ + h) (𝓝 0) (𝓝 ξ) := by
        have h : Tendsto (fun h : ℝ ↦ ξ + h) (𝓝 0) (𝓝 (ξ + 0)) :=
          tendsto_const_nhds.add tendsto_id
        rwa [add_zero] at h
      have hmem_nhds : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ξ + h ∈ Ioo a x ∧ h ≠ 0 :=
        ((hadd0.eventually hIoo_nhds).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      have hadd_nhds : Tendsto (fun h : ℝ ↦ ξ + h) (𝓝[≠] 0) (𝓝[≠] ξ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hadd0.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun h hh heq ↦
            hh (Set.mem_singleton_iff.mpr (by linarith [Set.mem_singleton_iff.mp heq])))
      have hslope_zero : ∀ {φ : ℝ → ℝ} {φ' : ℝ}, HasDerivAt φ φ' ξ →
          Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (ξ + h) - φ ξ)) (𝓝[≠] 0) (𝓝 φ') := by
        intro φ φ' hφ
        refine ((hasDerivAt_iff_tendsto_slope.mp hφ).comp hadd_nhds).congr fun h ↦ ?_
        dsimp only [Function.comp_apply]
        rw [slope_def_field]
        ring
      let A₁ : ℝ → ℝ := fun h ↦
        h⁻¹ * ((Ψ (ξ + h)).fst - (Ψ ξ).fst) + (h⁻¹ * (c (ξ + h) - c ξ)) * (g (ξ + h)).fst
      let A₂ : ℝ → ℝ := fun h ↦
        h⁻¹ * ((Ψ (ξ + h)).snd - (Ψ ξ).snd) + (h⁻¹ * (c (ξ + h) - c ξ)) * (g (ξ + h)).snd
      have hA₁_lim : Tendsto A₁ (𝓝[≠] 0) (𝓝 0) := by
        have h1 := hslope_zero hΨ_deriv_fst
        have h2 := hslope_zero hc_deriv
        have h3 : Tendsto (fun h : ℝ ↦ (g (ξ + h)).fst) (𝓝[≠] 0) (𝓝 (g ξ).fst) :=
          (NonemptyInterval.continuous_fst.continuousAt.tendsto.comp hg_cont.tendsto).comp
            (hadd0.mono_left nhdsWithin_le_nhds)
        simpa [A₁] using h1.add (h2.mul h3)
      have hA₂_lim : Tendsto A₂ (𝓝[≠] 0) (𝓝 0) := by
        have h1 := hslope_zero hΨ_deriv_snd
        have h2 := hslope_zero hc_deriv
        have h3 : Tendsto (fun h : ℝ ↦ (g (ξ + h)).snd) (𝓝[≠] 0) (𝓝 (g ξ).snd) :=
          (NonemptyInterval.continuous_snd.continuousAt.tendsto.comp hg_cont.tendsto).comp
            (hadd0.mono_left nhdsWithin_le_nhds)
        simpa [A₂] using h1.add (h2.mul h3)
      have hg_lim : Tendsto (fun h : ℝ ↦ c ξ • (h⁻¹ • markovSub (g (ξ + h)) (g ξ))) (𝓝[≠] 0)
          (𝓝 (c ξ • iteratedMarkovDeriv (m + 2) f ξ)) := by
        have hpair : Tendsto (fun h : ℝ ↦ (c ξ, h⁻¹ • markovSub (g (ξ + h)) (g ξ))) (𝓝[≠] 0)
            (𝓝 (c ξ, iteratedMarkovDeriv (m + 2) f ξ)) := by
          rw [nhds_prod_eq]
          exact (tendsto_const_nhds (x := c ξ)).prodMk
            (hasMarkovDerivAt_iff_tendsto_add_zero.mp hg_deriv)
        exact (NonemptyInterval.continuous_smul.tendsto
          (c ξ, iteratedMarkovDeriv (m + 2) f ξ)).comp hpair
      have hdist_lim : Tendsto (fun h : ℝ ↦
          dist (h⁻¹ • markovSub (Φ (ξ + h)) (Φ ξ)) (c ξ • iteratedMarkovDeriv (m + 2) f ξ))
          (𝓝[≠] 0) (𝓝 0) := by
        have hbound : Tendsto (fun h : ℝ ↦
            max |A₁ h| |A₂ h| +
              dist (c ξ • (h⁻¹ • markovSub (g (ξ + h)) (g ξ)))
                (c ξ • iteratedMarkovDeriv (m + 2) f ξ)) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (hA₁_lim.abs.max hA₂_lim.abs).add (tendsto_iff_dist_tendsto_zero.mp hg_lim)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
          (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        filter_upwards [hmem_nhds] with h ⟨hh_mem, hh_ne⟩
        have hc_nonneg : 0 ≤ c (ξ + h) :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr hh_mem.2.le) _) (Nat.cast_nonneg _)
        have hΦ_fst : (Φ (ξ + h)).fst - (Φ ξ).fst =
            ((Ψ (ξ + h)).fst - (Ψ ξ).fst) + (c (ξ + h) - c ξ) * (g (ξ + h)).fst +
              c ξ * ((g (ξ + h)).fst - (g ξ).fst) := by
          simp only [hΦ_eq, fst_add, smul_of_nonneg hc_nonneg, smul_of_nonneg hcξ_pos.le]
          change (Ψ (ξ + h)).fst + c (ξ + h) * (g (ξ + h)).fst -
            ((Ψ ξ).fst + c ξ * (g ξ).fst) = _
          ring
        have hΦ_snd : (Φ (ξ + h)).snd - (Φ ξ).snd =
            ((Ψ (ξ + h)).snd - (Ψ ξ).snd) + (c (ξ + h) - c ξ) * (g (ξ + h)).snd +
              c ξ * ((g (ξ + h)).snd - (g ξ).snd) := by
          simp only [hΦ_eq, snd_add, smul_of_nonneg hc_nonneg, smul_of_nonneg hcξ_pos.le]
          change (Ψ (ξ + h)).snd + c (ξ + h) * (g (ξ + h)).snd -
            ((Ψ ξ).snd + c ξ * (g ξ).snd) = _
          ring
        have hq_Φ : h⁻¹ • markovSub (Φ (ξ + h)) (Φ ξ) =
            unordered
              (A₁ h + c ξ * (h⁻¹ * ((g (ξ + h)).fst - (g ξ).fst)))
              (A₂ h + c ξ * (h⁻¹ * ((g (ξ + h)).snd - (g ξ).snd))) := by
          rcases lt_or_gt_of_ne hh_ne with hneg | hpos
          · have hinv : h⁻¹ ≤ 0 := (inv_lt_zero.mpr hneg).le
            rw [smul_markovSub, markovSub_def, smul_of_nonpos hinv, smul_of_nonpos hinv]
            dsimp only
            rw [← mul_sub, ← mul_sub, hΦ_snd, hΦ_fst, unordered_comm]
            congr 1 <;> dsimp [A₁, A₂] <;> ring
          · have hinv : 0 ≤ h⁻¹ := (inv_pos.mpr hpos).le
            rw [smul_markovSub, markovSub_def, smul_of_nonneg hinv, smul_of_nonneg hinv]
            dsimp only
            rw [← mul_sub, ← mul_sub, hΦ_fst, hΦ_snd]
            congr 1 <;> dsimp [A₁, A₂] <;> ring
        have hq_g : c ξ • (h⁻¹ • markovSub (g (ξ + h)) (g ξ)) =
            unordered
              (c ξ * (h⁻¹ * ((g (ξ + h)).fst - (g ξ).fst)))
              (c ξ * (h⁻¹ * ((g (ξ + h)).snd - (g ξ).snd))) := by
          rcases lt_or_gt_of_ne hh_ne with hneg | hpos
          · have hc_neg : c ξ * h⁻¹ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hcξ_pos.le (inv_lt_zero.mpr hneg).le
            rw [← mul_smul_real, smul_markovSub, markovSub_def, smul_of_nonpos hc_neg,
              smul_of_nonpos hc_neg, unordered_comm]
            dsimp only
            congr 1 <;> ring
          · have hc_pos : 0 ≤ c ξ * h⁻¹ :=
              mul_nonneg hcξ_pos.le (inv_pos.mpr hpos).le
            rw [← mul_smul_real, smul_markovSub, markovSub_def, smul_of_nonneg hc_pos,
              smul_of_nonneg hc_pos]
            dsimp only
            congr 1 <;> ring
        refine (dist_triangle _ (c ξ • (h⁻¹ • markovSub (g (ξ + h)) (g ξ))) _).trans ?_
        gcongr
        rw [hq_Φ, hq_g]
        exact dist_unordered_add_le _ _ _ _
      simpa [c, Nat.add_sub_cancel] using tendsto_iff_dist_tendsto_zero.mpr hdist_lim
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

/-- **Repaired Theorem 4.3 (Cauchy form on `[0, 1]`, `main.tex:650-660`)**:
closed-interval version of `thm4_3_cauchy_repair_Ioo` allowing $a \le x$. -/
theorem thm4_3_cauchy_repair {f : ℝ → NonemptyInterval ℝ} {a x : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hn : 1 ≤ n) (hax : a ≤ x) (hΩ : IsOpen Ω) (hΔ : Icc a x ⊆ Ω)
    (hf_diff : HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ k < n - 1, IsMuIncreasing1D (iteratedMarkovDeriv k f) Ω) :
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

private lemma thm4_3_lagrange_repair_core {f : ℝ → NonemptyInterval ℝ} {a x : ℝ} {m : ℕ}
    {Ω : Set ℝ} (hlt : a < x) (hΔ : Icc a x ⊆ Ω)
    (hc : ContinuousOn (iteratedMarkovDeriv (m + 1) f) (Icc a x))
    (hend_le : ∀ k ≤ m, ∀ t ∈ Ω,
      (iteratedMarkovDeriv k f t).fst = iteratedDeriv k (fun s ↦ (f s).fst) t ∧
      (iteratedMarkovDeriv k f t).snd = iteratedDeriv k (fun s ↦ (f s).snd) t)
    (hderiv_fst : ∀ k < m + 1, ∀ t ∈ Ω,
      HasDerivAt (iteratedDeriv k (fun s ↦ (f s).fst))
        (iteratedDeriv (k + 1) (fun s ↦ (f s).fst) t) t)
    (hderiv_snd : ∀ k < m + 1, ∀ t ∈ Ω,
      HasDerivAt (iteratedDeriv k (fun s ↦ (f s).snd))
        (iteratedDeriv (k + 1) (fun s ↦ (f s).snd) t) t)
    (htop_mem_fst : ∀ t ∈ Ω,
      iteratedDeriv (m + 1) (fun s ↦ (f s).fst) t ∈
        (iteratedMarkovDeriv (m + 1) f t : Set ℝ))
    (htop_mem_snd : ∀ t ∈ Ω,
      iteratedDeriv (m + 1) (fun s ↦ (f s).snd) t ∈
        (iteratedMarkovDeriv (m + 1) f t : Set ℝ))
    (htop_fst : ContinuousOn (iteratedDeriv (m + 1) (fun s ↦ (f s).fst)) (Icc a x))
    (htop_snd : ContinuousOn (iteratedDeriv (m + 1) (fun s ↦ (f s).snd)) (Icc a x)) :
    ((markovSub (f x)
        (∑ k ∈ Finset.range (m + 1),
          ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a) :
        NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ ξ ∈ Icc a x,
        ((((x - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
          iteratedMarkovDeriv (m + 1) f ξ : NonemptyInterval ℝ) : Set ℝ) := by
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
    rw [(hend_le k hkm a (hΔ (left_mem_Icc.mpr hlt.le))).1, hid a (left_mem_Icc.mpr hlt.le)]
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
    rw [(hend_le k hkm a (hΔ (left_mem_Icc.mpr hlt.le))).2, hid a (left_mem_Icc.mpr hlt.le)]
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
        c * iteratedDeriv (m + 1) (fun s ↦ (f s).fst) ξ₁ := by
      dsimp [c]; ring
    rw [heq_mul]
    exact smul_mem_smul (htop_mem_fst ξ₁ (hΔ (Ioo_subset_Icc_self hξ₁)))
  have hmem2 : (f x).snd - (∑ k ∈ Finset.range (m + 1),
      ((x - a) ^ k / (k.factorial : ℝ)) • iteratedMarkovDeriv k f a).snd ∈ U := by
    rw [hpoly_snd, heq₂]
    refine mem_iUnion₂.mpr ⟨ξ₂, Ioo_subset_Icc_self hξ₂, ?_⟩
    have heq_mul : iteratedDeriv (m + 1) (fun s ↦ (f s).snd) ξ₂ *
        (x - a) ^ (m + 1) / ((m + 1).factorial : ℝ) =
        c * iteratedDeriv (m + 1) (fun s ↦ (f s).snd) ξ₂ := by
      dsimp [c]; ring
    rw [heq_mul]
    exact smul_mem_smul (htop_mem_snd ξ₂ (hΔ (Ioo_subset_Icc_self hξ₂)))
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

/-- **Repaired Theorem 4.3 (Lagrange remainder form, `main.tex:650-660`)**:
if $n \ge 1$, $a \le x$, $[a, x] \subseteq \Omega$ with $\Omega$ open, $\hat{f}$ is $n$ times
gH-differentiable on $\Omega$, $\hat{f}, \hat{f}', \dots, \hat{f}^{(n-2)}$ are $\mu$-increasing
on $\Omega$, $\hat{f}^{(n-1)}$ is $\mu$-monotonic on $\Omega$, and $\hat{f}^{(n)}$ is continuous
on $[a, x]$, then
$$\hat{f}(x) \ominus_{gH} \sum_{k=0}^{n-1} \frac{(x-a)^k}{k!}\hat{f}^{(k)}(a)
\subseteq \bigcup_{\xi \in [a, x]} \frac{(x-a)^n}{n!} \hat{f}^{(n)}(\xi).$$ -/
theorem thm4_3_lagrange_repair {f : ℝ → NonemptyInterval ℝ} {a x : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hn : 1 ≤ n) (hax : a ≤ x) (hΩ : IsOpen Ω) (hΔ : Icc a x ⊆ Ω)
    (hf_diff : HasIteratedMarkovDerivOn f n Ω)
    (hf_inc : ∀ k < n - 1, IsMuIncreasing1D (iteratedMarkovDeriv k f) Ω)
    (hf_mon : IsMuMonotonic1D (iteratedMarkovDeriv (n - 1) f) Ω)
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
    simp only [Nat.succ_sub_one] at hf_inc hf_mon
    have hend_m := iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D hΩ
      (hf_diff.of_le (Nat.le_succ m)) hf_inc
    have hend_le : ∀ k ≤ m, ∀ t ∈ Ω,
        (iteratedMarkovDeriv k f t).fst = iteratedDeriv k (fun s ↦ (f s).fst) t ∧
        (iteratedMarkovDeriv k f t).snd = iteratedDeriv k (fun s ↦ (f s).snd) t :=
      fun k hk t ht ↦ ⟨(hend_m k hk t ht).1, (hend_m k hk t ht).2.1⟩
    rcases (isMuMonotonic1D_iff _ _).mp hf_mon with hinc_m | hdec_m
    · have hf_inc_all : ∀ k < m + 1, IsMuIncreasing1D (iteratedMarkovDeriv k f) Ω := by
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt_k | rfl
        · exact hf_inc k hlt_k
        · exact hinc_m
      have hend := iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D hΩ hf_diff hf_inc_all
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
      refine thm4_3_lagrange_repair_core hlt hΔ hc hend_le hderiv_fst hderiv_snd ?_ ?_ ?_ ?_
      · intro t ht
        rw [← (hend (m + 1) le_rfl t ht).1]
        exact left_mem_Icc.mpr (iteratedMarkovDeriv (m + 1) f t).fst_le_snd
      · intro t ht
        rw [← (hend (m + 1) le_rfl t ht).2.1]
        exact right_mem_Icc.mpr (iteratedMarkovDeriv (m + 1) f t).fst_le_snd
      · exact (continuous_fst.comp_continuousOn hc).congr fun t ht ↦
          ((hend (m + 1) le_rfl t (hΔ ht)).1).symm
      · exact (continuous_snd.comp_continuousOn hc).congr fun t ht ↦
          ((hend (m + 1) le_rfl t (hΔ ht)).2.1).symm
    · have hm_deriv : ∀ t ∈ Ω,
          HasDerivAt (iteratedDeriv m (fun s ↦ (f s).fst))
            ((iteratedMarkovDeriv (m + 1) f t).snd) t ∧
          HasDerivAt (iteratedDeriv m (fun s ↦ (f s).snd))
            ((iteratedMarkovDeriv (m + 1) f t).fst) t := by
        intro t ht
        have hd := endpoints_hasDerivAt_of_isMuDecreasing1D (hΩ.mem_nhds ht)
          (hf_diff.hasMarkovDerivAt (Nat.lt_succ_self m) ht) hdec_m
        have hev_fst : (fun s ↦ (iteratedMarkovDeriv m f s).fst) =ᶠ[𝓝 t]
            iteratedDeriv m (fun s ↦ (f s).fst) := by
          filter_upwards [hΩ.mem_nhds ht] with s hs
          exact (hend_le m le_rfl s hs).1
        have hev_snd : (fun s ↦ (iteratedMarkovDeriv m f s).snd) =ᶠ[𝓝 t]
            iteratedDeriv m (fun s ↦ (f s).snd) := by
          filter_upwards [hΩ.mem_nhds ht] with s hs
          exact (hend_le m le_rfl s hs).2
        exact ⟨hd.1.congr_of_eventuallyEq hev_fst.symm,
          hd.2.congr_of_eventuallyEq hev_snd.symm⟩
      have htop_fst_eq : ∀ t ∈ Ω,
          iteratedDeriv (m + 1) (fun s ↦ (f s).fst) t =
            (iteratedMarkovDeriv (m + 1) f t).snd := fun t ht ↦ by
        rw [iteratedDeriv_succ, (hm_deriv t ht).1.deriv]
      have htop_snd_eq : ∀ t ∈ Ω,
          iteratedDeriv (m + 1) (fun s ↦ (f s).snd) t =
            (iteratedMarkovDeriv (m + 1) f t).fst := fun t ht ↦ by
        rw [iteratedDeriv_succ, (hm_deriv t ht).2.deriv]
      have hderiv_fst : ∀ k < m + 1, ∀ t ∈ Ω,
          HasDerivAt (iteratedDeriv k (fun s ↦ (f s).fst))
            (iteratedDeriv (k + 1) (fun s ↦ (f s).fst) t) t := by
        intro k hk t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt_k | rfl
        · have h1 := ((hend_m k hlt_k.le t ht).2.2 hlt_k).1
          rwa [(hend_le (k + 1) hlt_k t ht).1] at h1
        · rw [htop_fst_eq t ht]
          exact (hm_deriv t ht).1
      have hderiv_snd : ∀ k < m + 1, ∀ t ∈ Ω,
          HasDerivAt (iteratedDeriv k (fun s ↦ (f s).snd))
            (iteratedDeriv (k + 1) (fun s ↦ (f s).snd) t) t := by
        intro k hk t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt_k | rfl
        · have h1 := ((hend_m k hlt_k.le t ht).2.2 hlt_k).2
          rwa [(hend_le (k + 1) hlt_k t ht).2] at h1
        · rw [htop_snd_eq t ht]
          exact (hm_deriv t ht).2
      refine thm4_3_lagrange_repair_core hlt hΔ hc hend_le hderiv_fst hderiv_snd ?_ ?_ ?_ ?_
      · intro t ht
        rw [htop_fst_eq t ht]
        exact right_mem_Icc.mpr (iteratedMarkovDeriv (m + 1) f t).fst_le_snd
      · intro t ht
        rw [htop_snd_eq t ht]
        exact left_mem_Icc.mpr (iteratedMarkovDeriv (m + 1) f t).fst_le_snd
      · exact (continuous_snd.comp_continuousOn hc).congr fun t ht ↦
          htop_fst_eq t (hΔ ht)
      · exact (continuous_fst.comp_continuousOn hc).congr fun t ht ↦
          htop_snd_eq t (hΔ ht)

/-- Non-vacuity witness for `thm4_3_lagrange_repair` at $n = 2$ when $\hat{f}$ is $\mu$-increasing
on $(0, 1)$ while $\hat{f}'$ is $\mu$-decreasing on $(0, 1)$. -/
example :
    let f : ℝ → NonemptyInterval ℝ := fun t ↦ unordered 0 (2 * t - t ^ 2 / 2)
    ((markovSub (f (1 / 2))
        (∑ k ∈ Finset.range 2,
          ((1 / 2 - 1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) •
            iteratedMarkovDeriv k f (1 / 4)) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ ξ ∈ Icc (1 / 4 : ℝ) (1 / 2),
        ((((1 / 2 - 1 / 4 : ℝ) ^ 2 / (Nat.factorial 2 : ℝ)) •
          iteratedMarkovDeriv 2 f ξ : NonemptyInterval ℝ) : Set ℝ) := by
  intro f
  have hd1 : ∀ t : ℝ, HasMarkovDerivAt f (unordered 0 (2 - t)) t := fun t ↦ by
    refine HasMarkovDerivAt.of_unordered_endpoints (hasDerivAt_const t 0) ?_
    exact (((hasDerivAt_id t).const_mul 2).sub
      (((hasDerivAt_id t).pow 2).div_const 2)).congr_deriv (by simp only [id]; ring)
  have hmd1 : markovDeriv f = fun t ↦ unordered 0 (2 - t) :=
    funext fun t ↦ (hd1 t).markovDeriv
  have hd2 : ∀ t : ℝ, HasMarkovDerivAt (markovDeriv f) (unordered 0 (-1)) t := fun t ↦ by
    rw [hmd1]
    exact HasMarkovDerivAt.of_unordered_endpoints (hasDerivAt_const t 0)
      (((hasDerivAt_id t).const_sub 2).congr_deriv (by norm_num))
  have hmd2 : iteratedMarkovDeriv 2 f = fun _ ↦ unordered 0 (-1) :=
    funext fun t ↦ (hd2 t).markovDeriv
  have hdiff : HasIteratedMarkovDerivOn f 2 (Ioo 0 1) := by
    rw [hasIteratedMarkovDerivOn_iff]
    intro k hk t _
    match k with
    | 0 => exact (hd1 t).markovDifferentiableAt
    | 1 => exact (hd2 t).markovDifferentiableAt
  have hf_inc : ∀ k < 2 - 1, IsMuIncreasing1D (iteratedMarkovDeriv k f) (Ioo 0 1) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [iteratedMarkovDeriv_zero, isMuIncreasing1D_iff]
    intro s t hs ht hst
    simp only [f, intervalSpread_def, fst_unordered, snd_unordered]
    have hs0 : 0 ≤ 2 * s - s ^ 2 / 2 := by nlinarith [hs.1, hs.2]
    have ht0 : 0 ≤ 2 * t - t ^ 2 / 2 := by nlinarith [ht.1, ht.2]
    rw [min_eq_left hs0, max_eq_right hs0, min_eq_left ht0, max_eq_right ht0]
    nlinarith [hs.1, hs.2, ht.1, ht.2, hst]
  have hf_dec : IsMuDecreasing1D (iteratedMarkovDeriv 1 f) (Ioo 0 1) := by
    rw [isMuDecreasing1D_iff]
    intro s t hs ht hst
    simp only [iteratedMarkovDeriv_one, hmd1, intervalSpread_def, fst_unordered, snd_unordered]
    have hs0 : 0 ≤ 2 - s := by linarith [hs.2]
    have ht0 : 0 ≤ 2 - t := by linarith [ht.2]
    rw [min_eq_left hs0, max_eq_right hs0, min_eq_left ht0, max_eq_right ht0]
    linarith
  have hcont : ContinuousOn (iteratedMarkovDeriv 2 f) (Icc (1 / 4) (1 / 2)) := by
    rw [hmd2]
    exact continuousOn_const
  exact thm4_3_lagrange_repair (by decide) (by norm_num) isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num)) hdiff hf_inc
    ((isMuMonotonic1D_iff _ _).mpr (Or.inr hf_dec)) hcont

end Papers.arxiv_1902_10561
