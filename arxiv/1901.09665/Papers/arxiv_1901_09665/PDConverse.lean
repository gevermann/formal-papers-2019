module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Cerquetti, "Exact Good-Turing
   characterization of the two-parameter Poisson-Dirichlet superpopulation model",
   arXiv:1901.09665, https://arxiv.org/abs/1901.09665. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_09665.InfiniteSimplexPD
public import Papers.arxiv_1901_09665.PDCharacterization

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Converse Good–Turing Characterization of the Two-Parameter Poisson–Dirichlet Model

This module proves the Section 3 converse characterization of Annalisa Cerquetti's preprint
`arXiv:1901.09665v1` (`main.tex`, line 288) under standard Lean axioms, establishing that within
the Gibbs-type superpopulation family, exact agreement between the Good–Turing estimator (Eq. (19))
and the modern Bayesian nonparametric estimator (Eq. (20)) forces product-form Gibbs weights
$V_{n, k} = g(k) / h(n)$, Poisson–Dirichlet weights `pdGibbsWeight α θ`, admissible parameters
`IsPDParameter α θ` (covering both $0 \le \alpha < 1$, $-\alpha < \theta$ and the finite-simplex
$\alpha < 0$, $\theta = |\alpha| s$ vanishing-$g$ branch), and the structural Beta law
`IsPDSuperpopulation μ P α θ`.

## Main declarations

* `Papers.arxiv_1901_09665.isPDParameter_or_degenerate_of_isGibbsWeights_mul_div`,
  `Papers.arxiv_1901_09665.isPDParameter_of_isGibbsWeights_mul_div_of_neg`,
  `Papers.arxiv_1901_09665.isPDParameter_of_isGibbsWeights_mul_div_of_ne_zero_two`:
  complete Gnedin–Pitman classification of product-form Gibbs weights $V_{n, k} = g(k) / h(n)$
  across all $\alpha < 1$, including the $\alpha < 0$ vanishing-$g$ branch $\theta = |\alpha| s$.
* `Papers.arxiv_1901_09665.gibbsExactGoodTuring`,
  `Papers.arxiv_1901_09665.exists_mul_div_of_ratio_indep`,
  `Papers.arxiv_1901_09665.exists_pdGibbsWeight_of_gibbsExactGoodTuring_eq_oldSpeciesProb`:
  weight-level converse proving that $k$-independence of $V_{n+1, k} / V_{n, k}$ (and hence
  agreement between `gibbsExactGoodTuring` and `gibbsOldSpeciesProb`) forces product form
  $V_{n, k} = g(k) / h(n)$ and `pdGibbsWeight α θ`.
* `IsGibbsSuperpopulation.structuralMeasure_eq_betaMeasure_of_pdGibbsWeight`,
  `IsGibbsSuperpopulation.isPDSuperpopulation_of_pdGibbsWeight`:
  recovery of the $\mathrm{Beta}(1 - \alpha, \theta + \alpha)$ structural distribution via compact
  moment determinacy from `pdGibbsWeight α θ` whenever $0 < \theta + \alpha$.
* `IsGibbsSuperpopulation.exists_isPDSuperpopulation_of_exactGoodTuring_eq_oldSpeciesProb`:
  formula-level superpopulation converse across admissible $(n, k, l)$.
* `IsGibbsSuperpopulation.exists_isPDSuperpopulation_of_exactGoodTuring_eq_cond_orderedSpeciesFreq`,
  `IsInfiniteDiscreteDist.iff_isPDSuperpopulation_of_isGibbsSuperpopulation`:
  sharp measure-theoretic converse using only realizable sample partitions $\pi$ (assuming no
  single-species atom $\forall j, P_j < 1$ a.s., automatic for `IsInfiniteDiscreteDist`).
* `Papers.arxiv_1901_09665.singleSpeciesMixMeasure`,
  `Papers.arxiv_1901_09665.singleSpeciesMixWeights`,
  `Papers.arxiv_1901_09665.singleSpeciesMix_exactGoodTuring_eq_cond_orderedSpeciesFreq_not_pd`:
  concrete 50/50 mixture of $\mathrm{GEM}(0, 1)$ and a single-species point mass demonstrating
  sharpness of the no-single-species-atom condition for realizable-partition agreement.

## Source correspondence

* Section 3, Eq. (21) and uniqueness characterization (`main.tex`,
  lines 283–288): all main declarations above.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology Finset

namespace Papers.arxiv_1901_09665

/-! ### 1. Complete classification of product-form Gibbs weights (including $\alpha < 0$) -/

private lemma gibbs_coeff_pos {α : ℝ} (hα : α < 1) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < (n : ℝ) - (k : ℝ) * α := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  nlinarith

/-- In any Gibbs weight array `IsGibbsWeights α V`, vanishing at `(n, k)` ($1 \le k \le n$)
propagates downward via the backward recursion to both `(n + 1, k)` and `(n + 1, k + 1)`. -/
theorem IsGibbsWeights.eq_zero_succ_of_eq_zero {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hV : IsGibbsWeights α V) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (h0 : V n k = 0) :
    V (n + 1) k = 0 ∧ V (n + 1) (k + 1) = 0 := by
  have hrec := hV.backward_rec hk hkn
  rw [h0] at hrec
  have hc : 0 < (n : ℝ) - (k : ℝ) * α := gibbs_coeff_pos hV.lt_one hk hkn
  have h1 : 0 ≤ V (n + 1) k := hV.nonneg hk (by omega)
  have h2 : 0 ≤ V (n + 1) (k + 1) := hV.nonneg (by omega) (by omega)
  have hm1 : 0 ≤ ((n : ℝ) - (k : ℝ) * α) * V (n + 1) k := mul_nonneg hc.le h1
  have hm1_zero : ((n : ℝ) - (k : ℝ) * α) * V (n + 1) k = 0 := by linarith
  have h2_zero : V (n + 1) (k + 1) = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hm1_zero).resolve_left hc.ne', h2_zero⟩

/-- If a Gibbs weight array satisfies $V_{2, 2} = 0$, then $V_{n, k} = 0$ for all $2 \le k \le n$
and $V_{n, k} = \mathrm{pdGibbsWeight}\,\alpha\,(-\alpha)\,n\,k$ for all $1 \le k \le n$
(the degenerate single-species weight array). -/
theorem IsGibbsWeights.eq_pdGibbsWeight_neg_alpha_of_two_two_eq_zero {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hV : IsGibbsWeights α V) (h22 : V 2 2 = 0) :
    (∀ n k, 2 ≤ k → k ≤ n → V n k = 0) ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α (-α) n k := by
  have hzero : ∀ n k, 2 ≤ k → k ≤ n → V n k = 0 := by
    intro n
    induction n with
    | zero => intro k hk hkn; omega
    | succ n ih =>
      intro k hk hkn
      rcases eq_or_lt_of_le (show 2 ≤ n + 1 by omega) with h2 | hgt
      · have hk2 : k = 2 := by omega
        have hn1 : n = 1 := by omega
        subst hk2; subst hn1; exact h22
      · rcases eq_or_lt_of_le hkn with rfl | hlt
        · exact (hV.eq_zero_succ_of_eq_zero (by omega) le_rfl (ih n (by omega) le_rfl)).2
        · exact (hV.eq_zero_succ_of_eq_zero (by omega) (by omega) (ih k hk (by omega))).1
  have hv1 : ∀ m : ℕ, V (m + 1) 1 = 1 / (ascPochhammer ℝ m).eval (1 - α) := by
    intro m
    induction m with
    | zero => simp [hV.one_one]
    | succ m ih =>
      have hrec := hV.backward_rec (n := m + 1) (k := 1) le_rfl (Nat.succ_pos m)
      change V (m + 1) 1 = (((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α) * V (m + 2) 1 + V (m + 2) 2 at hrec
      rw [hzero (m + 2) 2 le_rfl (by omega), add_zero] at hrec
      have hc : 0 < ((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α :=
        gibbs_coeff_pos hV.lt_one le_rfl (Nat.succ_pos m)
      have hpoch : (ascPochhammer ℝ (m + 1)).eval (1 - α) =
          (ascPochhammer ℝ m).eval (1 - α) * (((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α) := by
        rw [ascPochhammer_succ_eval]
        congr 1; push_cast; ring
      have hden_ne : (ascPochhammer ℝ m).eval (1 - α) ≠ 0 :=
        (ascPochhammer_pos m (1 - α) (sub_pos.mpr hV.lt_one)).ne'
      rw [hpoch]
      have hmul : (((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α) * V (m + 2) 1 =
          1 / (ascPochhammer ℝ m).eval (1 - α) := hrec.symm.trans ih
      field_simp [hc.ne', hden_ne] at hmul ⊢
      linarith
  refine ⟨hzero, fun n k hk hkn ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hkn
    rw [hv1 m, pdGibbsWeight_def, Nat.add_sub_cancel, Nat.sub_self, ascStepFactorial_zero]
    congr 2; ring
  · rw [hzero n k hk2 hkn, pdGibbsWeight_def, ascStepFactorial_def]
    have hmem : 0 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
    have hz : -α + α + ((0 : ℕ) : ℝ) * α = 0 := by ring
    rw [Finset.prod_eq_zero hmem hz, zero_div]

/-- Complete classification of product-form Gibbs weights $V_{n, k} = g(k) / h(n)$ across all
$\alpha < 1$ (without requiring $g(k) \ne 0$): setting $\theta := g(2) / g(1) - \alpha$, either
`IsPDParameter α θ` holds (covering both $0 \le \alpha < 1, -\alpha < \theta$ and the finite-simplex
$\alpha < 0, \theta = |\alpha| s$ branch) or $0 \le \alpha < 1$ and $\theta = -\alpha$ (the
degenerate single-species boundary with $g(2) = 0$). In every case,
$V_{n, k} = \mathrm{pdGibbsWeight}\,\alpha\,\theta\,n\,k$ for all $1 \le k \le n$. -/
theorem isPDParameter_or_degenerate_of_isGibbsWeights_mul_div {α : ℝ} {V : ℕ → ℕ → ℝ}
    {g h : ℕ → ℝ} (hV : IsGibbsWeights α V)
    (hprod : ∀ n k, 1 ≤ k → k ≤ n → V n k = g k / h n)
    (hh : ∀ n, 1 ≤ n → h n ≠ 0) :
    (IsPDParameter α (g 2 / g 1 - α) ∨ (0 ≤ α ∧ α < 1 ∧ g 2 / g 1 - α = -α)) ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α (g 2 / g 1 - α) n k := by
  classical
  set θ := g 2 / g 1 - α
  obtain ⟨hθ1_lt, hV_eq⟩ := eq_pdGibbsWeight_of_isGibbsWeights_mul_div hV hprod hh
  have hθ1 : 0 < θ + 1 := by linarith
  have hstep_nonneg : ∀ m : ℕ, 0 ≤ ascStepFactorial (θ + α) α m := by
    intro m
    have hVm := hV.nonneg (n := m + 1) (k := m + 1) (Nat.succ_pos m) le_rfl
    rw [hV_eq (m + 1) (m + 1) (Nat.succ_pos m) le_rfl, pdGibbsWeight_def,
      Nat.add_sub_cancel] at hVm
    exact (div_nonneg_iff.mp hVm).elim (fun h ↦ h.1) fun h ↦
      absurd h.2 (not_le_of_gt (ascPochhammer_pos m (θ + 1) hθ1))
  have hθa_nonneg : 0 ≤ θ + α := by
    simpa [ascStepFactorial_one] using hstep_nonneg 1
  refine ⟨?_, hV_eq⟩
  rcases lt_or_ge α 0 with hα_neg | hα_nonneg
  · left
    rw [isPDParameter_iff]
    right
    refine ⟨hα_neg, ?_⟩
    rcases eq_or_lt_of_le hθa_nonneg with h0 | hpos
    · refine ⟨1, le_rfl, ?_⟩
      rw [abs_of_neg hα_neg, Nat.cast_one]; linarith
    · have hex : ∃ m : ℕ, θ + α + (m : ℝ) * α ≤ 0 := by
        obtain ⟨m, hm⟩ := exists_nat_gt ((θ + α) / (-α))
        have hlt : θ + α < (m : ℝ) * (-α) := (div_lt_iff₀ (neg_pos.mpr hα_neg)).mp hm
        exact ⟨m, by linarith⟩
      let m₀ := Nat.find hex
      have hm₀_le : θ + α + (m₀ : ℝ) * α ≤ 0 := Nat.find_spec hex
      have hm₀_pos : ∀ i < m₀, 0 < θ + α + (i : ℝ) * α := fun i hi ↦
        lt_of_not_ge (Nat.find_min hex hi)
      have hstep_pos : 0 < ascStepFactorial (θ + α) α m₀ := ascStepFactorial_pos hm₀_pos
      have hstep_succ : 0 ≤ ascStepFactorial (θ + α) α m₀ * (θ + α + (m₀ : ℝ) * α) := by
        simpa [ascStepFactorial_succ] using hstep_nonneg (m₀ + 1)
      have hm₀_ge : 0 ≤ θ + α + (m₀ : ℝ) * α := nonneg_of_mul_nonneg_right hstep_succ hstep_pos
      have hm₀_eq : θ + α + (m₀ : ℝ) * α = 0 := le_antisymm hm₀_le hm₀_ge
      refine ⟨m₀ + 1, Nat.succ_pos m₀, ?_⟩
      rw [abs_of_neg hα_neg, Nat.cast_add, Nat.cast_one]; linarith
  · rcases eq_or_lt_of_le hθa_nonneg with h0 | hpos
    · exact Or.inr ⟨hα_nonneg, hV.lt_one, by linarith⟩
    · exact Or.inl ((isPDParameter_iff α θ).mpr (Or.inl ⟨hα_nonneg, hV.lt_one, by linarith⟩))

/-- Classification of the negative-discount ($\alpha < 0$) vanishing-$g$ product-form branch:
any Gibbs weight array `IsGibbsWeights α V` with $\alpha < 0$ and $V_{n, k} = g(k) / h(n)$
($h(n) \ne 0$) automatically has $\theta := g(2) / g(1) - \alpha = |\alpha| s$ for some integer
$s \ge 1$, hence satisfies `IsPDParameter α θ` and
$V_{n, k} = \mathrm{pdGibbsWeight}\,\alpha\,\theta\,n\,k$. -/
theorem isPDParameter_of_isGibbsWeights_mul_div_of_neg {α : ℝ} {V : ℕ → ℕ → ℝ}
    {g h : ℕ → ℝ} (hV : IsGibbsWeights α V) (hα : α < 0)
    (hprod : ∀ n k, 1 ≤ k → k ≤ n → V n k = g k / h n)
    (hh : ∀ n, 1 ≤ n → h n ≠ 0) :
    (∃ s : ℕ, 1 ≤ s ∧ g 2 / g 1 - α = |α| * (s : ℝ)) ∧
      IsPDParameter α (g 2 / g 1 - α) ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α (g 2 / g 1 - α) n k := by
  obtain ⟨hcls, hV_eq⟩ := isPDParameter_or_degenerate_of_isGibbsWeights_mul_div hV hprod hh
  have hPD : IsPDParameter α (g 2 / g 1 - α) :=
    hcls.resolve_right fun h ↦ absurd hα (not_lt_of_ge h.1)
  have hs : ∃ s : ℕ, 1 ≤ s ∧ g 2 / g 1 - α = |α| * (s : ℝ) := by
    rcases (isPDParameter_iff _ _).mp hPD with ⟨h0, _, _⟩ | ⟨_, hs⟩
    · exact absurd hα (not_lt_of_ge h0)
    · exact hs
  exact ⟨hs, hPD, hV_eq⟩

/-- Unified non-degenerate product-form characterization across all $\alpha < 1$: if
`IsGibbsWeights α V` has product form $V_{n, k} = g(k) / h(n)$ with $h(n) \ne 0$ for all $n \ge 1$
and $g(2) \ne 0$ (equivalently $V_{2, 2} \ne 0$), then $\theta := g(2) / g(1) - \alpha$ satisfies
`IsPDParameter α θ` and $0 < \theta + \alpha$ (covering both $0 \le \alpha < 1, -\alpha < \theta$
and $\alpha < 0, \theta = |\alpha| s$ with $s \ge 2$). -/
theorem isPDParameter_of_isGibbsWeights_mul_div_of_ne_zero_two {α : ℝ} {V : ℕ → ℕ → ℝ}
    {g h : ℕ → ℝ} (hV : IsGibbsWeights α V)
    (hprod : ∀ n k, 1 ≤ k → k ≤ n → V n k = g k / h n)
    (hh : ∀ n, 1 ≤ n → h n ≠ 0) (hg2 : g 2 ≠ 0) :
    0 < g 2 / g 1 - α + α ∧
      IsPDParameter α (g 2 / g 1 - α) ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α (g 2 / g 1 - α) n k := by
  obtain ⟨hcls, hV_eq⟩ := isPDParameter_or_degenerate_of_isGibbsWeights_mul_div hV hprod hh
  have hg1 : g 1 ≠ 0 := by
    have hh1 := hh 1 le_rfl
    have h1 := hprod 1 1 le_rfl le_rfl
    rw [hV.one_one] at h1
    intro h0; rw [h0, zero_div] at h1; exact one_ne_zero h1
  have hdiv_ne : g 2 / g 1 ≠ 0 := div_ne_zero hg2 hg1
  have hPD : IsPDParameter α (g 2 / g 1 - α) :=
    hcls.resolve_right fun h ↦ hdiv_ne (by linarith [h.2.2])
  have hpos : 0 < g 2 / g 1 - α + α := by
    have hnonneg : 0 ≤ g 2 / g 1 - α + α := by
      rcases (isPDParameter_iff _ _).mp hPD with ⟨_, _, hθ⟩ | ⟨hα, s, hs, hθ⟩
      · linarith
      · have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        rw [hθ, abs_of_neg hα]; nlinarith
    exact lt_of_le_of_ne hnonneg (by simpa using hdiv_ne.symm)
  exact ⟨hpos, hPD, hV_eq⟩

/-! ### 2. Ratio independence and weight-level converse of Good–Turing = modern BNP -/

/-- Closed-form Gibbs-type exact Good–Turing estimator expression (Proposition 1, Eq. (19)):
$(l - \alpha) \frac{\sum_{m=0}^{n-l} V_{n+1, m+1} S_{n-l, m}^{-1, -\alpha}}
                   {\sum_{m=0}^{n-l} V_{n, m+1} S_{n-l, m}^{-1, -\alpha}}$. -/
noncomputable def gibbsExactGoodTuring (α : ℝ) (V : ℕ → ℕ → ℝ) (n l : ℕ) : ℝ :=
  ((l : ℝ) - α) *
    (∑ m ∈ Finset.range (n - l + 1), V (n + 1) (m + 1) * genStirlingNegOne α (n - l) m) /
    (∑ m ∈ Finset.range (n - l + 1), V n (m + 1) * genStirlingNegOne α (n - l) m)

@[grind =]
theorem gibbsExactGoodTuring_def (α : ℝ) (V : ℕ → ℕ → ℝ) (n l : ℕ) :
    gibbsExactGoodTuring α V n l =
      ((l : ℝ) - α) *
        (∑ m ∈ Finset.range (n - l + 1), V (n + 1) (m + 1) * genStirlingNegOne α (n - l) m) /
        (∑ m ∈ Finset.range (n - l + 1), V n (m + 1) * genStirlingNegOne α (n - l) m) := by
  rfl

/-- If `IsGibbsWeights α V` has non-vanishing first column ($V_{n, 1} \ne 0$ for all $n \ge 1$) and
the ratio $V_{n+1, k} / V_{n, k}$ is independent of $k$ across all $1 \le k \le n$ with
$V_{n, k} \ne 0$, then $V$ has product form $V_{n, k} = g(k) / h(n)$ with $h(n) \ne 0$. -/
theorem exists_mul_div_of_ratio_indep {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hV : IsGibbsWeights α V) (hV1 : ∀ n, 1 ≤ n → V n 1 ≠ 0)
    (hratio : ∀ n, 1 ≤ n → ∃ c : ℝ, ∀ k, 1 ≤ k → k ≤ n → V n k ≠ 0 → V (n + 1) k / V n k = c) :
    ∃ g h : ℕ → ℝ, (∀ n, 1 ≤ n → h n ≠ 0) ∧ ∀ n k, 1 ≤ k → k ≤ n → V n k = g k / h n := by
  let g : ℕ → ℝ := fun k ↦ V k k / V k 1
  let h : ℕ → ℝ := fun n ↦ 1 / V n 1
  have hh : ∀ n, 1 ≤ n → h n ≠ 0 := fun n hn ↦ one_div_ne_zero (hV1 n hn)
  have hstep : ∀ n k, 1 ≤ k → k ≤ n → V (n + 1) k = (V (n + 1) 1 / V n 1) * V n k := by
    intro n k hk hkn
    by_cases hVk : V n k = 0
    · rw [hVk, mul_zero, (hV.eq_zero_succ_of_eq_zero hk hkn hVk).1]
    · obtain ⟨c, hc⟩ := hratio n (le_trans hk hkn)
      have hc1 : V (n + 1) 1 / V n 1 = c := hc 1 le_rfl (le_trans hk hkn) (hV1 n (le_trans hk hkn))
      have hck : V (n + 1) k / V n k = c := hc k hk hkn hVk
      rw [hc1, ← hck, div_mul_cancel₀ _ hVk]
  refine ⟨g, h, hh, fun n ↦ ?_⟩
  induction n with
  | zero => intro k hk hkn; omega
  | succ n ih =>
    intro k hk hkn
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp only [g, h]
      field_simp [hV1 (n + 1) (Nat.succ_pos n)]
    · have hkn' : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hn : 1 ≤ n := le_trans hk hkn'
      rw [hstep n k hk hkn', ih k hk hkn']
      have hVn1 : V n 1 ≠ 0 := hV1 n hn
      simp only [h]
      field_simp [hVn1]

/-- Weight-level converse characterization: if `IsGibbsWeights α V` has $V_{n, 1} \ne 0$ for all
$n \ge 1$ and the exact Good–Turing formula `gibbsExactGoodTuring α V n l` equals the modern BNP
sequential rule `gibbsOldSpeciesProb α V n k l` across all admissible $(n, k, l)$ ($1 \le k \le n$
with $V_{n, k} \ne 0$, and $1 \le l \le n$ with non-vanishing Stirling denominator), then $V$ has
product form and equals `pdGibbsWeight α θ` for some $\theta$ (with `IsPDParameter α θ` whenever
$V_{2, 2} \ne 0$ or $\alpha < 0$). -/
theorem exists_pdGibbsWeight_of_gibbsExactGoodTuring_eq_oldSpeciesProb {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hV : IsGibbsWeights α V) (hV1 : ∀ n, 1 ≤ n → V n 1 ≠ 0)
    (heq : ∀ n k l, 1 ≤ k → k ≤ n → V n k ≠ 0 → 1 ≤ l → l ≤ n →
      (∑ m ∈ Finset.range (n - l + 1), V n (m + 1) * genStirlingNegOne α (n - l) m ≠ 0) →
      gibbsExactGoodTuring α V n l = gibbsOldSpeciesProb α V n k l) :
    ∃ θ : ℝ,
      (IsPDParameter α θ ∨ (0 ≤ α ∧ α < 1 ∧ θ = -α)) ∧
      (V 2 2 ≠ 0 → 0 < θ + α ∧ IsPDParameter α θ) ∧
      (α < 0 → IsPDParameter α θ) ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α θ n k := by
  by_cases h22 : V 2 2 = 0
  · obtain ⟨_, hV_eq⟩ := hV.eq_pdGibbsWeight_neg_alpha_of_two_two_eq_zero h22
    refine ⟨-α, ?_, fun h ↦ absurd h22 h, ?_, hV_eq⟩
    · rcases lt_or_ge α 0 with hα | hα
      · exact Or.inl ((isPDParameter_iff α (-α)).mpr
          (Or.inr ⟨hα, 1, le_rfl, by rw [abs_of_neg hα, Nat.cast_one]; ring⟩))
      · exact Or.inr ⟨hα, hV.lt_one, rfl⟩
    · intro hα
      exact (isPDParameter_iff α (-α)).mpr
        (Or.inr ⟨hα, 1, le_rfl, by rw [abs_of_neg hα, Nat.cast_one]; ring⟩)
  · have hex_pos : ∀ n, 2 ≤ n → ∃ k, 2 ≤ k ∧ k ≤ n ∧ 0 < V n k := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le hn with h2 | hgt
        · obtain rfl : n = 1 := by omega
          exact ⟨2, le_rfl, le_rfl, lt_of_le_of_ne (hV.nonneg (by omega) le_rfl) (Ne.symm h22)⟩
        · obtain ⟨k, hk2, hkn, hpos⟩ := ih (by omega)
          have hrec := hV.backward_rec (by omega : 1 ≤ k) hkn
          by_cases h1 : 0 < V (n + 1) k
          · exact ⟨k, hk2, by omega, h1⟩
          · have h1_eq : V (n + 1) k = 0 :=
              le_antisymm (not_lt.mp h1) (hV.nonneg (by omega) (by omega))
            rw [h1_eq, mul_zero, zero_add] at hrec
            exact ⟨k + 1, by omega, by omega, hrec ▸ hpos⟩
    have hdenom1 : ∀ n, 1 ≤ n →
        ∑ m ∈ Finset.range (n - 1 + 1), V n (m + 1) * genStirlingNegOne α (n - 1) m ≠ 0 := by
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp [hV.one_one]
      · obtain ⟨k, hk2, hkn, hpos⟩ := hex_pos n hn2
        have hm_mem : k - 1 ∈ Finset.range (n - 1 + 1) := Finset.mem_range.mpr (by omega)
        have hterm_pos : 0 < V n (k - 1 + 1) * genStirlingNegOne α (n - 1) (k - 1) := by
          rw [Nat.sub_add_cancel (by omega)]
          exact mul_pos hpos (genStirlingNegOne_pos hV.lt_one (by omega) (by omega))
        have hnonneg : ∀ m ∈ Finset.range (n - 1 + 1),
            0 ≤ V n (m + 1) * genStirlingNegOne α (n - 1) m := fun m hm ↦
          mul_nonneg (hV.nonneg (Nat.succ_pos m) (by have := Finset.mem_range.mp hm; omega))
            (genStirlingNegOne_nonneg hV.lt_one (n - 1) m)
        exact (lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hm_mem)).ne'
    have hratio : ∀ n, 1 ≤ n → ∃ c : ℝ, ∀ k, 1 ≤ k → k ≤ n → V n k ≠ 0 →
        V (n + 1) k / V n k = c := by
      intro n hn
      have h1a : (1 : ℝ) - α ≠ 0 := (sub_pos.mpr hV.lt_one).ne'
      refine ⟨gibbsExactGoodTuring α V n 1 / (1 - α), fun k hk hkn hVk ↦ ?_⟩
      have hEq := heq n k 1 hk hkn hVk le_rfl hn (hdenom1 n hn)
      rw [gibbsOldSpeciesProb_def, Nat.cast_one] at hEq
      rw [hEq]
      field_simp [h1a, hVk]
    obtain ⟨g, h, hh, hprod⟩ := exists_mul_div_of_ratio_indep hV hV1 hratio
    have hg2 : g 2 ≠ 0 := by
      intro h0
      apply h22
      rw [hprod 2 2 (by omega) le_rfl, h0, zero_div]
    obtain ⟨hθa_pos, hPD, hV_eq⟩ :=
      isPDParameter_of_isGibbsWeights_mul_div_of_ne_zero_two hV hprod hh hg2
    exact ⟨g 2 / g 1 - α, Or.inl hPD, fun _ ↦ ⟨by linarith, hPD⟩, fun _ ↦ hPD, hV_eq⟩

/-! ### 3. Superpopulation support constancy, structural Beta recovery, and converse -/

/-- Canonical sample tuple of size `n` with `k` distinct species (`0, 1, ..., k - 1`) in order of
appearance ($1 \le k \le n$); when $k \ge 2$, the first species `0` occurs exactly once. -/
private def sampleKBlocks (n k : ℕ) : Fin n → ℕ :=
  fun i ↦ min i.1 (k - 1)

private lemma image_sampleKBlocks {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Finset.univ.image (sampleKBlocks n k) = Finset.range k := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, sampleKBlocks]
  constructor
  · rintro ⟨i, rfl⟩; omega
  · intro hj; exact ⟨⟨j, by omega⟩, by simp only; omega⟩

private lemma parts_card_sampleKBlocks {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (sampleFinpartition (sampleKBlocks n k)).parts.card = k := by
  rw [parts_card_sampleFinpartition, superpopDistinctSpecies_def, image_sampleKBlocks hk hkn,
    Finset.card_range]

private lemma orderedPartsEquiv_zero_card_sampleKBlocks {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (orderedPartsEquiv (sampleFinpartition (sampleKBlocks n k))
      ⟨0, by rw [parts_card_sampleKBlocks (by omega) hkn]; omega⟩).1.card = 1 := by
  have hn : 0 < n := by omega
  have h0 := orderedPartsEquiv_zero_eq_part_zero hn (sampleFinpartition (sampleKBlocks n k))
  have hpart : (sampleFinpartition (sampleKBlocks n k)).part ⟨0, hn⟩ = {⟨0, hn⟩} := by
    ext i
    rw [mem_part_sampleFinpartition, Finset.mem_singleton]
    dsimp only [sampleKBlocks]
    rw [Nat.zero_min]
    exact ⟨fun h ↦ Fin.ext (show i.1 = 0 by omega), fun h ↦ by subst h; simp⟩
  have heq : (orderedPartsEquiv (sampleFinpartition (sampleKBlocks n k))
      ⟨0, by rw [parts_card_sampleKBlocks (by omega) hkn]; omega⟩).1 = {⟨0, hn⟩} := by
    convert h0.trans hpart
  rw [heq, Finset.card_singleton]

private lemma orderedPartsEquiv_zero_card_sampleOneBlock {n : ℕ} (hn : 1 ≤ n) :
    (orderedPartsEquiv (sampleFinpartition (sampleKBlocks n 1))
      ⟨0, by rw [parts_card_sampleKBlocks le_rfl hn]; exact Nat.zero_lt_one⟩).1.card = n := by
  have h0 := orderedPartsEquiv_zero_eq_part_zero (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    (sampleFinpartition (sampleKBlocks n 1))
  have hpart : (sampleFinpartition (sampleKBlocks n 1)).part ⟨0, hn⟩ = Finset.univ := by
    ext i
    rw [mem_part_sampleFinpartition]
    simp [sampleKBlocks]
  have heq : (orderedPartsEquiv (sampleFinpartition (sampleKBlocks n 1))
      ⟨0, by rw [parts_card_sampleKBlocks le_rfl hn]; exact Nat.zero_lt_one⟩).1 = Finset.univ := by
    convert h0.trans hpart
  rw [heq, Finset.card_univ, Fintype.card_fin]

private lemma pow_le_self_of_pos {p : ℝ} (h0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    p ^ n ≤ p := by
  calc p ^ n = p * p ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    _ ≤ p * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 hp1) h0
    _ = p := mul_one _

private lemma summable_pow_of_hasSum {p : ℕ → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : HasSum p 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun j : ℕ ↦ p j ^ n) ∧ (∑' j : ℕ, p j ^ n) ≤ 1 := by
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦
    (Summable.le_tsum h1.summable j fun r _ ↦ h0 r).trans_eq h1.tsum_eq
  have hs : Summable (fun j : ℕ ↦ p j ^ n) :=
    Summable.of_nonneg_of_le (fun j ↦ pow_nonneg (h0 j) n)
      (fun j ↦ pow_le_self_of_pos (h0 j) (hp1 j) hn) h1.summable
  exact ⟨hs, (hs.tsum_le_tsum (fun j ↦ pow_le_self_of_pos (h0 j) (hp1 j) hn) h1.summable).trans_eq
    h1.tsum_eq⟩

private lemma aestronglyMeasurable_tsum_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) {n : ℕ} (hn : 1 ≤ n) :
    AEStronglyMeasurable (fun ω ↦ ∑' j : ℕ, P ω j ^ n) μ := by
  have hae : (fun ω ↦ ∑' j : ℕ, P ω j ^ n) =ᵐ[μ]
      fun ω ↦ (∑' j : ℕ, ENNReal.ofReal (P ω j ^ n)).toReal := by
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 hsum
    have hs := (summable_pow_of_hasSum h0 hsum hn).1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg (h0 j) n) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ pow_nonneg (h0 j) n)]
  exact (Measurable.ennreal_toReal (Measurable.tsum fun j : ℕ ↦ ENNReal.measurable_ofReal.comp
    (((measurable_pi_apply j).comp hP.measurable).pow_const n))).aestronglyMeasurable.congr hae.symm

private lemma integrable_tsum_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ ∑' j : ℕ, P ω j ^ n) μ := by
  let _ := hP.isProbabilityMeasure
  refine Integrable.of_bound (aestronglyMeasurable_tsum_pow hP hn) 1 ?_
  filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 hsum
  rw [Real.norm_of_nonneg (tsum_nonneg fun j ↦ pow_nonneg (h0 j) n)]
  exact (summable_pow_of_hasSum h0 hsum hn).2

private lemma summable_kingman_pointwise {p : ℕ → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1)
    {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j) :
    Summable (fun f : Fin k ↪ ℕ ↦ ∏ j : Fin k, p (f j) ^ m j) ∧
      (∑' f : Fin k ↪ ℕ, ∏ j : Fin k, p (f j) ^ m j) ≤ 1 := by
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦
    (Summable.le_tsum h1.summable i fun r _ ↦ h0 r).trans_eq h1.tsum_eq
  have hle : ∀ g : Fin k → ℕ, ∏ j : Fin k, p (g j) ^ m j ≤ ∏ j : Fin k, p (g j) := fun g ↦
    Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (h0 (g j)) _)
      (fun j _ ↦ pow_le_self_of_pos (h0 (g j)) (hp1 (g j)) (hm j))
  have hsum_all : Summable fun g : Fin k → ℕ ↦ ∏ j : Fin k, p (g j) ^ m j :=
    Summable.of_nonneg_of_le (fun g ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 (g j)) _)
      hle (hasSum_sampleProd h0 h1 k).summable
  have hinj : Function.Injective (fun f : Fin k ↪ ℕ ↦ (f : Fin k → ℕ)) := DFunLike.coe_injective
  refine ⟨hsum_all.comp_injective hinj, ?_⟩
  calc (∑' f : Fin k ↪ ℕ, ∏ j : Fin k, p (f j) ^ m j)
      ≤ ∑' g : Fin k → ℕ, ∏ j : Fin k, p (g j) ^ m j :=
        tsum_comp_le_tsum_of_inj hsum_all
          (fun g ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _) hinj
    _ ≤ ∑' g : Fin k → ℕ, ∏ j : Fin k, p (g j) :=
        hsum_all.tsum_le_tsum hle (hasSum_sampleProd h0 h1 k).summable
    _ = 1 := (hasSum_sampleProd h0 h1 k).tsum_eq

private lemma integrable_kingman_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P)
    {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j) :
    Integrable (fun ω ↦ ∑' f : Fin k ↪ ℕ, ∏ j : Fin k, P ω (f j) ^ m j) μ := by
  let _ := hP.isProbabilityMeasure
  have : Countable (Fin k ↪ ℕ) :=
    Function.Injective.countable (f := fun f : Fin k ↪ ℕ ↦ (f : Fin k → ℕ)) DFunLike.coe_injective
  have hae_eq : (fun ω ↦ ∑' f : Fin k ↪ ℕ, ∏ j : Fin k, P ω (f j) ^ m j) =ᵐ[μ]
      fun ω ↦ (∑' f : Fin k ↪ ℕ, ENNReal.ofReal (∏ j : Fin k, P ω (f j) ^ m j)).toReal := by
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 h1
    have hpt := summable_kingman_pointwise h0 h1 hm
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun f ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _) hpt.1,
      ENNReal.toReal_ofReal (tsum_nonneg fun f ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _)]
  have hm_enn : Measurable fun ω ↦
      (∑' f : Fin k ↪ ℕ, ENNReal.ofReal (∏ j : Fin k, P ω (f j) ^ m j)).toReal :=
    Measurable.ennreal_toReal (Measurable.tsum fun f : Fin k ↪ ℕ ↦ ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (((measurable_pi_apply (f j)).comp hP.measurable).pow_const (m j))))
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑' f : Fin k ↪ ℕ, ∏ j : Fin k, P ω (f j) ^ m j) μ :=
    hm_enn.aestronglyMeasurable.congr hae_eq.symm
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 h1
  rw [Real.norm_of_nonneg (tsum_nonneg fun f ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _)]
  exact (summable_kingman_pointwise h0 h1 hm).2

private lemma kingmanEPPF_oneBlock_eq_gibbs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hG : IsGibbsSuperpopulation μ P α V) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (∑' j : ℕ, P ω j ^ n) ∂μ = V n 1 * (ascPochhammer ℝ (n - 1)).eval (1 - α) := by
  let π := sampleFinpartition (sampleKBlocks n 1)
  have hcard : π.parts.card = 1 := parts_card_sampleKBlocks le_rfl hn
  have hmem0 := orderedPartsEquiv_zero_card_sampleOneBlock hn
  have hmeas := hG.measureReal_sampleFinpartition_eq n hn π
  rw [hG.isRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF π, gibbsEPPF_def,
    Finset.card_univ, Fintype.card_fin] at hmeas
  have hV1 : V n π.parts.card = V n 1 := by rw [hcard]
  have hprod : (∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α)) =
      (ascPochhammer ℝ (n - 1)).eval (1 - α) := by
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard
    have hm : (orderedPartsEquiv π ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩).1 ∈
        ({B} : Finset (Finset (Fin n))) :=
      hB ▸ (orderedPartsEquiv π ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩).2
    rw [hB, Finset.prod_singleton, (Finset.mem_singleton.mp hm).symm, hmem0]
  rw [hV1, hprod] at hmeas
  rw [← hmeas, hG.isRandomDiscreteDist.kingmanEPPF_eq_integral_tsum
    (fun j ↦ (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2).card_pos)]
  congr 1 with ω
  let fin1Equiv : ℕ ≃ (Fin π.parts.card ↪ ℕ) :=
    { toFun := fun j ↦ ⟨fun _ ↦ j, fun a b _ ↦ Fin.ext (by omega)⟩
      invFun := fun f ↦ f ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        ext i
        have hi : i = ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hi]; rfl }
  rw [← fin1Equiv.tsum_eq]
  congr 1 with j
  have h1 : (∏ i : Fin π.parts.card, P ω (fin1Equiv j i) ^ (orderedPartsEquiv π i).1.card) =
      P ω j ^ (orderedPartsEquiv π ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩).1.card := by
    have huniv : (Finset.univ : Finset (Fin π.parts.card)) =
        {⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
    rw [huniv, Finset.prod_singleton]; rfl
  rw [h1, hmem0]

/-- In any Gibbs-type superpopulation, the first column $V_{n, 1}$ is strictly positive for every
sample size $n \ge 1$. -/
theorem IsGibbsSuperpopulation.v_one_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hG : IsGibbsSuperpopulation μ P α V) {n : ℕ} (hn : 1 ≤ n) :
    0 < V n 1 := by
  let _ := hG.isRandomDiscreteDist.isProbabilityMeasure
  have hEq := kingmanEPPF_oneBlock_eq_gibbs hG hn
  have hpoch : 0 < (ascPochhammer ℝ (n - 1)).eval (1 - α) :=
    ascPochhammer_pos (n - 1) (1 - α) (sub_pos.mpr hG.isGibbsWeights.lt_one)
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < ∑' j : ℕ, P ω j ^ n := by
    filter_upwards [hG.isRandomDiscreteDist.ae_nonneg, hG.isRandomDiscreteDist.ae_hasSum]
      with ω h0 h1
    have hex : ∃ j, 0 < P ω j := by
      by_contra! hall
      have hz : P ω = fun _ ↦ 0 := funext fun j ↦ le_antisymm (hall j) (h0 j)
      have h10 := h1.tsum_eq
      rw [hz, tsum_zero] at h10
      exact zero_ne_one h10
    obtain ⟨j₀, hj₀⟩ := hex
    have hsum := (summable_pow_of_hasSum h0 h1 hn).1
    exact lt_of_lt_of_le (pow_pos hj₀ n) (hsum.le_tsum j₀ fun j _ ↦ pow_nonneg (h0 j) n)
  have hInt_pos : 0 < ∫ ω, (∑' j : ℕ, P ω j ^ n) ∂μ := by
    have hint := integrable_tsum_pow hG.isRandomDiscreteDist hn
    have hne : ∫ ω, (∑' j : ℕ, P ω j ^ n) ∂μ ≠ 0 := fun h0 ↦ by
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) hint).mp h0
      have hfalse : ∀ᵐ ω ∂μ, False := by
        filter_upwards [hpos_ae, hae0] with ω hpos hzero; exact hpos.ne' hzero
      simp [ae_iff] at hfalse
    exact lt_of_le_of_ne (integral_nonneg_of_ae (hpos_ae.mono fun _ h ↦ h.le)) hne.symm
  rw [hEq] at hInt_pos
  exact pos_of_mul_pos_left hInt_pos hpoch.le

/-- In any Gibbs-type superpopulation, positivity of $V_{n, k}$ depends only on the block count $k$
(and not on the sample size $n \ge k$): if $V_{n_1, k} > 0$, then $V_{n_2, k} > 0$ for every
$n_2 \ge k$. -/
theorem IsGibbsSuperpopulation.v_pos_of_pos_same_k {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hG : IsGibbsSuperpopulation μ P α V) {k n₁ n₂ : ℕ}
    (hk : 1 ≤ k) (hn₁ : k ≤ n₁) (hn₂ : k ≤ n₂) (hpos : 0 < V n₁ k) :
    0 < V n₂ k := by
  let _ := hG.isRandomDiscreteDist.isProbabilityMeasure
  let π₁ := sampleFinpartition (sampleKBlocks n₁ k)
  let π₂ := sampleFinpartition (sampleKBlocks n₂ k)
  have hc₁ : π₁.parts.card = k := parts_card_sampleKBlocks hk hn₁
  have hc₂ : π₂.parts.card = k := parts_card_sampleKBlocks hk hn₂
  have hm₁ : ∀ j : Fin π₁.parts.card, 1 ≤ (orderedPartsEquiv π₁ j).1.card := fun j ↦
    (π₁.nonempty_of_mem_parts (orderedPartsEquiv π₁ j).2).card_pos
  have hm₂ : ∀ j : Fin π₂.parts.card, 1 ≤ (orderedPartsEquiv π₂ j).1.card := fun j ↦
    (π₂.nonempty_of_mem_parts (orderedPartsEquiv π₂ j).2).card_pos
  have hK₁_pos :
      0 < kingmanEPPF μ P (fun j : Fin π₁.parts.card ↦ (orderedPartsEquiv π₁ j).1.card) := by
    rw [← hG.isRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF π₁,
      hG.measureReal_sampleFinpartition_eq n₁ (le_trans hk hn₁) π₁, gibbsEPPF_def,
      Finset.card_univ, Fintype.card_fin, hc₁]
    exact mul_pos hpos (Finset.prod_pos fun B _ ↦
      ascPochhammer_pos (B.card - 1) (1 - α) (sub_pos.mpr hG.isGibbsWeights.lt_one))
  by_contra! hle
  have hV₂0 : V n₂ k = 0 := le_antisymm hle (hG.isGibbsWeights.nonneg hk hn₂)
  have hK₂_zero :
      kingmanEPPF μ P (fun j : Fin π₂.parts.card ↦ (orderedPartsEquiv π₂ j).1.card) = 0 := by
    rw [← hG.isRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF π₂,
      hG.measureReal_sampleFinpartition_eq n₂ (le_trans hk hn₂) π₂, gibbsEPPF_def,
      Finset.card_univ, Fintype.card_fin, hc₂, hV₂0, zero_mul]
  rw [hG.isRandomDiscreteDist.kingmanEPPF_eq_integral_tsum hm₂] at hK₂_zero
  have hnonneg₂ : ∀ᵐ ω ∂μ, 0 ≤ ∑' f : Fin π₂.parts.card ↪ ℕ,
      ∏ j : Fin π₂.parts.card, P ω (f j) ^ (orderedPartsEquiv π₂ j).1.card := by
    filter_upwards [hG.isRandomDiscreteDist.ae_nonneg] with ω h0
    exact tsum_nonneg fun f ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _
  have hae₂ := (integral_eq_zero_iff_of_nonneg_ae hnonneg₂
    (integrable_kingman_tsum hG.isRandomDiscreteDist hm₂)).mp hK₂_zero
  let eFin : Fin π₁.parts.card ≃ Fin π₂.parts.card := finCongr (hc₁.trans hc₂.symm)
  have hK₁_zero :
      kingmanEPPF μ P (fun j : Fin π₁.parts.card ↦ (orderedPartsEquiv π₁ j).1.card) = 0 := by
    rw [hG.isRandomDiscreteDist.kingmanEPPF_eq_integral_tsum hm₁]
    have hae₁ : (fun ω ↦ ∑' f : Fin π₁.parts.card ↪ ℕ,
        ∏ j : Fin π₁.parts.card, P ω (f j) ^ (orderedPartsEquiv π₁ j).1.card) =ᵐ[μ] 0 := by
      filter_upwards [hG.isRandomDiscreteDist.ae_nonneg, hG.isRandomDiscreteDist.ae_hasSum, hae₂]
        with ω h0 h1 hsum0
      change (∑' f : Fin π₁.parts.card ↪ ℕ,
        ∏ j : Fin π₁.parts.card, P ω (f j) ^ (orderedPartsEquiv π₁ j).1.card) = 0
      have hpt₂ := summable_kingman_pointwise h0 h1 hm₂
      have hall₂ : ∀ f : Fin π₂.parts.card ↪ ℕ,
          ∏ j : Fin π₂.parts.card, P ω (f j) ^ (orderedPartsEquiv π₂ j).1.card = 0 := fun f ↦
        le_antisymm
          ((hpt₂.1.le_tsum f fun g _ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _).trans
            hsum0.le)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _)
      have hall₁ : ∀ f : Fin π₁.parts.card ↪ ℕ,
          ∏ j : Fin π₁.parts.card, P ω (f j) ^ (orderedPartsEquiv π₁ j).1.card = 0 := fun f ↦ by
        obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp (hall₂ (eFin.symm.toEmbedding.trans f))
        have hp0 : P ω (f (eFin.symm j)) = 0 := eq_zero_of_pow_eq_zero hj0
        exact Finset.prod_eq_zero (Finset.mem_univ (eFin.symm j))
          (by rw [hp0, zero_pow (Nat.ne_of_gt (hm₁ (eFin.symm j)))])
      simp only [hall₁, tsum_zero]
    rw [integral_congr_ae hae₁, Pi.zero_def, integral_zero]
  exact hK₁_pos.ne' hK₁_zero

private lemma gamma_add_nat_eq_poch {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + (m : ℝ)) = Real.Gamma x * (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hxm : 0 < x + (m : ℝ) := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg m)
    have hadd : x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one hxm.ne', ih, ascPochhammer_succ_eval]; ring

private lemma beta_pow_moment_eq_poch {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    ∫ q, q ^ r ∂betaMeasure a b =
      (ascPochhammer ℝ r).eval a / (ascPochhammer ℝ r).eval (a + b) := by
  have heq : (fun q : ℝ ↦ q ^ r) = fun q ↦ q ^ (r : ℝ) * (1 - q) ^ ((0 : ℕ) : ℝ) := by
    ext q; simp [Real.rpow_natCast]
  have har : 0 < a + (r : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg r)
  have hab : 0 < a + b := add_pos ha hb
  rw [heq, integral_rpow_mul_one_sub_rpow_betaMeasure ha hb har (by simpa using hb), beta, beta]
  have hsum : a + (r : ℝ) + (b + ((0 : ℕ) : ℝ)) = (a + b) + (r : ℝ) := by simp; ring
  rw [hsum, Nat.cast_zero, add_zero, gamma_add_nat_eq_poch ha r, gamma_add_nat_eq_poch hab r]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
    (Real.Gamma_pos_of_pos hab).ne', (ascPochhammer_pos r (a + b) hab).ne']

/-- **Structural Beta recovery**: any Gibbs-type superpopulation with Poisson–Dirichlet weights
`pdGibbsWeight α θ`, `IsPDParameter α θ`, and $0 < \theta + \alpha$ automatically has structural
distribution $\mathrm{Beta}(1 - \alpha, \theta + \alpha)$ (by compact moment determinacy on
$[0, 1]$) and therefore satisfies `IsPDSuperpopulation μ P α θ`. -/
theorem IsGibbsSuperpopulation.structuralMeasure_eq_betaMeasure_of_pdGibbsWeight
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDParameter α θ) (hθa : 0 < θ + α)
    (hG : IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ)) :
    structuralMeasure μ P = betaMeasure (1 - α) (θ + α) := by
  have ha : 0 < 1 - α := sub_pos.mpr hPD.lt_one
  let _ : IsProbabilityMeasure (structuralMeasure μ P) :=
    hG.isRandomDiscreteDist.isProbabilityMeasure_structuralMeasure
  let _ : IsProbabilityMeasure (betaMeasure (1 - α) (θ + α)) :=
    isProbabilityMeasureBeta ha hθa
  have hsupp_beta : betaMeasure (1 - α) (θ + α) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp (ae_mem_Icc_betaMeasure (1 - α) (θ + α))
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
    hG.isRandomDiscreteDist.structuralMeasure_compl_Icc_eq_zero hsupp_beta fun r ↦ ?_
  rw [hG.isRandomDiscreteDist.integral_pow_structuralMeasure_eq_integral_tsum r,
    kingmanEPPF_oneBlock_eq_gibbs hG (Nat.succ_pos r), pdGibbsWeight_def,
    Nat.succ_sub_one r, Nat.sub_self, ascStepFactorial_zero, beta_pow_moment_eq_poch ha hθa r]
  have hab : (1 - α) + (θ + α) = θ + 1 := by ring
  rw [hab]; ring

/-- Upgrading `IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ)` with `IsPDParameter α θ` and
$0 < \theta + \alpha$ to full `IsPDSuperpopulation μ P α θ`. -/
theorem IsGibbsSuperpopulation.isPDSuperpopulation_of_pdGibbsWeight
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α θ : ℝ}
    (hPD : IsPDParameter α θ) (hθa : 0 < θ + α)
    (hG : IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ)) :
    IsPDSuperpopulation μ P α θ :=
  ⟨hPD, hG, hG.structuralMeasure_eq_betaMeasure_of_pdGibbsWeight hPD hθa⟩

/-- Transfers `IsGibbsSuperpopulation` across weight arrays agreeing on $1 \le k \le n$. -/
theorem IsGibbsSuperpopulation.congr_weights {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ} {V W : ℕ → ℕ → ℝ}
    (hG : IsGibbsSuperpopulation μ P α V) (hW : IsGibbsWeights α W)
    (hVW : ∀ n k, 1 ≤ k → k ≤ n → V n k = W n k) :
    IsGibbsSuperpopulation μ P α W := by
  refine ⟨hG.isRandomDiscreteDist, hW, fun n hn π ↦ ?_⟩
  rw [hG.measureReal_sampleFinpartition_eq n hn π, gibbsEPPF_def, gibbsEPPF_def,
    Finset.card_univ, Fintype.card_fin]
  have hk1 : 1 ≤ π.parts.card :=
    parts_card_pos_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) π
  have hkn : π.parts.card ≤ n := by
    simpa [Fintype.card_fin] using Finpartition.card_parts_le_card π
  rw [hVW n π.parts.card hk1 hkn]

/-- **Superpopulation formula-level converse characterization (Section 3, `main.tex:288`)**:
if a non-degenerate Gibbs-type superpopulation `hG : IsGibbsSuperpopulation μ P α V`
($V_{2, 2} \ne 0$) satisfies exact Good–Turing = modern BNP (`gibbsOldSpeciesProb α V n k l`)
across all admissible $(n, k, l)$ ($1 \le k \le n$ with $V_{n, k} \ne 0$, and $1 \le l \le n$ with
nonzero conditioning probability), then there exists $\theta : \mathbb{R}$ such that
`IsPDSuperpopulation μ P α θ` and $V_{n, k} = \mathrm{pdGibbsWeight}\,\alpha\,\theta\,n\,k$
for all $1 \le k \le n$. -/
theorem IsGibbsSuperpopulation.exists_isPDSuperpopulation_of_exactGoodTuring_eq_oldSpeciesProb
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hG : IsGibbsSuperpopulation μ P α V) (hV22 : V 2 2 ≠ 0)
    (heq : ∀ (n k l : ℕ), 1 ≤ k → k ≤ n → V n k ≠ 0 →
      ∀ (hl : 1 ≤ l) (hln : l ≤ n),
      superpopJointMeasure μ P n
        {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
        0 →
      ∫ z, superpopFirstPickFreq P (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
          ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
        gibbsOldSpeciesProb α V n k l) :
    ∃ θ : ℝ, IsPDSuperpopulation μ P α θ ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α θ n k := by
  have hV1 : ∀ n, 1 ≤ n → V n 1 ≠ 0 := fun n hn ↦ (hG.v_one_pos hn).ne'
  have heq_w : ∀ n k l, 1 ≤ k → k ≤ n → V n k ≠ 0 → 1 ≤ l → l ≤ n →
      (∑ m ∈ Finset.range (n - l + 1), V n (m + 1) * genStirlingNegOne α (n - l) m ≠ 0) →
      gibbsExactGoodTuring α V n l = gibbsOldSpeciesProb α V n k l := by
    intro n k l hk hkn hVk hl hln hdenom
    have hcond := (hG.measure_superpopFirstCount_ne_zero_iff hl hln).mpr hdenom
    rw [gibbsExactGoodTuring_def, ← hG.integral_superpopFirstPickFreq_cond_eq_gibbs hl hln hcond]
    exact heq n k l hk hkn hVk hl hln hcond
  obtain ⟨θ, _, h22_imp, _, hV_eq⟩ :=
    exists_pdGibbsWeight_of_gibbsExactGoodTuring_eq_oldSpeciesProb hG.isGibbsWeights hV1 heq_w
  obtain ⟨hθa, hPD⟩ := h22_imp hV22
  have hG_pd : IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ) :=
    hG.congr_weights hPD.isGibbsWeights hV_eq
  exact ⟨θ, hG_pd.isPDSuperpopulation_of_pdGibbsWeight hPD hθa, hV_eq⟩

/-! ### 4. Sharp measure-theoretic converse using only realizable sample partitions $\pi$ -/

private lemma ascPochhammer_ratio_ge_inv_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a + 1) (m : ℕ) :
    a / (a + (m : ℝ)) ≤ (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval b := by
  have htel : (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) =
      a * (ascPochhammer ℝ m).eval (a + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have h1 : a + ((m + 1 : ℕ) : ℝ) = (a + 1) + (m : ℝ) := by push_cast; ring
      rw [h1]
      linear_combination (a + 1 + (m : ℝ)) * ih
  have hle : (ascPochhammer ℝ m).eval b ≤ (ascPochhammer ℝ m).eval (a + 1) := by
    clear htel
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      exact mul_le_mul ih (by linarith) (by positivity)
        (ascPochhammer_pos m (a + 1) (by linarith)).le
  have hden_b : 0 < (ascPochhammer ℝ m).eval b := ascPochhammer_pos m b hb
  have hden_a1 : 0 < (ascPochhammer ℝ m).eval (a + 1) := ascPochhammer_pos m (a + 1) (by linarith)
  have hden_am : 0 < a + (m : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg m)
  have h1 : a / (a + (m : ℝ)) =
      (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval (a + 1) := by
    rw [div_eq_div_iff hden_am.ne' hden_a1.ne']; linarith
  rw [h1]
  exact div_le_div_of_nonneg_left (ascPochhammer_pos m a ha).le hden_b hle

private lemma not_summable_inv_add_nat (a : ℝ) (ha : 0 < a) :
    ¬ Summable (fun m : ℕ ↦ a / (a + (m : ℝ))) := by
  intro hsum
  obtain ⟨K, hK⟩ := exists_nat_ge a
  have hge : ∀ m : ℕ, (1 : ℝ) / ((m + K : ℕ) : ℝ) ≤ (1 / a) * (a / (a + (m : ℝ))) := by
    intro m
    have hpos_m : 0 < a + (m : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg m)
    have hle_m : a + (m : ℝ) ≤ ((m + K : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (1 / a) * (a / (a + (m : ℝ))) = 1 / (a + (m : ℝ)) := by field_simp [ha.ne']
    rw [h1]
    exact one_div_le_one_div_of_le hpos_m hle_m
  have hsum_shift : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + K : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hge (hsum.mul_left (1 / a))
  have hharm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff K]
    simpa [one_div] using hsum_shift
  exact Real.not_summable_natCast_inv hharm

private lemma tendsto_ascPochhammer_ratio_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun m : ℕ ↦ (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval b) atTop (𝓝 0) := by
  have hb : 0 < b := lt_trans ha hab
  have hδ : 0 < b - a := sub_pos.mpr hab
  have hbound : ∀ m : ℕ,
      (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval b ≤
        Real.exp (-(b - a) * ∑ j ∈ Finset.range m, 1 / (b + (j : ℝ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      conv_rhs => rw [Finset.sum_range_succ, mul_add, Real.exp_add]
      have hbm : 0 < b + (m : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg m)
      have hstep : (a + (m : ℝ)) / (b + (m : ℝ)) ≤ Real.exp (-(b - a) * (1 / (b + (m : ℝ)))) := by
        have hrew : (a + (m : ℝ)) / (b + (m : ℝ)) = -(b - a) * (1 / (b + (m : ℝ))) + 1 := by
          field_simp [hbm.ne']; ring
        rw [hrew]
        exact Real.add_one_le_exp _
      rw [mul_div_mul_comm]
      exact mul_le_mul ih hstep (by positivity) (Real.exp_pos _).le
  have hdiv_sum : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, 1 / (b + (j : ℝ))) atTop atTop := by
    refine (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ by positivity)).mp fun hsum ↦ ?_
    exact not_summable_inv_add_nat b hb (by simpa [div_eq_mul_inv, mul_one] using hsum.mul_left b)
  have hexp_zero :
      Tendsto (fun m : ℕ ↦ Real.exp (-(b - a) * ∑ j ∈ Finset.range m, 1 / (b + (j : ℝ))))
        atTop (𝓝 0) := by
    have hneg : Tendsto (fun m : ℕ ↦ -(b - a) * ∑ j ∈ Finset.range m, 1 / (b + (j : ℝ)))
        atTop atBot := by
      simp_rw [neg_mul]
      exact Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hδ hdiv_sum)
    exact Real.tendsto_exp_atBot.comp hneg
  exact squeeze_zero (fun m ↦ div_nonneg (ascPochhammer_pos m a ha).le
      (ascPochhammer_pos m b hb).le) hbound hexp_zero

private lemma tendsto_integral_tsum_pow_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P)
    (hno1 : ∀ᵐ ω ∂μ, ∀ j, P ω j < 1) :
    Tendsto (fun m : ℕ ↦ ∫ ω, (∑' j : ℕ, P ω j ^ (m + 1)) ∂μ) atTop (𝓝 0) := by
  let _ := hP.isProbabilityMeasure
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (fun ω ↦ ∑' j : ℕ, P ω j ^ (m + 1)) μ :=
    fun m ↦ aestronglyMeasurable_tsum_pow hP (Nat.succ_pos m)
  have hbound : ∀ m : ℕ, ∀ᵐ ω ∂μ, ‖∑' j : ℕ, P ω j ^ (m + 1)‖ ≤ (1 : ℝ) := by
    intro m
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 hsum
    rw [Real.norm_of_nonneg (tsum_nonneg fun j ↦ pow_nonneg (h0 j) _)]
    exact (summable_pow_of_hasSum h0 hsum (Nat.succ_pos m)).2
  have hlim_ae : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ ∑' j : ℕ, P ω j ^ (m + 1)) atTop (𝓝 0) := by
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum, hP.ae_le_one, hno1] with ω h0 hsum hp1 hlt1
    have hpt : ∀ j : ℕ, Tendsto (fun m : ℕ ↦ P ω j ^ (m + 1)) atTop (𝓝 0) := fun j ↦
      (tendsto_pow_atTop_nhds_zero_of_lt_one (h0 j) (hlt1 j)).comp (tendsto_add_atTop_nat 1)
    have hdom : ∀ m j : ℕ, ‖P ω j ^ (m + 1)‖ ≤ P ω j := fun m j ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (h0 j) _)]
      exact pow_le_self_of_pos (h0 j) (hp1 j) (Nat.succ_pos m)
    simpa [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum.summable hpt
      (Eventually.of_forall hdom)
  simpa [integral_zero] using
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas
      (integrable_const (1 : ℝ)) hbound hlim_ae

private lemma pdGibbsWeight_succ_left {α θ : ℝ} (hθ1 : 0 < θ + 1) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    pdGibbsWeight α θ (n + 1) k = (1 / (θ + (n : ℝ))) * pdGibbsWeight α θ n k := by
  rw [pdGibbsWeight_def, pdGibbsWeight_def, Nat.add_sub_cancel]
  have hpoch : (ascPochhammer ℝ n).eval (θ + 1) =
      (ascPochhammer ℝ (n - 1)).eval (θ + 1) * (θ + (n : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, ascPochhammer_succ_eval]
    congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hθn : 0 < θ + (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0 :=
    (ascPochhammer_pos (n - 1) (θ + 1) hθ1).ne'
  rw [hpoch]
  field_simp [hθn.ne', hden]

/-- **Sharp measure-theoretic converse characterization using only realizable sample partitions**:
if a Gibbs-type superpopulation `hG : IsGibbsSuperpopulation μ P α V` has no single-species atom
(`∀ᵐ ω ∂μ, ∀ j, P ω j < 1`, automatic for any `IsInfiniteDiscreteDist`), and for every sample size
$n \ge 1$, every realizable partition $\pi$ of `Fin n` with $V_{n, |\pi|} \ne 0$, and every ordered
block $r < |\pi|$, the exact Good–Turing conditional expectation equals the modern Bayesian
nonparametric conditional expectation, then there exists $\theta : \mathbb{R}$ such that
`IsPDSuperpopulation μ P α θ` and $V_{n, k} = \mathrm{pdGibbsWeight}\,\alpha\,\theta\,n\,k$ for
all $1 \le k \le n$. -/
theorem
    IsGibbsSuperpopulation.exists_isPDSuperpopulation_of_exactGoodTuring_eq_cond_orderedSpeciesFreq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hG : IsGibbsSuperpopulation μ P α V)
    (hno1 : ∀ᵐ ω ∂μ, ∀ j, P ω j < 1)
    (heq : ∀ (n : ℕ) (π : Finpartition (Finset.univ : Finset (Fin n)))
      (_hV_ne : V n π.parts.card ≠ 0) (r : ℕ) (hr : r < π.parts.card),
      ∫ z, superpopFirstPickFreq P (pos_of_lt_parts_card hr) z
          ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
            (pos_of_lt_parts_card hr) z.2 = (orderedPartsEquiv π ⟨r, hr⟩).1.card}]) =
        ∫ z, orderedSpeciesFreq P z.1 z.2 r
          ∂((superpopJointMeasure μ P n)[|{z | sampleFinpartition z.2 = π}])) :
    ∃ θ : ℝ, IsPDSuperpopulation μ P α θ ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α θ n k := by
  let _ := hG.isRandomDiscreteDist.isProbabilityMeasure
  -- Step 1: `hno1` implies `P(K_2 = 1) < 1`, hence `0 < V 2 2` and `0 < V n 2` for all `n ≥ 2`.
  have hV22_pos : 0 < V 2 2 := by
    have hK2 : ∫ ω, (∑' j : ℕ, P ω j ^ 2) ∂μ = V 2 1 * (1 - α) := by
      simpa using kingmanEPPF_oneBlock_eq_gibbs hG (n := 2) (by decide)
    have hrec11 := hG.isGibbsWeights.backward_rec (n := 1) (k := 1) le_rfl le_rfl
    rw [hG.isGibbsWeights.one_one, Nat.cast_one, one_mul] at hrec11
    have hlt1 : ∫ ω, (∑' j : ℕ, P ω j ^ 2) ∂μ < 1 := by
      have hae_lt : ∀ᵐ ω ∂μ, ∑' j : ℕ, P ω j ^ 2 < 1 := by
        filter_upwards [hG.isRandomDiscreteDist.ae_nonneg, hG.isRandomDiscreteDist.ae_hasSum,
          hG.isRandomDiscreteDist.ae_le_one, hno1] with ω h0 hsum hp1 h1
        obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < P ω j := by
          by_contra! hall
          have h10 := hsum.tsum_eq
          rw [show P ω = fun _ ↦ 0 from funext fun j ↦ le_antisymm (hall j) (h0 j), tsum_zero]
            at h10
          exact zero_ne_one h10
        have hsq_le : ∀ j, P ω j ^ 2 ≤ P ω j := fun j ↦ by nlinarith [h0 j, hp1 j]
        have hs2 : Summable (fun j : ℕ ↦ P ω j ^ 2) :=
          Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq_le hsum.summable
        have hdiff_pos : 0 < ∑' j : ℕ, (P ω j - P ω j ^ 2) :=
          lt_of_lt_of_le (sub_pos.mpr (by nlinarith [h1 j₀]))
            ((hsum.summable.sub hs2).le_tsum j₀ fun j _ ↦ sub_nonneg.mpr (hsq_le j))
        rw [hsum.summable.tsum_sub hs2, hsum.tsum_eq] at hdiff_pos; linarith
      have hint2 := integrable_tsum_pow hG.isRandomDiscreteDist (n := 2) (by decide)
      have hne : ∫ ω, (1 - ∑' j : ℕ, P ω j ^ 2) ∂μ ≠ 0 := fun h0 ↦ by
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae
          (hae_lt.mono fun _ h ↦ sub_nonneg.mpr h.le) ((integrable_const 1).sub hint2)).mp h0
        have hfalse : ∀ᵐ ω ∂μ, False := by
          filter_upwards [hae_lt, hae0] with ω hlt hzero; exact (sub_pos.mpr hlt).ne' hzero
        simp [ae_iff] at hfalse
      have hpos_int : 0 < ∫ ω, (1 - ∑' j : ℕ, P ω j ^ 2) ∂μ :=
        lt_of_le_of_ne (integral_nonneg_of_ae (hae_lt.mono fun _ h ↦ sub_nonneg.mpr h.le)) hne.symm
      rw [integral_sub (integrable_const 1) hint2, integral_const, probReal_univ, one_smul]
        at hpos_int
      linarith
    linarith
  have hVn2_pos : ∀ n, 2 ≤ n → 0 < V n 2 := fun n hn ↦
    hG.v_pos_of_pos_same_k (by decide) le_rfl hn hV22_pos
  -- Step 2: For `n ≥ 2` and `2 ≤ k ≤ n`, `V (n + 1) k = c n * V n k` (`c n = V(n+1,2)/V(n,2)`).
  let c : ℕ → ℝ := fun n ↦ V (n + 1) 2 / V n 2
  have hc_pos : ∀ n, 2 ≤ n → 0 < c n := fun n hn ↦
    div_pos (hVn2_pos (n + 1) (by omega)) (hVn2_pos n hn)
  have hstep_ge2 : ∀ n k, 2 ≤ k → k ≤ n → V (n + 1) k = c n * V n k := by
    intro n k hk hkn
    by_cases hVk : V n k = 0
    · rw [hVk, mul_zero, (hG.isGibbsWeights.eq_zero_succ_of_eq_zero (by omega) hkn hVk).1]
    · have h1a : (1 : ℝ) - α ≠ 0 := (sub_pos.mpr hG.isGibbsWeights.lt_one).ne'
      let πk := sampleFinpartition (sampleKBlocks n k)
      let π2 := sampleFinpartition (sampleKBlocks n 2)
      have hck : πk.parts.card = k := parts_card_sampleKBlocks (by omega) hkn
      have hc2 : π2.parts.card = 2 := parts_card_sampleKBlocks (by decide) (by omega)
      have hrk : 0 < πk.parts.card := by rw [hck]; omega
      have hr2 : 0 < π2.parts.card := by rw [hc2]; omega
      have hcardk : (orderedPartsEquiv πk ⟨0, hrk⟩).1.card = 1 :=
        orderedPartsEquiv_zero_card_sampleKBlocks hk hkn
      have hcard2 : (orderedPartsEquiv π2 ⟨0, hr2⟩).1.card = 1 :=
        orderedPartsEquiv_zero_card_sampleKBlocks le_rfl (by omega)
      have hEqk := heq n πk (by rwa [hck]) 0 hrk
      have hEq2 := heq n π2 (by rw [hc2]; exact (hVn2_pos n (by omega)).ne') 0 hr2
      have hV_eqk : V (n + 1) πk.parts.card / V n πk.parts.card = V (n + 1) k / V n k := by
        rw [hck]
      have hV_eq2 : V (n + 1) π2.parts.card / V n π2.parts.card = V (n + 1) 2 / V n 2 := by
        rw [hc2]
      rw [hG.integral_orderedSpeciesFreq_cond_sampleFinpartition πk hrk (by rwa [hck]),
        hV_eqk, hcardk] at hEqk
      rw [hG.integral_orderedSpeciesFreq_cond_sampleFinpartition π2 hr2
        (by rw [hc2]; exact (hVn2_pos n (by omega)).ne'), hV_eq2, hcard2] at hEq2
      have hratio_eq : ((1 : ℝ) - α) * (V (n + 1) k / V n k) = ((1 : ℝ) - α) * c n := by
        simpa [c] using hEqk.symm.trans hEq2
      have hdiv : V (n + 1) k / V n k = c n := mul_left_cancel₀ h1a hratio_eq
      rw [← hdiv, div_mul_cancel₀ _ hVk]
  -- Step 3: Backward recursion at `k = 2` forces `c n = 1 / (θ + n)` for `θ = (c 2)⁻¹ - 2`.
  have hc_rec : ∀ n, 2 ≤ n → (c (n + 1))⁻¹ = (c n)⁻¹ + 1 := by
    intro n hn
    have hrec1 := hG.isGibbsWeights.backward_rec (n := n) (k := 2) (by decide) hn
    have hrec2 := hG.isGibbsWeights.backward_rec (n := n + 1) (k := 2) (by decide) (by omega)
    have h3 : V (n + 2) 3 = c (n + 1) * V (n + 1) 3 := hstep_ge2 (n + 1) 3 (by decide) (by omega)
    have h21 : V (n + 1) 2 = c n * V n 2 := hstep_ge2 n 2 le_rfl hn
    have h22 : V (n + 2) 2 = c (n + 1) * V (n + 1) 2 := hstep_ge2 (n + 1) 2 le_rfl (by omega)
    have hVn2_ne : V n 2 ≠ 0 := (hVn2_pos n hn).ne'
    have h1 : V (n + 2) 3 = c (n + 1) * (1 - ((n : ℝ) - 2 * α) * c n) * V n 2 := by
      have : V (n + 1) 3 = (1 - ((n : ℝ) - 2 * α) * c n) * V n 2 := by
        rw [h21] at hrec1; push_cast at hrec1; linarith
      rw [h3, this]; ring
    have h2 : V (n + 2) 3 = c n * (1 - ((n : ℝ) + 1 - 2 * α) * c (n + 1)) * V n 2 := by
      rw [h22, h21] at hrec2; push_cast at hrec2; linarith
    have heq_c : c (n + 1) * (1 - ((n : ℝ) - 2 * α) * c n) =
        c n * (1 - ((n : ℝ) + 1 - 2 * α) * c (n + 1)) :=
      mul_right_cancel₀ hVn2_ne (h1.symm.trans h2)
    have hsum_c : c (n + 1) + c n * c (n + 1) = c n := by linarith
    have hcn_ne : c n ≠ 0 := (hc_pos n hn).ne'
    have hcn1_ne : c (n + 1) ≠ 0 := (hc_pos (n + 1) (by omega)).ne'
    field_simp [hcn_ne, hcn1_ne]
    linarith
  set θ : ℝ := (c 2)⁻¹ - 2
  have hc_inv_eq : ∀ n, 2 ≤ n → (c n)⁻¹ = θ + (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with h2 | hgt
      · obtain rfl : n = 1 := by omega
        simp [θ]
      · rw [hc_rec n (by omega), ih (by omega)]; push_cast; ring
  have hθ2_pos : 0 < θ + 2 := by
    have := hc_inv_eq 2 le_rfl
    have hpos : 0 < (c 2)⁻¹ := inv_pos.mpr (hc_pos 2 le_rfl)
    linarith
  have hc_eq : ∀ n, 2 ≤ n → c n = 1 / (θ + (n : ℝ)) := fun n hn ↦ by
    rw [← inv_inv (c n), hc_inv_eq n hn, one_div]
  have hVn2_closed : ∀ m : ℕ, V (m + 2) 2 = V 2 2 / (ascPochhammer ℝ m).eval (θ + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hstep_ge2 (m + 2) 2 le_rfl (by omega), ih, hc_eq (m + 2) (by omega),
        ascPochhammer_succ_eval]
      have hcast : θ + ((m + 2 : ℕ) : ℝ) = θ + 2 + (m : ℝ) := by push_cast; ring
      have hden1 : (ascPochhammer ℝ m).eval (θ + 2) ≠ 0 :=
        (ascPochhammer_pos m (θ + 2) hθ2_pos).ne'
      have hden2 : θ + 2 + (m : ℝ) ≠ 0 :=
        (add_pos_of_pos_of_nonneg hθ2_pos (Nat.cast_nonneg m)).ne'
      rw [hcast]
      field_simp [hden1, hden2]
  -- Step 4: Telescoping backward recursion at `k = 1` forces `0 < θ + α`.
  have htel1 : ∀ N : ℕ,
      1 - (ascPochhammer ℝ N).eval (1 - α) * V (N + 1) 1 =
        V 2 2 * ∑ m ∈ Finset.range N,
          (ascPochhammer ℝ m).eval (1 - α) / (ascPochhammer ℝ m).eval (θ + 2) := by
    intro N
    induction N with
    | zero => simp [hG.isGibbsWeights.one_one]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, ascPochhammer_succ_eval]
      have hrec := hG.isGibbsWeights.backward_rec (n := N + 1) (k := 1) le_rfl (Nat.succ_pos N)
      rw [hVn2_closed N] at hrec
      have hcast : 1 - α + (N : ℝ) = ((N + 1 : ℕ) : ℝ) - (1 : ℕ) * α := by push_cast; ring
      rw [hcast]
      have hmul : (ascPochhammer ℝ N).eval (1 - α) * V (N + 1) 1 =
          (ascPochhammer ℝ N).eval (1 - α) * (((N + 1 : ℕ) : ℝ) - (1 : ℕ) * α) * V (N + 2) 1 +
            V 2 2 * ((ascPochhammer ℝ N).eval (1 - α) / (ascPochhammer ℝ N).eval (θ + 2)) := by
        rw [hrec]; ring
      linarith
  have hθa_pos : 0 < θ + α := by
    by_contra! hle
    have hbound_sum : ∀ N : ℕ,
        ∑ m ∈ Finset.range N, (1 - α) / ((1 - α) + (m : ℝ)) ≤ 1 / V 2 2 := by
      intro N
      have h1 := htel1 N
      have hnn : 0 ≤ (ascPochhammer ℝ N).eval (1 - α) * V (N + 1) 1 :=
        mul_nonneg (ascPochhammer_pos N (1 - α) (sub_pos.mpr hG.isGibbsWeights.lt_one)).le
          (hG.isGibbsWeights.nonneg le_rfl (Nat.succ_pos N))
      have hle1 : V 2 2 * ∑ m ∈ Finset.range N,
          (ascPochhammer ℝ m).eval (1 - α) / (ascPochhammer ℝ m).eval (θ + 2) ≤ 1 := by linarith
      have hle2 : ∑ m ∈ Finset.range N,
          (ascPochhammer ℝ m).eval (1 - α) / (ascPochhammer ℝ m).eval (θ + 2) ≤ 1 / V 2 2 :=
        (le_div_iff₀' hV22_pos).mpr hle1
      have hle_terms : ∑ m ∈ Finset.range N, (1 - α) / ((1 - α) + (m : ℝ)) ≤
          ∑ m ∈ Finset.range N,
            (ascPochhammer ℝ m).eval (1 - α) / (ascPochhammer ℝ m).eval (θ + 2) :=
        Finset.sum_le_sum fun m _ ↦
          ascPochhammer_ratio_ge_inv_add (sub_pos.mpr hG.isGibbsWeights.lt_one) hθ2_pos
            (by linarith) m
      exact hle_terms.trans hle2
    have hsum : Summable (fun m : ℕ ↦ (1 - α) / ((1 - α) + (m : ℝ))) :=
      summable_of_sum_range_le (fun m ↦ by
        have ha : 0 < 1 - α := sub_pos.mpr hG.isGibbsWeights.lt_one
        positivity) hbound_sum
    exact not_summable_inv_add_nat (1 - α) (sub_pos.mpr hG.isGibbsWeights.lt_one) hsum
  have hθ1_pos : 0 < θ + 1 := by linarith [hG.isGibbsWeights.lt_one]
  -- Step 5: Express `V n k = r * pdGibbsWeight α θ n k` for `2 ≤ k ≤ n`, then prove `r = 1`.
  let r : ℝ := V 2 2 * (θ + 1) / (θ + α)
  have hV_ge2 : ∀ k n, 2 ≤ k → k ≤ n → V n k = r * pdGibbsWeight α θ n k := by
    intro k
    induction k with
    | zero => intro _ hk _; omega
    | succ k ih =>
      intro n hk hkn
      rcases eq_or_lt_of_le hk with h2 | hk3
      · obtain rfl : k = 1 := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn
        have hm' : n = m + 2 := by omega
        subst hm'
        rw [hVn2_closed m, pdGibbsWeight_def, show m + 2 - 1 = m + 1 by omega,
          show (1 + 1 : ℕ) - 1 = 1 by rfl, ascStepFactorial_one]
        have hpoch_shift : (ascPochhammer ℝ (m + 1)).eval (θ + 1) =
            (θ + 1) * (ascPochhammer ℝ m).eval (θ + 2) := by
          clear hkn hm
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [ascPochhammer_succ_eval, ihm, ascPochhammer_succ_eval,
              show θ + 1 + ((m + 1 : ℕ) : ℝ) = θ + 2 + (m : ℝ) by push_cast; ring]; ring
        rw [hpoch_shift]; simp only [r]
        field_simp [hθ1_pos.ne', hθa_pos.ne', (ascPochhammer_pos m (θ + 2) hθ2_pos).ne']
      · have hk2 : 2 ≤ k := by omega
        have hdiag : V (k + 1) (k + 1) = r * pdGibbsWeight α θ (k + 1) (k + 1) := by
          have hrec := hG.isGibbsWeights.backward_rec (n := k) (k := k) (by omega) le_rfl
          rw [hstep_ge2 k k hk2 le_rfl, hc_eq k hk2, ih k hk2 le_rfl] at hrec
          have hθk_pos : 0 < θ + (k : ℝ) := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          have hpd_rec := pdGibbsWeight_backward_rec α θ (n := k) (k := k) (by omega) (by omega)
            hθk_pos.ne'
          rw [pdGibbsWeight_succ_left hθ1_pos (by omega : 1 ≤ k) k] at hpd_rec
          have hmul_pd : r * pdGibbsWeight α θ k k =
              ((k : ℝ) - (k : ℝ) * α) * (1 / (θ + (k : ℝ)) * (r * pdGibbsWeight α θ k k)) +
                r * pdGibbsWeight α θ (k + 1) (k + 1) := by
            conv_lhs => rw [hpd_rec]
            ring
          linarith
        induction n with
        | zero => omega
        | succ n ihn =>
          rcases eq_or_lt_of_le hkn with h | hlt
          · obtain rfl : n = k := by omega
            exact hdiag
          · have hle' : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
            rw [hstep_ge2 n (k + 1) (by omega) hle', ihn hle', hc_eq n (by omega),
              pdGibbsWeight_succ_left hθ1_pos (by omega : 1 ≤ n) (k + 1)]; ring
  -- Express `V (m + 1) 1` via `D_m = V (m + 1) 1 - r * pdGibbsWeight α θ (m + 1) 1`.
  have hV1_diff : ∀ m : ℕ,
      (ascPochhammer ℝ m).eval (1 - α) * V (m + 1) 1 =
        r * ((ascPochhammer ℝ m).eval (1 - α) / (ascPochhammer ℝ m).eval (θ + 1)) + (1 - r) := by
    intro m
    induction m with
    | zero => simp [hG.isGibbsWeights.one_one]
    | succ m ih =>
      have hrec := hG.isGibbsWeights.backward_rec (n := m + 1) (k := 1) le_rfl (Nat.succ_pos m)
      have hpd_rec := pdGibbsWeight_backward_rec α θ (n := m + 1) (k := 1) le_rfl (Nat.succ_pos m)
        (show 0 < θ + ((m + 1 : ℕ) : ℝ) by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; linarith).ne'
      change V (m + 1) 1 = (((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α) * V (m + 2) 1 + V (m + 2) 2 at hrec
      change pdGibbsWeight α θ (m + 1) 1 =
        (((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α) * pdGibbsWeight α θ (m + 2) 1 +
          pdGibbsWeight α θ (m + 2) 2 at hpd_rec
      rw [hV_ge2 2 (m + 2) le_rfl (by omega)] at hrec
      have hdiff : V (m + 1) 1 - r * pdGibbsWeight α θ (m + 1) 1 =
          (((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α) *
            (V (m + 2) 1 - r * pdGibbsWeight α θ (m + 2) 1) := by rw [hrec, hpd_rec]; ring
      have hcast : 1 - α + (m : ℝ) = ((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α := by push_cast; ring
      have hpd1 : ∀ t : ℕ, pdGibbsWeight α θ (t + 1) 1 = 1 / (ascPochhammer ℝ t).eval (θ + 1) :=
        fun t ↦ by simp [pdGibbsWeight_def]
      rw [ascPochhammer_succ_eval, hcast]
      have hmul := congrArg ((ascPochhammer ℝ m).eval (1 - α) * ·) hdiff
      rw [hpd1 m, hpd1 (m + 1)] at hmul
      have hleft : (ascPochhammer ℝ m).eval (1 - α) *
          (V (m + 1) 1 - r * (1 / (ascPochhammer ℝ m).eval (θ + 1))) = 1 - r := by
        have : (ascPochhammer ℝ m).eval (1 - α) *
            (V (m + 1) 1 - r * (1 / (ascPochhammer ℝ m).eval (θ + 1))) =
          (ascPochhammer ℝ m).eval (1 - α) * V (m + 1) 1 -
            r * ((ascPochhammer ℝ m).eval (1 - α) / (ascPochhammer ℝ m).eval (θ + 1)) := by ring
        linarith [ih]
      have hright : (ascPochhammer ℝ m).eval (1 - α) *
          ((((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α) *
            (V (m + 2) 1 - r * (1 / (ascPochhammer ℝ (m + 1)).eval (θ + 1)))) =
          (ascPochhammer ℝ m).eval (1 - α) * (((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α) * V (m + 2) 1 -
            r * (((ascPochhammer ℝ m).eval (1 - α) * (((m + 1 : ℕ) : ℝ) - (1 : ℕ) * α)) /
              (ascPochhammer ℝ (m + 1)).eval (θ + 1)) := by ring
      linarith
  -- Step 6: Take `m → ∞` using Dominated Convergence (`hno1`) to conclude `r = 1`.
  have hr_eq_one : r = 1 := by
    have hlim_lhs : Tendsto (fun m : ℕ ↦ (ascPochhammer ℝ m).eval (1 - α) * V (m + 1) 1)
        atTop (𝓝 0) := by
      have heq_fn : (fun m : ℕ ↦ (ascPochhammer ℝ m).eval (1 - α) * V (m + 1) 1) =
          fun m : ℕ ↦ ∫ ω, (∑' j : ℕ, P ω j ^ (m + 1)) ∂μ := by
        ext m; rw [kingmanEPPF_oneBlock_eq_gibbs hG (Nat.succ_pos m), Nat.succ_sub_one, mul_comm]
      rw [heq_fn]; exact tendsto_integral_tsum_pow_zero hG.isRandomDiscreteDist hno1
    have hlim_rhs : Tendsto (fun m : ℕ ↦ (ascPochhammer ℝ m).eval (1 - α) * V (m + 1) 1)
        atTop (𝓝 (1 - r)) := by
      simp_rw [hV1_diff]
      have h0 := tendsto_ascPochhammer_ratio_zero (sub_pos.mpr hG.isGibbsWeights.lt_one)
        (by linarith : 1 - α < θ + 1)
      simpa using (h0.const_mul r).add tendsto_const_nhds
    linarith [tendsto_nhds_unique hlim_lhs hlim_rhs]
  -- Step 7: Combine `k = 1` and `k ≥ 2` and classify `(α, θ)` into `IsPDParameter α θ`.
  have hV_all : ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α θ n k := by
    intro n k hk hkn
    rcases eq_or_lt_of_le hk with rfl | hk2
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hkn
      have h1 := hV1_diff m
      rw [hr_eq_one, sub_self, add_zero, one_mul] at h1
      have hden_ne : (ascPochhammer ℝ m).eval (1 - α) ≠ 0 :=
        (ascPochhammer_pos m (1 - α) (sub_pos.mpr hG.isGibbsWeights.lt_one)).ne'
      rw [pdGibbsWeight_def, Nat.add_sub_cancel, Nat.sub_self, ascStepFactorial_zero]
      exact mul_left_cancel₀ hden_ne (by rw [h1]; ring)
    · rw [hV_ge2 k n hk2 hkn, hr_eq_one, one_mul]
  have hprod : ∀ n k, 1 ≤ k → k ≤ n →
      V n k = ascStepFactorial (θ + α) α (k - 1) / (ascPochhammer ℝ (n - 1)).eval (θ + 1) :=
    fun n k hk hkn ↦ (hV_all n k hk hkn).trans (pdGibbsWeight_def α θ n k)
  have hg2_ne : ascStepFactorial (θ + α) α (2 - 1) ≠ 0 := by
    simpa [ascStepFactorial_one] using hθa_pos.ne'
  obtain ⟨_, hPD_raw, _⟩ := isPDParameter_of_isGibbsWeights_mul_div_of_ne_zero_two hG.isGibbsWeights
    hprod (fun n _ ↦ (ascPochhammer_pos (n - 1) (θ + 1) hθ1_pos).ne') hg2_ne
  have hθ_ident :
      ascStepFactorial (θ + α) α (2 - 1) / ascStepFactorial (θ + α) α (1 - 1) - α = θ := by
    simp
  rw [hθ_ident] at hPD_raw
  have hG_pd : IsGibbsSuperpopulation μ P α (pdGibbsWeight α θ) :=
    hG.congr_weights hPD_raw.isGibbsWeights hV_all
  exact ⟨θ, hG_pd.isPDSuperpopulation_of_pdGibbsWeight hPD_raw hθa_pos, hV_all⟩

/-- **Complete Exact Good–Turing Characterization on Infinite Discrete Superpopulations**:
for any strictly positive infinite random discrete distribution `IsInfiniteDiscreteDist μ P` that
is of Gibbs type `IsGibbsSuperpopulation μ P α V`, exact agreement between Good–Turing estimation
and modern Bayesian nonparametric estimation across all realizable sample partitions holds if and
only if `(μ, P)` is a two-parameter Poisson–Dirichlet superpopulation
`IsPDSuperpopulation μ P α θ` with $V_{n, k} = \mathrm{pdGibbsWeight}\,\alpha\,\theta\,n\,k$. -/
theorem IsInfiniteDiscreteDist.iff_isPDSuperpopulation_of_isGibbsSuperpopulation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ} {α : ℝ} {V : ℕ → ℕ → ℝ}
    (hInf : IsInfiniteDiscreteDist μ P) (hG : IsGibbsSuperpopulation μ P α V) :
    (∀ (n : ℕ) (π : Finpartition (Finset.univ : Finset (Fin n)))
      (_hV_ne : V n π.parts.card ≠ 0) (r : ℕ) (hr : r < π.parts.card),
      ∫ z, superpopFirstPickFreq P (pos_of_lt_parts_card hr) z
          ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount
            (pos_of_lt_parts_card hr) z.2 = (orderedPartsEquiv π ⟨r, hr⟩).1.card}]) =
        ∫ z, orderedSpeciesFreq P z.1 z.2 r
          ∂((superpopJointMeasure μ P n)[|{z | sampleFinpartition z.2 = π}])) ↔
    ∃ θ : ℝ, IsPDSuperpopulation μ P α θ ∧
      ∀ n k, 1 ≤ k → k ≤ n → V n k = pdGibbsWeight α θ n k := by
  constructor
  · intro heq
    have hno1 : ∀ᵐ ω ∂μ, ∀ j, P ω j < 1 := by
      filter_upwards [hInf.ae_pos, hInf.isRandomDiscreteDist.ae_hasSum] with ω hpos hsum j
      have hpair : P ω j + P ω (j + 1) ≤ 1 := by
        have hle := hsum.summable.sum_le_tsum ({j, j + 1} : Finset ℕ) (fun i _ ↦ (hpos i).le)
        rw [Finset.sum_pair (by omega), hsum.tsum_eq] at hle
        exact hle
      linarith [hpos (j + 1)]
    exact hG.exists_isPDSuperpopulation_of_exactGoodTuring_eq_cond_orderedSpeciesFreq hno1 heq
  · rintro ⟨θ, hPD, hV_eq⟩ n π hV_ne r hr
    have hn : 1 ≤ n := pos_of_lt_parts_card hr
    have hk1 : 1 ≤ π.parts.card := parts_card_pos_of_pos hn π
    have hkn : π.parts.card ≤ n := by
      simpa [Fintype.card_fin] using Finpartition.card_parts_le_card π
    have hV_pd_ne : pdGibbsWeight α θ n π.parts.card ≠ 0 := by
      rwa [← hV_eq n π.parts.card hk1 hkn]
    exact hPD.exactGoodTuring_eq_cond_orderedSpeciesFreq π hV_pd_ne hr

/-! ### 5. Sharpness boundary: 50/50 mixture of $\mathrm{GEM}(0, 1)$ and a single-species atom -/

/-- Equal mixture of $\mathrm{GEM}(0, 1)$ and the deterministic single-species stick sequence
`fun _ ↦ 1` (for which `gemWeights (fun _ ↦ 1) 0 = 1` and `gemWeights (fun _ ↦ 1) (j + 1) = 0`). -/
noncomputable def singleSpeciesMixMeasure : Measure (ℕ → ℝ) :=
  (1 / 2 : ℝ≥0∞) • gemMeasure 0 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : ℕ ↦ (1 : ℝ))

/-- Gibbs weight array of `singleSpeciesMixMeasure`: equal mixture of `pdGibbsWeight 0 1` and the
degenerate single-species array `pdGibbsWeight 0 0`. -/
noncomputable def singleSpeciesMixWeights (n k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * pdGibbsWeight 0 1 n k + (1 / 2 : ℝ) * pdGibbsWeight 0 0 n k

private lemma gemWeights_const_one_zero : gemWeights (fun _ : ℕ ↦ (1 : ℝ)) 0 = 1 := by
  simp [gemWeights_zero]

private lemma gemWeights_const_one_succ (j : ℕ) :
    gemWeights (fun _ : ℕ ↦ (1 : ℝ)) (j + 1) = 0 := by
  rw [gemWeights_succ]; simp

private lemma dirac_const_one_isRandomDiscreteDist :
    IsRandomDiscreteDist (Measure.dirac (fun _ : ℕ ↦ (1 : ℝ))) gemWeights := by
  rw [isRandomDiscreteDist_def]
  refine ⟨inferInstance, measurable_gemWeights, ?_⟩
  rw [ae_dirac_eq, Filter.eventually_pure]
  refine ⟨fun j ↦ ?_, ?_⟩
  · cases j with
    | zero => simp
    | succ j => simp [gemWeights_const_one_succ]
  · have h : HasSum (gemWeights (fun _ : ℕ ↦ (1 : ℝ)))
        (∑ j ∈ ({0} : Finset ℕ), gemWeights (fun _ : ℕ ↦ (1 : ℝ)) j) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.mp hj)
        exact gemWeights_const_one_succ j'
    simpa [gemWeights_const_one_zero] using h

private lemma pdGibbsWeight_zero_zero_isGibbsWeights :
    IsGibbsWeights 0 (pdGibbsWeight 0 0) := by
  rw [isGibbsWeights_iff]
  refine ⟨by norm_num, pdGibbsWeight_one_one 0 0, ?_, ?_⟩
  · intro n k hk _
    rw [pdGibbsWeight_def, add_zero, zero_add, ascStepFactorial_zero_right]
    exact div_nonneg (pow_nonneg le_rfl _) (ascPochhammer_pos (n - 1) (1 : ℝ) (by norm_num)).le
  · intro n k hk hkn
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans hk hkn
    exact pdGibbsWeight_backward_rec 0 0 hk (le_trans hk hkn) (by linarith)

private lemma dirac_const_one_isGibbsSuperpopulation :
    IsGibbsSuperpopulation (Measure.dirac (fun _ : ℕ ↦ (1 : ℝ))) gemWeights 0
      (pdGibbsWeight 0 0) := by
  have hP := dirac_const_one_isRandomDiscreteDist
  refine ⟨hP, pdGibbsWeight_zero_zero_isGibbsWeights, fun n hn π ↦ ?_⟩
  rw [hP.measureReal_sampleFinpartition_eq_kingmanEPPF π,
    hP.kingmanEPPF_eq_integral_tsum
      (fun j ↦ (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2).card_pos),
    integral_dirac, gibbsEPPF_def, Finset.card_univ, Fintype.card_fin]
  have hk1 : 1 ≤ π.parts.card := parts_card_pos_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) π
  rcases eq_or_lt_of_le hk1 with h1 | hk2
  · have hcard1 : π.parts.card = 1 := h1.symm
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard1
    have hB_card : B.card = n := by
      have hs := π.sum_card_parts
      rw [hB, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at hs; exact hs
    have hrhs : pdGibbsWeight 0 0 n π.parts.card *
        (∏ C ∈ π.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - 0)) = 1 := by
      rw [hcard1, hB, Finset.prod_singleton, hB_card, pdGibbsWeight_def, Nat.sub_self,
        ascStepFactorial_zero, zero_add, sub_zero,
        one_div_mul_cancel (ascPochhammer_pos (n - 1) (1 : ℝ) (by norm_num)).ne']
    rw [hrhs]
    let f0 : Fin π.parts.card ↪ ℕ := ⟨fun _ ↦ 0, fun a b _ ↦ Fin.ext (by omega)⟩
    rw [tsum_eq_single f0]
    · exact Finset.prod_eq_one fun j _ ↦ by
        change gemWeights (fun _ ↦ 1) 0 ^ _ = 1; rw [gemWeights_const_one_zero, one_pow]
    · intro f hf
      obtain ⟨j, hj⟩ : ∃ j : Fin π.parts.card, f j ≠ 0 := by
        by_contra! hall; exact hf (by ext j; exact hall j)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [hm, gemWeights_const_one_succ, zero_pow
          (Nat.ne_of_gt (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2).card_pos)])
  · rw [pdGibbsWeight_def, add_zero, ascStepFactorial_zero_right,
      zero_pow (by omega), zero_div, zero_mul]
    have hall : ∀ f : Fin π.parts.card ↪ ℕ,
        ∏ j : Fin π.parts.card,
          gemWeights (fun _ : ℕ ↦ (1 : ℝ)) (f j) ^ (orderedPartsEquiv π j).1.card = 0 := fun f ↦ by
      obtain ⟨j, hj⟩ : ∃ j : Fin π.parts.card, f j ≠ 0 := by
        by_contra! h0
        have := f.injective ((h0 ⟨0, by omega⟩).trans (h0 ⟨1, by omega⟩).symm)
        simp only [Fin.mk.injEq, zero_ne_one] at this
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [hm, gemWeights_const_one_succ, zero_pow
          (Nat.ne_of_gt (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2).card_pos)])
    simp only [hall, tsum_zero]

/-- `singleSpeciesMixMeasure` is a valid Gibbs-type superpopulation at $\alpha = 0$ with weight
array `singleSpeciesMixWeights`. -/
theorem singleSpeciesMix_isGibbsSuperpopulation :
    IsGibbsSuperpopulation singleSpeciesMixMeasure gemWeights 0 singleSpeciesMixWeights := by
  have h1 : IsGibbsSuperpopulation (gemMeasure 0 1) gemWeights 0 (pdGibbsWeight 0 1) :=
    gem_isGibbsSuperpopulation le_rfl (by norm_num) (by norm_num)
  have h0 : IsGibbsSuperpopulation (Measure.dirac (fun _ : ℕ ↦ (1 : ℝ))) gemWeights 0
      (pdGibbsWeight 0 0) := dirac_const_one_isGibbsSuperpopulation
  let _ := h1.isRandomDiscreteDist.isProbabilityMeasure
  let _ := h0.isRandomDiscreteDist.isProbabilityMeasure
  have hprob : IsProbabilityMeasure singleSpeciesMixMeasure := ⟨by
    simp only [singleSpeciesMixMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩
  have hP_mix : IsRandomDiscreteDist singleSpeciesMixMeasure gemWeights := by
    rw [isRandomDiscreteDist_def]
    refine ⟨hprob, measurable_gemWeights, ?_⟩
    rw [ae_iff]
    simp only [singleSpeciesMixMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [ae_iff.mp ((isRandomDiscreteDist_def _ _).mp h1.isRandomDiscreteDist).2.2,
      ae_iff.mp ((isRandomDiscreteDist_def _ _).mp h0.isRandomDiscreteDist).2.2]
    simp
  have hW_mix : IsGibbsWeights 0 singleSpeciesMixWeights := by
    rw [isGibbsWeights_iff]
    refine ⟨by norm_num, ?_, fun n k hk hkn ↦ ?_, fun n k hk hkn ↦ ?_⟩
    · simp [singleSpeciesMixWeights, h1.isGibbsWeights.one_one, h0.isGibbsWeights.one_one]; norm_num
    · have a := h1.isGibbsWeights.nonneg hk hkn; have b := h0.isGibbsWeights.nonneg hk hkn
      dsimp [singleSpeciesMixWeights]; linarith
    · have r1 := h1.isGibbsWeights.backward_rec hk hkn
      have r0 := h0.isGibbsWeights.backward_rec hk hkn
      dsimp [singleSpeciesMixWeights]; linarith
  refine ⟨hP_mix, hW_mix, fun n hn π ↦ ?_⟩
  have hm : ∀ j : Fin π.parts.card, 1 ≤ (orderedPartsEquiv π j).1.card := fun j ↦
    (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2).card_pos
  have hK1 := h1.measureReal_sampleFinpartition_eq n hn π
  have hK0 := h0.measureReal_sampleFinpartition_eq n hn π
  rw [h1.isRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF π,
    h1.isRandomDiscreteDist.kingmanEPPF_eq_integral_tsum hm] at hK1
  rw [h0.isRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF π,
    h0.isRandomDiscreteDist.kingmanEPPF_eq_integral_tsum hm] at hK0
  rw [hP_mix.measureReal_sampleFinpartition_eq_kingmanEPPF π,
    hP_mix.kingmanEPPF_eq_integral_tsum hm]
  have hint1 := (integrable_kingman_tsum h1.isRandomDiscreteDist hm).smul_measure
    (by simp : ((1 / 2 : ℝ≥0∞) ≠ ⊤))
  have hint0 := (integrable_kingman_tsum h0.isRandomDiscreteDist hm).smul_measure
    (by simp : ((1 / 2 : ℝ≥0∞) ≠ ⊤))
  rw [singleSpeciesMixMeasure, integral_add_measure hint1 hint0, integral_smul_measure,
    integral_smul_measure, hK1, hK0, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul, gibbsEPPF_def, gibbsEPPF_def, gibbsEPPF_def]
  dsimp [singleSpeciesMixWeights]; ring

/-- **Sharpness witness for the realizable-partition converse**: on the genuine Gibbs-type
superpopulation `(singleSpeciesMixMeasure, gemWeights)`, exact Good–Turing agrees with modern BNP
on **every** realizable sample partition $\pi$ of every size $n \ge 1$ and every block $r < |\pi|$,
yet `singleSpeciesMixWeights` is **not** `pdGibbsWeight 0 θ` for any $\theta \in \mathbb{R}$. -/
theorem singleSpeciesMix_exactGoodTuring_eq_cond_orderedSpeciesFreq_not_pd :
    (∀ (n : ℕ) (π : Finpartition (Finset.univ : Finset (Fin n)))
      (_hV_ne : singleSpeciesMixWeights n π.parts.card ≠ 0) (r : ℕ) (hr : r < π.parts.card),
      ∫ z, superpopFirstPickFreq gemWeights (pos_of_lt_parts_card hr) z
          ∂((superpopJointMeasure singleSpeciesMixMeasure gemWeights n)[|{z | superpopFirstCount
            (pos_of_lt_parts_card hr) z.2 = (orderedPartsEquiv π ⟨r, hr⟩).1.card}]) =
        ∫ z, orderedSpeciesFreq gemWeights z.1 z.2 r
          ∂((superpopJointMeasure singleSpeciesMixMeasure gemWeights n)[|{z |
            sampleFinpartition z.2 = π}])) ∧
    ¬ ∃ θ : ℝ, ∀ n k, 1 ≤ k → k ≤ n → singleSpeciesMixWeights n k = pdGibbsWeight 0 θ n k := by
  have hG := singleSpeciesMix_isGibbsSuperpopulation
  have hPD1 : IsPDParameter 0 1 :=
    (isPDParameter_iff 0 1).mpr (Or.inl ⟨le_rfl, by norm_num, by norm_num⟩)
  have h0_ge2 : ∀ n k, 2 ≤ k → pdGibbsWeight 0 0 n k = 0 := fun n k hk ↦ by
    rw [pdGibbsWeight_def, add_zero, ascStepFactorial_zero_right, zero_pow (by omega), zero_div]
  constructor
  · intro n π hV_ne r hr
    have hn : 1 ≤ n := pos_of_lt_parts_card hr
    let l := (orderedPartsEquiv π ⟨r, hr⟩).1.card
    have hl : 1 ≤ l := (π.nonempty_of_mem_parts (orderedPartsEquiv π ⟨r, hr⟩).2).card_pos
    have hln : l ≤ n :=
      (Finset.card_le_univ (orderedPartsEquiv π ⟨r, hr⟩).1).trans_eq (Fintype.card_fin n)
    have hk1 : 1 ≤ π.parts.card := parts_card_pos_of_pos hn π
    rw [hG.integral_orderedSpeciesFreq_cond_sampleFinpartition π hr hV_ne]
    rcases eq_or_lt_of_le hk1 with h1 | hk2
    · have hcard1 : π.parts.card = 1 := h1.symm
      obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard1
      have hB_card : B.card = n := by
        have hs := π.sum_card_parts
        rw [hB, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at hs; exact hs
      have hl_eq_n : l = n := by
        have hm : (orderedPartsEquiv π ⟨r, hr⟩).1 ∈ ({B} : Finset (Finset (Fin n))) :=
          hB ▸ (orderedPartsEquiv π ⟨r, hr⟩).2
        exact (congrArg Finset.card (Finset.mem_singleton.mp hm)).trans hB_card
      have hcond : superpopJointMeasure singleSpeciesMixMeasure gemWeights n
          {z | superpopFirstCount (pos_of_lt_parts_card hr) z.2 = l} ≠ 0 := by
        rw [hG.measure_superpopFirstCount_ne_zero_iff hl hln, hl_eq_n, Nat.sub_self]
        simpa [hcard1] using hV_ne
      have hV_eq1 :
          singleSpeciesMixWeights (n + 1) π.parts.card / singleSpeciesMixWeights n π.parts.card =
            singleSpeciesMixWeights (n + 1) 1 / singleSpeciesMixWeights n 1 := by rw [hcard1]
      rw [hG.integral_superpopFirstPickFreq_cond_eq_gibbs hl hln hcond, hV_eq1]
      change (((l : ℝ) - 0) * ∑ m ∈ Finset.range (n - l + 1),
          singleSpeciesMixWeights (n + 1) (m + 1) * genStirlingNegOne 0 (n - l) m) /
          (∑ m ∈ Finset.range (n - l + 1),
            singleSpeciesMixWeights n (m + 1) * genStirlingNegOne 0 (n - l) m) =
        ((l : ℝ) - 0) * (singleSpeciesMixWeights (n + 1) 1 / singleSpeciesMixWeights n 1)
      rw [hl_eq_n, Nat.sub_self]; simp [mul_div_assoc]
    · have hl_lt_n : l < n := by
        have hsum := π.sum_card_parts
        rw [Finset.card_univ, Fintype.card_fin] at hsum
        obtain ⟨B', hB', hne⟩ := Finset.exists_mem_ne (by omega : 1 < π.parts.card)
          (orderedPartsEquiv π ⟨r, hr⟩).1
        have hB'_pos : 1 ≤ B'.card := (π.nonempty_of_mem_parts hB').card_pos
        have hle := Finset.sum_le_sum_of_subset
          (Finset.insert_subset_iff.mpr ⟨(orderedPartsEquiv π ⟨r, hr⟩).2,
            Finset.singleton_subset_iff.mpr hB'⟩) (f := Finset.card)
        rw [Finset.sum_pair hne.symm, hsum] at hle; exact by dsimp [l]; omega
      have hmix_sum : ∀ t : ℕ,
          ∑ m ∈ Finset.range (n - l + 1),
            singleSpeciesMixWeights t (m + 1) * genStirlingNegOne 0 (n - l) m =
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n - l + 1),
            pdGibbsWeight 0 1 t (m + 1) * genStirlingNegOne 0 (n - l) m := fun t ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        cases m with
        | zero =>
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ n - l)
          rw [hd, genStirlingNegOne_succ_zero]; ring
        | succ m => dsimp [singleSpeciesMixWeights]; rw [h0_ge2 t (m + 2) (by omega)]; ring
      have hdenom_ne :
          ∑ m ∈ Finset.range (n - l + 1),
            singleSpeciesMixWeights n (m + 1) * genStirlingNegOne 0 (n - l) m ≠ 0 := by
        rw [hmix_sum n, sum_pdGibbsWeight_mul_genStirlingNegOne]
        exact mul_ne_zero (by norm_num) (div_ne_zero
          (ascPochhammer_pos (n - l) (1 + 0) (by norm_num)).ne'
          (hPD1.eval_ascPochhammer_theta_add_one_pos (n - 1)).ne')
      have hcond := (hG.measure_superpopFirstCount_ne_zero_iff hl hln).mpr hdenom_ne
      rw [hG.integral_superpopFirstPickFreq_cond_eq_gibbs hl hln hcond, hmix_sum (n + 1),
        hmix_sum n, mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
        sum_pdGibbsWeight_succ_div_eq (by norm_num : (-1 : ℝ) < 1) hn (n - l)
          (ascPochhammer_pos (n - l) (1 + 0) (by norm_num)).ne']
      have hV_rhs : singleSpeciesMixWeights (n + 1) π.parts.card /
          singleSpeciesMixWeights n π.parts.card = 1 / (1 + (n : ℝ)) := by
        dsimp [singleSpeciesMixWeights]
        rw [h0_ge2 (n + 1) π.parts.card hk2, h0_ge2 n π.parts.card hk2, mul_zero, add_zero,
          add_zero, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
        simpa [gibbsOldSpeciesProb_def] using gibbsOldSpeciesProb_pdGibbsWeight (α := 0) (θ := 1)
          (by norm_num) hn 1
          (pdGibbsWeight_pos_of_nonneg le_rfl (by norm_num) (by norm_num) n π.parts.card).ne'
      rw [hV_rhs]
  · rintro ⟨θ, hθ⟩
    have h21 := hθ 2 1 le_rfl (by decide)
    have h32 := hθ 3 2 (by decide) (by decide)
    simp only [singleSpeciesMixWeights, pdGibbsWeight_def, ascStepFactorial_zero,
      ascStepFactorial_one, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
      show (3 : ℕ) - 1 = 2 by rfl, ascPochhammer_one, Polynomial.eval_X, ascPochhammer_succ_eval,
      one_mul, add_zero, zero_add] at h21 h32
    have hθ1 : θ + 1 ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at h21; norm_num at h21
    have h21' : (3 : ℝ) / 4 = 1 / (θ + 1) := by linarith
    have hθ_val : θ = 1 / 3 := by field_simp [hθ1] at h21'; linarith
    rw [hθ_val] at h32; norm_num at h32

end Papers.arxiv_1901_09665
