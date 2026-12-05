module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kazimirow, "On some estimates for
   Erd\"os-R\`enyi random graph", arXiv:1904.01263, https://arxiv.org/abs/1904.01263. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1904_01263.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Order.Field

/-!
# Fixed-$n$ Asymptotics, the Tree Generating Function $\beta(x)$, and Section 6 Consequences

Formalizes Section 5.1 (*Asymptotics for $n = \mathrm{const}$*, Lemma 15 and
Theorem 1), the convergence and asymptotic properties of the labeled-tree
exponential generating function $\beta(x) = \sum_{k=1}^\infty \frac{k^{k-2}}{k!} x^k$ in
Section 5.2 (`main.tex:595-599, 729`), and Section 6 (*Several Consequences*,
`main.tex:766-841`) of Nikolay Kazimirow, *On some estimates for Erdős–Rényi random graph*
(`arXiv:1904.01263v1`):

1. **Section 5.1 fixed-$n$ asymptotics as $p \to 0$ (`main.tex:578-591`)**:
   - **Lemma 15 (`main.tex:581-584`)**:
     $\mathsf{P}\{\nu_n = s\} = F_{s,n} p^{n-s} + O(p^{n-s+1})$ for $s \le n$, and in particular
     $p_n = n^{n-2} p^{n-1} + O(p^n)$ for $n \ge 1$.
   - **Theorem 1 (`main.tex:586-591`)**:
     $\mathsf{E}\nu_n^s = n^s(1 + o(1))$, $\mathsf{E}(\nu_n)^{\underline{s}} \to n^{\underline{s}}$,
     the repaired shifted factorial moment limit
     $\mathsf{E}(\nu_n - 1)^{\underline{s}} \to (n - 1)^{\underline{s}}$, and the counterexample at
     $n = 2, s = 1$ showing that the literal printed limit $n^{\underline{s}}$ fails for
     $\mathsf{E}(\nu_n - 1)^{\underline{s}}$.
2. **Analytic properties of the tree series $\beta(x)$ (`main.tex:595-599, 729`)**:
   - Absolute convergence of `treeBeta x` for $|x| \le e^{-1}$, positivity on $(0, e^{-1}]$,
     and the asymptotic equivalence $\beta(x) / x \to 1$ ($\beta(x) \sim x$) as $x \to 0$.
3. **Section 6 isolated-vertex probability $pi_n$ and connectivity bounds (`main.tex:766-841`)**:
   - Markov lower bound Eq. (21) on $p_n$ via $\mathsf{E}(\nu_n - 1)$.
   - Inclusion-exclusion formula
     $pi_n = \sum_{k=1}^n (-1)^{k-1} \binom{n}{k} q^{k(n-k)+\binom{k}{2}}$
     (`isolatedProb_eq_isolatedProbPoly`, `main.tex:788-795`).
   - SG-function identity $PI = A(1 - e^{-x})$ (`sgPI_eq_sgA_mul_one_sub_exp_neg`,
     `main.tex:797-803`).
   - Upper bound $pi_n \le n q^{n-1}$ (Eq. (24), `main.tex:807`), cross-bound
     $n q^n p_n \le pi_{n+1}$ (Eq. (25), `main.tex:816`), connectivity upper bound
     $p_n \le pi_{n+1} / (n q^n) \le 1 / (n q^n)$ (Eq. (26), `main.tex:823`), and
     isolated-vertex lower bound $1 - 1 / (n q^n) \le pi_n$ (`main.tex:826-839`).

## Main declarations

- `Papers.arxiv_1904_01263.isBigO_componentProbPoly_sub_forestCount`,
  `Papers.arxiv_1904_01263.isBigO_connectedProbPoly_sub_treeCount`
- `Papers.arxiv_1904_01263.moment_nu_eq_sum_componentProbPoly`,
  `Papers.arxiv_1904_01263.tendsto_rawMoment_nhds_zero`,
  `Papers.arxiv_1904_01263.isLittleO_rawMoment_sub`,
  `Papers.arxiv_1904_01263.isEquivalent_rawMoment`
- `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMomentPoly_nhds_zero`,
  `Papers.arxiv_1904_01263.tendsto_compFactorialMomentPoly_nhds_zero`,
  `Papers.arxiv_1904_01263.not_tendsto_compSubOneFactorialMomentPoly_two_one`
- `Papers.arxiv_1904_01263.summable_treeBeta`,
  `Papers.arxiv_1904_01263.treeBeta_zero`,
  `Papers.arxiv_1904_01263.treeBeta_pos`,
  `Papers.arxiv_1904_01263.tendsto_treeBeta_div_self`,
  `Papers.arxiv_1904_01263.isEquivalent_treeBeta`
- `Papers.arxiv_1904_01263.isolatedProb_eq_isolatedProbPoly`,
  `Papers.arxiv_1904_01263.sgPI_eq_sgA_mul_one_sub_exp_neg`,
  `Papers.arxiv_1904_01263.isolatedProbPoly_le`,
  `Papers.arxiv_1904_01263.isolatedProb_le`,
  `Papers.arxiv_1904_01263.mul_connectedProb_le_isolatedProb_succ`,
  `Papers.arxiv_1904_01263.connectedProb_le_div_isolatedProb_succ`,
  `Papers.arxiv_1904_01263.connectedProb_le_inv`,
  `Papers.arxiv_1904_01263.one_sub_inv_le_isolatedProb`

## Source correspondence

`main.tex` (`arXiv:1904.01263v1`):
- Section 5.1 (*Asymptotics for $n = \mathrm{const}$*, Lemma 15 and Theorem 1, lines 578–591),
- Section 5.2 (labeled-tree exponential generating function $\beta(x)$, lines 595–599, 729),
- Section 6 (*Several Consequences*, lines 766–841).

## Implementation notes

In Theorem 1 (`main.tex:589`), the second limit as $p \to 0$ with $n$ fixed is printed as
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \to n^{\underline{s}}$, whereas the proof of Lemma 14 in
Section 4 (`main.tex:545`) notes $(n - 1)^{\underline{s}}$ at $q = 1$. Because $\nu_n \to n$ in
distribution as $p \to 0$, $\mathsf{E}(\nu_n - 1)^{\underline{s}} \to (n - 1)^{\underline{s}}$
(`tendsto_compSubOneFactorialMomentPoly_nhds_zero`) and
$\mathsf{E}(\nu_n)^{\underline{s}} \to n^{\underline{s}}$
(`tendsto_compFactorialMomentPoly_nhds_zero`), while the literal limit $n^{\underline{s}}$ for
$\mathsf{E}(\nu_n - 1)^{\underline{s}}$ is refuted at $n = 2, s = 1$ by
`not_tendsto_compSubOneFactorialMomentPoly_two_one`. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1904_01263

open MeasureTheory ProbabilityTheory SimpleGraph Polynomial Asymptotics Filter
open scoped BigOperators Nat Topology

local instance instMeasurableSingletonClassSimpleGraphConsequences (n : ℕ) :
    MeasurableSingletonClass (SimpleGraph (Fin n)) := by
  refine ⟨fun x ↦ ?_⟩
  change @MeasurableSet (SimpleGraph (Fin n))
    (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) {x}
  rw [SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)]
  trivial

private lemma measureReal_coe_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Finset α) :
    μ.real (S : Set α) = ∑ x ∈ S, μ.real {x} := by
  rw [measureReal_def, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

private lemma continuous_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : Filter ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isBigO_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero g l
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Section 5.1: Fixed-$n$ Asymptotics as $p \to 0$ (Lemma 15 and Theorem 1) -/

private lemma one_sub_pow_sub_one (m : ℕ) (p : ℝ) :
    (1 - p) ^ m - 1 = -p * ∑ j ∈ Finset.range m, (1 - p) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Finset.sum_range_succ, mul_add]
    calc
      (1 - p) ^ m * (1 - p) - 1 = ((1 - p) ^ m - 1) - p * (1 - p) ^ m := by ring
      _ = -p * (∑ j ∈ Finset.range m, (1 - p) ^ j) + -p * (1 - p) ^ m := by rw [ih]; ring

private lemma continuous_componentProbPoly_remainder (n s : ℕ) :
    Continuous fun p : ℝ ↦
      (-(forestCount s n : ℝ) * ∑ j ∈ Finset.range (n.choose 2 - (n - s)), (1 - p) ^ j) +
        ∑ k ∈ Finset.Ico (n - s + 1) (n.choose 2 + 1),
          (graphCount n k s : ℝ) * p ^ (k - (n - s + 1)) * (1 - p) ^ (n.choose 2 - k) := by
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul (continuous_sum _ fun j _ ↦ ?_)
    exact (continuous_const.sub continuous_id).pow j
  · refine continuous_sum _ fun k _ ↦ ?_
    exact ((continuous_const.mul (continuous_id.pow _)).mul
      ((continuous_const.sub continuous_id).pow _))

private lemma componentProbPoly_sub_forestCount_eq {n s : ℕ} (hs : s ≤ n) (p : ℝ) :
    componentProbPoly n s (1 - p) - (forestCount s n : ℝ) * p ^ (n - s) =
      ((-(forestCount s n : ℝ) * ∑ j ∈ Finset.range (n.choose 2 - (n - s)), (1 - p) ^ j) +
        ∑ k ∈ Finset.Ico (n - s + 1) (n.choose 2 + 1),
          (graphCount n k s : ℝ) * p ^ (k - (n - s + 1)) * (1 - p) ^ (n.choose 2 - k)) *
        p ^ (n - s + 1) := by
  rw [componentProbPoly_def]
  simp only [sub_sub_cancel]
  by_cases hle : n - s ≤ n.choose 2
  · have hlt : n - s < n.choose 2 + 1 := Nat.lt_succ_of_le hle
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hlt)]
    have hzero : ∑ k ∈ Finset.range (n - s),
        (graphCount n k s : ℝ) * p ^ k * (1 - p) ^ (n.choose 2 - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k + s < n := by
        have := Finset.mem_range.mp hk
        omega
      simp [graphCount_eq_zero_of_lt hklt]
    rw [hzero, zero_add, Finset.sum_eq_sum_Ico_succ_bot hlt,
      graphCount_sub_eq_forestCount hs]
    have hhead :
        (forestCount s n : ℝ) * p ^ (n - s) * (1 - p) ^ (n.choose 2 - (n - s)) -
            (forestCount s n : ℝ) * p ^ (n - s) =
          (-(forestCount s n : ℝ) * ∑ j ∈ Finset.range (n.choose 2 - (n - s)), (1 - p) ^ j) *
            p ^ (n - s + 1) := by
      calc
        (forestCount s n : ℝ) * p ^ (n - s) * (1 - p) ^ (n.choose 2 - (n - s)) -
            (forestCount s n : ℝ) * p ^ (n - s) =
          (forestCount s n : ℝ) * p ^ (n - s) *
            ((1 - p) ^ (n.choose 2 - (n - s)) - 1) := by ring
        _ = (-(forestCount s n : ℝ) * ∑ j ∈ Finset.range (n.choose 2 - (n - s)), (1 - p) ^ j) *
            p ^ (n - s + 1) := by
          rw [one_sub_pow_sub_one, pow_succ]
          ring
    have htail :
        ∑ k ∈ Finset.Ico (n - s + 1) (n.choose 2 + 1),
            (graphCount n k s : ℝ) * p ^ k * (1 - p) ^ (n.choose 2 - k) =
          (∑ k ∈ Finset.Ico (n - s + 1) (n.choose 2 + 1),
            (graphCount n k s : ℝ) * p ^ (k - (n - s + 1)) * (1 - p) ^ (n.choose 2 - k)) *
            p ^ (n - s + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkge : n - s + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow : p ^ k = p ^ (k - (n - s + 1)) * p ^ (n - s + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hkge]
      rw [hpow]
      ring
    linarith
  · have hgt : n.choose 2 < n - s := Nat.lt_of_not_ge hle
    have hzero : ∑ k ∈ Finset.range (n.choose 2 + 1),
        (graphCount n k s : ℝ) * p ^ k * (1 - p) ^ (n.choose 2 - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k + s < n := by
        have := Finset.mem_range.mp hk
        omega
      simp [graphCount_eq_zero_of_lt hklt]
    have hforest : forestCount s n = 0 := by
      rw [← graphCount_sub_eq_forestCount hs]
      exact graphCount_of_gt_edges hgt
    have hIco : Finset.Ico (n - s + 1) (n.choose 2 + 1) = ∅ :=
      Finset.Ico_eq_empty (by omega)
    simp [hzero, hforest, hIco]

/-- **Lemma 15 (`main.tex:581-583`)**:
For fixed $n$ and $s \le n$, as $p \to 0$,
$\mathsf{P}\{\nu_n = s\} = F_{s,n} p^{n-s} + O(p^{n-s+1})$. -/
theorem isBigO_componentProbPoly_sub_forestCount {n s : ℕ} (hs : s ≤ n) :
    (fun p : ℝ ↦ componentProbPoly n s (1 - p) - (forestCount s n : ℝ) * p ^ (n - s)) =O[𝓝 0]
      fun p : ℝ ↦ p ^ (n - s + 1) := by
  have hcont := continuous_componentProbPoly_remainder n s
  have hO :
      (fun p : ℝ ↦
        (-(forestCount s n : ℝ) * ∑ j ∈ Finset.range (n.choose 2 - (n - s)), (1 - p) ^ j) +
          ∑ k ∈ Finset.Ico (n - s + 1) (n.choose 2 + 1),
            (graphCount n k s : ℝ) * p ^ (k - (n - s + 1)) * (1 - p) ^ (n.choose 2 - k)) =O[𝓝 0]
        fun _ : ℝ ↦ (1 : ℝ) :=
    (hcont.tendsto 0).isBigO_one ℝ
  have hmul := hO.mul (isBigO_refl (fun p : ℝ ↦ p ^ (n - s + 1)) (𝓝 0))
  refine hmul.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ one_mul _)
  exact (componentProbPoly_sub_forestCount_eq hs p).symm

/-- **Lemma 15 (`main.tex:583`)**, connectivity specialization:
For fixed $n \ge 1$, as $p \to 0$, $p_n = n^{n-2} p^{n-1} + O(p^n)$. -/
theorem isBigO_connectedProbPoly_sub_treeCount {n : ℕ} (hn : 1 ≤ n) :
    (fun p : ℝ ↦ connectedProbPoly n (1 - p) - ((n ^ (n - 2) : ℕ) : ℝ) * p ^ (n - 1)) =O[𝓝 0]
      fun p : ℝ ↦ p ^ n := by
  have h1 := isBigO_componentProbPoly_sub_forestCount (n := n) (s := 1) hn
  rw [forestCount_one n hn, Nat.sub_add_cancel hn] at h1
  refine h1.congr' (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [← connectedProbPoly_eq_componentProbPoly_one]

/-- As $p \to 0$ with $s \le n$, $\mathsf{P}\{\nu_n = s\} = O(p^{n-s})$. -/
theorem isBigO_componentProbPoly_of_le {n s : ℕ} (hs : s ≤ n) :
    (fun p : ℝ ↦ componentProbPoly n s (1 - p)) =O[𝓝 0] fun p : ℝ ↦ p ^ (n - s) := by
  have hsub := isBigO_componentProbPoly_sub_forestCount hs
  have hpow : (fun p : ℝ ↦ p ^ (n - s + 1)) =O[𝓝 0] fun p : ℝ ↦ p ^ (n - s) := by
    have hp : (fun p : ℝ ↦ p) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
      (continuous_id.tendsto (0 : ℝ)).isBigO_one ℝ
    have hmul := (isBigO_refl (fun p : ℝ ↦ p ^ (n - s)) (𝓝 0)).mul hp
    refine hmul.congr' (Eventually.of_forall fun p ↦ (pow_succ p (n - s)).symm)
      (Eventually.of_forall fun p ↦ mul_one _)
  have hlead : (fun p : ℝ ↦ (forestCount s n : ℝ) * p ^ (n - s)) =O[𝓝 0]
      fun p : ℝ ↦ p ^ (n - s) :=
    (isBigO_refl (fun p : ℝ ↦ p ^ (n - s)) (𝓝 0)).const_mul_left (forestCount s n : ℝ)
  have hadd := (hsub.trans hpow).add hlead
  refine hadd.congr' (Eventually.of_forall fun p ↦ sub_add_cancel _ _) EventuallyEq.rfl

/-- For $s = n$, $\mathsf{P}\{\nu_n = n\} - 1 = O(p)$ as $p \to 0$. -/
theorem isBigO_componentProbPoly_self_sub_one (n : ℕ) :
    (fun p : ℝ ↦ componentProbPoly n n (1 - p) - 1) =O[𝓝 0] fun p : ℝ ↦ p := by
  have h := isBigO_componentProbPoly_sub_forestCount (le_refl n)
  simpa [forestCount_self] using h

/-- For $s < n$, $\mathsf{P}\{\nu_n = s\} = O(p)$ as $p \to 0$. -/
theorem isBigO_componentProbPoly_of_lt {n s : ℕ} (hs : s < n) :
    (fun p : ℝ ↦ componentProbPoly n s (1 - p)) =O[𝓝 0] fun p : ℝ ↦ p := by
  refine (isBigO_componentProbPoly_of_le (Nat.le_of_lt hs)).trans ?_
  have hge : 1 ≤ n - s := Nat.sub_pos_of_lt hs
  have hrem : (fun p : ℝ ↦ p ^ (n - s - 1)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    ((continuous_id.pow (n - s - 1)).tendsto (0 : ℝ)).isBigO_one ℝ
  have hmul := (isBigO_refl (fun p : ℝ ↦ p) (𝓝 0)).mul hrem
  refine hmul.congr' (Eventually.of_forall fun p ↦ ?_)
    (Eventually.of_forall fun p ↦ mul_one p)
  dsimp only
  rw [← pow_succ', Nat.sub_add_cancel hge]

theorem continuous_componentProbPoly (n s : ℕ) :
    Continuous (componentProbPoly n s) := by
  change Continuous fun q ↦ componentProbPoly n s q
  simp_rw [componentProbPoly_def]
  refine continuous_sum _ fun k _ ↦ ?_
  exact (continuous_const.mul ((continuous_const.sub continuous_id).pow k)).mul
    (continuous_id.pow _)

@[simp]
theorem componentProbPoly_one_right (n s : ℕ) :
    componentProbPoly n s 1 = if s = n then 1 else 0 := by
  by_cases hs : s ≤ n
  · have h := componentProbPoly_sub_forestCount_eq hs 0
    rw [sub_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, sub_eq_zero] at h
    rw [h]
    rcases eq_or_lt_of_le hs with rfl | hlt
    · simp [forestCount_self]
    · have hne : n - s ≠ 0 := Nat.sub_ne_zero_of_lt hlt
      simp [hne, hlt.ne]
  · have hgt : n < s := Nat.lt_of_not_ge hs
    have hne : s ≠ n := hgt.ne'
    simp [componentProbPoly_of_gt hgt, hne]

/-- As $p \to 0$, $\mathsf{P}\{\nu_n = s\} \to \delta_{s, n}$. -/
theorem tendsto_componentProbPoly_nhds_zero (n s : ℕ) :
    Tendsto (fun p : ℝ ↦ componentProbPoly n s (1 - p))
      (𝓝 0) (𝓝 (if s = n then 1 else 0)) := by
  have hcont : Continuous fun p : ℝ ↦ componentProbPoly n s (1 - p) :=
    (continuous_componentProbPoly n s).comp (continuous_const.sub continuous_id)
  simpa [componentProbPoly_one_right] using hcont.tendsto 0

/-- Raw $s$-th moment $\mathsf{E}(\nu_n^s)$ under `erdosRenyiMeasure (Fin n) p` equals its
polynomial-in-$q$ expansion $\sum_{k=0}^n k^s \mathsf{P}\{\nu_n = k\}$. -/
theorem moment_nu_eq_sum_componentProbPoly (n s : ℕ) (p : unitInterval) :
    moment (nu n) s (erdosRenyiMeasure (Fin n) p) =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ s * componentProbPoly n k (1 - (p : ℝ)) := by
  classical
  rw [moment_def]
  simp_rw [← componentProb_eq_componentProbPoly, componentProb_def]
  rw [integral_fintype (Integrable.of_finite)]
  have hmaps : ∀ g ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      componentCount g ∈ Finset.range (n + 1) := fun g _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (componentCount_le g))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun g : SimpleGraph (Fin n) ↦ componentCount g = k),
        (erdosRenyiMeasure (Fin n) p).real {x} • (nu n ^ s) x =
      ∑ x ∈ Finset.univ.filter (fun g : SimpleGraph (Fin n) ↦ componentCount g = k),
        (k : ℝ) ^ s * (erdosRenyiMeasure (Fin n) p).real {x} :=
    Finset.sum_congr rfl fun g hg ↦ by
      rw [Pi.pow_apply, nu_apply, (Finset.mem_filter.mp hg).2, smul_eq_mul, mul_comm]
  rw [hconst, ← Finset.mul_sum]
  congr 1
  have hset : {g : SimpleGraph (Fin n) | componentCount g = k} =
      ↑(Finset.univ.filter fun g : SimpleGraph (Fin n) ↦ componentCount g = k) := by
    ext g; simp
  rw [hset, measureReal_coe_finset]

/-- **Theorem 1 (`main.tex:586-591`)**, raw moment limit:
For fixed $n$ and $s$, $\mathsf{E}\nu_n^s \to n^s$ as $p \to 0$. -/
theorem tendsto_rawMoment_nhds_zero (n s : ℕ) :
    Tendsto
      (fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ s * componentProbPoly n k (1 - p))
      (𝓝 0) (𝓝 ((n : ℝ) ^ s)) := by
  have h : Tendsto
      (fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ s * componentProbPoly n k (1 - p))
      (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ s * (if k = n then (1 : ℝ) else 0))) :=
    tendsto_sum _ fun k _ ↦
      (tendsto_componentProbPoly_nhds_zero n k).const_mul ((k : ℝ) ^ s)
  simpa [Finset.mem_range] using h

/-- **Theorem 1 (`main.tex:586-591`)**, $O(p)$ error bound for the raw moment:
$\mathsf{E}\nu_n^s - n^s = O(p)$ as $p \to 0$. -/
theorem isBigO_rawMoment_sub (n s : ℕ) :
    (fun p : ℝ ↦
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ s * componentProbPoly n k (1 - p)) - (n : ℝ) ^ s)
      =O[𝓝 0] fun p : ℝ ↦ p := by
  have hsplit : ∀ p : ℝ,
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ s * componentProbPoly n k (1 - p)) - (n : ℝ) ^ s =
        (∑ k ∈ Finset.range n, (k : ℝ) ^ s * componentProbPoly n k (1 - p)) +
          (n : ℝ) ^ s * (componentProbPoly n n (1 - p) - 1) := fun p ↦ by
    rw [Finset.sum_range_succ]
    ring
  have h1 : (fun p : ℝ ↦ ∑ k ∈ Finset.range n, (k : ℝ) ^ s * componentProbPoly n k (1 - p))
      =O[𝓝 0] fun p : ℝ ↦ p :=
    isBigO_sum _ fun k hk ↦
      (isBigO_componentProbPoly_of_lt (Finset.mem_range.mp hk)).const_mul_left ((k : ℝ) ^ s)
  have h2 : (fun p : ℝ ↦ (n : ℝ) ^ s * (componentProbPoly n n (1 - p) - 1)) =O[𝓝 0]
      fun p : ℝ ↦ p :=
    (isBigO_componentProbPoly_self_sub_one n).const_mul_left ((n : ℝ) ^ s)
  exact (h1.add h2).congr' (Eventually.of_forall fun p ↦ (hsplit p).symm) EventuallyEq.rfl

/-- **Theorem 1 (`main.tex:586-591`)**, little-$o$ form:
For $n \ge 1$, $\mathsf{E}\nu_n^s - n^s = o(n^s)$ as $p \to 0$. -/
theorem isLittleO_rawMoment_sub {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (fun p : ℝ ↦
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ s * componentProbPoly n k (1 - p)) - (n : ℝ) ^ s)
      =o[𝓝 0] fun _ : ℝ ↦ (n : ℝ) ^ s := by
  rw [isLittleO_const_iff (by positivity : ((n : ℝ) ^ s) ≠ 0)]
  simpa using (tendsto_rawMoment_nhds_zero n s).sub_const ((n : ℝ) ^ s)

/-- **Theorem 1 (`main.tex:586-591`)**, asymptotic equivalence form:
For $n \ge 1$, $\mathsf{E}\nu_n^s \sim n^s$ as $p \to 0$. -/
theorem isEquivalent_rawMoment {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ s * componentProbPoly n k (1 - p))
      ~[𝓝 0] fun _ : ℝ ↦ (n : ℝ) ^ s :=
  isLittleO_rawMoment_sub hn s

/-- **Theorem 1 (`main.tex:586-591`)**, general Pochhammer limit for
$\mathsf{E}(\nu_n - 1)^{\underline{s}}$ as $p \to 0$. -/
theorem tendsto_compSubOneFactorialMomentPoly_nhds_zero_eval (n s : ℕ) :
    Tendsto (fun p : ℝ ↦ compSubOneFactorialMomentPoly n s (1 - p))
      (𝓝 0) (𝓝 ((descPochhammer ℝ s).eval ((n : ℝ) - 1))) := by
  simp_rw [compSubOneFactorialMomentPoly_def]
  have h : Tendsto
      (fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ s).eval ((k : ℝ) - 1) * componentProbPoly n k (1 - p))
      (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ s).eval ((k : ℝ) - 1) * (if k = n then (1 : ℝ) else 0))) :=
    tendsto_sum _ fun k _ ↦
      (tendsto_componentProbPoly_nhds_zero n k).const_mul
        ((descPochhammer ℝ s).eval ((k : ℝ) - 1))
  simpa [Finset.mem_range] using h

/-- **Theorem 1 (`main.tex:545, 586-591`)**, repaired factorial moment limit:
For $n \ge 1$, $\mathsf{E}(\nu_n - 1)^{\underline{s}} \to (n - 1)^{\underline{s}}$ as $p \to 0$. -/
theorem tendsto_compSubOneFactorialMomentPoly_nhds_zero {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    Tendsto (fun p : ℝ ↦ compSubOneFactorialMomentPoly n s (1 - p))
      (𝓝 0) (𝓝 (((n - 1).descFactorial s : ℕ) : ℝ)) := by
  have heval : (descPochhammer ℝ s).eval ((n : ℝ) - 1) = (((n - 1).descFactorial s : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hn, descPochhammer_eval_eq_descFactorial]
  rw [← heval]
  exact tendsto_compSubOneFactorialMomentPoly_nhds_zero_eval n s

/-- **Theorem 1 (`main.tex:586-591`)**, unshifted factorial moment limit:
For all $n, s \ge 0$, $\mathsf{E}(\nu_n)^{\underline{s}} \to n^{\underline{s}}$ as $p \to 0$. -/
theorem tendsto_compFactorialMomentPoly_nhds_zero (n s : ℕ) :
    Tendsto (fun p : ℝ ↦ compFactorialMomentPoly n s (1 - p))
      (𝓝 0) (𝓝 ((n.descFactorial s : ℕ) : ℝ)) := by
  simp_rw [compFactorialMomentPoly_def]
  have h : Tendsto
      (fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ s).eval (k : ℝ) * componentProbPoly n k (1 - p))
      (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ s).eval (k : ℝ) * (if k = n then (1 : ℝ) else 0))) :=
    tendsto_sum _ fun k _ ↦
      (tendsto_componentProbPoly_nhds_zero n k).const_mul ((descPochhammer ℝ s).eval (k : ℝ))
  simpa [Finset.mem_range, descPochhammer_eval_eq_descFactorial] using h

/-- Counterexample to the literal printed limit $\mathsf{E}(\nu_n - 1)^{\underline{s}} \to
n^{\underline{s}}$ in Theorem 1 (`main.tex:589`) at $n = 2, s = 1$:
$\mathsf{E}(\nu_2 - 1)^{\underline{1}} = 1 - p \to 1 = (2 - 1)^{\underline{1}} \ne
2^{\underline{1}} = 2$. -/
theorem not_tendsto_compSubOneFactorialMomentPoly_two_one :
    ¬ Tendsto (fun p : ℝ ↦ compSubOneFactorialMomentPoly 2 1 (1 - p))
        (𝓝 0) (𝓝 ((Nat.descFactorial 2 1 : ℕ) : ℝ)) := by
  intro h
  have h1 := tendsto_compSubOneFactorialMomentPoly_nhds_zero (by decide : 1 ≤ 2) 1
  have heq := tendsto_nhds_unique h1 h
  norm_num [Nat.descFactorial] at heq

/-! ### 2. Analytic Properties of the Tree Series $\beta(x)$ (`main.tex:595-599, 729`) -/

private lemma tree_coeff_le_exp_pow_div_sq {k : ℕ} (hk : 1 ≤ k) :
    ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k / (k : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · norm_num
  · have hpow_nat : k ^ (k - 2) * k ^ 2 = k ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk2]
    have hpow : ((k ^ (k - 2) : ℕ) : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ k := by
      exact_mod_cast hpow_nat
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) (k + 1)
      have hle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hle.trans hsum
    have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp, ← hpow, mul_div_right_comm] at hterm
    exact (le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mpr hterm

private lemma norm_treeBeta_term_le {x : ℝ} (hx : |x| ≤ Real.exp (-1)) (k : ℕ) :
    ‖if k = 0 then (0 : ℝ) else ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * x ^ k‖ ≤
      ((k : ℝ) ^ 2)⁻¹ := by
  rcases k with _ | k
  · simp
  · have hk : 1 ≤ k + 1 := Nat.succ_pos k
    simp only [Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div,
      Nat.abs_cast, abs_pow]
    calc
      (((k + 1) ^ (k + 1 - 2) : ℕ) : ℝ) / ((k + 1).factorial : ℝ) * |x| ^ (k + 1) ≤
          ((Real.exp 1) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2) * (Real.exp (-1)) ^ (k + 1) := by
        refine mul_le_mul (tree_coeff_le_exp_pow_div_sq hk)
          (pow_le_pow_left₀ (abs_nonneg x) hx (k + 1)) (by positivity) (by positivity)
      _ = (((Real.exp 1 * Real.exp (-1)) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [mul_pow, div_mul_eq_mul_div]
      _ = (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_pow, one_div]

/-- The labeled-tree exponential generating series
$\beta(x) = \sum_{k=1}^\infty \frac{k^{k-2}}{k!} x^k$ converges for all $|x| \le e^{-1}$
(`main.tex:597-599`). -/
theorem summable_treeBeta {x : ℝ} (hx : |x| ≤ Real.exp (-1)) :
    Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * x ^ k) :=
  Summable.of_norm_bounded (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    (norm_treeBeta_term_le hx)

@[simp]
theorem treeBeta_zero : treeBeta 0 = 0 := by
  have h : (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
      ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * (0 : ℝ) ^ k) = fun _ ↦ 0 := by
    ext (_ | k) <;> simp
  rw [treeBeta_def, h, tsum_zero]

theorem treeBeta_nonneg {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ treeBeta x := by
  rw [treeBeta_def]
  refine tsum_nonneg fun k ↦ ?_
  split_ifs
  · exact le_rfl
  · positivity

/-- For $0 < x \le e^{-1}$, $\beta(x) > 0$ (`main.tex:597-599`). -/
theorem treeBeta_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.exp (-1)) :
    0 < treeBeta x := by
  have hx : |x| ≤ Real.exp (-1) := by
    rwa [abs_of_pos hx0]
  rw [treeBeta_def]
  have hle : (if (1 : ℕ) = 0 then (0 : ℝ) else
      (((1 ^ (1 - 2) : ℕ) : ℝ) / ((1 : ℕ).factorial : ℝ) * x ^ 1)) ≤
      ∑' k : ℕ, if k = 0 then (0 : ℝ)
        else ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * x ^ k :=
    (summable_treeBeta hx).le_tsum 1 fun k _ ↦ by
      split_ifs
      · exact le_rfl
      · positivity
  have h1 : (if (1 : ℕ) = 0 then (0 : ℝ) else
      (((1 ^ (1 - 2) : ℕ) : ℝ) / ((1 : ℕ).factorial : ℝ) * x ^ 1)) = x := by
    simp
  linarith

private noncomputable def treeBetaTailConst : ℝ :=
  ∑' k : ℕ, (Real.exp 1) ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹

private lemma summable_treeBetaTailBound :
    Summable (fun k : ℕ ↦ (Real.exp 1) ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have hp2 : Summable (fun k : ℕ ↦ (((k : ℝ) ^ 2)⁻¹)) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  exact ((summable_nat_add_iff 2).mpr hp2).mul_left ((Real.exp 1) ^ 2)

private lemma abs_treeBeta_sub_self_le {x : ℝ} (hx : |x| ≤ Real.exp (-1)) :
    |treeBeta x - x| ≤ treeBetaTailConst * |x| ^ 2 := by
  let f : ℕ → ℝ := fun k ↦
    if k = 0 then (0 : ℝ) else ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * x ^ k
  let g : ℕ → ℝ := fun k ↦
    (((k + 2) ^ k : ℕ) : ℝ) / ((k + 2).factorial : ℝ) * x ^ k
  have hf : Summable f := summable_treeBeta hx
  have hsplit := hf.sum_add_tsum_nat_add 2
  have hsum2 : ∑ i ∈ Finset.range 2, f i = x := by
    simp [f, Finset.sum_range_succ]
  have hfg : ∀ k : ℕ, f (k + 2) = x ^ 2 * g k := fun k ↦ by
    simp only [f, g, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, pow_add]
    ring
  have hg_bound : ∀ k : ℕ, ‖g k‖ ≤ (Real.exp 1) ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
    simp only [g, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow]
    have hk : 1 ≤ k + 2 := by omega
    have hcoeff := tree_coeff_le_exp_pow_div_sq hk
    simp only [Nat.add_sub_cancel] at hcoeff
    calc
      (((k + 2) ^ k : ℕ) : ℝ) / ((k + 2).factorial : ℝ) * |x| ^ k ≤
          ((Real.exp 1) ^ (k + 2) / ((k + 2 : ℕ) : ℝ) ^ 2) * (Real.exp (-1)) ^ k := by
        refine mul_le_mul hcoeff (pow_le_pow_left₀ (abs_nonneg x) hx k)
          (by positivity) (by positivity)
      _ = (Real.exp 1) ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [pow_add (Real.exp 1) k 2]
        have h1 : (Real.exp 1) ^ k * (Real.exp (-1)) ^ k = 1 := by
          rw [← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_pow]
        calc
          (Real.exp 1) ^ k * (Real.exp 1) ^ 2 / ((k + 2 : ℕ) : ℝ) ^ 2 * (Real.exp (-1)) ^ k =
              ((Real.exp 1) ^ k * (Real.exp (-1)) ^ k) *
                ((Real.exp 1) ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) := by
            ring
          _ = (Real.exp 1) ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [h1, one_mul]
  have hg_sum : Summable g :=
    Summable.of_norm_bounded summable_treeBetaTailBound hg_bound
  have hsub : treeBeta x - x = x ^ 2 * ∑' k : ℕ, g k := by
    rw [treeBeta_def, ← hsplit, hsum2, add_sub_cancel_left]
    simp_rw [hfg]
    exact tsum_mul_left
  rw [hsub, abs_mul, abs_pow, mul_comm (|x| ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hg_sum.norm).trans
    (hg_sum.norm.tsum_le_tsum hg_bound summable_treeBetaTailBound)

/-- As $x \to 0$ with $x \ne 0$, $\beta(x) / x \to 1$ (`main.tex:729`). -/
theorem tendsto_treeBeta_div_self :
    Tendsto (fun x : ℝ ↦ treeBeta x / x) (𝓝[≠] 0) (𝓝 1) := by
  suffices h0 : Tendsto (fun x : ℝ ↦ treeBeta x / x - 1) (𝓝[≠] 0) (𝓝 0) by
    simpa using h0.add_const (1 : ℝ)
  have hball : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| ≤ Real.exp (-1) ∧ x ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) (Real.exp_pos (-1))),
      self_mem_nhdsWithin] with x hx1 hx2
    exact ⟨by simpa [Real.dist_eq] using hx1, hx2⟩
  have hbound : ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖treeBeta x / x - 1‖ ≤ treeBetaTailConst * |x| := by
    filter_upwards [hball] with x ⟨hx, hne⟩
    rw [Real.norm_eq_abs, div_sub_one hne, abs_div]
    calc
      |treeBeta x - x| / |x| ≤ (treeBetaTailConst * |x| ^ 2) / |x| :=
        div_le_div_of_nonneg_right (abs_treeBeta_sub_self_le hx) (abs_nonneg x)
      _ = treeBetaTailConst * |x| := by
        have hpos : |x| ≠ 0 := abs_ne_zero.mpr hne
        rw [sq, mul_div_assoc, mul_div_cancel_right₀ _ hpos]
  have htend : Tendsto (fun x : ℝ ↦ treeBetaTailConst * |x|) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ treeBetaTailConst * |x|) :=
      continuous_const.mul continuous_abs
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound htend

/-- Asymptotic equivalence $\beta(x) \sim x$ as $x \to 0$ (`main.tex:729`). -/
theorem isEquivalent_treeBeta :
    treeBeta ~[𝓝[≠] 0] fun x : ℝ ↦ x := by
  rw [IsEquivalent]
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx h0
    exact False.elim (Set.mem_compl_singleton_iff.mp hx h0)
  · have hsub : (fun x : ℝ ↦ (treeBeta x - x) / x) =ᶠ[𝓝[≠] 0]
        fun x : ℝ ↦ treeBeta x / x - 1 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (div_sub_one hx).symm
    exact (tendsto_congr' hsub).mpr (by simpa using tendsto_treeBeta_div_self.sub_const 1)

/-! ### 3. Section 6: Isolated-Vertex Probability $pi_n$ and Connectivity Bounds -/

/-- Markov inequality Eq. (21) (`main.tex:768`):
For $n \ge 1$, $1 - \mathsf{E}(\nu_n - 1) \le p_n$. -/
theorem one_sub_compSubOneFactorialMoment_le_connectedProb {n : ℕ} (hn : 1 ≤ n)
    (p : unitInterval) :
    1 - compSubOneFactorialMoment n 1 p ≤ connectedProb n p := by
  rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly,
    connectedProb_eq_connectedProbPoly, connectedProbPoly_eq_componentProbPoly_one,
    compSubOneFactorialMomentPoly_def]
  have hsum := sum_componentProbPoly n (1 - (p : ℝ))
  have hle : ∑ k ∈ Finset.range (n + 1), componentProbPoly n k (1 - (p : ℝ)) -
      componentProbPoly n 1 (1 - (p : ℝ)) ≤
      ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ 1).eval ((k : ℝ) - 1) * componentProbPoly n k (1 - (p : ℝ)) := by
    have h1 : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    rw [← Finset.sum_erase_add (Finset.range (n + 1)) _ h1, add_sub_cancel_right]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 1 (Finset.range (n + 1)))
        fun k _ _ ↦ ?_)
    · rcases k with _ | _ | k
      · simp [componentProbPoly_zero_right_of_ne (by omega : n ≠ 0)]
      · exact False.elim ((Finset.mem_erase.mp hk).1 rfl)
      · have hprob : 0 ≤ componentProbPoly n (k + 2) (1 - (p : ℝ)) := by
          rw [← componentProb_eq_componentProbPoly, componentProb_def]
          exact measureReal_nonneg
        have hpoch : (1 : ℝ) ≤ (descPochhammer ℝ 1).eval (((k + 2 : ℕ) : ℝ) - 1) := by
          simp only [descPochhammer_one, eval_X]
          push_cast
          linarith
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpoch hprob
    · rcases k with _ | k
      · simp [componentProbPoly_zero_right_of_ne (by omega : n ≠ 0)]
      · have hprob : 0 ≤ componentProbPoly n (k + 1) (1 - (p : ℝ)) := by
          rw [← componentProb_eq_componentProbPoly, componentProb_def]
          exact measureReal_nonneg
        have hpoch : (0 : ℝ) ≤ (descPochhammer ℝ 1).eval (((k + 1 : ℕ) : ℝ) - 1) := by
          simp only [descPochhammer_one, eval_X]
          push_cast
          linarith
        exact mul_nonneg hpoch hprob
  linarith

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (I : Finset α) :
    ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card = if I = ∅ then 1 else 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hdisj : Disjoint I.powerset (I.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun S hS1 hS2 ↦ by
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
        exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (I.powerset : Set (Finset α)) := fun S hS T hT hST ↦ by
      ext x
      have hx : x ∈ insert a S ↔ x ∈ insert a T := by rw [hST]
      rcases eq_or_ne x a with rfl | hne
      · have hSx : x ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
        have hTx : x ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        simp [hSx, hTx]
      · simpa [hne] using hx
    simp only [Finset.insert_ne_empty, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem haS, pow_succ]
    ring

private lemma indicator_nonempty_eq_sum_powerset_erase {α : Type*} [Fintype α] [DecidableEq α]
    (I : Finset α) :
    (if I.Nonempty then (1 : ℝ) else 0) =
      ∑ S ∈ (Finset.univ : Finset α).powerset.erase ∅,
        (-1 : ℝ) ^ (S.card - 1) * (if S ⊆ I then 1 else 0) := by
  have hsub : ∑ S ∈ (Finset.univ : Finset α).powerset.erase ∅,
        (-1 : ℝ) ^ (S.card - 1) * (if S ⊆ I then (1 : ℝ) else 0) =
      ∑ S ∈ I.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) := by
    simp_rw [mul_boole, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun S _ ↦ rfl
    ext S
    simp [Finset.mem_erase, Finset.mem_powerset]
  rw [hsub]
  have hsum := sum_powerset_neg_one_pow_card I
  have hempty : (∅ : Finset α) ∈ I.powerset := Finset.empty_mem_powerset I
  rw [← Finset.add_sum_erase _ _ hempty, Finset.card_empty, pow_zero] at hsum
  have hsign : ∑ S ∈ I.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) =
      - ∑ S ∈ I.powerset.erase ∅, (-1 : ℝ) ^ S.card := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    have hcard : 1 ≤ S.card := Finset.Nonempty.card_pos hne
    conv_rhs => rw [← Nat.sub_add_cancel hcard, pow_succ]
    ring
  rw [hsign]
  by_cases hI : I = ∅
  · subst hI
    simp
  · have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
    simp only [hne, ↓reduceIte, hI] at hsum ⊢
    linarith

private lemma sum_powerset_pow_mul_one_sub_pow {α : Type*}
    (A : Finset α) (p : ℝ) :
    ∑ s ∈ A.powerset, p ^ s.card * (1 - p) ^ (A.card - s.card) = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hdisj : Disjoint A.powerset (A.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun S hS1 hS2 ↦ by
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
        exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (A.powerset : Set (Finset α)) := fun S hS T hT hST ↦ by
      ext x
      have hx : x ∈ insert a S ↔ x ∈ insert a T := by rw [hST]
      rcases eq_or_ne x a with rfl | hne
      · have hSx : x ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
        have hTx : x ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        simp [hSx, hTx]
      · simpa [hne] using hx
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha, ← Finset.sum_add_distrib]
    have hcongr :
        ∑ x ∈ A.powerset,
          (p ^ x.card * (1 - p) ^ (A.card + 1 - x.card) +
            p ^ (insert a x).card * (1 - p) ^ (A.card + 1 - (insert a x).card)) =
        ∑ x ∈ A.powerset, p ^ x.card * (1 - p) ^ (A.card - x.card) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have has : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
      have hle : s.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hs)
      have hsub1 : A.card + 1 - s.card = A.card - s.card + 1 := Nat.succ_sub hle
      rw [Finset.card_insert_of_notMem has, Nat.add_sub_add_right, hsub1, pow_succ, pow_succ]
      ring
    rw [hcongr, ih]

private def nonIncidentEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ ∀ v ∈ S, v ∉ e

private lemma card_nonIncidentEdges {n : ℕ} (S : Finset (Fin n)) :
    (nonIncidentEdges S).card = (n - S.card).choose 2 := by
  classical
  let α := {x : Fin n // x ∉ S}
  have hcardα : Fintype.card α = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcard_sym : Fintype.card {e : Sym2 α // ¬ e.IsDiag} = (n - S.card).choose 2 := by
    simpa [hcardα] using Sym2.card_subtype_not_diag (α := α)
  rw [← hcard_sym, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e.1) ?_ ?_ ?_
  · rintro ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u.1 ≠ v.1 := fun h ↦ he (Sym2.mk_isDiag_iff.mpr (Subtype.ext h))
      change s(u.1, v.1) ∈ nonIncidentEdges S
      simp only [nonIncidentEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, top_adj,
        ne_eq, Sym2.mem_iff]
      refine ⟨hne, fun w hw hmem ↦ ?_⟩
      rcases hmem with rfl | rfl
      · exact u.2 hw
      · exact v.2 hw
  · rintro ⟨e1, _⟩ _ ⟨e2, _⟩ _ h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective h)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [nonIncidentEdges, Finset.mem_filter, mem_edgeFinset, top_adj, ne_eq,
        mem_edgeSet, Sym2.mem_iff] at he
      have hu : u ∉ S := fun h ↦ he.2 u h (Or.inl rfl)
      have hv : v ∉ S := fun h ↦ he.2 v h (Or.inr rfl)
      refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩, Finset.mem_univ _, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      exact fun h ↦ he.1 (congrArg Subtype.val h)

private lemma forall_neighborSet_eq_empty_iff_edgeFinset_subset {n : ℕ}
    (g : SimpleGraph (Fin n)) [Fintype g.edgeSet] (S : Finset (Fin n)) :
    (∀ v ∈ S, g.neighborSet v = ∅) ↔ g.edgeFinset ⊆ nonIncidentEdges S := by
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : g.Adj u w := mem_edgeFinset.mp he
      simp only [nonIncidentEdges, Finset.mem_filter, mem_edgeFinset, top_adj, ne_eq,
        mem_edgeSet, Sym2.mem_iff]
      refine ⟨hadj.ne, fun v hv hmem ↦ ?_⟩
      have hempty := h v hv
      rcases hmem with rfl | rfl
      · have : w ∈ g.neighborSet v := hadj
        rw [hempty] at this
        exact this
      · have : u ∈ g.neighborSet v := hadj.symm
        rw [hempty] at this
        exact this
  · intro h v hv
    ext w
    simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    have he : s(v, w) ∈ nonIncidentEdges S := h (mem_edgeFinset.mpr hadj)
    simp only [nonIncidentEdges, Finset.mem_filter, Sym2.mem_iff] at he
    exact he.2 v hv (Or.inl rfl)

private lemma erdosRenyi_real_forall_neighborSet_eq_empty {n : ℕ} (p : unitInterval)
    (S : Finset (Fin n)) :
    (erdosRenyiMeasure (Fin n) p).real
        {g : SimpleGraph (Fin n) | ∀ v ∈ S, g.neighborSet v = ∅} =
      (1 - (p : ℝ)) ^ (S.card * (n - S.card) + S.card.choose 2) := by
  classical
  let G_S : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun g ↦ ∀ v ∈ S, g.neighborSet v = ∅
  have hset : {g : SimpleGraph (Fin n) | ∀ v ∈ S, g.neighborSet v = ∅} =
      (G_S : Set (SimpleGraph (Fin n))) := by
    ext g; simp [G_S]
  rw [hset, measureReal_coe_finset]
  simp_rw [erdosRenyi_real_singleton]
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hmem_fromEdgeSet : ∀ {s : Finset (Sym2 (Fin n))}, s ⊆ E →
      ∀ e : Sym2 (Fin n), e ∈ (fromEdgeSet (s : Set (Sym2 (Fin n)))).edgeSet ↔ e ∈ s := by
    intro s hs e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
      have htop : (⊤ : SimpleGraph (Fin n)).Adj u v := mem_edgeFinset.mp (hs he)
      exact htop.ne
  have hbij : ∑ g ∈ G_S, (p : ℝ) ^ edgeCount g * (1 - (p : ℝ)) ^ (n.choose 2 - edgeCount g) =
      ∑ s ∈ (nonIncidentEdges S).powerset,
        (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (n.choose 2 - s.card) := by
    refine Finset.sum_bij (fun g _ ↦ g.edgeFinset) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_powerset, ← forall_neighborSet_eq_empty_iff_edgeFinset_subset]
      exact (Finset.mem_filter.mp hg).2
    · intro g1 _ g2 _ h
      ext u v
      have he : s(u, v) ∈ g1.edgeFinset ↔ s(u, v) ∈ g2.edgeFinset := by rw [h]
      simpa [mem_edgeFinset] using he
    · intro s hs
      have hsE : s ⊆ E :=
        (Finset.mem_powerset.mp hs).trans (Finset.filter_subset _ _)
      refine ⟨fromEdgeSet (s : Set (Sym2 (Fin n))), ?_, by
        ext e
        simp only [mem_edgeFinset]
        exact hmem_fromEdgeSet hsE e⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [forall_neighborSet_eq_empty_iff_edgeFinset_subset]
      intro e he
      rw [mem_edgeFinset, hmem_fromEdgeSet hsE e] at he
      exact Finset.mem_powerset.mp hs he
    · intro g _
      rw [edgeCount_eq_card_edgeFinset]
  rw [hbij]
  have hcardS : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  have hsplit : n.choose 2 =
      (nonIncidentEdges S).card + (S.card * (n - S.card) + S.card.choose 2) := by
    rw [card_nonIncidentEdges]
    have h2 : ∀ m : ℕ, 2 * m.choose 2 + m = m * m := fun m ↦ by
      have h : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, mul_comm]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
      rw [h]
      cases m with
      | zero => rfl
      | succ d => simp only [Nat.add_sub_cancel]; ring
    have h2n := h2 n
    have h2k := h2 S.card
    have h2nk := h2 (n - S.card)
    have hsum_sq : (S.card + (n - S.card)) * (S.card + (n - S.card)) =
        S.card * S.card + (n - S.card) * (n - S.card) + 2 * (S.card * (n - S.card)) := by ring
    rw [Nat.add_sub_of_le hcardS] at hsum_sq
    omega
  have hfactor :
      ∑ s ∈ (nonIncidentEdges S).powerset,
        (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (n.choose 2 - s.card) =
      (1 - (p : ℝ)) ^ (S.card * (n - S.card) + S.card.choose 2) *
        ∑ s ∈ (nonIncidentEdges S).powerset,
          (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ ((nonIncidentEdges S).card - s.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s.card ≤ (nonIncidentEdges S).card :=
      Finset.card_le_card (Finset.mem_powerset.mp hs)
    have hsub : n.choose 2 - s.card =
        (S.card * (n - S.card) + S.card.choose 2) + ((nonIncidentEdges S).card - s.card) := by
      omega
    rw [hsub, pow_add]
    ring
  rw [hfactor, sum_powerset_pow_mul_one_sub_pow, mul_one]

/-- **Inclusion-Exclusion Formula for $pi_n$ (`main.tex:788-795`)**:
$pi_n = \sum_{k=1}^n (-1)^{k-1} \binom{n}{k} q^{k(n-k) + \binom{k}{2}}$ with $q = 1 - p$. -/
theorem isolatedProb_eq_isolatedProbPoly (n : ℕ) (p : unitInterval) :
    isolatedProb n p = isolatedProbPoly n (1 - (p : ℝ)) := by
  classical
  rw [isolatedProb_def, isolatedProbPoly_def]
  let A : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun g ↦ ∃ v : Fin n, g.neighborSet v = ∅
  have hset : {g : SimpleGraph (Fin n) | ∃ v : Fin n, g.neighborSet v = ∅} =
      (A : Set (SimpleGraph (Fin n))) := by
    ext g; simp [A]
  rw [hset, measureReal_coe_finset]
  rw [← Finset.sum_indicator_subset _ (Finset.subset_univ A)]
  have hind : ∀ g : SimpleGraph (Fin n),
      Set.indicator (A : Set (SimpleGraph (Fin n)))
        (fun g ↦ (erdosRenyiMeasure (Fin n) p).real {g}) g =
      (erdosRenyiMeasure (Fin n) p).real {g} *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
          (-1 : ℝ) ^ (S.card - 1) *
            (if ∀ v ∈ S, g.neighborSet v = ∅ then 1 else 0) := fun g ↦ by
    let I : Finset (Fin n) := Finset.univ.filter fun v ↦ g.neighborSet v = ∅
    have hINonempty : I.Nonempty ↔ g ∈ (A : Set (SimpleGraph (Fin n))) := by
      simp [I, A, Finset.Nonempty]
    have hISub : ∀ S : Finset (Fin n), S ⊆ I ↔ ∀ v ∈ S, g.neighborSet v = ∅ := fun S ↦ by
      simp [I, Finset.subset_iff]
    have h1 := indicator_nonempty_eq_sum_powerset_erase I
    simp_rw [hISub] at h1
    rw [← h1]
    by_cases hg : g ∈ (A : Set (SimpleGraph (Fin n)))
    · have hne : I.Nonempty := hINonempty.mpr hg
      simp [hg, hne]
    · have hne : ¬ I.Nonempty := fun h ↦ hg (hINonempty.mp h)
      simp [hg, hne]
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hS_sum :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        ∑ g : SimpleGraph (Fin n),
          (erdosRenyiMeasure (Fin n) p).real {g} *
            ((-1 : ℝ) ^ (S.card - 1) * (if ∀ v ∈ S, g.neighborSet v = ∅ then 1 else 0)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (-1 : ℝ) ^ (S.card - 1) *
          (1 - (p : ℝ)) ^ (S.card * (n - S.card) + S.card.choose 2) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← erdosRenyi_real_forall_neighborSet_eq_empty p S]
    let G_S : Finset (SimpleGraph (Fin n)) :=
      Finset.univ.filter fun g ↦ ∀ v ∈ S, g.neighborSet v = ∅
    have hsetS : {g : SimpleGraph (Fin n) | ∀ v ∈ S, g.neighborSet v = ∅} =
        (G_S : Set (SimpleGraph (Fin n))) := by
      ext g; simp [G_S]
    rw [hsetS, measureReal_coe_finset]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> ring
  rw [hS_sum]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
      S.card ∈ Finset.Icc 1 n := fun S hS ↦ by
    rw [Finset.mem_Icc]
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    exact ⟨Finset.Nonempty.card_pos hne, by simpa using Finset.card_le_univ S⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hfilter :
      ((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter (fun S ↦ S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
      Finset.mem_powersetCard, Finset.subset_univ, and_true, true_and]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rintro rfl
    simp only [Finset.card_empty] at h
    omega
  have hconst :
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter (fun S ↦ S.card = k),
        (-1 : ℝ) ^ (S.card - 1) * (1 - (p : ℝ)) ^ (S.card * (n - S.card) + S.card.choose 2) =
      ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (-1 : ℝ) ^ (k - 1) * (1 - (p : ℝ)) ^ (k * (n - k) + k.choose 2) := by
    rw [hfilter]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

@[simp]
theorem isolatedProbPoly_zero (q : ℝ) : isolatedProbPoly 0 q = 0 := by
  simp [isolatedProbPoly_def]

@[simp]
theorem isolatedProb_zero (p : unitInterval) : isolatedProb 0 p = 0 := by
  rw [isolatedProb_eq_isolatedProbPoly, isolatedProbPoly_zero]

@[simp]
theorem isolatedProbPoly_one (q : ℝ) : isolatedProbPoly 1 q = 1 := by
  simp [isolatedProbPoly_def]

@[simp]
theorem isolatedProb_one (p : unitInterval) : isolatedProb 1 p = 1 := by
  rw [isolatedProb_eq_isolatedProbPoly, isolatedProbPoly_one]

/-- **SG-Function Identity $PI = A(1 - e^{-x})$ (`main.tex:797-803`)**:
For $q \ne 0$, $\text{sgPI } q = \text{sgA } q \cdot (1 - e^{-x})$. -/
theorem sgPI_eq_sgA_mul_one_sub_exp_neg {q : ℝ} (hq : q ≠ 0) :
    sgPI q = sgA q * (1 - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) := by
  let r : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) * q ^ k.choose 2
  have hr : sgSeries q r = 1 - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) := by
    ext k
    rcases k with _ | k
    · rw [coeff_sgSeries, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp]
      simp [r]
    · simp only [r, coeff_sgSeries, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        map_sub, PowerSeries.coeff_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        map_div₀, map_one, map_natCast, zero_sub]
      have hq2 : q ^ (k + 1).choose 2 ≠ 0 := pow_ne_zero _ hq
      rw [mul_div_mul_right _ _ hq2, pow_succ (-1 : ℝ) k]
      ring
  rw [mul_comm (sgA q), ← hr, sgA_def, sgSeries_mul hq, sgPI_def]
  congr 1
  ext n
  rw [isolatedProbPoly_def, sgConv_def]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : (n.choose 0 : ℝ) * q ^ (0 * (n - 0)) * r 0 * 1 = 0 := by simp [r]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  simp only [r, hk0, ↓reduceIte, mul_one, pow_add]
  ring

/-- Upper bound Eq. (24) (`main.tex:807`) on $pi_n$:
$pi_n \le n (1 - p)^{n-1}$. -/
theorem isolatedProb_le (n : ℕ) (p : unitInterval) :
    isolatedProb n p ≤ (n : ℝ) * (1 - (p : ℝ)) ^ (n - 1) := by
  classical
  rw [isolatedProb_def]
  let A : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun g ↦ ∃ v : Fin n, g.neighborSet v = ∅
  have hset : {g : SimpleGraph (Fin n) | ∃ v : Fin n, g.neighborSet v = ∅} =
      (A : Set (SimpleGraph (Fin n))) := by
    ext g; simp [A]
  rw [hset, measureReal_coe_finset]
  rw [← Finset.sum_indicator_subset _ (Finset.subset_univ A)]
  have hle : ∀ g : SimpleGraph (Fin n),
      Set.indicator (A : Set (SimpleGraph (Fin n)))
        (fun g ↦ (erdosRenyiMeasure (Fin n) p).real {g}) g ≤
      ∑ v : Fin n,
        (erdosRenyiMeasure (Fin n) p).real {g} *
          (if g.neighborSet v = ∅ then 1 else 0) := fun g ↦ by
    by_cases hg : g ∈ (A : Set (SimpleGraph (Fin n)))
    · simp only [Set.indicator_of_mem hg]
      have hex : ∃ v : Fin n, g.neighborSet v = ∅ := by
        simpa [A] using hg
      obtain ⟨v₀, hv₀⟩ := hex
      have hterm : (erdosRenyiMeasure (Fin n) p).real {g} =
          (erdosRenyiMeasure (Fin n) p).real {g} *
            (if g.neighborSet v₀ = ∅ then 1 else 0) := by
        simp [hv₀]
      conv_lhs => rw [hterm]
      exact Finset.single_le_sum
        (f := fun v : Fin n ↦
          (erdosRenyiMeasure (Fin n) p).real {g} * (if g.neighborSet v = ∅ then (1 : ℝ) else 0))
        (fun v _ ↦ mul_nonneg measureReal_nonneg (by split_ifs <;> positivity))
        (Finset.mem_univ v₀)
    · simp only [Set.indicator_of_notMem hg]
      refine Finset.sum_nonneg fun v _ ↦ mul_nonneg measureReal_nonneg ?_
      split_ifs <;> positivity
  refine (Finset.sum_le_sum fun g _ ↦ hle g).trans ?_
  rw [Finset.sum_comm]
  have hv_sum : ∀ v : Fin n,
      ∑ g : SimpleGraph (Fin n),
        (erdosRenyiMeasure (Fin n) p).real {g} *
          (if g.neighborSet v = ∅ then (1 : ℝ) else 0) =
      (1 - (p : ℝ)) ^ (n - 1) := fun v ↦ by
    have h1 := erdosRenyi_real_forall_neighborSet_eq_empty p ({v} : Finset (Fin n))
    simp only [Finset.card_singleton, one_mul, Nat.choose_two_right, Nat.sub_self,
      mul_zero, Nat.zero_div, add_zero, Finset.mem_singleton, forall_eq] at h1
    rw [← h1]
    let G_v : Finset (SimpleGraph (Fin n)) :=
      Finset.univ.filter fun g ↦ g.neighborSet v = ∅
    have hset_v : {g : SimpleGraph (Fin n) | g.neighborSet v = ∅} =
        (G_v : Set (SimpleGraph (Fin n))) := by
      ext g; simp [G_v]
    rw [hset_v, measureReal_coe_finset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hv_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_rfl

/-- Polynomial-in-$q$ form of Eq. (24) (`main.tex:807`):
For $q \in [0, 1]$, $\text{isolatedProbPoly } n\ q \le n q^{n-1}$. -/
theorem isolatedProbPoly_le (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    isolatedProbPoly n q ≤ (n : ℝ) * q ^ (n - 1) := by
  let p : unitInterval := ⟨1 - q, by constructor <;> linarith⟩
  have hpq : 1 - (p : ℝ) = q := sub_sub_cancel 1 q
  rw [← hpq, ← isolatedProb_eq_isolatedProbPoly]
  exact isolatedProb_le n p

private def extendIsolated {n : ℕ} (v : Fin (n + 1)) (h : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun x y ↦
    ∃ x' y' : Fin n, v.succAbove x' = x ∧ v.succAbove y' = y ∧ h.Adj x' y'

private lemma extendIsolated_adj {n : ℕ} (v : Fin (n + 1)) (h : SimpleGraph (Fin n))
    (x y : Fin (n + 1)) :
    (extendIsolated v h).Adj x y ↔
      ∃ x' y' : Fin n, v.succAbove x' = x ∧ v.succAbove y' = y ∧ h.Adj x' y' := by
  rw [extendIsolated, fromRel_adj]
  refine ⟨fun ⟨hne, hrel⟩ ↦ ?_, fun ⟨x', y', hx, hy, hadj⟩ ↦ ?_⟩
  · rcases hrel with ⟨x', y', hx, hy, hadj⟩ | ⟨y', x', hy, hx, hadj⟩
    · exact ⟨x', y', hx, hy, hadj⟩
    · exact ⟨x', y', hx, hy, hadj.symm⟩
  · refine ⟨?_, Or.inl ⟨x', y', hx, hy, hadj⟩⟩
    rintro rfl
    exact h.ne_of_adj hadj (v.succAbove_right_injective (hx.trans hy.symm))

private lemma extendIsolated_adj_succAbove {n : ℕ} (v : Fin (n + 1))
    (h : SimpleGraph (Fin n)) (x' y' : Fin n) :
    (extendIsolated v h).Adj (v.succAbove x') (v.succAbove y') ↔ h.Adj x' y' := by
  rw [extendIsolated_adj]
  refine ⟨?_, fun hadj ↦ ⟨x', y', rfl, rfl, hadj⟩⟩
  rintro ⟨a, b, ha, hb, hadj⟩
  rw [← v.succAbove_right_injective ha, ← v.succAbove_right_injective hb]
  exact hadj

private lemma extendIsolated_neighborSet_self {n : ℕ} (v : Fin (n + 1))
    (h : SimpleGraph (Fin n)) :
    (extendIsolated v h).neighborSet v = ∅ := by
  ext w
  simp only [mem_neighborSet, extendIsolated_adj, Set.mem_empty_iff_false, iff_false]
  rintro ⟨x', _, hx, _, _⟩
  exact Fin.succAbove_ne v x' hx

private lemma eq_of_extendIsolated_neighborSet_eq_empty {n : ℕ} (hn : 2 ≤ n)
    (v w : Fin (n + 1)) {h : SimpleGraph (Fin n)} (hconn : h.Connected)
    (hw : (extendIsolated v h).neighborSet w = ∅) : w = v := by
  by_contra hne
  obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hne
  have h_ex : ∃ z' : Fin n, w' ≠ z' := by
    by_cases hw0 : w'.1 = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hval : w'.1 = 1 := congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro heq
      have hval : w'.1 = 0 := congrArg Fin.val heq
      exact hw0 hval
  obtain ⟨z', hwz⟩ := h_ex
  obtain ⟨p⟩ := hconn w' z'
  cases p with
  | nil => exact hwz rfl
  | @cons _ u' _ hadj _ =>
    have hadj' : (extendIsolated v h).Adj (v.succAbove w') (v.succAbove u') :=
      (extendIsolated_adj_succAbove v h w' u').mpr hadj
    have hmem : v.succAbove u' ∈ (extendIsolated v h).neighborSet (v.succAbove w') := hadj'
    rw [hw] at hmem
    exact hmem

private lemma extendIsolated_injective_of_connected {n : ℕ} (hn : 2 ≤ n)
    {v₁ v₂ : Fin (n + 1)} {h₁ h₂ : SimpleGraph (Fin n)}
    (hc₁ : h₁.Connected)
    (heq : extendIsolated v₁ h₁ = extendIsolated v₂ h₂) :
    v₁ = v₂ ∧ h₁ = h₂ := by
  have hv₂ : (extendIsolated v₁ h₁).neighborSet v₂ = ∅ := by
    rw [heq]
    exact extendIsolated_neighborSet_self v₂ h₂
  have hv : v₂ = v₁ := eq_of_extendIsolated_neighborSet_eq_empty hn v₁ v₂ hc₁ hv₂
  subst hv
  refine ⟨rfl, ?_⟩
  ext x' y'
  rw [← extendIsolated_adj_succAbove v₂ h₁, heq, extendIsolated_adj_succAbove v₂ h₂]

private lemma edgeCount_extendIsolated {n : ℕ} (v : Fin (n + 1)) (h : SimpleGraph (Fin n)) :
    edgeCount (extendIsolated v h) = edgeCount h := by
  classical
  rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map v.succAbove e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x' y' =>
      rw [mem_edgeFinset] at he ⊢
      exact (extendIsolated_adj_succAbove v h x' y').mpr he
  · intro e1 _ e2 _ hmap
    exact Sym2.map.injective v.succAbove_right_injective hmap
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset] at he
      obtain ⟨x', y', rfl, rfl, hadj⟩ := (extendIsolated_adj v h x y).mp he
      exact ⟨s(x', y'), mem_edgeFinset.mpr hadj, rfl⟩

/-- Bound Eq. (25) (`main.tex:816`):
For all $n \ge 0$, $n (1 - p)^n p_n \le pi_{n+1}$. -/
theorem mul_connectedProb_le_isolatedProb_succ (n : ℕ) (p : unitInterval) :
    (n : ℝ) * (1 - (p : ℝ)) ^ n * connectedProb n p ≤ isolatedProb (n + 1) p := by
  rcases n with _ | _ | m
  · simp only [CharP.cast_eq_zero, zero_mul, isolatedProb_def]
    exact measureReal_nonneg
  · rw [connectedProb_one, isolatedProb_eq_isolatedProbPoly, isolatedProbPoly_def]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num [Nat.choose]
    linarith
  · classical
    let n := m + 2
    have hn2 : 2 ≤ n := by omega
    have hstrong : ((n + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ n * connectedProb n p ≤
        isolatedProb (n + 1) p := by
      rw [connectedProb_def, isolatedProb_def]
      let C : Finset (SimpleGraph (Fin n)) :=
        Finset.univ.filter fun h ↦ h.Connected
      let A : Finset (SimpleGraph (Fin (n + 1))) :=
        Finset.univ.filter fun g ↦ ∃ v : Fin (n + 1), g.neighborSet v = ∅
      have hsetC : {h : SimpleGraph (Fin n) | h.Connected} =
          (C : Set (SimpleGraph (Fin n))) := by
        ext h; simp [C]
      have hsetA : {g : SimpleGraph (Fin (n + 1)) | ∃ v : Fin (n + 1), g.neighborSet v = ∅} =
          (A : Set (SimpleGraph (Fin (n + 1)))) := by
        ext g; simp [A]
      rw [hsetC, hsetA, measureReal_coe_finset, measureReal_coe_finset]
      let pairs : Finset (Fin (n + 1) × SimpleGraph (Fin n)) :=
        (Finset.univ : Finset (Fin (n + 1))) ×ˢ C
      let emb : Fin (n + 1) × SimpleGraph (Fin n) → SimpleGraph (Fin (n + 1)) :=
        fun vh ↦ extendIsolated vh.1 vh.2
      have hemb_sub : pairs.image emb ⊆ A := by
        intro g hg
        obtain ⟨⟨v, h⟩, _, rfl⟩ := Finset.mem_image.mp hg
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, v, extendIsolated_neighborSet_self v h⟩
      have hemb_inj : Set.InjOn emb (pairs : Set (Fin (n + 1) × SimpleGraph (Fin n))) := by
        rintro ⟨v₁, h₁⟩ hP₁ ⟨v₂, h₂⟩ _ hφeq
        have hc₁ : h₁.Connected := (Finset.mem_filter.mp (Finset.mem_product.mp hP₁).2).2
        obtain ⟨rfl, rfl⟩ := extendIsolated_injective_of_connected hn2 hc₁ hφeq
        rfl
      have hemb_mass : ∀ vh : Fin (n + 1) × SimpleGraph (Fin n),
          (erdosRenyiMeasure (Fin (n + 1)) p).real {emb vh} =
            (1 - (p : ℝ)) ^ n * (erdosRenyiMeasure (Fin n) p).real {vh.2} := fun ⟨v, h⟩ ↦ by
        rw [erdosRenyi_real_singleton, erdosRenyi_real_singleton, edgeCount_extendIsolated]
        have hch : (n + 1).choose 2 = n.choose 2 + n := by
          rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
        have hle : edgeCount h ≤ n.choose 2 := edgeCount_le_choose_two h
        have hsub : (n + 1).choose 2 - edgeCount h = (n.choose 2 - edgeCount h) + n := by
          omega
        rw [hsub, pow_add]
        ring
      have hsum_image :
          ∑ g ∈ pairs.image emb, (erdosRenyiMeasure (Fin (n + 1)) p).real {g} =
            ((n + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ n *
              ∑ h ∈ C, (erdosRenyiMeasure (Fin n) p).real {h} := by
        rw [Finset.sum_image hemb_inj]
        simp_rw [hemb_mass]
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, nsmul_eq_mul, mul_assoc]
      rw [← hsum_image]
      exact Finset.sum_le_sum_of_subset_of_nonneg hemb_sub fun _ _ _ ↦ measureReal_nonneg
    have hnonneg : 0 ≤ (1 - (p : ℝ)) ^ n * connectedProb n p := by
      rw [connectedProb_def]
      exact mul_nonneg (pow_nonneg (unitInterval.one_sub_nonneg p) n) measureReal_nonneg
    have hcast : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    simp only [mul_assoc] at hstrong ⊢
    exact (mul_le_mul_of_nonneg_right hcast hnonneg).trans hstrong

/-- First inequality of Eq. (26) (`main.tex:823`):
For $n \ge 1$ and $1 - p > 0$, $p_n \le pi_{n+1} / (n (1 - p)^n)$. -/
theorem connectedProb_le_div_isolatedProb_succ {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (hq : 0 < 1 - (p : ℝ)) :
    connectedProb n p ≤ isolatedProb (n + 1) p / ((n : ℝ) * (1 - (p : ℝ)) ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdenom : 0 < (n : ℝ) * (1 - (p : ℝ)) ^ n := mul_pos hn_pos (pow_pos hq n)
  rw [le_div_iff₀ hdenom, mul_comm (connectedProb n p)]
  exact mul_connectedProb_le_isolatedProb_succ n p

/-- Second inequality of Eq. (26) (`main.tex:823`, and `main.tex:836`):
For $n \ge 1$ and $1 - p > 0$, $p_n \le 1 / (n (1 - p)^n)$. -/
theorem connectedProb_le_inv {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (hq : 0 < 1 - (p : ℝ)) :
    connectedProb n p ≤ 1 / ((n : ℝ) * (1 - (p : ℝ)) ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdenom : 0 < (n : ℝ) * (1 - (p : ℝ)) ^ n := mul_pos hn_pos (pow_pos hq n)
  have hpi_le : isolatedProb (n + 1) p ≤ 1 := by
    rw [isolatedProb_def]
    exact measureReal_le_one
  exact (connectedProb_le_div_isolatedProb_succ hn p hq).trans
    (div_le_div_of_nonneg_right hpi_le hdenom.le)

/-- Isolated-vertex lower bound (`main.tex:826-837`):
From $PI = (A - PI)(e^x - 1) \gg (A - PI) x$, for all $n \ge 1$ and $1 - p > 0$,
$1 - \frac{1}{n (1 - p)^n} \le pi_n$. -/
theorem one_sub_inv_le_isolatedProb {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (hq : 0 < 1 - (p : ℝ)) :
    1 - 1 / ((n : ℝ) * (1 - (p : ℝ)) ^ n) ≤ isolatedProb n p := by
  set q : ℝ := 1 - (p : ℝ)
  have hq_ne : q ≠ 0 := hq.ne'
  have hPI_id : sgPI q = (sgA q - sgPI q) * (PowerSeries.exp ℝ - 1) := by
    have hmul : PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) * PowerSeries.exp ℝ = 1 := by
      have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) (-1 : ℝ) (1 : ℝ)
      simpa using h1
    calc
      sgPI q = sgA q * (1 - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) :=
        sgPI_eq_sgA_mul_one_sub_exp_neg hq_ne
      _ = sgA q * ((1 - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) *
            PowerSeries.exp ℝ) - sgPI q * (PowerSeries.exp ℝ - 1) := by
        rw [sgPI_eq_sgA_mul_one_sub_exp_neg hq_ne]
        ring
      _ = sgA q * (PowerSeries.exp ℝ - 1) - sgPI q * (PowerSeries.exp ℝ - 1) := by
        rw [sub_mul, one_mul, hmul]
      _ = (sgA q - sgPI q) * (PowerSeries.exp ℝ - 1) := by ring
  have hdom_exp : sgDom (PowerSeries.exp ℝ - 1) PowerSeries.X := by
    rw [sgDom_iff]
    intro k
    rcases k with _ | _ | k
    · rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, PowerSeries.coeff_X]
      simp
    · simp [PowerSeries.coeff_one]
    · have hne1 : k + 1 + 1 ≠ 1 := by omega
      have hne0 : k + 1 + 1 ≠ 0 := by omega
      simp only [PowerSeries.coeff_X, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
        hne1, hne0, ↓reduceIte, sub_zero, map_div₀, map_one, map_natCast]
      positivity
  have hdom_sub : sgDom (sgA q - sgPI q) 0 := by
    rw [sgDom_iff]
    intro m
    rw [sgA_def, sgPI_def, ← sgSeries_sub, map_zero, coeff_sgSeries]
    have hle1 : isolatedProbPoly m q ≤ 1 := by
      rw [← isolatedProb_eq_isolatedProbPoly m p, isolatedProb_def]
      exact measureReal_le_one
    have hnum : 0 ≤ 1 - isolatedProbPoly m q := sub_nonneg.mpr hle1
    have hden : 0 < (m.factorial : ℝ) * q ^ m.choose 2 :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hq _)
    exact div_nonneg hnum hden.le
  have hdom : sgDom (sgPI q) ((sgA q - sgPI q) * PowerSeries.X) := by
    have h1 := sgDom.mul_left hdom_sub hdom_exp
    rwa [← hPI_id] at h1
  have hcoeff := sgDom_iff.mp hdom (n + 1)
  rw [mul_comm (sgA q - sgPI q) PowerSeries.X, PowerSeries.coeff_succ_X_mul,
    sgA_def, sgPI_def, ← sgSeries_sub, coeff_sgSeries, coeff_sgSeries] at hcoeff
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hden_n : 0 < (n.factorial : ℝ) * q ^ n.choose 2 :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hq _)
  have hden_succ : 0 < ((n + 1).factorial : ℝ) * q ^ (n + 1).choose 2 :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))) (pow_pos hq _)
  have hstep : (1 - isolatedProb n p) * (((n + 1 : ℕ) : ℝ) * q ^ n) ≤
      isolatedProb (n + 1) p := by
    rw [isolatedProb_eq_isolatedProbPoly n p, isolatedProb_eq_isolatedProbPoly (n + 1) p]
    have hmul := (div_le_div_iff₀ hden_n hden_succ).mp hcoeff
    have hsplit : ((n + 1).factorial : ℝ) * q ^ (n + 1).choose 2 =
        (((n + 1 : ℕ) : ℝ) * q ^ n) * ((n.factorial : ℝ) * q ^ n.choose 2) := by
      rw [hfac, hch, pow_add]
      ring
    rw [hsplit, ← mul_assoc] at hmul
    exact le_of_mul_le_mul_right hmul hden_n
  have hpi_le1 : isolatedProb (n + 1) p ≤ 1 := by
    rw [isolatedProb_def]
    exact measureReal_le_one
  have hpi_n_le1 : 0 ≤ 1 - isolatedProb n p := by
    rw [sub_nonneg, isolatedProb_def]
    exact measureReal_le_one
  have hle_n : (1 - isolatedProb n p) * ((n : ℝ) * q ^ n) ≤ 1 := by
    have hcast : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have h1 : (1 - isolatedProb n p) * ((n : ℝ) * q ^ n) ≤
        (1 - isolatedProb n p) * (((n + 1 : ℕ) : ℝ) * q ^ n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcast (pow_nonneg hq.le n)) hpi_n_le1
    exact (h1.trans hstep).trans hpi_le1
  have hnq_pos : 0 < (n : ℝ) * q ^ n := mul_pos (Nat.cast_pos.mpr hn) (pow_pos hq n)
  have hdiv : 1 - isolatedProb n p ≤ 1 / ((n : ℝ) * q ^ n) :=
    (le_div_iff₀ hnq_pos).mpr hle_n
  linarith

end Papers.arxiv_1904_01263
