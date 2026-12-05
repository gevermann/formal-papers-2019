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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1904_01263.BasicRelations
public import Papers.arxiv_1904_01263.Defs
public import Papers.arxiv_1904_01263.MomentEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Section 4: Moment Inequalities (Lemmas 13–14) and Section 5.3 Difference Bounds

Formalizes Section 4 (*Several Inequations*, Lemmas 13–14 and the remark at $s = n - 1$) and the
monotonicity and difference bounds from Section 5.3 (`main.tex:661-675`) of Nikolay Kazimirow,
*On some estimates for Erdős–Rényi random graph* (`arXiv:1904.01263v1`). All results are proved
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1904_01263

open ProbabilityTheory SimpleGraph
open PowerSeries (C X derivative rescale)
open scoped BigOperators Nat

/-! ### 1. Positivity, Endpoint Values, and Basic Moment Bounds -/

private lemma le_on_Icc_of_Ioc {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ g t) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    f q ≤ g q := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · let u : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hu : ∀ m : ℕ, u m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
    have htw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall hu)
    exact le_of_tendsto_of_tendsto ((hf 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp htw)
      ((hg 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp htw)
      (Filter.Eventually.of_forall fun m ↦ h (u m) (by positivity) (hu m).2)
  · exact h q hq_pos hq1

/-- Nonnegativity of $\mathsf{P}\{\nu_n = s\}$ as a polynomial in $q \in [0, 1]$. -/
theorem componentProbPoly_nonneg (n s : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ componentProbPoly n s q := by
  rw [componentProbPoly_def]
  exact Finset.sum_nonneg fun k _ ↦ by have : 0 ≤ 1 - q := sub_nonneg.mpr hq1; positivity

/-- Nonnegativity of $p_n = \mathsf{P}\{\nu_n = 1\}$ as a polynomial in $q \in [0, 1]$. -/
theorem connectedProbPoly_nonneg (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ connectedProbPoly n q := by
  rw [connectedProbPoly_eq_componentProbPoly_one]; exact componentProbPoly_nonneg n 1 hq0 hq1

/-- Nonnegativity of $\mathsf{E}(\nu_n)^{\underline{s}}$ for $q \in [0, 1]$. -/
theorem compFactorialMomentPoly_nonneg (n s : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ compFactorialMomentPoly n s q := by
  rw [compFactorialMomentPoly_def]
  exact Finset.sum_nonneg fun k _ ↦ by
    rw [descPochhammer_eval_eq_descFactorial]
    exact mul_nonneg (Nat.cast_nonneg _) (componentProbPoly_nonneg n k hq0 hq1)

/-- Nonnegativity of $\mathsf{E}(\nu_n - 1)^{\underline{s}}$ for $n \ge 1$ and $q \in [0, 1]$. -/
theorem compSubOneFactorialMomentPoly_nonneg {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ compSubOneFactorialMomentPoly n s q := by
  rw [compSubOneFactorialMomentPoly_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rcases k with _ | m
  · rw [componentProbPoly_zero_right_of_ne (by omega), mul_zero]
  · rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      descPochhammer_eval_eq_descFactorial]
    exact mul_nonneg (Nat.cast_nonneg _) (componentProbPoly_nonneg n (m + 1) hq0 hq1)

private lemma sgDom_derivative {F : PowerSeries ℝ} (hF : sgDom F 0) :
    sgDom (derivative F) 0 := sgDom_iff.mpr fun n ↦ by
  rw [map_zero, PowerSeries.coeff_derivative]
  have : 0 ≤ PowerSeries.coeff (n + 1) F := by simpa using sgDom_iff.mp hF (n + 1)
  positivity

private lemma sgDom_C_nonneg {c : ℝ} (hc : 0 ≤ c) : sgDom (C c) 0 :=
  sgDom_iff.mpr fun n ↦ by cases n with | zero => simpa using hc | succ => simp

private lemma sgDom_X : sgDom (X : PowerSeries ℝ) 0 :=
  sgDom_iff.mpr fun n ↦ by rcases n with _ | _ | m <;> simp [PowerSeries.coeff_X]

private lemma sgDom_mul_nonneg {F G : PowerSeries ℝ} (hF : sgDom F 0) (hG : sgDom G 0) :
    sgDom (F * G) 0 := by simpa using hF.mul_right hG

private lemma sgDom_pow_nonneg {F : PowerSeries ℝ} (hF : sgDom F 0) (s : ℕ) :
    sgDom (F ^ s) 0 := by
  induction s with
  | zero => exact sgDom_iff.mpr fun n ↦ by rcases n with _ | m <;> simp
  | succ m ih => rw [pow_succ]; exact sgDom_mul_nonneg ih hF

private lemma sgDom_sgA {q : ℝ} (hq0 : 0 < q) : sgDom (sgA q) 0 :=
  sgDom_iff.mpr fun n ↦ by rw [map_zero, sgA_def, coeff_sgSeries]; positivity

/-- Coefficientwise nonnegativity $B \gg 0$ for $0 < q \le 1$. -/
theorem sgDom_sgB {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : sgDom (sgB q) 0 :=
  sgDom_iff.mpr fun n ↦ by
    rw [map_zero, sgB_def, coeff_sgSeries]
    exact div_nonneg (connectedProbPoly_nonneg n hq0.le hq1) (by positivity)

/-- Coefficientwise bound $B' \gg 1$ for $0 < q \le 1$ (`main.tex:438`). -/
theorem sgDom_derivative_sgB_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (derivative (sgB q)) 1 := sgDom_iff.mpr fun n ↦ by
  rw [PowerSeries.coeff_derivative, sgB_def, coeff_sgSeries]
  rcases n with _ | m
  · simp [connectedProbPoly_one]
  · simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
    exact mul_nonneg (div_nonneg (connectedProbPoly_nonneg (m + 2) hq0.le hq1) (by positivity))
      (by positivity)

/-- Coefficientwise nonnegativity $B'' \gg 0$ for $0 < q \le 1$. -/
theorem sgDom_derivative_derivative_sgB {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (derivative (derivative (sgB q))) 0 :=
  sgDom_derivative (sgDom_derivative (sgDom_sgB hq0 hq1))

/-- Coefficientwise nonnegativity $M_s \gg 0$ for $0 < q \le 1$. -/
theorem sgDom_sgM (s : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : sgDom (sgM s q) 0 :=
  sgDom_iff.mpr fun n ↦ by
    rw [map_zero, sgM_def, coeff_sgSeries]
    exact div_nonneg (compFactorialMomentPoly_nonneg n s hq0.le hq1) (by positivity)

/-- Coefficientwise nonnegativity $\mathcal{M}_s' \gg 0$ for $0 < q \le 1$. -/
theorem sgDom_derivative_sgCalM (s : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (derivative (sgCalM s q)) 0 := by
  rw [derivative_sgCalM_eq_derivative_sgB_mul_sgM s hq0.ne']
  exact sgDom_mul_nonneg (sgDom_derivative (sgDom_sgB hq0 hq1)) (sgDom_sgM s hq0 hq1)

/-- At $q = 1$ ($p = 0$), $\mathsf{P}\{\nu_n = s\}\big|_{q=1} = \mathbf{1}_{s = n}$. -/
theorem componentProbPoly_one (n s : ℕ) : componentProbPoly n s 1 = if s = n then 1 else 0 := by
  rw [componentProbPoly_def, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun k _ ↦ by simp), zero_add, sub_self, pow_zero, one_pow, mul_one, mul_one]
  split_ifs with hsn
  · subst hsn
    simp [show graphCount s 0 s = 1 by
      simpa using graphCount_sub_eq_forestCount (n := s) (s := s) le_rfl]
  · rcases lt_or_gt_of_ne hsn with hlt | hgt
    · rw [graphCount_eq_zero_of_lt (by omega)]; simp
    · rw [graphCount_of_gt_components hgt]; simp

private lemma graphCount_self_eq_zero_of_pos {n k : ℕ} (hk : 0 < k) :
    graphCount n k n = 0 := by
  classical
  rw [graphCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, he, hc⟩ ↦ ?_⟩
  have hne : g.edgeSet.Nonempty := by
    rw [edgeCount_def] at he; by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty; rw [hempty] at he; simp at he; omega
  obtain ⟨e, hemem⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : g.Adj u v := hemem
    have hcard : Fintype.card g.ConnectedComponent = Fintype.card (Fin n) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← componentCount_def, hc]
    exact hadj.ne (((Fintype.bijective_iff_surjective_and_card g.connectedComponentMk).mpr
      ⟨Quot.exists_rep, hcard.symm⟩).1 (ConnectedComponent.sound hadj.reachable))

/-- Exact probability of $n$ components on $n$ vertices:
$\mathsf{P}\{\nu_n = n\} = q^{\binom{n}{2}}$. -/
theorem componentProbPoly_self (n : ℕ) (q : ℝ) : componentProbPoly n n q = q ^ n.choose 2 := by
  rw [componentProbPoly_def, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun k _ ↦ by rw [graphCount_self_eq_zero_of_pos (Nat.succ_pos k)]; simp),
    zero_add, show graphCount n 0 n = 1 by
      simpa using graphCount_sub_eq_forestCount (n := n) (s := n) le_rfl]
  simp

/-- At $q = 1$, $\mathsf{E}(\nu_n)^{\underline{s}}\big|_{q=1} = n^{\underline{s}}$. -/
theorem compFactorialMomentPoly_one (n s : ℕ) :
    compFactorialMomentPoly n s 1 = (n.descFactorial s : ℝ) := by
  rw [compFactorialMomentPoly_def]; simp_rw [componentProbPoly_one]
  rw [Finset.sum_eq_single n]
  · simp [descPochhammer_eval_eq_descFactorial]
  · intro k _ hkn; simp [hkn]
  · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- At $q = 1$ and $n \ge 1$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}}\big|_{q=1} = (n - 1)^{\underline{s}}$ (`main.tex:545`). -/
theorem compSubOneFactorialMomentPoly_one {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    compSubOneFactorialMomentPoly n s 1 = ((n - 1).descFactorial s : ℝ) := by
  rw [compSubOneFactorialMomentPoly_def]; simp_rw [componentProbPoly_one]
  rw [Finset.sum_eq_single n]
  · rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one]]
    simp [descPochhammer_eval_eq_descFactorial]
  · intro k _ hkn; simp [hkn]
  · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Elementary upper bound $\mathsf{E}(\nu_n)^{\underline{s}} \le n^s$ for $q \in [0, 1]$. -/
theorem compFactorialMomentPoly_le_pow (n s : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    compFactorialMomentPoly n s q ≤ (n : ℝ) ^ s := by
  rw [compFactorialMomentPoly_def]
  calc ∑ k ∈ Finset.range (n + 1), (descPochhammer ℝ s).eval (k : ℝ) * componentProbPoly n k q
      ≤ ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ s * componentProbPoly n k q :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [descPochhammer_eval_eq_descFactorial]
          have hle : k.descFactorial s ≤ n ^ s := (Nat.descFactorial_le_pow k s).trans
            (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) s)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
            (componentProbPoly_nonneg n k hq0 hq1)
    _ = (n : ℝ) ^ s := by rw [← Finset.mul_sum, sum_componentProbPoly, mul_one]

/-- Elementary upper bound $\mathsf{E}(\nu_n - 1)^{\underline{s}} \le n^s$ for $n \ge 1$ and
$q \in [0, 1]$ (`main.tex:632`). -/
theorem compSubOneFactorialMomentPoly_le_pow {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : compSubOneFactorialMomentPoly n s q ≤ (n : ℝ) ^ s := by
  rw [compSubOneFactorialMomentPoly_def]
  calc ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ s).eval ((k : ℝ) - 1) * componentProbPoly n k q
      ≤ ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ s * componentProbPoly n k q :=
        Finset.sum_le_sum fun k hk ↦ by
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases k with _ | m
          · rw [componentProbPoly_zero_right_of_ne (by omega), mul_zero, mul_zero]
          · rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
              descPochhammer_eval_eq_descFactorial]
            have hle : m.descFactorial s ≤ n ^ s :=
              (Nat.descFactorial_le_pow m s).trans (Nat.pow_le_pow_left (by omega) s)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
              (componentProbPoly_nonneg n (m + 1) hq0 hq1)
    _ = (n : ℝ) ^ s := by rw [← Finset.mul_sum, sum_componentProbPoly, mul_one]

/-- Vanishing of $\mathsf{E}(\nu_n - 1)^{\underline{s}}$ when $n \ge 1$ and $s > n - 1$. -/
theorem compSubOneFactorialMomentPoly_eq_zero_of_lt {n s : ℕ} (hn : 1 ≤ n) (hs : n - 1 < s)
    (q : ℝ) : compSubOneFactorialMomentPoly n s q = 0 := by
  rw [compSubOneFactorialMomentPoly_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases k with _ | m
  · rw [componentProbPoly_zero_right_of_ne (by omega), mul_zero]
  · rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_of_lt (by omega)]; simp

/-! ### 2. Lemma 13 (`main.tex:429-442`) -/

private lemma coeff_derivative_sgSeries_pred {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ≠ 0)
    (r : ℕ → ℝ) :
    PowerSeries.coeff (n - 1) (derivative (sgSeries q r)) =
      r n / (((n - 1).factorial : ℝ) * q ^ (n - 1).choose 2 * q ^ (n - 1)) := by
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]; rw [derivative_sgSeries hq, coeff_sgSeries, div_div]; ring

/-- **Lemma 13, left inequality** (`main.tex:431`):
$q^{n-1} \mathsf{E}(\nu_{n-1})^{\underline{s}} \le \mathsf{E}(\nu_n - 1)^{\underline{s}}$. -/
theorem pow_mul_compFactorialMomentPoly_le_compSubOne {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ (n - 1) * compFactorialMomentPoly (n - 1) s q ≤ compSubOneFactorialMomentPoly n s q := by
  refine le_on_Icc_of_Ioc
    ((continuous_pow (n - 1)).mul
      (differentiable_compFactorialMomentPoly (n - 1) s).continuous).continuousOn
    (differentiable_compSubOneFactorialMomentPoly n s).continuous.continuousOn
    (fun t ht0 ht1 ↦ ?_) hq0 hq1
  have hdom : sgDom (derivative (sgCalM s t)) (sgM s t) := by
    rw [derivative_sgCalM_eq_derivative_sgB_mul_sgM s ht0.ne']
    simpa only [one_mul] using
      (sgDom_derivative_sgB_one ht0 ht1).mul_right (sgDom_sgM s ht0 ht1)
  have hcoeff := sgDom_iff.mp hdom (n - 1)
  rw [sgM_def, sgCalM_def, coeff_sgSeries, coeff_derivative_sgSeries_pred hn ht0.ne'] at hcoeff
  have hden1 : 0 < ((n - 1).factorial : ℝ) * t ^ (n - 1).choose 2 := by positivity
  have hden2 : 0 < t ^ (n - 1) := by positivity
  rw [show compFactorialMomentPoly (n - 1) s t /
        (((n - 1).factorial : ℝ) * t ^ (n - 1).choose 2) =
      t ^ (n - 1) * compFactorialMomentPoly (n - 1) s t /
        (((n - 1).factorial : ℝ) * t ^ (n - 1).choose 2 * t ^ (n - 1)) by
      field_simp [hden1.ne', hden2.ne'],
    div_le_div_iff_of_pos_right (mul_pos hden1 hden2)] at hcoeff
  exact hcoeff

private lemma derivative_sgA_eq_rescale_inv {q : ℝ} (hq : q ≠ 0) :
    derivative (sgA q) = rescale q⁻¹ (sgA q) := by
  ext n
  rw [sgA_def, derivative_sgSeries hq, coeff_sgSeries, PowerSeries.coeff_rescale, coeff_sgSeries,
    inv_pow]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hqc : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  field_simp [hfn, hqc, hqn]

private lemma sgDom_rescale_inv_sgB {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (rescale q⁻¹ (sgB q)) (sgB q) := sgDom_iff.mpr fun n ↦ by
  rw [PowerSeries.coeff_rescale]
  have hB : 0 ≤ PowerSeries.coeff n (sgB q) := by simpa using sgDom_iff.mp (sgDom_sgB hq0 hq1) n
  simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ ((one_le_inv₀ hq0).mpr hq1) (n := n)) hB

private lemma sgDom_rescale_inv_sgB_pow (s : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom ((rescale q⁻¹ (sgB q)) ^ s) ((sgB q) ^ s) := by
  induction s with
  | zero => simp only [pow_zero]; exact sgDom_refl 1
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have hB := sgDom_sgB hq0 hq1
    exact (ih.mul_right ((sgDom_rescale_inv_sgB hq0 hq1).trans hB)).trans
      ((sgDom_pow_nonneg hB m).mul_left (sgDom_rescale_inv_sgB hq0 hq1))

/-- **Lemma 13, right inequality** (`main.tex:431`):
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \le \mathsf{E}(\nu_{n-1})^{\underline{s}}$. -/
theorem compSubOneFactorialMomentPoly_le_compFactorialMomentPoly {n : ℕ} (hn : 1 ≤ n) (s : ℕ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    compSubOneFactorialMomentPoly n s q ≤ compFactorialMomentPoly (n - 1) s q := by
  refine le_on_Icc_of_Ioc
    (differentiable_compSubOneFactorialMomentPoly n s).continuous.continuousOn
    (differentiable_compFactorialMomentPoly (n - 1) s).continuous.continuousOn
    (fun t ht0 ht1 ↦ ?_) hq0 hq1
  have hdom : sgDom (rescale t⁻¹ (sgM s t)) (derivative (sgCalM s t)) := by
    have hL : derivative (sgCalM s t) = rescale t⁻¹ (sgA t) * (sgB t) ^ s := by
      rw [derivative_sgCalM_eq_derivative_sgB_mul_sgM s ht0.ne',
        sgM_eq_sgA_mul_sgB_pow s ht0.ne', ← mul_assoc, mul_comm (derivative (sgB t)),
        ← derivative_sgA_eq_sgA_mul_derivative_sgB ht0.ne',
        derivative_sgA_eq_rescale_inv ht0.ne']
    have hA : sgDom (rescale t⁻¹ (sgA t)) 0 := by
      rw [← derivative_sgA_eq_rescale_inv ht0.ne']; exact sgDom_derivative (sgDom_sgA ht0)
    rw [hL, sgM_eq_sgA_mul_sgB_pow s ht0.ne', map_mul, map_pow]
    exact hA.mul_left (sgDom_rescale_inv_sgB_pow s ht0 ht1)
  have hcoeff := sgDom_iff.mp hdom (n - 1)
  rw [sgCalM_def, sgM_def, coeff_derivative_sgSeries_pred hn ht0.ne',
    PowerSeries.coeff_rescale, coeff_sgSeries] at hcoeff
  have hden1 : 0 < ((n - 1).factorial : ℝ) * t ^ (n - 1).choose 2 := by positivity
  have hden2 : 0 < t ^ (n - 1) := by positivity
  rw [show (t⁻¹) ^ (n - 1) * (compFactorialMomentPoly (n - 1) s t /
        (((n - 1).factorial : ℝ) * t ^ (n - 1).choose 2)) =
      compFactorialMomentPoly (n - 1) s t /
        (((n - 1).factorial : ℝ) * t ^ (n - 1).choose 2 * t ^ (n - 1)) by
      rw [inv_pow]; field_simp [hden1.ne', hden2.ne'],
    div_le_div_iff_of_pos_right (mul_pos hden1 hden2)] at hcoeff
  exact hcoeff

/-- **Lemma 13** (`main.tex:429-442`) on $G(n, p)$. -/
theorem compSubOneFactorialMoment_lemma13 {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (p : unitInterval) :
    (1 - (p : ℝ)) ^ (n - 1) * compFactorialMoment (n - 1) s p ≤
        compSubOneFactorialMoment n s p ∧
      compSubOneFactorialMoment n s p ≤ compFactorialMoment (n - 1) s p := by
  rw [compFactorialMoment_eq_compFactorialMomentPoly,
    compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly]
  exact ⟨pow_mul_compFactorialMomentPoly_le_compSubOne hn s
      (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1),
    compSubOneFactorialMomentPoly_le_compFactorialMomentPoly hn s
      (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)⟩

/-! ### 3. Lemma 14 (`main.tex:444-548`) and Remark (`main.tex:550-554`) -/

private lemma descFactorial_nat_eq_choose_mul {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n - 1) :
    s.factorial * n.choose (n - s) * (n - s) = n * (n - 1).descFactorial s := by
  have h1 : n.choose (n - s) * (n - s) = n * (n - 1).choose s := by
    have hadd := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - s)
    rw [show n - 1 + 1 = n by omega, show n - 1 - s + 1 = n - s by omega,
      Nat.choose_symm hs] at hadd
    exact hadd.symm
  rw [mul_assoc, h1, ← mul_assoc, mul_comm s.factorial n, mul_assoc,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- **Lemma 14, left inequality** (`main.tex:446`):
$(n - 1)^{\underline{s}} q^{(n-1)s} \le \mathsf{E}(\nu_n - 1)^{\underline{s}}$. -/
theorem descFactorial_mul_pow_le_compSubOneFactorialMomentPoly {n s : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((n - 1).descFactorial s : ℝ) * q ^ ((n - 1) * s) ≤ compSubOneFactorialMomentPoly n s q := by
  by_cases hsn : s ≤ n - 1
  · rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · rw [zero_pow (Nat.mul_ne_zero (by omega) (by omega)), mul_zero]
      exact compSubOneFactorialMomentPoly_nonneg hn s le_rfl hq1
    · have hseries : C (1 / (s.factorial : ℝ)) * (X * derivative (sgCalM s q)) =
          (X * derivative (sgA q)) * sgBs s q := by
        rw [derivative_sgCalM_eq_derivative_sgB_mul_sgM s hq_pos.ne',
          sgM_eq_sgA_mul_sgB_pow s hq_pos.ne', sgBs_eq_div_factorial_mul_sgB_pow s hq_pos.ne',
          derivative_sgA_eq_sgA_mul_derivative_sgB hq_pos.ne']; ring
      rw [sgCalM_def, sgA_def, sgBs_def, X_mul_derivative_sgSeries, X_mul_derivative_sgSeries,
        ← sgSeries_const_mul] at hseries
      have hcoeff := congrArg (sgCoeff q · n) hseries
      rw [sgCoeff_sgSeries hq_pos.ne', sgCoeff_mul hq_pos.ne'] at hcoeff
      have hsingle := Finset.single_le_sum (f := fun k ↦ (n.choose k : ℝ) * q ^ (k * (n - k)) *
          ((k : ℝ) * 1) * componentProbPoly (n - k) s q)
        (fun k _ ↦ by have := componentProbPoly_nonneg (n - k) s hq0 hq1; positivity)
        (Finset.mem_range.mpr (by omega : n - s < n + 1))
      rw [← hcoeff, show n - (n - s) = s by omega, componentProbPoly_self, mul_one] at hsingle
      have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
      have hmul := mul_le_mul_of_nonneg_left hsingle hfac_pos.le
      rw [show (s.factorial : ℝ) *
          (1 / (s.factorial : ℝ) * ((n : ℝ) * compSubOneFactorialMomentPoly n s q)) =
          (n : ℝ) * compSubOneFactorialMomentPoly n s q by field_simp [hfac_pos.ne']] at hmul
      have hcomb : (s.factorial : ℝ) * (n.choose (n - s) : ℝ) * ((n - s : ℕ) : ℝ) =
          (n : ℝ) * ((n - 1).descFactorial s : ℝ) := by
        exact_mod_cast descFactorial_nat_eq_choose_mul hn hsn
      have hpow_le : q ^ ((n - 1) * s) ≤ q ^ ((n - s) * s + s.choose 2) := by
        refine pow_le_pow_of_le_one hq0 hq1 ?_
        have hch : s.choose 2 ≤ s * (s - 1) := Nat.choose_two_right s ▸ Nat.div_le_self _ 2
        have h1 : (n - s) * s + s * (s - 1) = (n - 1) * s := by
          rw [mul_comm s (s - 1), ← add_mul, show n - s + (s - 1) = n - 1 by omega]
        omega
      refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (by omega : 0 < n))
      calc (n : ℝ) * (((n - 1).descFactorial s : ℝ) * q ^ ((n - 1) * s))
          ≤ (n : ℝ) * (((n - 1).descFactorial s : ℝ) * q ^ ((n - s) * s + s.choose 2)) := by gcongr
        _ = (s.factorial : ℝ) * ((n.choose (n - s) : ℝ) * q ^ ((n - s) * s) *
              ((n - s : ℕ) : ℝ) * q ^ s.choose 2) := by rw [pow_add, ← mul_assoc, ← hcomb]; ring
        _ ≤ (n : ℝ) * compSubOneFactorialMomentPoly n s q := hmul
  · rw [Nat.descFactorial_of_lt (by omega)]; simp only [Nat.cast_zero, zero_mul]
    exact compSubOneFactorialMomentPoly_nonneg hn s hq0 hq1

/-- Strict positivity $\mathsf{E}(\nu_n - 1)^{\underline{s}} > 0$ for $n \ge 1$, $s \le n - 1$,
and $0 < q \le 1$. -/
theorem compSubOneFactorialMomentPoly_pos {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n - 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : 0 < compSubOneFactorialMomentPoly n s q := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · have hdesc : 0 < (n - 1).descFactorial s := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_pos (Nat.factorial_pos s) (Nat.choose_pos hs)
    exact lt_of_lt_of_le (by positivity)
      (descFactorial_mul_pow_le_compSubOneFactorialMomentPoly
        hn (Nat.one_le_iff_ne_zero.mpr hs0) hq0.le hq1)

private lemma sgHat_sgM_eq_unscaled {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    sgHat (fun n t ↦ compFactorialMomentPoly n s t) q =
      C ((s : ℝ) / (2 * q)) * X ^ 2 * derivative (sgB q) * derivative (sgM (s - 1) q) := by
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    have h1 := sgHat_sgM_div_factorial_eq_deriv (s := m + 1) (by omega) hq
    simp only [Nat.add_sub_cancel] at h1
    have hmul := congrArg (C ((m + 1).factorial : ℝ) * ·) h1
    have hsf : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac : ((m + 1).factorial : ℝ) * (1 / (2 * q)) * (m.factorial : ℝ)⁻¹ =
        ((m + 1 : ℕ) : ℝ) / (2 * q) := by
      rw [Nat.factorial_succ]; push_cast; field_simp [hmf, hq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hsf, map_one, one_mul] at hmul
    rw [hmul, ← hfac, map_mul, map_mul]; ring

private lemma sgDom_sgHat_sgM {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (sgHat (fun n t ↦ compFactorialMomentPoly n s t) q) 0 := by
  rw [sgHat_sgM_eq_unscaled hs hq0.ne']
  exact sgDom_mul_nonneg (sgDom_mul_nonneg
    (sgDom_mul_nonneg (sgDom_C_nonneg (by positivity)) (sgDom_pow_nonneg sgDom_X 2))
    (sgDom_derivative (sgDom_sgB hq0 hq1))) (sgDom_derivative (sgDom_sgM (s - 1) hq0 hq1))

private lemma derivative_C_mul_ps (c : ℝ) (F : PowerSeries ℝ) :
    derivative (C c * F) = C c * derivative F := by
  ext n; simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]; ring

private lemma X_mul_deriv_sgHat_sgCalM_sub_eq {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    X * derivative (sgHat (fun n t ↦ compSubOneFactorialMomentPoly n s t) q) -
      C ((s : ℝ) / q) * X ^ 2 * derivative (derivative (sgCalM s q)) =
      C ((s : ℝ) / q) * X ^ 2 * derivative (derivative (sgB q)) * sgM (s - 1) q *
        (X * derivative (sgB q) - sgB q) +
      C 2 * sgHat (fun n t ↦ compFactorialMomentPoly n s t) q *
        (C (1 / 2 : ℝ) * X * derivative (sgB q) - sgB q) := by
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    set B := sgB q; set B' := derivative B; set B'' := derivative B'
    set M := sgM m q; set M' := derivative M; set c := C (((m + 1 : ℕ) : ℝ) / (2 * q))
    have hM_mul : sgM (m + 1) q = B * M := by
      dsimp only [B, M]
      rw [sgM_eq_sgA_mul_sgB_pow (m + 1) hq, sgM_eq_sgA_mul_sgB_pow m hq, pow_succ]; ring
    have hM_deriv : derivative (sgM (m + 1) q) = B' * M + B * M' := by
      rw [hM_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have hCalM2 : derivative (derivative (sgCalM (m + 1) q)) =
        B'' * (B * M) + B' * (B' * M + B * M') := by
      rw [derivative_sgCalM_eq_derivative_sgB_mul_sgM (m + 1) hq, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, hM_deriv, hM_mul]; ring
    have hHatCalM : sgHat (fun n t ↦ compSubOneFactorialMomentPoly n (m + 1) t) q =
        c * (X ^ 2 * (B' ^ 2 * M)) := by
      rw [sgHat_sgCalM_eq (s := m + 1) (by omega) hq, Nat.add_sub_cancel]; ring
    have hDX2 : derivative (X ^ 2 : PowerSeries ℝ) = C 2 * X := by
      rw [PowerSeries.derivative_pow]; simp [map_ofNat]
    have hDB'2 : derivative (B' ^ 2) = C 2 * B' * B'' := by
      dsimp only [B'']; rw [PowerSeries.derivative_pow]; simp [map_ofNat]
    have hHatCalM' : derivative (sgHat (fun n t ↦ compSubOneFactorialMomentPoly n (m + 1) t) q) =
        c * (C 2 * X * (B' ^ 2 * M) + X ^ 2 * (C 2 * B' * B'' * M + B' ^ 2 * M')) := by
      rw [hHatCalM, derivative_C_mul_ps, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDX2, hDB'2]; ring
    have hHatM := sgHat_sgM_eq_unscaled (s := m + 1) (by omega) hq
    simp only [Nat.add_sub_cancel] at hHatM
    have hC2 : C (((m + 1 : ℕ) : ℝ) / q) = c * C 2 := by
      dsimp only [c]; rw [← map_mul]; congr 1; field_simp [hq]
    have h2half : C (2 : ℝ) * C (1 / 2 : ℝ) = (1 : PowerSeries ℝ) := by rw [← map_mul]; norm_num
    rw [hHatCalM', hCalM2, hHatM, hC2]
    calc _ = c * C 2 * X ^ 2 * B'' * M * (X * B' - B) +
          (C (2 : ℝ) * C (1 / 2 : ℝ)) * c * X ^ 3 * B' ^ 2 * M' -
          C 2 * (c * X ^ 2 * B' * M') * B := by rw [h2half]; ring
      _ = _ := by ring

private lemma sgDom_X_mul_deriv_sgB_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (X * derivative (sgB q) - sgB q) 0 := sgDom_iff.mpr fun n ↦ by
  rw [map_zero, map_sub]
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    have hB : 0 ≤ PowerSeries.coeff (m + 1) (sgB q) := by
      simpa using sgDom_iff.mp (sgDom_sgB hq0 hq1) (m + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma sgDom_half_X_mul_deriv_sgB_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (C (1 / 2 : ℝ) * X * derivative (sgB q) - sgB q) (-(C (1 / 2 : ℝ) * X)) :=
  sgDom_iff.mpr fun n ↦ by
    rw [map_neg, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    rcases n with _ | _ | m
    · simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_X,
        sgB_def, coeff_sgSeries]; simp; norm_num
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_X,
        ite_eq_right_iff.mpr (by omega)]
      have hB : 0 ≤ PowerSeries.coeff (m + 2) (sgB q) := by
        simpa using sgDom_iff.mp (sgDom_sgB hq0 hq1) (m + 2)
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma sgDom_X_mul_deriv_sgHat_sgCalM_add {s : ℕ} (hs : 1 ≤ s) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (X * derivative (sgHat (fun n t ↦ compSubOneFactorialMomentPoly n s t) q) +
        X * sgHat (fun n t ↦ compFactorialMomentPoly n s t) q)
      (C ((s : ℝ) / q) * X ^ 2 * derivative (derivative (sgCalM s q))) := by
  have h1 := sgDom_mul_nonneg (sgDom_mul_nonneg (sgDom_mul_nonneg (sgDom_mul_nonneg
    (sgDom_C_nonneg (c := (s : ℝ) / q) (by positivity)) (sgDom_pow_nonneg sgDom_X 2))
    (sgDom_derivative_derivative_sgB hq0 hq1)) (sgDom_sgM (s - 1) hq0 hq1))
    (sgDom_X_mul_deriv_sgB_sub hq0 hq1)
  have h2 := (sgDom_mul_nonneg (sgDom_C_nonneg (c := (2 : ℝ)) (by norm_num))
      (sgDom_sgHat_sgM hs hq0 hq1)).mul_left (sgDom_half_X_mul_deriv_sgB_sub hq0 hq1)
  have h2_simp : C (2 : ℝ) * sgHat (fun n t ↦ compFactorialMomentPoly n s t) q *
      (-(C (1 / 2 : ℝ) * X)) = -(X * sgHat (fun n t ↦ compFactorialMomentPoly n s t) q) := by
    have h2half : C (2 : ℝ) * C (1 / 2 : ℝ) = (1 : PowerSeries ℝ) := by rw [← map_mul]; norm_num
    calc _ = -((C (2 : ℝ) * C (1 / 2 : ℝ)) * X *
            sgHat (fun n t ↦ compFactorialMomentPoly n s t) q) := by ring
      _ = _ := by rw [h2half, one_mul]
  rw [h2_simp] at h2
  have hsum := h1.add h2
  rw [zero_add, ← X_mul_deriv_sgHat_sgCalM_sub_eq hs hq0.ne'] at hsum
  refine sgDom_iff.mpr fun n ↦ ?_
  have hn := sgDom_iff.mp hsum n; simp only [map_sub, map_neg, map_add] at hn ⊢; linarith

private lemma deriv_compSubOne_add_pow_mul_deriv_ge {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (s : ℝ) * ((n - 1 : ℕ) : ℝ) / q * compSubOneFactorialMomentPoly n s q ≤
      deriv (compSubOneFactorialMomentPoly n s) q +
        q ^ (n - 1) * deriv (compFactorialMomentPoly (n - 1) s) q := by
  have hdom := sgDom_iff.mp (sgDom_X_mul_deriv_sgHat_sgCalM_add hs hq0 hq1) n
  have hL1 : PowerSeries.coeff n
        (X * derivative (sgHat (fun m t ↦ compSubOneFactorialMomentPoly m s t) q)) =
      (n : ℝ) * deriv (compSubOneFactorialMomentPoly n s) q /
        ((n.factorial : ℝ) * q ^ n.choose 2) := by
    rw [sgHat_def, X_mul_derivative_sgSeries, coeff_sgSeries]
  have hL2 : PowerSeries.coeff n (X * sgHat (fun m t ↦ compFactorialMomentPoly m s t) q) =
      (n : ℝ) * q ^ (n - 1) * deriv (compFactorialMomentPoly (n - 1) s) q /
        ((n.factorial : ℝ) * q ^ n.choose 2) := by
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      rw [PowerSeries.coeff_succ_X_mul, sgHat_def, coeff_sgSeries, Nat.factorial_succ,
        show (m + 1).choose 2 = m.choose 2 + m by
          rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm], pow_add]
      push_cast; field_simp [Nat.factorial_ne_zero m, hq0.ne']
  have hR : PowerSeries.coeff n (C ((s : ℝ) / q) * X ^ 2 * derivative (derivative (sgCalM s q))) =
      (n : ℝ) * ((s : ℝ) * ((n - 1 : ℕ) : ℝ) / q * compSubOneFactorialMomentPoly n s q) /
        ((n.factorial : ℝ) * q ^ n.choose 2) := by
    rw [show C ((s : ℝ) / q) * X ^ 2 * derivative (derivative (sgCalM s q)) =
        X * (X * (C ((s : ℝ) / q) * derivative (derivative (sgCalM s q)))) by ring]
    rcases n with _ | _ | m
    · omega
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, sgCalM_def, coeff_sgSeries]
      push_cast; ring
  rw [map_add, hL1, hL2, hR, ← add_div, div_le_div_iff_of_pos_right (by positivity)] at hdom
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr (by omega : 0 < n))

/-- Differential inequality Eq. (15) (`main.tex:510`). -/
theorem deriv_compSubOne_add_pow_mul_ge {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ((n - 1 : ℕ) : ℝ) / q *
        ((s : ℝ) * compSubOneFactorialMomentPoly n s q +
          q ^ (n - 1) * compFactorialMomentPoly (n - 1) s q) ≤
      deriv (fun t ↦ compSubOneFactorialMomentPoly n s t +
        t ^ (n - 1) * compFactorialMomentPoly (n - 1) s t) q := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n - 1)) (((n - 1 : ℕ) : ℝ) / q * q ^ (n - 1)) q := by
    refine (hasDerivAt_pow (n - 1) q).congr_deriv ?_
    rcases n with _ | _ | m
    · omega
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hq0.ne']
  have hderiv :=
    (differentiable_compSubOneFactorialMomentPoly n s).differentiableAt.hasDerivAt.fun_add
      (hpow.fun_mul (differentiable_compFactorialMomentPoly (n - 1) s).differentiableAt.hasDerivAt)
  rw [hderiv.deriv]
  have hleq2 := deriv_compSubOne_add_pow_mul_deriv_ge hn hs hq0 hq1
  have hrew : ((n - 1 : ℕ) : ℝ) / q * ((s : ℝ) * compSubOneFactorialMomentPoly n s q) =
      (s : ℝ) * ((n - 1 : ℕ) : ℝ) / q * compSubOneFactorialMomentPoly n s q := by ring
  linarith

/-- Logarithmic-derivative inequality Eq. (16) (`main.tex:514`). -/
theorem log_deriv_compSubOne_add_pow_mul_ge {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hsn : s ≤ n - 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ((n - 1 : ℕ) : ℝ) / q *
        (((s : ℝ) * compSubOneFactorialMomentPoly n s q +
          q ^ (n - 1) * compFactorialMomentPoly (n - 1) s q) /
        (compSubOneFactorialMomentPoly n s q +
          q ^ (n - 1) * compFactorialMomentPoly (n - 1) s q)) ≤
      deriv (fun t ↦ compSubOneFactorialMomentPoly n s t +
        t ^ (n - 1) * compFactorialMomentPoly (n - 1) s t) q /
      (compSubOneFactorialMomentPoly n s q +
        q ^ (n - 1) * compFactorialMomentPoly (n - 1) s q) := by
  have ha := compSubOneFactorialMomentPoly_pos hn hsn hq0 hq1
  have hb := mul_nonneg (pow_nonneg hq0.le (n - 1))
    (compFactorialMomentPoly_nonneg (n - 1) s hq0.le hq1)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (deriv_compSubOne_add_pow_mul_ge hn hs hq0 hq1) (by linarith)

private lemma log_deriv_ge_half_succ {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n - 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (((n - 1) * (s + 1) : ℕ) : ℝ) / (2 * q) ≤
      deriv (fun t ↦ compSubOneFactorialMomentPoly n s t +
        t ^ (n - 1) * compFactorialMomentPoly (n - 1) s t) q /
      (compSubOneFactorialMomentPoly n s q +
        q ^ (n - 1) * compFactorialMomentPoly (n - 1) s q) := by
  set a := compSubOneFactorialMomentPoly n s q
  set b := q ^ (n - 1) * compFactorialMomentPoly (n - 1) s q
  have ha : 0 < a := compSubOneFactorialMomentPoly_pos hn hsn hq0 hq1
  have hb : 0 ≤ b := mul_nonneg (pow_nonneg hq0.le _)
    (compFactorialMomentPoly_nonneg (n - 1) s hq0.le hq1)
  have hab : b ≤ a := pow_mul_compFactorialMomentPoly_le_compSubOne hn s hq0.le hq1
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hfrac : ((s : ℝ) + 1) / 2 ≤ ((s : ℝ) * a + b) / (a + b) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  rw [show (((n - 1) * (s + 1) : ℕ) : ℝ) / (2 * q) =
      ((n - 1 : ℕ) : ℝ) / q * (((s : ℝ) + 1) / 2) by push_cast; ring]
  exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans
    (log_deriv_compSubOne_add_pow_mul_ge hn hs hsn hq0 hq1)

/-- **Lemma 14, right inequality** (`main.tex:446`):
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \le 2 (n - 1)^{\underline{s}} q^{(n-1)(s+1)/2}$. -/
theorem compSubOneFactorialMomentPoly_le_two_mul_descFactorial {n s : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    compSubOneFactorialMomentPoly n s q ≤
      2 * ((n - 1).descFactorial s : ℝ) * q ^ ((((n - 1) * (s + 1) : ℕ) : ℝ) / 2) := by
  by_cases hsn : s ≤ n - 1
  · let α : ℝ := (((n - 1) * (s + 1) : ℕ) : ℝ) / 2
    refine le_on_Icc_of_Ioc
      (differentiable_compSubOneFactorialMomentPoly n s).continuous.continuousOn
      ((Real.continuous_rpow_const (by positivity)).continuousOn.const_mul _)
      (fun t ht0 ht1 ↦ ?_) hq0 hq1
    let f : ℝ → ℝ := fun u ↦
      compSubOneFactorialMomentPoly n s u + u ^ (n - 1) * compFactorialMomentPoly (n - 1) s u
    let g : ℝ → ℝ := fun u ↦ Real.log (f u) - α * Real.log u
    have hf_diff : Differentiable ℝ f := (differentiable_compSubOneFactorialMomentPoly n s).add
      ((differentiable_id.pow (n - 1)).mul (differentiable_compFactorialMomentPoly (n - 1) s))
    have hf_pos : ∀ u ∈ Set.Icc t 1, 0 < f u := fun u hu ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
      have ha := compSubOneFactorialMomentPoly_pos hn hsn hu0 hu.2
      have hb := mul_nonneg (pow_nonneg hu0.le (n - 1))
        (compFactorialMomentPoly_nonneg (n - 1) s hu0.le hu.2)
      linarith
    have hg_hd : ∀ u ∈ Set.Icc t 1, HasDerivAt g (deriv f u / f u - α / u) u := fun u hu ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
      simpa [g, div_eq_mul_inv] using ((hf_diff u).hasDerivAt.log (hf_pos u hu).ne').fun_sub
        ((Real.hasDerivAt_log hu0.ne').const_mul α)
    have hgt_le : g t ≤ g 1 := monotoneOn_of_deriv_nonneg (convex_Icc t 1)
      (fun u hu ↦ (hg_hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg_hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have humem := interior_subset hu
        have hu0 : 0 < u := lt_of_lt_of_le ht0 humem.1
        rw [(hg_hd u humem).deriv, sub_nonneg,
          show α / u = (((n - 1) * (s + 1) : ℕ) : ℝ) / (2 * u) by dsimp [α]; ring]
        exact log_deriv_ge_half_succ hn hs hsn hu0 humem.2)
      ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
    have hlog_le : Real.log (f t) ≤ Real.log (f 1) + α * Real.log t := by
      dsimp [g] at hgt_le; rw [Real.log_one, mul_zero, sub_zero] at hgt_le; linarith
    have hf1 : f 1 = 2 * ((n - 1).descFactorial s : ℝ) := by
      dsimp [f]; rw [compSubOneFactorialMomentPoly_one hn s, one_pow, one_mul,
        compFactorialMomentPoly_one (n - 1) s]; ring
    have hft_le : f t ≤ f 1 * t ^ α := by
      calc f t = Real.exp (Real.log (f t)) := (Real.exp_log (hf_pos t ⟨le_rfl, ht1⟩)).symm
        _ ≤ Real.exp (Real.log (f 1) + α * Real.log t) := Real.exp_le_exp.mpr hlog_le
        _ = Real.exp (Real.log (f 1)) * Real.exp (Real.log t * α) := by
            rw [Real.exp_add, mul_comm α]
        _ = f 1 * t ^ α := by
            rw [Real.exp_log (hf_pos 1 ⟨ht1, le_rfl⟩), ← Real.rpow_def_of_pos ht0]
    have hb := mul_nonneg (pow_nonneg ht0.le (n - 1))
      (compFactorialMomentPoly_nonneg (n - 1) s ht0.le ht1)
    rw [← hf1]
    exact (show compSubOneFactorialMomentPoly n s t ≤ f t by dsimp [f]; linarith).trans hft_le
  · rw [compSubOneFactorialMomentPoly_eq_zero_of_lt hn (by omega),
      Nat.descFactorial_of_lt (by omega)]; simp

/-- **Lemma 14** (`main.tex:444-548`) on $G(n, p)$. -/
theorem compSubOneFactorialMoment_lemma14 {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (p : unitInterval) :
    ((n - 1).descFactorial s : ℝ) * (1 - (p : ℝ)) ^ ((n - 1) * s) ≤
        compSubOneFactorialMoment n s p ∧
      compSubOneFactorialMoment n s p ≤ 2 * ((n - 1).descFactorial s : ℝ) *
        (1 - (p : ℝ)) ^ ((((n - 1) * (s + 1) : ℕ) : ℝ) / 2) := by
  rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly]
  exact ⟨descFactorial_mul_pow_le_compSubOneFactorialMomentPoly hn hs
      (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1),
    compSubOneFactorialMomentPoly_le_two_mul_descFactorial hn hs
      (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)⟩

/-- **Remark** (`main.tex:550-554`): at $s = n - 1$ for $n \ge 1$,
$\mathsf{E}(\nu_n - 1)^{\underline{n-1}} = (n - 1)! \, q^{\binom{n}{2}}$. -/
theorem compSubOneFactorialMomentPoly_pred_eq {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    compSubOneFactorialMomentPoly n (n - 1) q = ((n - 1).factorial : ℝ) * q ^ n.choose 2 := by
  rw [compSubOneFactorialMomentPoly_def, Finset.sum_eq_single n]
  · rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self, componentProbPoly_self]
  · intro k hk hkn
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases k with _ | m
    · rw [componentProbPoly_zero_right_of_ne (by omega), mul_zero]
    · rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_of_lt (by omega)]; simp
  · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-! ### 4. Monotonicity in $q$ and Section 5.3 Difference Bounds (`main.tex:661-675`) -/

/-- Nonnegativity of $\frac{d}{dq}\mathsf{E}(\nu_n - 1)^{\underline{s}}$ for $s \ge 1$ and
$0 < q \le 1$. -/
theorem deriv_compSubOneFactorialMomentPoly_nonneg (n : ℕ) {s : ℕ} (hs : 1 ≤ s)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : 0 ≤ deriv (compSubOneFactorialMomentPoly n s) q := by
  have hdom : sgDom (sgHat (fun m t ↦ compSubOneFactorialMomentPoly m s t) q) 0 := by
    rw [sgHat_sgCalM_eq hs hq0.ne']
    exact sgDom_mul_nonneg (sgDom_mul_nonneg (sgDom_mul_nonneg (sgDom_C_nonneg (by positivity))
      (sgDom_pow_nonneg sgDom_X 2)) (sgDom_pow_nonneg (sgDom_derivative (sgDom_sgB hq0 hq1)) 2))
      (sgDom_sgM (s - 1) hq0 hq1)
  rw [sgHat_def, show (0 : PowerSeries ℝ) = sgSeries q (fun _ ↦ 0) by ext m; simp,
    sgDom_sgSeries_iff hq0] at hdom
  exact hdom n

/-- Monotonicity of $q \mapsto \mathsf{E}(\nu_n - 1)^{\underline{s}}$ on $[0, 1]$. -/
theorem monotoneOn_compSubOneFactorialMomentPoly (n s : ℕ) :
    MonotoneOn (compSubOneFactorialMomentPoly n s) (Set.Icc 0 1) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · intro a _ b _ _; simp
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (differentiable_compSubOneFactorialMomentPoly n s).continuous.continuousOn
      (differentiable_compSubOneFactorialMomentPoly n s).differentiableOn fun q hq ↦ ?_
    rw [interior_Icc] at hq
    exact deriv_compSubOneFactorialMomentPoly_nonneg n (Nat.one_le_iff_ne_zero.mpr hs0) hq.1 hq.2.le

private lemma one_sub_pow_le_mul (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 - q ^ m ≤ (m : ℝ) * (1 - q) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have : 0 ≤ 1 - q ^ k := sub_nonneg.mpr (pow_le_one₀ hq0 hq1)
    rw [pow_succ']; push_cast; nlinarith

private lemma coeff_rescale_derivative_sgCalM (n s : ℕ) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.coeff n (rescale q (derivative (sgCalM s q))) =
      compSubOneFactorialMomentPoly (n + 1) s q / ((n.factorial : ℝ) * q ^ n.choose 2) := by
  rw [PowerSeries.coeff_rescale, sgCalM_def, derivative_sgSeries hq, coeff_sgSeries]
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hqc : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq
  field_simp [hqn, hfn, hqc]

/-- Difference bound from Section 5.3 (`main.tex:670`):
$\mathsf{E}(\nu_n)^{\underline{s}} - \mathsf{E}(\nu_{n+1} - 1)^{\underline{s}}
\le s (1 - q) n \, \mathsf{E}(\nu_n - 1)^{\underline{s-1}}$. -/
theorem compFactorialMomentPoly_sub_compSubOne_succ_le (n : ℕ) {s : ℕ} (hs : 1 ≤ s)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    compFactorialMomentPoly n s q - compSubOneFactorialMomentPoly (n + 1) s q ≤
      (s : ℝ) * (1 - q) * (n : ℝ) * compSubOneFactorialMomentPoly n (s - 1) q := by
  refine le_on_Icc_of_Ioc
    (f := fun t ↦ compFactorialMomentPoly n s t - compSubOneFactorialMomentPoly (n + 1) s t)
    (g := fun t ↦ (s : ℝ) * (1 - t) * (n : ℝ) * compSubOneFactorialMomentPoly n (s - 1) t)
    ((differentiable_compFactorialMomentPoly n s).continuous.sub
      (differentiable_compSubOneFactorialMomentPoly (n + 1) s).continuous).continuousOn
    (((((continuous_const.sub continuous_id).const_mul (s : ℝ)).mul continuous_const).mul
      (differentiable_compSubOneFactorialMomentPoly n (s - 1)).continuous).continuousOn)
    (fun t ht0 ht1 ↦ ?_) hq0 hq1
  have hrescaleA : rescale t (derivative (sgA t)) = sgA t := by
    ext m; rw [derivative_sgA_eq_rescale_inv ht0.ne', PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
  have hL_eq : sgM s t - rescale t (derivative (sgCalM s t)) =
      sgA t * ((sgB t) ^ s - rescale t ((sgB t) ^ s)) := by
    have hderiv : derivative (sgCalM s t) = derivative (sgA t) * (sgB t) ^ s := by
      rw [derivative_sgCalM_eq_derivative_sgB_mul_sgM s ht0.ne',
        sgM_eq_sgA_mul_sgB_pow s ht0.ne', ← mul_assoc, mul_comm (derivative (sgB t)),
        ← derivative_sgA_eq_sgA_mul_derivative_sgB ht0.ne']
    rw [hderiv, map_mul, hrescaleA, sgM_eq_sgA_mul_sgB_pow s ht0.ne', mul_sub]
  have hdom_B : sgDom (C (1 - t) * X * derivative ((sgB t) ^ s))
      ((sgB t) ^ s - rescale t ((sgB t) ^ s)) := sgDom_iff.mpr fun m ↦ by
    rw [map_sub, PowerSeries.coeff_rescale, mul_assoc, PowerSeries.coeff_C_mul]
    have hBs : 0 ≤ PowerSeries.coeff m ((sgB t) ^ s) := by
      simpa using sgDom_iff.mp (sgDom_pow_nonneg (sgDom_sgB ht0 ht1) s) m
    rcases m with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      have hmul := mul_le_mul_of_nonneg_right (one_sub_pow_le_mul (k + 1) ht0.le ht1) hBs
      push_cast at hmul; linarith
  have hR_eq : sgA t * (C (1 - t) * X * derivative ((sgB t) ^ s)) =
      C ((s : ℝ) * (1 - t)) * (X * derivative (sgCalM (s - 1) t)) := by
    rcases s with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel,
        derivative_sgCalM_eq_derivative_sgB_mul_sgM m ht0.ne', sgM_eq_sgA_mul_sgB_pow m ht0.ne',
        show ((m + 1 : ℕ) : PowerSeries ℝ) = C ((m + 1 : ℕ) : ℝ) from
          (map_natCast C (m + 1)).symm, map_mul]; ring
  have hdom := (sgDom_sgA ht0).mul_left hdom_B
  rw [← hL_eq, hR_eq] at hdom
  have hcoeff := sgDom_iff.mp hdom n
  rw [map_sub, sgM_def, coeff_sgSeries, coeff_rescale_derivative_sgCalM n s ht0.ne',
    sgCalM_def, X_mul_derivative_sgSeries, PowerSeries.coeff_C_mul, coeff_sgSeries,
    ← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at hcoeff
  linarith

/-- Shifted difference bound (`main.tex:674` with sharp factor $n - 1$). -/
theorem compFactorialMomentPoly_pred_le_add_pred {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    compFactorialMomentPoly (n - 1) s q ≤ compSubOneFactorialMomentPoly n s q +
      (s : ℝ) * (1 - q) * ((n - 1 : ℕ) : ℝ) * compSubOneFactorialMomentPoly (n - 1) (s - 1) q := by
  have h := compFactorialMomentPoly_sub_compSubOne_succ_le (n - 1) hs hq0 hq1
  rw [Nat.sub_add_cancel hn] at h; linarith

/-- Shifted difference bound from Section 5.3 (`main.tex:674`) for $n \ge 2$. -/
theorem compFactorialMomentPoly_pred_le_add {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    compFactorialMomentPoly (n - 1) s q ≤ compSubOneFactorialMomentPoly n s q +
      (s : ℝ) * (1 - q) * (n : ℝ) * compSubOneFactorialMomentPoly (n - 1) (s - 1) q := by
  have h1 := compFactorialMomentPoly_pred_le_add_pred (n := n) (by omega) hs hq0 hq1
  have hnonneg := compSubOneFactorialMomentPoly_nonneg (n := n - 1) (by omega) (s - 1) hq0 hq1
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have : (s : ℝ) * (1 - q) * ((n - 1 : ℕ) : ℝ) * compSubOneFactorialMomentPoly (n - 1) (s - 1) q ≤
      (s : ℝ) * (1 - q) * (n : ℝ) * compSubOneFactorialMomentPoly (n - 1) (s - 1) q := by gcongr
  linarith

end Papers.arxiv_1904_01263
