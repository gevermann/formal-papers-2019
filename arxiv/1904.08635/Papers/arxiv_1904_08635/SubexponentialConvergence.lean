module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_08635.KorovkinConvergence
public import Papers.arxiv_1904_08635.LocalApproximation
public import Papers.arxiv_1904_08635.RateAndVoronovskaya

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polynomial/Exponential Growth Convergence and Domain Counterexamples

Resolves the function-space growth and subset nonemptiness discrepancies in Section 4 of
Prashantkumar Patel, *Some Approximation Properties of New Families of Positive Linear Operators*
(`arXiv:1904.08635v1`, *FILOMAT*):

1. **Counterexamples without growth control (Theorem 1 & Theorem 6)**:
   The smooth function `f(t) = exp(exp(t))` satisfies `f, f', f'' ∈ C[0, ∞)`, yet for every
   `n ≥ 1`, `0 ≤ β < 1`, and `x > 0`, the infinite series defining `P_n^{[β]}(f, x)` diverges to
   `+∞` (`not_summable_patelOp_expExp`), falsifying unguarded `C[0, ∞)` convergence in Theorem 1
   (`theorem1_unbounded_growth_counterexample`) and Theorem 6
   (`theorem6_unbounded_growth_counterexample`). Moreover, even for the quartic polynomial
   `f(t) = t^4` at `x = 1`, the squared Peano remainder `r(t; 1)^2` is not quadratically bounded
   (`not_isQuadBounded_peanoRemainder_sq_quartic`), refuting the intermediate proof claim
   `r^2(·, x) ∈ C_{x^2}^*[0, ∞)`.
2. **Sharp relaxed growth theorems (polynomial, subexponential, and exponential growth)**:
   - Every subexponential function (and hence every polynomially bounded function, including all
     polynomials `t^d` of degree `d ≥ 3` excluded from `QuadWeightedSpace`) has an everywhere
     absolutely summable Patel series for all `n ≥ 1`, `0 ≤ β < 1`, and `x ≥ 0`
     (`summable_patelOpIci_of_subexp`, `summable_patelOpIci_of_polyBounded`).
   - By clamping at `R = 64 (b + 1)` and bounding the geometric tail by `4 M (1 / 2)^{n + 1}`,
     both **Theorem 1** (uniform convergence on `[a, b]`) and **Theorem 6** (Voronovskaya second
     order asymptotic formula) hold for all exponentially bounded continuous functions
     `|f(t)| ≤ M exp(A t)`, and in particular for all subexponential and polynomially bounded
     functions (`tendsto_patelOpIci_uniformOn_Icc_of_expBounded`,
     `tendsto_patelOpIci_uniformOn_Icc_of_subexp`,
     `tendsto_patelOpIci_uniformOn_Icc_of_polyBounded`,
     `tendsto_patelOpEval_voronovskaya_of_tendsto_mul_expBounded`,
     `tendsto_patelOpEval_voronovskaya_of_expBounded`,
     `tendsto_patelOpEval_voronovskaya_of_subexp`,
     `tendsto_patelOpEval_voronovskaya_of_polyBounded`), instantiated explicitly on `t^3` and `t^4`.
3. **Counterexample for empty `E = ∅` in Theorem 3**:
   When `E = ∅`, `IsLocallyLipOnIci f ∅ α M` holds vacuously for every `f` and `M` while no closest
   point `x₀ ∈ closure E` exists and the displayed inequality fails
   (`theorem3_empty_set_counterexample`).

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Theorem 1 (Section 4), Theorem 3 (Section 4.1), and Theorem 6 (Section 4.4).

## Formalization notes
- Theorem 1 and Theorem 6 omit growth control on `f ∈ C[0, ∞)` (and the Theorem 6 proof asserts
  `r^2(·, x) ∈ C_{x^2}^*[0, ∞)`); Theorem 3 omits `E ≠ ∅`. See `README.md`
  (`## Formalization Notes`, Notes 6–7).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1904_08635

/-! ### Theorem 3 empty-subset counterexample (`E = ∅`) -/

/-- Formal counterexample showing that Theorem 3 (Section 4.1, lines 465–474) fails when `E = ∅`:
for `f(t) = 10 t`, `α = 1`, and `E = ∅`, `IsLocallyLipOnIci f ∅ 1 M` holds vacuously both for
`M = 0` and for `M = 1 > 0`, whereas at `n = 1`, `β = 1 / 2`, and `x = 0` we have
`|P_1^{[1 / 2]}(f, 0) - f(0)| = 20`, violating the Theorem 3 bound. -/
theorem theorem3_empty_set_counterexample :
    let f : Set.Ici (0 : ℝ) → ℝ := fun t ↦ 10 * (t : ℝ)
    let x₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
    let E : Set (Set.Ici (0 : ℝ)) := ∅
    Continuous f ∧
      IsLocallyLipOnIci f E 1 0 ∧
      IsLocallyLipOnIci f E 1 1 ∧
      |patelOpIci (1 / 2) 1 f x₀ - f x₀| = 20 ∧
      ¬ (|patelOpIci (1 / 2) 1 f x₀ - f x₀| ≤
        (1 : ℝ) * (((1 + (2 + (1 : ℝ)) * (1 / 2 : ℝ) ^ 2) /
          ((1 : ℝ) * (1 - (1 / 2 : ℝ)) ^ 4) *
          ((x₀ : ℝ) * (1 + (x₀ : ℝ)) + 1 / (1 : ℝ))) ^ ((1 : ℝ) / 2) +
          2 * Metric.infDist x₀ E ^ (1 : ℝ))) := by
  dsimp only
  let f : Set.Ici (0 : ℝ) → ℝ := fun t ↦ 10 * (t : ℝ)
  let x₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hlip0 : IsLocallyLipOnIci f ∅ 1 0 := fun _ _ hy ↦ False.elim hy
  have hlip1 : IsLocallyLipOnIci f ∅ 1 1 := fun _ _ hy ↦ False.elim hy
  have heval : patelOpIci (1 / 2) 1 f x₀ = 20 := by
    rw [patelOpIci_eq_patelOpEval]
    have hclamp : patelOpEval (1 / 2) 1 (fun t ↦ f ⟨max t 0, le_max_right t 0⟩) 0 =
        patelOpEval (1 / 2) 1 (fun t ↦ 10 * t) 0 := by
      rw [patelOpEval_def, patelOpEval_def]
      congr 1; ext k; dsimp [f]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) / ((1 : ℕ) : ℝ) :=
        div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg 1)
      rw [max_eq_left hk_nn]
    rw [hclamp, patelOpEval_smul (c := (10 : ℝ)) (f := fun t ↦ t)]
    have hid := patelOpEval_id (n := 1) le_rfl (x := 0) le_rfl
      (β := 1 / 2) (by norm_num) (by norm_num)
    change patelOpEval (1 / 2) 1 (fun t ↦ t) 0 = _ at hid
    rw [hid]
    norm_num
  have habs : |patelOpIci (1 / 2) 1 f x₀ - f x₀| = 20 := by
    rw [heval]; dsimp [f, x₀]; norm_num
  refine ⟨hf_cont, hlip0, hlip1, habs, ?_⟩
  rw [habs, Metric.infDist_empty, Real.rpow_one]
  have hnum : (1 + (2 + (1 : ℝ)) * (1 / 2 : ℝ) ^ 2) /
      ((1 : ℝ) * (1 - (1 / 2 : ℝ)) ^ 4) * ((x₀ : ℝ) * (1 + (x₀ : ℝ)) + 1 / (1 : ℝ)) = 28 := by
    dsimp [x₀]; norm_num
  rw [hnum, ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt 28 ≤ 6 := by
    have h6 : (6 : ℝ) = Real.sqrt 36 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h6]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-! ### Super-exponential counterexamples for Theorem 1 and Theorem 6 -/

/-- Super-exponential smooth test function `t ↦ exp(exp(t))` on `ℝ`. -/
noncomputable def expExpReal (t : ℝ) : ℝ :=
  Real.exp (Real.exp t)

/-- Restriction of `t ↦ exp(exp(t))` to `[0, ∞)`. -/
noncomputable def expExpIci (t : Set.Ici (0 : ℝ)) : ℝ :=
  Real.exp (Real.exp (t : ℝ))

/-- Smoothness (`C^∞`) of `expExpReal` on `ℝ`. -/
theorem contDiff_expExpReal : ContDiff ℝ (⊤ : ℕ∞) expExpReal := by
  unfold expExpReal
  exact Real.contDiff_exp.comp Real.contDiff_exp

/-- Continuity of `expExpIci` on `[0, ∞)`. -/
theorem continuous_expExpIci : Continuous expExpIci := by
  unfold expExpIci
  fun_prop

private lemma succ_factorial_le_pow (m : ℕ) : (m + 1).factorial ≤ (m + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ (j + 1), pow_succ' (j + 2) (j + 1)]
    exact Nat.mul_le_mul_left (j + 2) (ih.trans (Nat.pow_le_pow_left (by omega) (j + 1)))

private lemma nat_factorial_le_pow (k : ℕ) : k.factorial ≤ (max k 1) ^ k := by
  rcases k with _ | m
  · simp
  · rw [Nat.max_eq_left (Nat.succ_pos m)]
    exact succ_factorial_le_pow m

private lemma sq_div_two_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ Real.exp y := by
  have hsum := Real.sum_le_exp_of_nonneg hy 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at hsum
  norm_num [Nat.factorial] at hsum
  linarith

/-- For every `n ≥ 1`, `0 ≤ β < 1`, and `x > 0`, the infinite series defining
`P_n^{[β]}(exp ∘ exp, x)` diverges (`¬ Summable`). -/
theorem not_summable_patelOp_expExp {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hx : 0 < x) :
    ¬ Summable (fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * expExpReal ((k : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let c : ℝ := x / (8 * (n : ℝ) ^ 3 * Real.exp β)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let K₀ : ℕ := max 1 (Nat.ceil (1 / c) + 1)
  have hlower : ∀ k : ℕ, K₀ ≤ k →
      (1 - β) * Real.exp (-((n : ℝ) * x)) ≤
        patelWeight β ((n : ℝ) * x) k * expExpReal ((k : ℝ) / (n : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hck : 1 ≤ c * (k : ℝ) := by
      have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (1 / c) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by dsimp [K₀] at hk; omega : Nat.ceil (1 / c) ≤ k)
      exact (div_le_iff₀' hc_pos).mp (hceil.trans hlt)
    have hfact_le : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
      have hnat := nat_factorial_le_pow k
      rw [Nat.max_eq_left hk1] at hnat
      exact_mod_cast hnat
    have harg_ge : (n : ℝ) * x ≤ (n : ℝ) * x + β * (k : ℝ) :=
      le_add_of_nonneg_right (by positivity)
    have hpow_div :
        ((n : ℝ) * x / (k : ℝ)) ^ k ≤
          ((n : ℝ) * x + β * (k : ℝ)) ^ k / (k.factorial : ℝ) := by
      rw [div_pow]
      have hnum : ((n : ℝ) * x) ^ k ≤ ((n : ℝ) * x + β * (k : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) harg_ge k
      have hden := div_le_div_of_nonneg_left (pow_nonneg (by positivity : 0 ≤ (n : ℝ) * x) k)
        (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfact_le
      exact hden.trans (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg k.factorial))
    have hexp_inner : (k : ℝ) * ((k : ℝ) / (2 * (n : ℝ) ^ 2)) ≤ Real.exp ((k : ℝ) / (n : ℝ)) := by
      have h := sq_div_two_le_exp (div_nonneg hk_pos.le hn_pos.le)
      refine (le_of_eq ?_).trans h
      field_simp [hn_pos.ne']
    have hexp_outer :
        Real.exp ((k : ℝ) / (2 * (n : ℝ) ^ 2)) ^ k ≤ expExpReal ((k : ℝ) / (n : ℝ)) := by
      rw [expExpReal, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hexp_inner
    have hexp_quad :
        (k : ℝ) ^ 2 / (8 * (n : ℝ) ^ 4) ≤ Real.exp ((k : ℝ) / (2 * (n : ℝ) ^ 2)) := by
      have h := sq_div_two_le_exp (by positivity : 0 ≤ (k : ℝ) / (2 * (n : ℝ) ^ 2))
      refine (le_of_eq ?_).trans h
      field_simp [hn_pos.ne']; ring
    have hbase_ge_one :
        1 ≤ ((n : ℝ) * x / (k : ℝ)) * Real.exp (-β) * ((k : ℝ) ^ 2 / (8 * (n : ℝ) ^ 4)) := by
      have heq :
          ((n : ℝ) * x / (k : ℝ)) * Real.exp (-β) * ((k : ℝ) ^ 2 / (8 * (n : ℝ) ^ 4)) =
            c * (k : ℝ) := by
        dsimp [c]
        rw [Real.exp_neg]
        field_simp [hk_pos.ne', hn_pos.ne', (Real.exp_pos β).ne']
      rwa [heq]
    have hprod_ge_one :
        1 ≤ (((n : ℝ) * x + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
          Real.exp (-(β * (k : ℝ))) * expExpReal ((k : ℝ) / (n : ℝ)) := by
      have h1 : 1 ≤ (((n : ℝ) * x / (k : ℝ)) * Real.exp (-β) *
          ((k : ℝ) ^ 2 / (8 * (n : ℝ) ^ 4))) ^ k :=
        one_le_pow₀ hbase_ge_one
      rw [mul_pow, mul_pow] at h1
      have hexp_β : Real.exp (-β) ^ k = Real.exp (-(β * (k : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_β] at h1
      have h2 : ((k : ℝ) ^ 2 / (8 * (n : ℝ) ^ 4)) ^ k ≤ expExpReal ((k : ℝ) / (n : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) hexp_quad k).trans hexp_outer
      refine h1.trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hpow_div (Real.exp_pos _).le)
        h2 (by positivity) (by positivity)
    rw [patelWeight_def, neg_add, Real.exp_add]
    calc
      (1 - β) * Real.exp (-((n : ℝ) * x))
        = ((1 - β) * Real.exp (-((n : ℝ) * x))) * 1 := (mul_one _).symm
      _ ≤ ((1 - β) * Real.exp (-((n : ℝ) * x))) *
            ((((n : ℝ) * x + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
              Real.exp (-(β * (k : ℝ))) * expExpReal ((k : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_ge_one (by positivity)
      _ = (1 - β) * (((n : ℝ) * x + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
            (Real.exp (-((n : ℝ) * x)) * Real.exp (-(β * (k : ℝ)))) *
            expExpReal ((k : ℝ) / (n : ℝ)) := by ring
  intro hs
  have hzero := hs.tendsto_atTop_zero
  let δ : ℝ := (1 - β) * Real.exp (-((n : ℝ) * x))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) δ hδ
  let m : ℕ := max K₀ N
  have hm_dist := hN m (le_max_right _ _)
  have hm_low := hlower m (le_max_left _ _)
  have hm_nn : 0 ≤ patelWeight β ((n : ℝ) * x) m * expExpReal ((m : ℝ) / (n : ℝ)) :=
    hδ.le.trans hm_low
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hm_nn] at hm_dist
  linarith

/-- Formal counterexample to **Theorem 1** (Section 4) without growth
control on `f ∈ C[0, ∞)`: `expExpIci` is continuous on `[0, ∞)`, yet for any sequence `0 ≤ β_n < 1`
with `β_n → 0`, the Patel series diverges at every `x > 0` and `P_{n+1}^{[β_n]}(expExpIci)` fails
to converge uniformly to `expExpIci` on `[1, 2]`. -/
theorem theorem1_unbounded_growth_counterexample {β : ℕ → ℝ}
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (_hβ : Tendsto β atTop (𝓝 0)) :
    Continuous expExpIci ∧
      (∀ (n : ℕ) (x : Set.Ici (0 : ℝ)), 0 < (x : ℝ) →
        ¬ Summable fun k : ℕ ↦
          patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
            expExpIci ⟨(k : ℝ) / ((n + 1 : ℕ) : ℝ),
              div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)⟩) ∧
      ¬ TendstoUniformlyOn (fun n x ↦ patelOpIci (β n) (n + 1) expExpIci x) expExpIci atTop
          {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc 1 2} := by
  have hnot_sum : ∀ (n : ℕ) (x : Set.Ici (0 : ℝ)), 0 < (x : ℝ) →
      ¬ Summable fun k : ℕ ↦
        patelWeight (β n) (((n + 1 : ℕ) : ℝ) * (x : ℝ)) k *
          expExpIci ⟨(k : ℝ) / ((n + 1 : ℕ) : ℝ),
            div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)⟩ :=
    fun n x hx ↦ not_summable_patelOp_expExp (Nat.succ_pos n) (hβ0 n) (hβ1 n) hx
  refine ⟨continuous_expExpIci, hnot_sum, fun hunif ↦ ?_⟩
  let x₁ : Set.Ici (0 : ℝ) := ⟨1, zero_le_one⟩
  have hx₁_mem : x₁ ∈ {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc 1 2} := ⟨le_rfl, by norm_num⟩
  have hpt : Tendsto (fun n ↦ patelOpIci (β n) (n + 1) expExpIci x₁) atTop (𝓝 (expExpIci x₁)) :=
    hunif.tendsto_at hx₁_mem
  have hzero_seq : ∀ n : ℕ, patelOpIci (β n) (n + 1) expExpIci x₁ = 0 := fun n ↦ by
    rw [patelOpIci_def]
    exact tsum_eq_zero_of_not_summable (hnot_sum n x₁ zero_lt_one)
  simp_rw [hzero_seq] at hpt
  have heq : (0 : ℝ) = expExpIci x₁ := tendsto_nhds_unique tendsto_const_nhds hpt
  exact (Real.exp_pos _).ne heq

/-- Formal counterexample to **Theorem 6** (Section 4.4, lines 701–705) without growth control on
`f, f', f'' ∈ C[0, ∞)`: `expExpReal` is `C^∞` on `ℝ`, and even for `β_n = 0` (`n * β_n = 0 → 0`),
at `x = 1 > 0` the series defining `P_{n+1}^{[0]}(expExpIci, 1)` diverges for every `n` and
`n (P_{n+1}^{[0]}(expExpIci, 1) - expExpIci(1))` does not converge to `(1 / 2) f''(1)`. -/
theorem theorem6_unbounded_growth_counterexample :
    let x₁ : Set.Ici (0 : ℝ) := ⟨1, zero_le_one⟩
    ContDiff ℝ (⊤ : ℕ∞) expExpReal ∧
      (∀ n : ℕ, ¬ Summable fun k : ℕ ↦
        patelWeight 0 (((n + 1 : ℕ) : ℝ) * (x₁ : ℝ)) k *
          expExpIci ⟨(k : ℝ) / ((n + 1 : ℕ) : ℝ),
            div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)⟩) ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci 0 (n + 1) expExpIci x₁ - expExpIci x₁))
          atTop (𝓝 (((x₁ : ℝ) / 2) * deriv (deriv expExpReal) 1)) := by
  dsimp only
  let x₁ : Set.Ici (0 : ℝ) := ⟨1, zero_le_one⟩
  have hnot_sum : ∀ n : ℕ, ¬ Summable fun k : ℕ ↦
      patelWeight 0 (((n + 1 : ℕ) : ℝ) * (x₁ : ℝ)) k *
        expExpIci ⟨(k : ℝ) / ((n + 1 : ℕ) : ℝ),
          div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)⟩ :=
    fun n ↦ not_summable_patelOp_expExp (Nat.succ_pos n) le_rfl zero_lt_one zero_lt_one
  refine ⟨contDiff_expExpReal, hnot_sum, fun hlim ↦ ?_⟩
  have hzero_seq : ∀ n : ℕ, patelOpIci 0 (n + 1) expExpIci x₁ = 0 := fun n ↦ by
    rw [patelOpIci_def]
    exact tsum_eq_zero_of_not_summable (hnot_sum n)
  have hlin_seq : (fun n : ℕ ↦ (n : ℝ) * (patelOpIci 0 (n + 1) expExpIci x₁ - expExpIci x₁)) =
      fun n : ℕ ↦ (n : ℝ) * (-expExpIci x₁) := by
    ext n; rw [hzero_seq]; ring
  rw [hlin_seq] at hlim
  let L : ℝ := ((x₁ : ℝ) / 2) * deriv (deriv expExpReal) 1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  have h1 := hN N le_rfl
  have h2 := hN (N + 2) (by omega)
  rw [Real.dist_eq] at h1 h2
  push_cast at h2
  have hpos_val : (1 : ℝ) ≤ expExpIci x₁ := by
    dsimp [expExpIci, x₁]
    exact Real.one_le_exp (Real.exp_pos 1).le
  have hdiff : 2 * expExpIci x₁ ≤
      ((N : ℝ) * -expExpIci x₁ - L) - (((N : ℝ) + 2) * -expExpIci x₁ - L) := by
    linarith
  have htri : ((N : ℝ) * -expExpIci x₁ - L) - (((N : ℝ) + 2) * -expExpIci x₁ - L) ≤
      |(N : ℝ) * -expExpIci x₁ - L| + |((N : ℝ) + 2) * -expExpIci x₁ - L| := by
    linarith [le_abs_self ((N : ℝ) * -expExpIci x₁ - L),
      neg_le_abs (((N : ℝ) + 2) * -expExpIci x₁ - L)]
  linarith

/-- Formal refutation of the intermediate proof claim on line 725 of Theorem 6 (`r^2(·, x) ∈
C_{x^2}^*[0, ∞)`): even for the quartic polynomial `f(t) = t^4` at `x = 1`, the squared Peano
remainder `r(t; 1)^2 = ((t - 1)(t + 3))^2` is not quadratically bounded on `[0, ∞)`. -/
theorem not_isQuadBounded_peanoRemainder_sq_quartic :
    let r : Set.Ici (0 : ℝ) → ℝ := fun t ↦ ((t : ℝ) - 1) * ((t : ℝ) + 3)
    (∀ t : Set.Ici (0 : ℝ),
      (t : ℝ) ^ 4 = 1 + 4 * ((t : ℝ) - 1) + 6 * ((t : ℝ) - 1) ^ 2 +
        r t * ((t : ℝ) - 1) ^ 2) ∧
      Tendsto r (𝓝 ⟨1, zero_le_one⟩) (𝓝 0) ∧
      ¬ ContinuousMap.IsQuadBounded (fun t : Set.Ici (0 : ℝ) ↦ (r t) ^ 2) := by
  dsimp only
  let r : Set.Ici (0 : ℝ) → ℝ := fun t ↦ ((t : ℝ) - 1) * ((t : ℝ) + 3)
  have hid : ∀ t : Set.Ici (0 : ℝ),
      (t : ℝ) ^ 4 = 1 + 4 * ((t : ℝ) - 1) + 6 * ((t : ℝ) - 1) ^ 2 +
        r t * ((t : ℝ) - 1) ^ 2 := fun t ↦ by dsimp [r]; ring
  have hlim : Tendsto r (𝓝 ⟨1, zero_le_one⟩) (𝓝 0) := by
    have hcont : Continuous r := by dsimp [r]; fun_prop
    have hr1 : r ⟨1, zero_le_one⟩ = 0 := by dsimp [r]; ring
    convert hcont.tendsto ⟨1, zero_le_one⟩
    exact hr1.symm
  refine ⟨hid, hlim, fun hquad ↦ ?_⟩
  obtain ⟨C, hC⟩ := (ContinuousMap.isQuadBounded_iff _).mp hquad
  let T : ℝ := max 2 (Real.sqrt (2 * max C 1) + 2)
  have hT_ge2 : (2 : ℝ) ≤ T := le_max_left _ _
  have hT_nn : (0 : ℝ) ≤ T := by linarith
  have hbound := hC ⟨T, hT_nn⟩
  dsimp only at hbound
  rw [abs_of_nonneg (sq_nonneg (r ⟨T, hT_nn⟩))] at hbound
  have hT_gt : Real.sqrt (2 * max C 1) < T - 1 := by
    have hle : Real.sqrt (2 * max C 1) + 2 ≤ T := le_max_right _ _
    linarith
  have hsq_gt : 2 * max C 1 < (T - 1) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hT_gt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have h1T : 1 + T ^ 2 ≤ 2 * (T + 3) ^ 2 := by nlinarith
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have h1 : C * (1 + T ^ 2) ≤ (max C 1) * (2 * (T + 3) ^ 2) := by
    calc
      C * (1 + T ^ 2) ≤ (max C 1) * (1 + T ^ 2) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ ≤ (max C 1) * (2 * (T + 3) ^ 2) :=
        mul_le_mul_of_nonneg_left h1T (by positivity)
  have h2 : (max C 1) * (2 * (T + 3) ^ 2) < ((T - 1) * (T + 3)) ^ 2 := by
    rw [mul_pow]
    have hpos3 : 0 < (T + 3) ^ 2 := by positivity
    nlinarith
  dsimp only [r] at hbound
  exact lt_irrefl _ (lt_of_le_of_lt hbound (lt_of_le_of_lt h1 h2))

/-! ### Summability and convergence under polynomial, subexponential, and exponential growth -/

/-- For every polynomially bounded function `|f(t)| ≤ M (1 + t^m)` on `[0, ∞)`, the series defining
`patelOpIci β n f x` is summable for all `n : ℕ`, `0 ≤ β < 1`, and `x ≥ 0`. -/
theorem summable_patelOpIci_of_polyBounded {β M : ℝ} (n m : ℕ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * (1 + (t : ℝ) ^ m))
    (x : Set.Ici (0 : ℝ)) :
    Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k *
        f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩ := by
  have hα : 0 ≤ (n : ℝ) * (x : ℝ) := mul_nonneg (Nat.cast_nonneg n) x.2
  let M' : ℝ := max M 0
  have hs0 := summable_patelWeight_mul_nat_pow 0 ((n : ℝ) * (x : ℝ)) hα hβ0 hβ1
  have hsm := summable_patelWeight_mul_nat_pow m ((n : ℝ) * (x : ℝ)) hα hβ0 hβ1
  have hdom : Summable fun k : ℕ ↦
      M' * (patelWeight β ((n : ℝ) * (x : ℝ)) k * (k : ℝ) ^ 0 +
        (((n : ℝ) ^ m)⁻¹) * (patelWeight β ((n : ℝ) * (x : ℝ)) k * (k : ℝ) ^ m)) :=
    (hs0.add (hsm.mul_left (((n : ℝ) ^ m)⁻¹))).mul_left M'
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (patelWeight_nonneg hβ0 hβ1.le hα k)]
  have hfk := hf ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩
  have hfk' : |f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩| ≤
      M' * (1 + ((k : ℝ) / (n : ℝ)) ^ m) :=
    hfk.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
  calc
    patelWeight β ((n : ℝ) * (x : ℝ)) k *
        |f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩|
      ≤ patelWeight β ((n : ℝ) * (x : ℝ)) k * (M' * (1 + ((k : ℝ) / (n : ℝ)) ^ m)) :=
        mul_le_mul_of_nonneg_left hfk' (patelWeight_nonneg hβ0 hβ1.le hα k)
    _ = M' * (patelWeight β ((n : ℝ) * (x : ℝ)) k * (k : ℝ) ^ 0 +
          (((n : ℝ) ^ m)⁻¹) * (patelWeight β ((n : ℝ) * (x : ℝ)) k * (k : ℝ) ^ m)) := by
        rw [div_pow, pow_zero, div_eq_mul_inv]; ring

/-- Every polynomially bounded function `|f(t)| ≤ M (1 + t^m)` on `[0, ∞)` is subexponential
(`∀ ε > 0, ∃ C, |f(t)| ≤ C exp(ε t)`). -/
theorem subexp_of_polyBounded {M : ℝ} (m : ℕ) {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * (1 + (t : ℝ) ^ m)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : Set.Ici (0 : ℝ), |f t| ≤ C * Real.exp (ε * (t : ℝ)) := by
  intro ε hε
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  refine ⟨M' * (1 + (m.factorial : ℝ) / ε ^ m), fun t ↦ ?_⟩
  have hεt : 0 ≤ ε * (t : ℝ) := mul_nonneg hε.le t.2
  have hsum := Real.sum_le_exp_of_nonneg hεt (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hterm : (ε * (t : ℝ)) ^ m / (m.factorial : ℝ) ≤ Real.exp (ε * (t : ℝ)) :=
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hεt i) (Nat.cast_nonneg _))
      hmem).trans hsum
  have hpow_le : (t : ℝ) ^ m ≤ ((m.factorial : ℝ) / ε ^ m) * Real.exp (ε * (t : ℝ)) := by
    rw [mul_pow] at hterm
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hterm
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hε m)]
    linarith
  have hone_le : (1 : ℝ) ≤ Real.exp (ε * (t : ℝ)) := Real.one_le_exp hεt
  have h1t : 0 ≤ 1 + (t : ℝ) ^ m := add_nonneg zero_le_one (pow_nonneg t.2 m)
  calc
    |f t| ≤ M' * (1 + (t : ℝ) ^ m) :=
      (hf t).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) h1t)
    _ ≤ M' * (Real.exp (ε * (t : ℝ)) + ((m.factorial : ℝ) / ε ^ m) * Real.exp (ε * (t : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hone_le hpow_le) hM'
    _ = M' * (1 + (m.factorial : ℝ) / ε ^ m) * Real.exp (ε * (t : ℝ)) := by ring

/-- For every subexponential function on `[0, ∞)`, the series defining `patelOpIci β n f x` is
summable for all `n ≥ 1`, `0 ≤ β < 1`, and `x ≥ 0`. -/
theorem summable_patelOpIci_of_subexp {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * Real.exp (ε * (t : ℝ)))
    (x : Set.Ici (0 : ℝ)) :
    Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k *
        f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : 0 ≤ (n : ℝ) * (x : ℝ) := mul_nonneg hn_pos.le x.2
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · obtain ⟨M, hM⟩ := hf 1 zero_lt_one
    let M' : ℝ := max M 0
    have hdom : Summable fun k : ℕ ↦
        (M' * Real.exp (-((n : ℝ) * (x : ℝ)))) *
          ((((n : ℝ) * (x : ℝ) * Real.exp (1 / (n : ℝ))) ^ k) / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial _).mul_left _
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (patelWeight_nonneg le_rfl zero_le_one hα k)]
    have hfk := (hM ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) hn_pos.le⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.exp_pos _).le)
    calc
      patelWeight 0 ((n : ℝ) * (x : ℝ)) k *
          |f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) hn_pos.le⟩|
        ≤ patelWeight 0 ((n : ℝ) * (x : ℝ)) k * (M' * Real.exp (1 * ((k : ℝ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hfk (patelWeight_nonneg le_rfl zero_le_one hα k)
      _ = (M' * Real.exp (-((n : ℝ) * (x : ℝ)))) *
            ((((n : ℝ) * (x : ℝ) * Real.exp (1 / (n : ℝ))) ^ k) / (k.factorial : ℝ)) := by
          rw [patelWeight_def, mul_pow, ← Real.exp_nat_mul]
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          have hexp_eq :
              Real.exp ((k : ℝ) * (1 / (n : ℝ))) = Real.exp ((k : ℝ) / (n : ℝ)) := by
            congr 1; ring
          rw [hexp_eq]; ring
  · have hs_lt1 : β * Real.exp (1 - β) < 1 := beta_mul_exp_one_sub_lt_one hβ0 hβ1
    let s : ℝ := β * Real.exp (1 - β)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    let u : ℝ := (1 - s) / 4
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have h1u_pos : 0 < 1 - u := by dsimp [u]; linarith
    have hexp_u : Real.exp u ≤ (1 - u)⁻¹ := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      rw [← one_div, le_div_iff₀ h1u_pos]
      linarith
    have hs_div : s * (1 - u)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one h1u_pos]
      dsimp [u]; linarith
    let q : ℝ := (1 + s * (1 - u)⁻¹) / 2
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hq_lt1 : q < 1 := by dsimp [q]; linarith
    let ρ : ℝ := q / (Real.exp (1 - β) * (1 - u)⁻¹)
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hβ_lt_ρ : β < ρ := by
      dsimp [ρ, q, s]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    obtain ⟨M, hM⟩ := hf ((n : ℝ) * u) (mul_pos hn_pos hu_pos)
    let M' : ℝ := max M 0
    let α₀ : ℝ := (n : ℝ) * (x : ℝ)
    have hdom : Summable fun k : ℕ ↦
        ((1 - β) * M' * Real.exp (α₀ / ρ - α₀)) * q ^ k :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (patelWeight_nonneg hβ0 hβ1.le hα k)]
    have hfk := (hM ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) hn_pos.le⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.exp_pos _).le)
    have hsum_exp := Real.sum_le_exp_of_nonneg (div_nonneg (by positivity : 0 ≤ α₀ + β * (k : ℝ))
      hρ_pos.le) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hterm : ((α₀ + β * (k : ℝ)) / ρ) ^ k / (k.factorial : ℝ) ≤
        Real.exp ((α₀ + β * (k : ℝ)) / ρ) :=
      (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum_exp
    have hpow_fact : (α₀ + β * (k : ℝ)) ^ k / (k.factorial : ℝ) ≤
        ρ ^ k * Real.exp (α₀ / ρ + (k : ℝ)) := by
      rw [div_pow, div_div] at hterm
      have hmul := (div_le_iff₀ (mul_pos (pow_pos hρ_pos k)
        (Nat.cast_pos.mpr (Nat.factorial_pos k)))).mp hterm
      have h1 : (α₀ + β * (k : ℝ)) ^ k / (k.factorial : ℝ) ≤
          ρ ^ k * Real.exp ((α₀ + β * (k : ℝ)) / ρ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]; linarith
      have hexp_arg : (α₀ + β * (k : ℝ)) / ρ ≤ α₀ / ρ + (k : ℝ) := by
        have hrat : β / ρ ≤ 1 := (div_le_one hρ_pos).mpr hβ_lt_ρ.le
        have hsplit : (α₀ + β * (k : ℝ)) / ρ = α₀ / ρ + (β / ρ) * (k : ℝ) := by ring
        linarith [mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg k)]
      exact h1.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (pow_nonneg hρ_pos.le k))
    have hexp_fk : Real.exp (((n : ℝ) * u) * ((k : ℝ) / (n : ℝ))) ≤ ((1 - u)⁻¹) ^ k := by
      have harg : ((n : ℝ) * u) * ((k : ℝ) / (n : ℝ)) = (k : ℝ) * u := by
        field_simp [hn_pos.ne']
      rw [harg, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos u).le hexp_u k
    have hq_pow : ρ ^ k * Real.exp ((k : ℝ) * (1 - β)) * ((1 - u)⁻¹) ^ k = q ^ k := by
      have hden_pos : 0 < Real.exp (1 - β) * (1 - u)⁻¹ :=
        mul_pos (Real.exp_pos (1 - β)) (inv_pos.mpr h1u_pos)
      have hq_eq : ρ * Real.exp (1 - β) * (1 - u)⁻¹ = q := by
        dsimp [ρ]; rw [mul_assoc, div_mul_cancel₀ q hden_pos.ne']
      rw [← hq_eq, mul_pow, mul_pow, Real.exp_nat_mul]
    rw [patelWeight_def]
    change (1 - β) * ((α₀ + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
        Real.exp (-(α₀ + β * (k : ℝ))) *
        |f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) hn_pos.le⟩| ≤ _
    calc
      (1 - β) * ((α₀ + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
          Real.exp (-(α₀ + β * (k : ℝ))) *
          |f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) hn_pos.le⟩|
        ≤ (1 - β) * (ρ ^ k * Real.exp (α₀ / ρ + (k : ℝ))) *
            (Real.exp (-α₀) * Real.exp (-(β * (k : ℝ)))) *
            (M' * ((1 - u)⁻¹) ^ k) := by
          rw [neg_add, Real.exp_add]
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_fact (sub_nonneg.mpr hβ1.le))
              (by positivity))
            (hfk.trans (mul_le_mul_of_nonneg_left hexp_fk (le_max_right M 0)))
            (abs_nonneg _) (by positivity)
      _ = ((1 - β) * M' * Real.exp (α₀ / ρ - α₀)) *
            (ρ ^ k * Real.exp ((k : ℝ) * (1 - β)) * ((1 - u)⁻¹) ^ k) := by
          have hexp_comb :
              Real.exp (α₀ / ρ + (k : ℝ)) * (Real.exp (-α₀) * Real.exp (-(β * (k : ℝ)))) =
                Real.exp (α₀ / ρ - α₀) * Real.exp ((k : ℝ) * (1 - β)) := by
            rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          calc
            (1 - β) * (ρ ^ k * Real.exp (α₀ / ρ + (k : ℝ))) *
                (Real.exp (-α₀) * Real.exp (-(β * (k : ℝ)))) * (M' * ((1 - u)⁻¹) ^ k)
              = (1 - β) * M' * ρ ^ k * ((1 - u)⁻¹) ^ k *
                  (Real.exp (α₀ / ρ + (k : ℝ)) *
                    (Real.exp (-α₀) * Real.exp (-(β * (k : ℝ))))) := by ring
            _ = (1 - β) * M' * ρ ^ k * ((1 - u)⁻¹) ^ k *
                  (Real.exp (α₀ / ρ - α₀) * Real.exp ((k : ℝ) * (1 - β))) := by rw [hexp_comb]
            _ = ((1 - β) * M' * Real.exp (α₀ / ρ - α₀)) *
                  (ρ ^ k * Real.exp ((k : ℝ) * (1 - β)) * ((1 - u)⁻¹) ^ k) := by ring
      _ = ((1 - β) * M' * Real.exp (α₀ / ρ - α₀)) * q ^ k := by rw [hq_pow]

private noncomputable def clampQuadWeighted {R : ℝ} (hR : 0 ≤ R) {f : Set.Ici (0 : ℝ) → ℝ}
    (hf_cont : Continuous f) : ContinuousMap.QuadWeightedSpace :=
  ⟨⟨fun t ↦ f ⟨min (t : ℝ) R, le_min t.2 hR⟩, by
      refine hf_cont.comp (Continuous.subtype_mk ?_ _)
      exact continuous_subtype_val.min continuous_const⟩, by
    rw [ContinuousMap.isQuadBounded_iff]
    let g : ℝ → ℝ := fun s ↦ f ⟨min (max s 0) R, le_min (le_max_right s 0) hR⟩
    have hg_cont : Continuous g := by
      dsimp [g]
      refine hf_cont.comp (Continuous.subtype_mk ?_ _)
      exact (continuous_id.max continuous_const).min continuous_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) R) hg_cont.continuousOn
    refine ⟨max C 0, fun t ↦ ?_⟩
    have hmem : min (t : ℝ) R ∈ Set.Icc (0 : ℝ) R := ⟨le_min t.2 hR, min_le_right _ _⟩
    have hb := hC (min (t : ℝ) R) hmem
    rw [Real.norm_eq_abs] at hb
    have hgt : g (min (t : ℝ) R) = f ⟨min (t : ℝ) R, le_min t.2 hR⟩ := by
      dsimp [g]
      congr 1
      refine Subtype.ext ?_
      dsimp only
      rw [max_eq_left hmem.1, min_eq_left hmem.2]
    rw [hgt] at hb
    change |f ⟨min (t : ℝ) R, le_min t.2 hR⟩| ≤ (max C 0) * (1 + (t : ℝ) ^ 2)
    calc
      |f ⟨min (t : ℝ) R, le_min t.2 hR⟩| ≤ max C 0 := hb.trans (le_max_left C 0)
      _ = (max C 0) * 1 := (mul_one _).symm
      _ ≤ (max C 0) * (1 + (t : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (t : ℝ)]) (le_max_right C 0)⟩

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma abs_patelOpIci_sub_clamp_le {b R M A β : ℝ} {m : ℕ} (hb : 0 ≤ b)
    (hR_eq : R = 64 * (b + 1)) (hR0 : 0 ≤ R) (hM : 0 ≤ M) (hA : 0 ≤ A) (hm : 1 ≤ m)
    (hAm : A ≤ (m : ℝ)) (hβ0 : 0 ≤ β) (hβ_small : β ≤ 1 / 64)
    {f : Set.Ici (0 : ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_exp : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * Real.exp (A * (t : ℝ)))
    {x : Set.Ici (0 : ℝ)} (hxb : (x : ℝ) ≤ b) :
    |patelOpIci β m f x - patelOpIci β m (clampQuadWeighted hR0 hf_cont) x| ≤
      4 * M * (1 / 2 : ℝ) ^ m := by
  have hβ1 : β < 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : 0 ≤ (m : ℝ) * (x : ℝ) := mul_nonneg hm_pos.le x.2
  let fR : ContinuousMap.QuadWeightedSpace := clampQuadWeighted hR0 hf_cont
  have htail_term : ∀ k : ℕ, m ≤ k → R < (k : ℝ) / (m : ℝ) →
      patelWeight β ((m : ℝ) * (x : ℝ)) k *
        (|f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩| +
          |fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩|) ≤
      2 * M * (1 / 2 : ℝ) ^ k := by
    intro k _ hRk
    have hk_gt : R * (m : ℝ) < (k : ℝ) := (lt_div_iff₀ hm_pos).mp hRk
    have hmx_le : (m : ℝ) * (x : ℝ) ≤ (k : ℝ) / 64 := by
      have h1 : 64 * ((m : ℝ) * (x : ℝ)) ≤ R * (m : ℝ) := by rw [hR_eq]; nlinarith
      linarith
    have harg_le : (m : ℝ) * (x : ℝ) + β * (k : ℝ) ≤ (k : ℝ) / 32 := by
      have hβk : β * (k : ℝ) ≤ (k : ℝ) / 64 := by
        have := mul_le_mul_of_nonneg_right hβ_small (Nat.cast_nonneg k)
        linarith
      linarith
    have hstirl : ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp 1 ^ k := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
      have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
      have h1 := (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
      rwa [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul, mul_one] at h1
    have hw_le : patelWeight β ((m : ℝ) * (x : ℝ)) k ≤ (Real.exp 1 / 32) ^ k := by
      rw [patelWeight_def]
      have h1β_le : 1 - β ≤ 1 := by linarith
      have hexp_le1 : Real.exp (-((m : ℝ) * (x : ℝ) + β * (k : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hpow_le : ((m : ℝ) * (x : ℝ) + β * (k : ℝ)) ^ k / (k.factorial : ℝ) ≤
          (1 / 32 : ℝ) ^ k * Real.exp 1 ^ k := by
        have hp := pow_le_pow_left₀ (by positivity) harg_le k
        calc
          ((m : ℝ) * (x : ℝ) + β * (k : ℝ)) ^ k / (k.factorial : ℝ)
            ≤ ((k : ℝ) / 32) ^ k / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)
          _ = (1 / 32 : ℝ) ^ k * (((k : ℝ) ^ k) / (k.factorial : ℝ)) := by
              rw [div_pow, div_pow, one_pow]; ring
          _ ≤ (1 / 32 : ℝ) ^ k * Real.exp 1 ^ k :=
              mul_le_mul_of_nonneg_left hstirl (by positivity)
      calc
        (1 - β) * (((m : ℝ) * (x : ℝ) + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
            Real.exp (-((m : ℝ) * (x : ℝ) + β * (k : ℝ)))
          ≤ 1 * ((1 / 32 : ℝ) ^ k * Real.exp 1 ^ k) * 1 :=
            mul_le_mul
              (mul_le_mul h1β_le hpow_le (by positivity) zero_le_one)
              hexp_le1 (Real.exp_pos _).le (by positivity)
        _ = (Real.exp 1 / 32) ^ k := by rw [div_pow, div_pow, one_pow]; ring
    have hf_sum_le :
        |f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩| +
          |fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩| ≤
          2 * M * Real.exp 1 ^ k := by
      have hf1 := hf_exp ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩
      have hf2 : |fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩| ≤
          M * Real.exp (A * R) := by
        dsimp [fR, clampQuadWeighted]
        have hmin : min ((k : ℝ) / (m : ℝ)) R = R := min_eq_right hRk.le
        have h := hf_exp ⟨min ((k : ℝ) / (m : ℝ)) R,
          le_min (div_nonneg (Nat.cast_nonneg k) hm_pos.le) hR0⟩
        simpa [hmin] using h
      have hAR : Real.exp (A * R) ≤ Real.exp (A * ((k : ℝ) / (m : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRk.le hA)
      have hAk : Real.exp (A * ((k : ℝ) / (m : ℝ))) ≤ Real.exp 1 ^ k := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hdiv1 : A / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hAm
        have hrew : A * ((k : ℝ) / (m : ℝ)) = (A / (m : ℝ)) * (k : ℝ) := by ring
        rw [hrew, mul_one]
        exact mul_le_of_le_one_left (Nat.cast_nonneg k) hdiv1
      have hM_ak : M * Real.exp (A * R) ≤ M * Real.exp (A * ((k : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hAR hM
      have hboth :
          |f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩| +
            |fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩| ≤
            2 * M * Real.exp (A * ((k : ℝ) / (m : ℝ))) := by linarith
      exact hboth.trans (mul_le_mul_of_nonneg_left hAk (by positivity))
    have hbase_half : (Real.exp 1 / 32) * Real.exp 1 ≤ 1 / 2 := by
      have he4 := exp_one_le_four
      have he_pos := (Real.exp_pos 1).le
      nlinarith
    calc
      patelWeight β ((m : ℝ) * (x : ℝ)) k *
          (|f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩| +
            |fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩|)
        ≤ (Real.exp 1 / 32) ^ k * (2 * M * Real.exp 1 ^ k) :=
          mul_le_mul hw_le hf_sum_le (by positivity) (by positivity)
      _ = 2 * M * ((Real.exp 1 / 32) * Real.exp 1) ^ k := by rw [mul_pow]; ring
      _ ≤ 2 * M * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_half k) (by positivity)
  have hs_fR : Summable fun k : ℕ ↦
      patelWeight β ((m : ℝ) * (x : ℝ)) k *
        fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩ :=
    summable_patelOpIci_of_polyBounded m 2 hβ0 hβ1
      (fun t ↦ fR.abs_apply_le_norm_mul t) x
  have hs_diff : Summable fun k : ℕ ↦
      patelWeight β ((m : ℝ) * (x : ℝ)) k *
        (f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩ -
          fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩) := by
    let K : ℕ := Nat.ceil (R * (m : ℝ)) + m + 1
    rw [← summable_nat_add_iff K]
    have hgeom : Summable fun j : ℕ ↦ 2 * M * (1 / 2 : ℝ) ^ (j + K) :=
      (summable_nat_add_iff K).mpr
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * M))
    refine Summable.of_norm_bounded hgeom fun j ↦ ?_
    let k : ℕ := j + K
    have hkm : m ≤ k := by dsimp [k, K]; omega
    have hRk : R < (k : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_pos]
      have hceil := Nat.le_ceil (R * (m : ℝ))
      have hlt : (Nat.ceil (R * (m : ℝ)) : ℝ) < (k : ℝ) := by
        exact_mod_cast (by dsimp [k, K]; omega : Nat.ceil (R * (m : ℝ)) < j + K)
      exact hceil.trans_lt hlt
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (patelWeight_nonneg hβ0 hβ1.le hα k)]
    have htri := abs_sub
      (f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩)
      (fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩)
    exact (mul_le_mul_of_nonneg_left htri (patelWeight_nonneg hβ0 hβ1.le hα k)).trans
      (htail_term k hkm hRk)
  have hs_f : Summable fun k : ℕ ↦
      patelWeight β ((m : ℝ) * (x : ℝ)) k *
        f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩ := by
    refine (hs_diff.add hs_fR).congr fun k ↦ ?_; ring
  have hsub_tsum : patelOpIci β m f x - patelOpIci β m fR x =
      ∑' k : ℕ, patelWeight β ((m : ℝ) * (x : ℝ)) k *
        (f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩ -
          fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩) := by
    rw [patelOpIci_def, patelOpIci_def, ← Summable.tsum_sub hs_f hs_fR]
    congr 1; ext k; ring
  rw [hsub_tsum]
  have hzero_below : ∀ k : ℕ, k < m →
      patelWeight β ((m : ℝ) * (x : ℝ)) k *
        (f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩ -
          fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩) = 0 := by
    intro k hk
    have hk_le : (k : ℝ) / (m : ℝ) ≤ R := by
      have h1 : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk.le)
      have hR1 : 1 ≤ R := by rw [hR_eq]; linarith
      exact h1.trans hR1
    have hf_eq : fR ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩ =
        f ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg k) hm_pos.le⟩ := by
      dsimp [fR, clampQuadWeighted]
      congr 1
      exact Subtype.ext (min_eq_left hk_le)
    rw [hf_eq, sub_self, mul_zero]
  rw [← hs_diff.sum_add_tsum_nat_add m,
    Finset.sum_eq_zero (fun k hk ↦ hzero_below k (Finset.mem_range.mp hk)), zero_add]
  have hgeom_shift : Summable fun j : ℕ ↦ 2 * M * (1 / 2 : ℝ) ^ (j + m) :=
    (summable_nat_add_iff m).mpr
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * M))
  have hterm_bound : ∀ j : ℕ,
      |patelWeight β ((m : ℝ) * (x : ℝ)) (j + m) *
        (f ⟨((j + m : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le⟩ -
          fR ⟨((j + m : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le⟩)| ≤
        2 * M * (1 / 2 : ℝ) ^ (j + m) := by
    intro j
    by_cases hRk : R < ((j + m : ℕ) : ℝ) / (m : ℝ)
    · rw [abs_mul, abs_of_nonneg (patelWeight_nonneg hβ0 hβ1.le hα (j + m))]
      have htri := abs_sub
        (f ⟨((j + m : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le⟩)
        (fR ⟨((j + m : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le⟩)
      exact (mul_le_mul_of_nonneg_left htri (patelWeight_nonneg hβ0 hβ1.le hα (j + m))).trans
        (htail_term (j + m) (Nat.le_add_left m j) hRk)
    · push Not at hRk
      have hf_eq :
          fR ⟨((j + m : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le⟩ =
            f ⟨((j + m : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le⟩ := by
        dsimp [fR, clampQuadWeighted]
        congr 1
        exact Subtype.ext (min_eq_left hRk)
      rw [hf_eq, sub_self, mul_zero, abs_zero]
      positivity
  have hlim1 := (continuous_abs.tendsto _).comp
    ((summable_nat_add_iff m).mpr hs_diff).hasSum.tendsto_sum_nat
  have hlim2 := hgeom_shift.hasSum.tendsto_sum_nat
  have htsum_le : |∑' j : ℕ, patelWeight β ((m : ℝ) * (x : ℝ)) (j + m) *
      (f ⟨((j + m : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le⟩ -
        fR ⟨((j + m : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hm_pos.le⟩)| ≤
      ∑' j : ℕ, 2 * M * (1 / 2 : ℝ) ^ (j + m) :=
    le_of_tendsto_of_tendsto' hlim1 hlim2 fun N ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_bound j)
  have hgeom_val : (∑' j : ℕ, 2 * M * (1 / 2 : ℝ) ^ (j + m)) = 4 * M * (1 / 2 : ℝ) ^ m := by
    have hs_half := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hrew : (fun j : ℕ ↦ 2 * M * (1 / 2 : ℝ) ^ (j + m)) =
        fun j : ℕ ↦ (2 * M * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ j := by
      ext j; rw [pow_add]; ring
    rw [hrew, Summable.tsum_mul_left _ hs_half,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  exact htsum_le.trans_eq hgeom_val

/-- **Theorem 1 (exponential growth)**: uniform convergence of `P_{n+1}^{[β_n]} f` to
`f` on `[a, b] ⊆ [0, ∞)` for every continuous exponentially bounded function
`|f(t)| ≤ M exp(A t)`. -/
theorem tendsto_patelOpIci_uniformOn_Icc_of_expBounded {a b M A : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0))
    {f : Set.Ici (0 : ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_exp : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * Real.exp (A * (t : ℝ))) :
    TendstoUniformlyOn (fun n x ↦ patelOpIci (β n) (n + 1) f x) f atTop
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} := by
  let M' : ℝ := max M 0
  let A' : ℝ := max A 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hA' : 0 ≤ A' := le_max_right A 0
  have hf_exp' : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M' * Real.exp (A' * (t : ℝ)) := fun t ↦ by
    refine (hf_exp t).trans ?_
    calc
      M * Real.exp (A * (t : ℝ)) ≤ M' * Real.exp (A * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.exp_pos _).le
      _ ≤ M' * Real.exp (A' * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A 0) t.2)) hM'
  have hb : 0 ≤ b := ha.trans hab
  let R : ℝ := 64 * (b + 1)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  let fR : ContinuousMap.QuadWeightedSpace := clampQuadWeighted hR0 hf_cont
  have hunif_fR := Metric.tendstoUniformlyOn_iff.mp
    (tendsto_patelOpIci_uniformOn_Icc ha hab hβ0 hβ1 hβ fR)
  have hβ_ev : ∀ᶠ n : ℕ in atTop, β n ≤ 1 / 64 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hβ) (1 / 64) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ0 n)] at hd
    exact hd.le
  have htail_lim : Tendsto (fun n : ℕ ↦ 4 * M' * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 * M') * (1 / 2 : ℝ) ^ n) atTop (𝓝 ((2 * M') * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 * M')
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [pow_succ]; ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail_ev : ∀ᶠ n : ℕ in atTop, 4 * M' * (1 / 2 : ℝ) ^ (n + 1) < ε / 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  filter_upwards [hunif_fR (ε / 2) (half_pos hε), hβ_ev, htail_ev,
    eventually_ge_atTop (Nat.ceil A')] with n hn_fR hn_β hn_tail hn_A x hx
  have hf_eq : fR x = f x := by
    dsimp [fR, clampQuadWeighted]
    congr 1
    refine Subtype.ext (min_eq_left ?_)
    have : (x : ℝ) ≤ b := hx.2
    dsimp [R]; linarith
  have hA_le : A' ≤ ((n + 1 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil A'
    have hle : (Nat.ceil A' : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ_of_le hn_A)
    exact hceil.trans hle
  have hclamp : |patelOpIci (β n) (n + 1) f x - patelOpIci (β n) (n + 1) fR x| ≤
      4 * M' * (1 / 2 : ℝ) ^ (n + 1) :=
    abs_patelOpIci_sub_clamp_le hb rfl hR0 hM' hA' (Nat.succ_pos n) hA_le (hβ0 n) hn_β
      hf_cont hf_exp' hx.2
  have hd_fR := hn_fR x hx
  rw [hf_eq, Real.dist_eq] at hd_fR
  rw [Real.dist_eq]
  have htri := abs_sub_le (f x) (patelOpIci (β n) (n + 1) fR x) (patelOpIci (β n) (n + 1) f x)
  rw [abs_sub_comm (patelOpIci (β n) (n + 1) fR x) (patelOpIci (β n) (n + 1) f x)] at htri
  linarith

/-- **Theorem 1 (subexponential growth)**: uniform convergence of `P_{n+1}^{[β_n]} f`
to `f` on `[a, b] ⊆ [0, ∞)` for every continuous subexponential function (whose defining series also
converges for all `n ≥ 1` and `0 ≤ β < 1`). -/
theorem tendsto_patelOpIci_uniformOn_Icc_of_subexp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0))
    {f : Set.Ici (0 : ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_subexp : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : Set.Ici (0 : ℝ),
      |f t| ≤ M * Real.exp (ε * (t : ℝ))) :
    TendstoUniformlyOn (fun n x ↦ patelOpIci (β n) (n + 1) f x) f atTop
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} := by
  obtain ⟨M, hM⟩ := hf_subexp 1 zero_lt_one
  exact tendsto_patelOpIci_uniformOn_Icc_of_expBounded ha hab hβ0 hβ1 hβ hf_cont hM

/-- **Theorem 1 (polynomial growth)**: uniform convergence of `P_{n+1}^{[β_n]} f` to
`f` on `[a, b] ⊆ [0, ∞)` for every continuous polynomially bounded function `|f(t)| ≤ M (1 + t^m)`
(covering all polynomials of arbitrary degree `m`). -/
theorem tendsto_patelOpIci_uniformOn_Icc_of_polyBounded {a b M : ℝ} (m : ℕ) (ha : 0 ≤ a)
    (hab : a ≤ b) {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1)
    (hβ : Tendsto β atTop (𝓝 0)) {f : Set.Ici (0 : ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_poly : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * (1 + (t : ℝ) ^ m)) :
    TendstoUniformlyOn (fun n x ↦ patelOpIci (β n) (n + 1) f x) f atTop
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} :=
  tendsto_patelOpIci_uniformOn_Icc_of_subexp ha hab hβ0 hβ1 hβ hf_cont
    (subexp_of_polyBounded m hf_poly)

/-- Concrete non-quadratically-bounded polynomial witness for Theorem 1: `f(t) = t^3` is not in
`QuadWeightedSpace` (`¬ ContinuousMap.IsQuadBounded`), yet `P_{n+1}^{[β_n]}(t^3)` converges
uniformly to `t^3` on every `[a, b] ⊆ [0, ∞)` as `β_n → 0`. -/
theorem tendsto_patelOpIci_cube_uniformOn_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 0)) :
    ¬ ContinuousMap.IsQuadBounded (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 3) ∧
      TendstoUniformlyOn (fun n x ↦ patelOpIci (β n) (n + 1) (fun t ↦ (t : ℝ) ^ 3) x)
        (fun x ↦ (x : ℝ) ^ 3) atTop {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} := by
  refine ⟨fun hquad ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (ContinuousMap.isQuadBounded_iff _).mp hquad
    let T : ℝ := 2 * max C 1 + 1
    have hT_nn : 0 ≤ T := by dsimp [T]; positivity
    have hb := hC ⟨T, hT_nn⟩
    dsimp only at hb
    rw [abs_of_nonneg (pow_nonneg hT_nn 3)] at hb
    have hC_le : C ≤ max C 1 := le_max_left C 1
    have h1 : C * (1 + T ^ 2) ≤ (max C 1) * (1 + T ^ 2) :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    have hT_def : 2 * max C 1 + 1 = T := rfl
    have h1_lt : (max C 1) * (1 + T ^ 2) < T ^ 3 := by
      have hm1 : 1 ≤ max C 1 := le_max_right C 1
      nlinarith [sq_nonneg T]
    exact lt_irrefl _ (lt_of_le_of_lt hb (lt_of_le_of_lt h1 h1_lt))
  · refine tendsto_patelOpIci_uniformOn_Icc_of_polyBounded 3 ha hab hβ0 hβ1 hβ (by fun_prop)
      (M := 1) fun t ↦ ?_
    rw [abs_of_nonneg (pow_nonneg t.2 3)]
    linarith

/-- **Theorem 6 (Section 4.4, general Voronovskaya under exponential growth)**: if `f` is
continuous and satisfies `|f(t)| ≤ M exp(A t)` on `[0, ∞)`, `0 ≤ β_n < 1`, `n * β_n → ℓ`, and `f`
has second-order Peano expansion with derivatives `d₁, d₂` at `x ≥ 0`, then
`lim_{n → ∞} n (P_{n+1}^{[β_n]}(f, x) - f(x)) = ℓ x d₁ + (x / 2) d₂`. -/
theorem tendsto_patelOpEval_voronovskaya_of_tendsto_mul_expBounded {M A : ℝ}
    {f : Set.Ici (0 : ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_exp : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * Real.exp (A * (t : ℝ)))
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1) {ℓ : ℝ}
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 ℓ))
    {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci (β n) (n + 1) f x - f x))
      atTop (𝓝 (ℓ * (x : ℝ) * d₁ + (x : ℝ) / 2 * d₂)) := by
  let M' : ℝ := max M 0
  let A' : ℝ := max A 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hA' : 0 ≤ A' := le_max_right A 0
  have hf_exp' : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M' * Real.exp (A' * (t : ℝ)) := fun t ↦ by
    refine (hf_exp t).trans ?_
    calc
      M * Real.exp (A * (t : ℝ)) ≤ M' * Real.exp (A * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.exp_pos _).le
      _ ≤ M' * Real.exp (A' * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A 0) t.2)) hM'
  let b : ℝ := (x : ℝ) + 1
  have hb : 0 ≤ b := add_nonneg x.2 zero_le_one
  have hxb : (x : ℝ) ≤ b := by dsimp [b]; linarith
  let R : ℝ := 64 * (b + 1)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  let fR : ContinuousMap.QuadWeightedSpace := clampQuadWeighted hR0 hf_cont
  have hx_lt_R : (x : ℝ) < R := by dsimp [R, b]; linarith [x.2]
  have hfR_x : fR x = f x := by
    dsimp [fR, clampQuadWeighted]
    congr 1
    exact Subtype.ext (min_eq_left hx_lt_R.le)
  have hf_fR : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (fR t - fR x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0) := by
    refine hf.congr' ?_
    have hnhds : {t : Set.Ici (0 : ℝ) | (t : ℝ) < R} ∈ 𝓝 x :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hx_lt_R
    filter_upwards [hnhds] with t ht
    have hfR_t : fR t = f t := by
      dsimp [fR, clampQuadWeighted]
      congr 1
      exact Subtype.ext (min_eq_left ht.le)
    rw [hfR_t, hfR_x]
  have hmain := tendsto_patelOpEval_voronovskaya_of_tendsto_mul fR hβ0 hβ1 hnβ hf_fR
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hprod := hinv.mul hnβ
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hβ_ev : ∀ᶠ n : ℕ in atTop, β n ≤ 1 / 64 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hβ_lim) (1 / 64) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ0 n)] at hd
    exact hd.le
  have hrem_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (patelOpIci (β n) (n + 1) f x - patelOpIci (β n) (n + 1) fR x)) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun n : ℕ ↦ (2 * M') * ((n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n))
        atTop (𝓝 ((2 * M') * 0)) :=
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by norm_num)).tendsto_atTop_zero.const_mul (2 * M')
    rw [mul_zero] at hgeom
    refine squeeze_zero_norm' ?_ hgeom
    filter_upwards [hβ_ev, eventually_ge_atTop (Nat.ceil A')] with n hn_β hn_A
    have hA_le : A' ≤ ((n + 1 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil A'
      have hle : (Nat.ceil A' : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_succ_of_le hn_A)
      exact hceil.trans hle
    have hclamp : |patelOpIci (β n) (n + 1) f x - patelOpIci (β n) (n + 1) fR x| ≤
        4 * M' * (1 / 2 : ℝ) ^ (n + 1) :=
      abs_patelOpIci_sub_clamp_le hb rfl hR0 hM' hA' (Nat.succ_pos n) hA_le (hβ0 n) hn_β
        hf_cont hf_exp' hxb
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      (n : ℝ) * |patelOpIci (β n) (n + 1) f x - patelOpIci (β n) (n + 1) fR x|
        ≤ (n : ℝ) * (4 * M' * (1 / 2 : ℝ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hclamp (Nat.cast_nonneg n)
      _ = (2 * M') * ((n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) := by
          rw [pow_succ, pow_one]; ring
  have hsum := hmain.add hrem_lim
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [hfR_x]; ring

/-- **Theorem 6 (Section 4.4, classical Voronovskaya under exponential growth)**: when
`0 ≤ β_n < 1`, `n * β_n → 0`, and `|f(t)| ≤ M exp(A t)`,
`lim_{n → ∞} n (P_{n+1}^{[β_n]}(f, x) - f(x)) = (x / 2) d₂`. -/
theorem tendsto_patelOpEval_voronovskaya_of_expBounded {M A : ℝ}
    {f : Set.Ici (0 : ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_exp : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * Real.exp (A * (t : ℝ)))
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1)
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 0))
    {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci (β n) (n + 1) f x - f x))
      atTop (𝓝 ((x : ℝ) / 2 * d₂)) := by
  simpa using tendsto_patelOpEval_voronovskaya_of_tendsto_mul_expBounded
    hf_cont hf_exp hβ0 hβ1 hnβ hf

/-- **Theorem 6 (Section 4.4, Voronovskaya under subexponential growth)**: holds for every
continuous subexponential function on `[0, ∞)` (whose Patel series converges for all `n ≥ 1` and
`0 ≤ β < 1`). -/
theorem tendsto_patelOpEval_voronovskaya_of_subexp {f : Set.Ici (0 : ℝ) → ℝ}
    (hf_cont : Continuous f)
    (hf_subexp : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : Set.Ici (0 : ℝ),
      |f t| ≤ M * Real.exp (ε * (t : ℝ)))
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1)
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 0))
    {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci (β n) (n + 1) f x - f x))
      atTop (𝓝 ((x : ℝ) / 2 * d₂)) := by
  obtain ⟨M, hM⟩ := hf_subexp 1 zero_lt_one
  exact tendsto_patelOpEval_voronovskaya_of_expBounded hf_cont hM hβ0 hβ1 hnβ hf

/-- **Theorem 6 (Section 4.4, Voronovskaya under polynomial growth)**: holds for every continuous
polynomially bounded function `|f(t)| ≤ M (1 + t^m)` on `[0, ∞)` (covering polynomials of arbitrary
degree `m`, such as `t^3` and `t^4`). -/
theorem tendsto_patelOpEval_voronovskaya_of_polyBounded {M : ℝ} (m : ℕ)
    {f : Set.Ici (0 : ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_poly : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * (1 + (t : ℝ) ^ m))
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n < 1)
    (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 0))
    {x : Set.Ici (0 : ℝ)} {d₁ d₂ : ℝ}
    (hf : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (patelOpIci (β n) (n + 1) f x - f x))
      atTop (𝓝 ((x : ℝ) / 2 * d₂)) :=
  tendsto_patelOpEval_voronovskaya_of_subexp hf_cont (subexp_of_polyBounded m hf_poly)
    hβ0 hβ1 hnβ hf

/-- Concrete quartic polynomial witness for Theorem 6: for `f(t) = t^4` (whose Peano remainder
squared is not in `C_{x^2}^*[0, ∞)`), `lim_{n → ∞} n (P_{n+1}^{[β_n]}(t^4, x) - x^4) = 6 x^3`
whenever `0 ≤ β_n < 1` and `n * β_n → 0`. -/
theorem tendsto_patelOpEval_voronovskaya_pow_four {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n)
    (hβ1 : ∀ n, β n < 1) (hnβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 0))
    (x : Set.Ici (0 : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (patelOpIci (β n) (n + 1) (fun t ↦ (t : ℝ) ^ 4) x - (x : ℝ) ^ 4))
      atTop (𝓝 (6 * (x : ℝ) ^ 3)) := by
  have hf_peano : Tendsto (fun t : Set.Ici (0 : ℝ) ↦
      if (t : ℝ) = x then 0
      else ((t : ℝ) ^ 4 - (x : ℝ) ^ 4 - (4 * (x : ℝ) ^ 3) * ((t : ℝ) - x) -
        (12 * (x : ℝ) ^ 2) / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2) (𝓝 x) (𝓝 0) := by
    let g : Set.Ici (0 : ℝ) → ℝ := fun t ↦
      4 * (x : ℝ) * ((t : ℝ) - x) + ((t : ℝ) - x) ^ 2
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg_x : g x = 0 := by dsimp [g]; ring
    have hg_lim : Tendsto g (𝓝 x) (𝓝 0) := by
      convert hg_cont.tendsto x
      exact hg_x.symm
    refine hg_lim.congr fun t ↦ ?_
    by_cases htx : (t : ℝ) = x
    · simp [g, htx]
    · simp only [htx, ↓reduceIte, g]
      have hne : ((t : ℝ) - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr htx)
      field_simp [hne]; ring
  have h := tendsto_patelOpEval_voronovskaya_of_polyBounded 4 (by fun_prop)
    (M := 1) (fun t ↦ by rw [abs_of_nonneg (pow_nonneg t.2 4)]; linarith)
    hβ0 hβ1 hnβ hf_peano
  rwa [show (x : ℝ) / 2 * (12 * (x : ℝ) ^ 2) = 6 * (x : ℝ) ^ 3 by ring] at h

end Papers.arxiv_1904_08635
