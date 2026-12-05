module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Radu Miculescu, Alexandru Mihail, and
Silviu-Aurelian Urziceanu, "A new algorithm that generates the image of the attractor of a
generalized iterated function system", arXiv:1905.09725 (v1), https://arxiv.org/abs/1905.09725v1.
Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Complexity Analysis of Deterministic and Grid Algorithms for GIFSs

This module formalizes the complexity analysis and constrained step-error optimization for
generalized iterated function systems (GIFSs) of order `p` on `[0, D]^M` from Sections IV and V
of Radu Miculescu, Alexandru Mihail, and Silviu-Aurelian Urziceanu, *A new algorithm that
generates the image of the attractor of a generalized iterated function system*
(`arXiv:1905.09725v1`).

## Main declarations

* **Deterministic recurrence and complexity**:
  `Papers.arxiv_1905_09725.detRecurrence_bound`, `Papers.arxiv_1905_09725.rpow_log_inv_eq`,
  `Papers.arxiv_1905_09725.complexityDet`,
  `Papers.arxiv_1905_09725.complexityDet_def`, `Papers.arxiv_1905_09725.complexityDet_pos`.
* **Grid discretization error recurrence and constrained step-error optimization**:
  `Papers.arxiv_1905_09725.gridCostObjective`, `Papers.arxiv_1905_09725.gridCostObjective_def`,
  `Papers.arxiv_1905_09725.gridConstraintLHS`, `Papers.arxiv_1905_09725.gridConstraintLHS_def`,
  `Papers.arxiv_1905_09725.gridErrorRecurrence_le_gridConstraintLHS`,
  `Papers.arxiv_1905_09725.optStepScale`, `Papers.arxiv_1905_09725.optStepScale_def`,
  `Papers.arxiv_1905_09725.optStepScale_pos`,
  `Papers.arxiv_1905_09725.optStepError`, `Papers.arxiv_1905_09725.optStepError_def`,
  `Papers.arxiv_1905_09725.optStepError_pos`,
  `Papers.arxiv_1905_09725.gridConstraintLHS_optStepError`,
  `Papers.arxiv_1905_09725.gridCostObjective_optStepError`,
  `Papers.arxiv_1905_09725.gridCostObjective_optStepError_le`.
* **Step-count minimization and grid complexity**:
  `Papers.arxiv_1905_09725.stepCountObjective`, `Papers.arxiv_1905_09725.stepCountObjective_def`,
  `Papers.arxiv_1905_09725.hasDerivAt_stepCountObjective`,
  `Papers.arxiv_1905_09725.tendsto_stepCountObjective_atTop`,
  `Papers.arxiv_1905_09725.tendsto_stepCountObjective_nhdsGT`,
  `Papers.arxiv_1905_09725.rpow_add_one_gt_self`,
  `Papers.arxiv_1905_09725.stepCountObjective_min_val`,
  `Papers.arxiv_1905_09725.stepCountObjective_min_lt`,
  `Papers.arxiv_1905_09725.stepCountObjective_min_le`, `Papers.arxiv_1905_09725.complexityGrid`,
  `Papers.arxiv_1905_09725.complexityGrid_def`, `Papers.arxiv_1905_09725.complexityGrid_pos`,
  `Papers.arxiv_1905_09725.minGridObjective`, `Papers.arxiv_1905_09725.minGridObjective_def`,
  `Papers.arxiv_1905_09725.stepCountObjective_eq_minGridObjective`,
  `Papers.arxiv_1905_09725.tendsto_minGridObjective_div_complexityGrid`.
* **Constructive integer rounding of step counts and grid subdivisions**:
  `Papers.arxiv_1905_09725.optIntSteps`, `Papers.arxiv_1905_09725.optIntSteps_def`,
  `Papers.arxiv_1905_09725.optIntSteps_pos`,
  `Papers.arxiv_1905_09725.optIntSubdiv`, `Papers.arxiv_1905_09725.optIntSubdiv_def`,
  `Papers.arxiv_1905_09725.optIntSubdiv_pos`,
  `Papers.arxiv_1905_09725.feasibility_optIntSteps`,
  `Papers.arxiv_1905_09725.gridConstraintLHS_optIntSubdiv_lt`.
* **Asymptotic efficiency comparisons and classical IFS (`p = 1`) comparison**:
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero_of_two_le_L`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero_of_two_le_seed`,
  `Papers.arxiv_1905_09725.complexityDet_one_one`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero_atTop`,
  `Papers.arxiv_1905_09725.not_tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero`,
  `Papers.arxiv_1905_09725.complexityIFS`, `Papers.arxiv_1905_09725.complexityIFS_def`,
  `Papers.arxiv_1905_09725.complexityIFS_pos`,
  `Papers.arxiv_1905_09725.ifsRecurrence_bound`,
  `Papers.arxiv_1905_09725.rpow_log_inv_eq_complexityIFS`,
  `Papers.arxiv_1905_09725.tendsto_inv_log_inv_nhdsLT_one`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one_of_two_le_L`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one_of_two_le_seed`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one_atTop`,
  `Papers.arxiv_1905_09725.not_tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one`.

## Source correspondence

* **Section IV.A** (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 366–400):
  eq. (1) (`Papers.arxiv_1905_09725.detRecurrence_bound`), change-of-base identity
  (`Papers.arxiv_1905_09725.rpow_log_inv_eq`),
  and deterministic complexity function `𝒞_c` (`Papers.arxiv_1905_09725.complexityDet`).
* **Section IV.B** (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 404–601):
  cumulative error propagation (`Papers.arxiv_1905_09725.gridErrorRecurrence_le_gridConstraintLHS`),
  objective
  `f` (`Papers.arxiv_1905_09725.gridCostObjective`) and affine constraint
  (`Papers.arxiv_1905_09725.gridConstraintLHS`),
  eq. (1) (`Papers.arxiv_1905_09725.optStepError`), eq. (2)
  (`Papers.arxiv_1905_09725.optStepScale`), eq. (3)
  (`Papers.arxiv_1905_09725.gridCostObjective_optStepError`), global constrained optimality on the
  positive
  orthant (`Papers.arxiv_1905_09725.gridCostObjective_optStepError_le`), auxiliary function `h` on
  `(a, ∞)`
  (`Papers.arxiv_1905_09725.stepCountObjective`,
  `Papers.arxiv_1905_09725.hasDerivAt_stepCountObjective`,
  `Papers.arxiv_1905_09725.tendsto_stepCountObjective_atTop`,
  `Papers.arxiv_1905_09725.tendsto_stepCountObjective_nhdsGT`,
  `Papers.arxiv_1905_09725.stepCountObjective_min_val`,
  `Papers.arxiv_1905_09725.stepCountObjective_min_le`), grid complexity
  `𝒞_g` (`Papers.arxiv_1905_09725.complexityGrid`, `Papers.arxiv_1905_09725.minGridObjective`,
  `Papers.arxiv_1905_09725.tendsto_minGridObjective_div_complexityGrid`), and integer rounding
  parameters `N` and
  `n_k` (`Papers.arxiv_1905_09725.optIntSteps`, `Papers.arxiv_1905_09725.optIntSubdiv`,
  `Papers.arxiv_1905_09725.feasibility_optIntSteps`,
  `Papers.arxiv_1905_09725.gridConstraintLHS_optIntSubdiv_lt`).
* **Section V** (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 609–674):
  Remark 5.1 (`Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero` and
  corollaries) and
  Remark 5.3 (`Papers.arxiv_1905_09725.complexityIFS`,
  `Papers.arxiv_1905_09725.ifsRecurrence_bound`,
  `Papers.arxiv_1905_09725.rpow_log_inv_eq_complexityIFS`,
  `Papers.arxiv_1905_09725.tendsto_inv_log_inv_nhdsLT_one`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one` and corollaries).

## Formalization Notes

* **Section V, Remarks 5.1 and 5.3 (`arXiv:1905.09725v1`, lines 609–619 and 671–673)**:
  The standing setup in Section III (`arXiv:1905.09725v1`, lines 243–248 and 281) permits a single
  constitutive contraction `L = 1` and a singleton initial compact set `K_0` (`x_0 = |K_0| = 1`).
  When `L = 1` and `x_0 = 1`, the base `x_0 L^{1 / (p - 1)}` equals `1`, so `𝒞_c(ε) = 1`
  identically (`Papers.arxiv_1905_09725.complexityDet_one_one`), while `𝒞_g(ε) → +∞` both as `ε →
  0⁺`
  (`Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero_atTop`,
  `Papers.arxiv_1905_09725.not_tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero`) and as
  `C → 1⁻`
  (`Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one_atTop`,
  `Papers.arxiv_1905_09725.not_tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one`). The
  claimed zero
  limits hold under the sharp non-degeneracy hypothesis `1 < x_0 L^{1 / (p - 1)}`
  (`Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one`), and in particular
  whenever
  `L ≥ 2` and `x_0 ≥ 1` or `x_0 ≥ 2` and `L ≥ 1`.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_1905_09725

/-! ### Deterministic recurrence and complexity -/

/-- Upper bound for a superlinear point-count recurrence `x_{k + 1} ≤ L x_k^p` of order `p ≥ 2`
with branching factor `L > 0`: for every `k`,
`x_k ≤ L^{-1 / (p - 1)} (x_0 L^{1 / (p - 1)})^{p^k}`. -/
theorem detRecurrence_bound {L p : ℕ} (hL : 0 < L) (hp : 2 ≤ p) {x : ℕ → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hstep : ∀ k, x (k + 1) ≤ (L : ℝ) * (x k) ^ p) (k : ℕ) :
    x k ≤ (1 / (L : ℝ) ^ (1 / ((p : ℝ) - 1))) *
      (x 0 * (L : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ (p ^ k) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set r : ℝ := 1 / ((p : ℝ) - 1)
  set A : ℝ := (L : ℝ) ^ r
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hL_pos r
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have hp_cast : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
    linarith
  have hLA : (L : ℝ) * (1 / A) ^ p = 1 / A := by
    have hAp : A ^ p = (L : ℝ) * A := by
      calc
        A ^ p = ((L : ℝ) ^ r) ^ (p : ℝ) := (Real.rpow_natCast A p).symm
        _ = (L : ℝ) ^ (r * (p : ℝ)) := (Real.rpow_mul hL_pos.le r (p : ℝ)).symm
        _ = (L : ℝ) ^ (1 + r) := by
          congr 1
          dsimp [r]
          field_simp [hp1_ne]
          ring
        _ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ r := Real.rpow_add hL_pos 1 r
        _ = (L : ℝ) * A := by rw [Real.rpow_one]
    rw [one_div_pow, mul_one_div, div_eq_div_iff (pow_ne_zero p hA_pos.ne') hA_pos.ne']
    linear_combination -hAp
  induction k with
  | zero =>
    have h0 : (1 / A) * (x 0 * A) = x 0 := by field_simp [hA_pos.ne']
    rw [pow_zero, pow_one, h0]
  | succ k ih =>
    have hpow : (x k) ^ p ≤ ((1 / A) * (x 0 * A) ^ (p ^ k)) ^ p :=
      pow_le_pow_left₀ (hx0 k) ih p
    calc
      x (k + 1) ≤ (L : ℝ) * (x k) ^ p := hstep k
      _ ≤ (L : ℝ) * ((1 / A) * (x 0 * A) ^ (p ^ k)) ^ p :=
        mul_le_mul_of_nonneg_left hpow hL_pos.le
      _ = ((L : ℝ) * (1 / A) ^ p) * ((x 0 * A) ^ (p ^ k)) ^ p := by ring
      _ = (1 / A) * (x 0 * A) ^ (p ^ (k + 1)) := by
        rw [hLA, ← pow_mul, ← pow_succ]

/-- Logarithmic exponent symmetry `p^{\log(1 / ε) / \log(1 / C)} = (1 / ε)^{\log p / \log(1 / C)}`
for `p > 0`, `0 < C < 1`, and `ε > 0`. -/
theorem rpow_log_inv_eq {p C ε : ℝ} (hp : 0 < p) (hC0 : 0 < C) (hC1 : C < 1) (hε : 0 < ε) :
    p ^ (Real.log (1 / ε) / Real.log (1 / C)) =
      (1 / ε) ^ (Real.log p / Real.log (1 / C)) := by
  have hlogC : Real.log (1 / C) ≠ 0 := (Real.log_pos (one_lt_one_div hC0 hC1)).ne'
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos (one_div_pos.mpr hε),
    ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  exact (div_eq_div_iff hlogC hlogC).mpr (by ring)

/-- Complexity function `(x_0 L^{1 / (p - 1)})^{(1 / ε)^{\log p / \log(1 / C)}}` describing the
point-count growth of the deterministic algorithm for a GIFS of order `p` with `L` maps,
contraction constant `C`, and initial seed cardinality `x_0`. -/
@[expose]
noncomputable def complexityDet (x₀ : ℝ) (L p : ℕ) (C ε : ℝ) : ℝ :=
  (x₀ * (L : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ ((1 / ε) ^ (Real.log p / Real.log (1 / C)))

theorem complexityDet_def (x₀ : ℝ) (L p : ℕ) (C ε : ℝ) :
    complexityDet x₀ L p C ε =
      (x₀ * (L : ℝ) ^ (1 / ((p : ℝ) - 1))) ^
        ((1 / ε) ^ (Real.log p / Real.log (1 / C))) :=
  rfl

/-- `complexityDet x₀ L p C ε` is strictly positive whenever `x₀ > 0` and `L > 0`. -/
theorem complexityDet_pos {x₀ : ℝ} {L : ℕ} (hx₀ : 0 < x₀) (hL : 0 < L) (p : ℕ) (C ε : ℝ) :
    0 < complexityDet x₀ L p C ε := by
  unfold complexityDet
  exact Real.rpow_pos_of_pos
    (mul_pos hx₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hL) _)) _

/-! ### Constrained grid step-error optimization -/

/-- Normalized cumulative grid point-count objective `∑_{k = 1}^N (1 / ε_k)^β` over `N` steps. -/
@[expose]
noncomputable def gridCostObjective (β : ℝ) (N : ℕ) (εs : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (1 / εs k) ^ β

theorem gridCostObjective_def (β : ℝ) (N : ℕ) (εs : ℕ → ℝ) :
    gridCostObjective β N εs = ∑ k ∈ Finset.Icc 1 N, (1 / εs k) ^ β :=
  rfl

@[simp, grind =]
theorem gridCostObjective_zero (β : ℝ) (εs : ℕ → ℝ) :
    gridCostObjective β 0 εs = 0 := by
  simp [gridCostObjective]

/-- Cumulative Hausdorff error upper bound `(∑_{k = 1}^N C^{N - k} ε_k) + C^N D √M` after `N`
steps of the grid algorithm on `[0, D]^M` with contraction factor `C` and step discretization
tolerances `ε_k`. -/
@[expose]
noncomputable def gridConstraintLHS (C D : ℝ) (M N : ℕ) (εs : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 N, C ^ (N - k) * εs k) + C ^ N * (D * Real.sqrt M)

theorem gridConstraintLHS_def (C D : ℝ) (M N : ℕ) (εs : ℕ → ℝ) :
    gridConstraintLHS C D M N εs =
      (∑ k ∈ Finset.Icc 1 N, C ^ (N - k) * εs k) + C ^ N * (D * Real.sqrt M) :=
  rfl

@[simp, grind =]
theorem gridConstraintLHS_zero (C D : ℝ) (M : ℕ) (εs : ℕ → ℝ) :
    gridConstraintLHS C D M 0 εs = D * Real.sqrt M := by
  simp [gridConstraintLHS]

/-- Telescoping bound for any sequence `e` satisfying the initial diameter bound `e 0 ≤ D √M` and
the one-step contraction-discretization inequality `e k ≤ ε_k + C e_{k - 1}` for `1 ≤ k ≤ N`:
after `N` steps, `e N ≤ gridConstraintLHS C D M N εs`. -/
theorem gridErrorRecurrence_le_gridConstraintLHS {C D : ℝ} (hC0 : 0 ≤ C) (M N : ℕ)
    {e εs : ℕ → ℝ} (he0 : e 0 ≤ D * Real.sqrt M)
    (hstep : ∀ k ∈ Finset.Icc 1 N, e k ≤ εs k + C * e (k - 1)) :
    e N ≤ gridConstraintLHS C D M N εs := by
  induction N with
  | zero =>
    simpa [gridConstraintLHS] using he0
  | succ n ih =>
    have hstep_sub : ∀ k ∈ Finset.Icc 1 n, e k ≤ εs k + C * e (k - 1) := fun k hk ↦
      hstep k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
    have htop : e (n + 1) ≤ εs (n + 1) + C * e n := by
      simpa using hstep (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hrec : gridConstraintLHS C D M (n + 1) εs =
        εs (n + 1) + C * gridConstraintLHS C D M n εs := by
      unfold gridConstraintLHS
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.sub_self, pow_zero, one_mul,
        mul_add, Finset.mul_sum]
      have hsum :
          ∑ x ∈ Finset.Icc 1 n, C ^ (n + 1 - x) * εs x =
            ∑ x ∈ Finset.Icc 1 n, C * (C ^ (n - x) * εs x) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hsum, pow_succ]
      ring
    rw [hrec]
    linarith [mul_le_mul_of_nonneg_left (ih hstep_sub) hC0]

/-- Optimal step-error scale factor
`k_N = ((1 - C^{pM / (pM + 1)}) / (C^{-(pM / (pM + 1)) N} - 1)) (ε / C^N - D √M)`
from Lagrange-multiplier minimization of `gridCostObjective` subject to `gridConstraintLHS = ε`. -/
@[expose]
noncomputable def optStepScale (C D : ℝ) (M p N : ℕ) (ε : ℝ) : ℝ :=
  ((1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) /
    (C ^ (-((p * M : ℝ) / ((p * M : ℝ) + 1)) * (N : ℝ)) - 1)) *
    (ε / C ^ N - D * Real.sqrt M)

theorem optStepScale_def (C D : ℝ) (M p N : ℕ) (ε : ℝ) :
    optStepScale C D M p N ε =
      ((1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) /
        (C ^ (-((p * M : ℝ) / ((p * M : ℝ) + 1)) * (N : ℝ)) - 1)) *
        (ε / C ^ N - D * Real.sqrt M) :=
  rfl

/-- Optimal step discretization tolerance `ε_k^0 = k_N C^{k / (pM + 1)}` at step `k`. -/
@[expose]
noncomputable def optStepError (C D : ℝ) (M p N : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  optStepScale C D M p N ε * C ^ ((k : ℝ) / ((p * M : ℝ) + 1))

theorem optStepError_def (C D : ℝ) (M p N : ℕ) (ε : ℝ) (k : ℕ) :
    optStepError C D M p N ε k =
      optStepScale C D M p N ε * C ^ ((k : ℝ) / ((p * M : ℝ) + 1)) :=
  rfl

private lemma sum_Icc_one_pow {r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, r ^ k = r * (r ^ N - 1) / (r - 1) := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, pow_succ]
    field_simp [hsub]
    ring

private lemma geom_sum_rpow_neg_div {C β : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hβ : 0 < β) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (C ^ (-(β / (β + 1)))) ^ k =
      (C ^ (-(β / (β + 1)) * (N : ℝ)) - 1) / (1 - C ^ (β / (β + 1))) := by
  set α : ℝ := β / (β + 1)
  have hα_pos : 0 < α := div_pos hβ (by linarith)
  have hCα_pos : 0 < C ^ α := Real.rpow_pos_of_pos hC0 α
  have hCα_lt : C ^ α < 1 := Real.rpow_lt_one hC0.le hC1 hα_pos
  set r : ℝ := C ^ (-α)
  have hr_gt : 1 < r := by
    dsimp [r]
    rw [Real.rpow_neg hC0.le]
    exact one_lt_inv₀ hCα_pos |>.mpr hCα_lt
  rw [sum_Icc_one_pow hr_gt.ne' N]
  have hrN : r ^ N = C ^ (-α * (N : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC0.le]
  have hr_rel : r - 1 = r * (1 - C ^ α) := by
    dsimp [r]
    rw [mul_sub, mul_one, ← Real.rpow_add hC0, neg_add_cancel, Real.rpow_zero]
  have hr_ne : r ≠ 0 := (zero_lt_one.trans hr_gt).ne'
  have hK1_ne : 1 - C ^ α ≠ 0 := (sub_pos.mpr hCα_lt).ne'
  rw [hrN, hr_rel]
  field_simp [hr_ne, hK1_ne]

private lemma rpow_neg_ratio_bounds {C : ℝ} {M p N : ℕ} (hC0 : 0 < C) (hC1 : C < 1)
    (hp : 0 < p) (hM : 0 < M) (hN : 0 < N) :
    0 < 1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1)) ∧
      0 < C ^ (-((p * M : ℝ) / ((p * M : ℝ) + 1)) * (N : ℝ)) - 1 := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  set α : ℝ := (p * M : ℝ) / ((p * M : ℝ) + 1)
  have hα : 0 < α := div_pos hβ (by linarith)
  have h1 : 0 < 1 - C ^ α := sub_pos.mpr (Real.rpow_lt_one hC0.le hC1 hα)
  have hαN : 0 < α * (N : ℝ) := mul_pos hα (Nat.cast_pos.mpr hN)
  have hCαN_pos : 0 < C ^ (α * (N : ℝ)) := Real.rpow_pos_of_pos hC0 _
  have hCαN_lt : C ^ (α * (N : ℝ)) < 1 := Real.rpow_lt_one hC0.le hC1 hαN
  have h2 : 0 < C ^ (-α * (N : ℝ)) - 1 := by
    rw [neg_mul, Real.rpow_neg hC0.le, sub_pos]
    exact (one_lt_inv₀ hCαN_pos).mpr hCαN_lt
  exact ⟨h1, h2⟩

/-- Under `0 < C < 1`, `p > 0`, `M > 0`, `N > 0`, and strict feasibility `ε / C^N - D √M > 0`,
the optimal step-error scale `optStepScale C D M p N ε` is strictly positive. -/
theorem optStepScale_pos {C D : ℝ} {M p N : ℕ} {ε : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hp : 0 < p) (hM : 0 < M) (hN : 0 < N)
    (hfeas : 0 < ε / C ^ N - D * Real.sqrt M) :
    0 < optStepScale C D M p N ε := by
  obtain ⟨h1, h2⟩ := rpow_neg_ratio_bounds hC0 hC1 hp hM hN
  unfold optStepScale
  exact mul_pos (div_pos h1 h2) hfeas

/-- Under `0 < C < 1`, `p > 0`, `M > 0`, `N > 0`, and strict feasibility `ε / C^N - D √M > 0`,
every optimal step discretization tolerance `optStepError C D M p N ε k` is strictly positive. -/
theorem optStepError_pos {C D : ℝ} {M p N : ℕ} {ε : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hp : 0 < p) (hM : 0 < M) (hN : 0 < N)
    (hfeas : 0 < ε / C ^ N - D * Real.sqrt M) (k : ℕ) :
    0 < optStepError C D M p N ε k := by
  unfold optStepError
  exact mul_pos (optStepScale_pos hC0 hC1 hp hM hN hfeas) (Real.rpow_pos_of_pos hC0 _)

/-- The candidate optimal step tolerances `optStepError C D M p N ε` satisfy the cumulative error
constraint `gridConstraintLHS C D M N (optStepError C D M p N ε) = ε`. -/
theorem gridConstraintLHS_optStepError {C D : ℝ} {M p N : ℕ} {ε : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hp : 0 < p) (hM : 0 < M) (hN : 0 < N) :
    gridConstraintLHS C D M N (optStepError C D M p N ε) = ε := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  obtain ⟨hK1, ht⟩ := rpow_neg_ratio_bounds hC0 hC1 hp hM hN
  set β : ℝ := (p * M : ℝ)
  set α : ℝ := β / (β + 1)
  have hβ1_ne : β + 1 ≠ 0 := by linarith
  have hCN_ne : C ^ N ≠ 0 := pow_ne_zero N hC0.ne'
  unfold gridConstraintLHS optStepError
  have hterm :
      ∑ k ∈ Finset.Icc 1 N,
          C ^ (N - k) * (optStepScale C D M p N ε * C ^ ((k : ℝ) / (β + 1))) =
        optStepScale C D M p N ε * C ^ N *
          ∑ k ∈ Finset.Icc 1 N, (C ^ (-α)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hpow_sub : C ^ (N - k) = C ^ ((N : ℝ) - (k : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hk_le]
    have hrk : (C ^ (-α)) ^ k = C ^ (-α * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC0.le]
    have hexp : (N : ℝ) - (k : ℝ) + (k : ℝ) / (β + 1) = (N : ℝ) + (-α * (k : ℝ)) := by
      dsimp [α]
      field_simp [hβ1_ne]
      ring
    calc
      C ^ (N - k) * (optStepScale C D M p N ε * C ^ ((k : ℝ) / (β + 1))) =
          optStepScale C D M p N ε * (C ^ (N - k) * C ^ ((k : ℝ) / (β + 1))) := by ring
      _ = optStepScale C D M p N ε * (C ^ ((N : ℝ) - (k : ℝ)) * C ^ ((k : ℝ) / (β + 1))) := by
        rw [hpow_sub]
      _ = optStepScale C D M p N ε * C ^ ((N : ℝ) - (k : ℝ) + (k : ℝ) / (β + 1)) := by
        rw [← Real.rpow_add hC0]
      _ = optStepScale C D M p N ε * C ^ ((N : ℝ) + (-α * (k : ℝ))) := by rw [hexp]
      _ = optStepScale C D M p N ε * (C ^ N * (C ^ (-α)) ^ k) := by
        rw [Real.rpow_add hC0, Real.rpow_natCast, hrk]
      _ = optStepScale C D M p N ε * C ^ N * (C ^ (-α)) ^ k := by ring
  rw [hterm, geom_sum_rpow_neg_div hC0 hC1 hβ N]
  unfold optStepScale
  have hcancel : ∀ x y z w : ℝ, x ≠ 0 → y ≠ 0 → (x / y) * z * w * (y / x) = z * w := by
    intro x y z w hx hy
    field_simp [hx, hy]
  change ((1 - C ^ α) / (C ^ (-α * (N : ℝ)) - 1)) * (ε / C ^ N - D * Real.sqrt M) * C ^ N *
      ((C ^ (-α * (N : ℝ)) - 1) / (1 - C ^ α)) + C ^ N * (D * Real.sqrt M) = ε
  rw [hcancel (1 - C ^ α) (C ^ (-α * (N : ℝ)) - 1) _ _ hK1.ne' ht.ne']
  field_simp [hCN_ne]
  ring

private lemma gridCostObjective_optStepError_eq_sum_rpow {C D : ℝ} {M p N : ℕ} {ε : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hp : 0 < p) (hM : 0 < M) (hN : 0 < N)
    (hfeas : 0 < ε / C ^ N - D * Real.sqrt M) :
    gridCostObjective (p * M : ℝ) N (optStepError C D M p N ε) =
      (ε / C ^ N - D * Real.sqrt M) ^ (-(p * M : ℝ)) *
        (∑ k ∈ Finset.Icc 1 N, (C ^ (-((p * M : ℝ) / ((p * M : ℝ) + 1)))) ^ k) ^
          ((p * M : ℝ) + 1) := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  obtain ⟨hK1, ht⟩ := rpow_neg_ratio_bounds hC0 hC1 hp hM hN
  set β : ℝ := (p * M : ℝ)
  set α : ℝ := β / (β + 1)
  set S : ℝ := ∑ k ∈ Finset.Icc 1 N, (C ^ (-α)) ^ k
  have hS_eq : S = (C ^ (-α * (N : ℝ)) - 1) / (1 - C ^ α) :=
    geom_sum_rpow_neg_div hC0 hC1 hβ N
  have hS_pos : 0 < S := hS_eq ▸ div_pos ht hK1
  have hkN_eq : optStepScale C D M p N ε = (ε / C ^ N - D * Real.sqrt M) / S := by
    rw [hS_eq]
    unfold optStepScale
    change ((1 - C ^ α) / (C ^ (-α * (N : ℝ)) - 1)) * (ε / C ^ N - D * Real.sqrt M) =
      (ε / C ^ N - D * Real.sqrt M) / ((C ^ (-α * (N : ℝ)) - 1) / (1 - C ^ α))
    field_simp [hK1.ne', ht.ne']
  have hkN_pos : 0 < optStepScale C D M p N ε := optStepScale_pos hC0 hC1 hp hM hN hfeas
  unfold gridCostObjective optStepError
  have hsum :
      ∑ k ∈ Finset.Icc 1 N,
          (1 / (optStepScale C D M p N ε * C ^ ((k : ℝ) / (β + 1)))) ^ β =
        (optStepScale C D M p N ε) ^ (-β) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hCk_pos : 0 < C ^ ((k : ℝ) / (β + 1)) := Real.rpow_pos_of_pos hC0 _
    rw [one_div, Real.inv_rpow (mul_pos hkN_pos hCk_pos).le,
      Real.mul_rpow hkN_pos.le hCk_pos.le, mul_inv,
      ← Real.rpow_neg hkN_pos.le, ← Real.rpow_neg hCk_pos.le,
      ← Real.rpow_mul hC0.le, ← Real.rpow_natCast, ← Real.rpow_mul hC0.le]
    congr 2
    dsimp [α]
    ring
  rw [hsum, hkN_eq, Real.rpow_neg (div_pos hfeas hS_pos).le,
    Real.div_rpow hfeas.le hS_pos.le, inv_div, div_eq_mul_inv,
    ← Real.rpow_neg hfeas.le, mul_comm (S ^ β), mul_assoc,
    ← Real.rpow_add_one hS_pos.ne']

/-- Closed-form evaluation of `gridCostObjective (p * M) N` at the optimal tolerance vector
`optStepError C D M p N ε`. -/
theorem gridCostObjective_optStepError {C D : ℝ} {M p N : ℕ} {ε : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hp : 0 < p) (hM : 0 < M) (hN : 0 < N)
    (hε : 0 < ε) (hfeas : 0 < ε / C ^ N - D * Real.sqrt M) :
    gridCostObjective (p * M : ℝ) N (optStepError C D M p N ε) =
      (1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1)) *
        ε ^ (-(p * M : ℝ)) *
        ((1 / C ^ N) ^ ((p * M : ℝ) / ((p * M : ℝ) + 1)) - 1) ^ ((p * M : ℝ) + 1) *
        (1 / C ^ N - D * Real.sqrt M / ε) ^ (-(p * M : ℝ)) := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  obtain ⟨hK1, ht⟩ := rpow_neg_ratio_bounds hC0 hC1 hp hM hN
  set β : ℝ := (p * M : ℝ)
  set α : ℝ := β / (β + 1)
  rw [gridCostObjective_optStepError_eq_sum_rpow hC0 hC1 hp hM hN hfeas,
    geom_sum_rpow_neg_div hC0 hC1 hβ N]
  have hF_split :
      ε / C ^ N - D * Real.sqrt M = ε * (1 / C ^ N - D * Real.sqrt M / ε) := by
    field_simp [hε.ne']
  have hF2_pos : 0 < 1 / C ^ N - D * Real.sqrt M / ε := by
    have hmul : 0 < ε * (1 / C ^ N - D * Real.sqrt M / ε) := hF_split ▸ hfeas
    exact (mul_pos_iff_of_pos_left hε).mp hmul
  have hF_rpow :
      (ε / C ^ N - D * Real.sqrt M) ^ (-β) =
        ε ^ (-β) * (1 / C ^ N - D * Real.sqrt M / ε) ^ (-β) := by
    rw [hF_split, Real.rpow_neg (mul_pos hε hF2_pos).le,
      Real.mul_rpow hε.le hF2_pos.le, mul_inv,
      ← Real.rpow_neg hε.le, ← Real.rpow_neg hF2_pos.le]
  have hy_eq : C ^ (-α * (N : ℝ)) = (1 / C ^ N) ^ α := by
    rw [one_div, Real.inv_rpow (pow_pos hC0 N).le, ← Real.rpow_natCast,
      ← Real.rpow_mul hC0.le, ← Real.rpow_neg hC0.le]
    congr 1
    ring
  have hS_rpow :
      ((C ^ (-α * (N : ℝ)) - 1) / (1 - C ^ α)) ^ (β + 1) =
        ((1 / C ^ N) ^ α - 1) ^ (β + 1) * (1 - C ^ α) ^ (-(β + 1)) := by
    rw [Real.div_rpow ht.le hK1.le, div_eq_mul_inv, ← Real.rpow_neg hK1.le, hy_eq]
  rw [hF_rpow, hS_rpow]
  ring

/-- Global constrained optimality of `optStepError`: among all positive step-tolerance sequences
`εs` on `{1, …, N}` satisfying `gridConstraintLHS C D M N εs = ε`, the sequence
`optStepError C D M p N ε` achieves the global minimum of `gridCostObjective (p * M) N`. -/
theorem gridCostObjective_optStepError_le {C D : ℝ} {M p N : ℕ} {ε : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hp : 0 < p) (hM : 0 < M) (hN : 0 < N)
    (hfeas : 0 < ε / C ^ N - D * Real.sqrt M)
    {εs : ℕ → ℝ} (hpos : ∀ k ∈ Finset.Icc 1 N, 0 < εs k)
    (hcon : gridConstraintLHS C D M N εs = ε) :
    gridCostObjective (p * M : ℝ) N (optStepError C D M p N ε) ≤
      gridCostObjective (p * M : ℝ) N εs := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  obtain ⟨hK1, ht⟩ := rpow_neg_ratio_bounds hC0 hC1 hp hM hN
  set β : ℝ := (p * M : ℝ)
  set α : ℝ := β / (β + 1)
  set F : ℝ := ε / C ^ N - D * Real.sqrt M
  set s : Finset ℕ := Finset.Icc 1 N
  set S : ℝ := ∑ k ∈ s, (C ^ (-α)) ^ k
  have hS_pos : 0 < S := by
    dsimp only [S, s, α]
    rw [geom_sum_rpow_neg_div hC0 hC1 hβ N]
    exact div_pos ht hK1
  have hβ1_pos : 0 < β + 1 := by linarith
  have hF_sum : ∑ k ∈ s, C ^ (-(k : ℝ)) * εs k = F := by
    have hCN_pos : 0 < C ^ N := pow_pos hC0 N
    have hcon' : ∑ k ∈ s, C ^ (N - k) * εs k = ε - C ^ N * (D * Real.sqrt M) := by
      unfold gridConstraintLHS at hcon
      linarith
    have hdiv :
        (∑ k ∈ s, C ^ (N - k) * εs k) / C ^ N = F := by
      rw [hcon']
      dsimp [F]
      field_simp [hCN_pos.ne']
    rw [← hdiv, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hCk : C ^ (N - k) / C ^ N = C ^ (-(k : ℝ)) := by
      rw [← Real.rpow_natCast C (N - k), ← Real.rpow_natCast C N,
        ← Real.rpow_sub hC0, Nat.cast_sub hk_le]
      congr 1
      ring
    rw [← hCk, div_mul_eq_mul_div]
  set u : ℕ → ℝ := fun k ↦ (1 / εs k) ^ α
  set v : ℕ → ℝ := fun k ↦ (C ^ (-(k : ℝ)) * εs k) ^ α
  have hpq : Real.HolderConjugate (β + 1) ((β + 1) / β) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp [hβ.ne', hβ1_pos.ne']
    ring
  have hu_nonneg : ∀ k ∈ s, 0 ≤ u k := fun k hk ↦
    Real.rpow_nonneg (one_div_nonneg.mpr (hpos k hk).le) α
  have hv_nonneg : ∀ k ∈ s, 0 ≤ v k := fun k hk ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hC0.le _) (hpos k hk).le) α
  have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) hpq hu_nonneg hv_nonneg
  have huv_sum : ∑ k ∈ s, u k * v k = S := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hεk_pos : 0 < εs k := hpos k hk
    have hCk_pos : 0 < C ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hC0 _
    dsimp [u, v]
    rw [← Real.mul_rpow (one_div_pos.mpr hεk_pos).le (mul_pos hCk_pos hεk_pos).le]
    have hprod : (1 / εs k) * (C ^ (-(k : ℝ)) * εs k) = C ^ (-(k : ℝ)) := by
      field_simp [hεk_pos.ne']
    rw [hprod, ← Real.rpow_mul hC0.le, ← Real.rpow_natCast, ← Real.rpow_mul hC0.le]
    congr 1
    ring
  have hu_pow : ∑ k ∈ s, u k ^ (β + 1) = gridCostObjective β N εs := by
    unfold gridCostObjective
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [u, α]
    rw [← Real.rpow_mul (one_div_nonneg.mpr (hpos k hk).le), div_mul_cancel₀ β hβ1_pos.ne']
  have hv_pow : ∑ k ∈ s, v k ^ ((β + 1) / β) = F := by
    rw [← hF_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hbase_nn : 0 ≤ C ^ (-(k : ℝ)) * εs k :=
      mul_nonneg (Real.rpow_nonneg hC0.le _) (hpos k hk).le
    dsimp [v, α]
    rw [← Real.rpow_mul hbase_nn]
    have hexp : β / (β + 1) * ((β + 1) / β) = 1 := by
      field_simp [hβ.ne', hβ1_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [huv_sum, hu_pow, hv_pow] at hHolder
  have hobj_nn : 0 ≤ gridCostObjective β N εs := by
    unfold gridCostObjective
    exact Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (one_div_nonneg.mpr (hpos k hk).le) β
  have hrpow_le :
      S ^ (β + 1) ≤ gridCostObjective β N εs * F ^ β := by
    have h1 := Real.rpow_le_rpow hS_pos.le hHolder hβ1_pos.le
    have hrhs :
        (gridCostObjective β N εs ^ (1 / (β + 1)) * F ^ (1 / ((β + 1) / β))) ^ (β + 1) =
          gridCostObjective β N εs * F ^ β := by
      rw [Real.mul_rpow (Real.rpow_nonneg hobj_nn _) (Real.rpow_nonneg hfeas.le _),
        ← Real.rpow_mul hobj_nn, ← Real.rpow_mul hfeas.le]
      have he1 : 1 / (β + 1) * (β + 1) = 1 := one_div_mul_cancel hβ1_pos.ne'
      have he2 : 1 / ((β + 1) / β) * (β + 1) = β := by
        field_simp [hβ.ne', hβ1_pos.ne']
      rw [he1, he2, Real.rpow_one]
    exact hrhs ▸ h1
  rw [gridCostObjective_optStepError_eq_sum_rpow hC0 hC1 hp hM hN hfeas]
  calc
    F ^ (-β) * S ^ (β + 1) ≤ F ^ (-β) * (gridCostObjective β N εs * F ^ β) :=
      mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hfeas.le _)
    _ = gridCostObjective β N εs * (F ^ (-β) * F ^ β) := by ring
    _ = gridCostObjective β N εs := by
      rw [← Real.rpow_add hfeas, neg_add_cancel, Real.rpow_zero, mul_one]

/-! ### Step-count minimization and grid complexity -/

/-- Auxiliary continuous step-count objective
`h(y) = K₃ (y^{β / (β + 1)} - 1)^{β + 1} (y - a)^{-β}` for `y ∈ (a, ∞)`, where `y = 1 / C^N`
and `a = D √M / ε`. -/
@[expose]
noncomputable def stepCountObjective (K₃ β a y : ℝ) : ℝ :=
  K₃ * (y ^ (β / (β + 1)) - 1) ^ (β + 1) * (y - a) ^ (-β)

theorem stepCountObjective_def (K₃ β a y : ℝ) :
    stepCountObjective K₃ β a y =
      K₃ * (y ^ (β / (β + 1)) - 1) ^ (β + 1) * (y - a) ^ (-β) :=
  rfl

/-- Derivative formula for `stepCountObjective K₃ β a` on `(a, ∞)` when `β > 0` and `a > 1`. -/
theorem hasDerivAt_stepCountObjective (K₃ : ℝ) {β a : ℝ} (hβ : 0 < β) (ha : 1 < a)
    {y : ℝ} (hy : a < y) :
    HasDerivAt (stepCountObjective K₃ β a)
      (K₃ * β * (y ^ (β / (β + 1)) - 1) ^ β * (y - a) ^ (-β - 1) *
        (1 - a * y ^ (-1 / (β + 1)))) y := by
  have hy1 : 1 < y := ha.trans hy
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hya : 0 < y - a := sub_pos.mpr hy
  have hβ1 : 0 < β + 1 := by linarith
  set α : ℝ := β / (β + 1)
  have hα : 0 < α := div_pos hβ hβ1
  have hyα1 : 0 < y ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow hy1 hα)
  have hd_inner : HasDerivAt (fun z : ℝ ↦ z ^ α - 1) (α * y ^ (α - 1)) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).sub_const 1
  have hd_f1 :
      HasDerivAt (fun z : ℝ ↦ (z ^ α - 1) ^ (β + 1))
        ((α * y ^ (α - 1)) * (β + 1) * (y ^ α - 1) ^ β) y := by
    exact (hd_inner.rpow_const (p := β + 1) (Or.inl hyα1.ne')).congr_deriv
      (by rw [add_sub_cancel_right])
  have hd_f2 :
      HasDerivAt (fun z : ℝ ↦ (z - a) ^ (-β)) (1 * (-β) * (y - a) ^ (-β - 1)) y :=
    ((hasDerivAt_id y).sub_const a).rpow_const (Or.inl hya.ne')
  have hd_prod := (hd_f1.const_mul K₃).mul hd_f2
  refine hd_prod.congr_deriv ?_
  have hα_sub : α - 1 = -1 / (β + 1) := by
    dsimp [α]
    field_simp [hβ1.ne']
    ring
  have hα_mul : α * (β + 1) = β := div_mul_cancel₀ β hβ1.ne'
  have hf2_split : (y - a) ^ (-β) = (y - a) ^ (-β - 1) * (y - a) := by
    nth_rw 1 [show -β = (-β - 1) + 1 by ring]
    exact Real.rpow_add_one hya.ne' (-β - 1)
  have hf1_split : (y ^ α - 1) ^ (β + 1) = (y ^ α - 1) ^ β * (y ^ α - 1) :=
    Real.rpow_add_one hyα1.ne' β
  have hy_prod : y ^ (-1 / (β + 1)) * y = y ^ α := by
    nth_rw 2 [← Real.rpow_one y]
    rw [← Real.rpow_add hy0]
    congr 1
    dsimp [α]
    field_simp [hβ1.ne']
    ring
  rw [hα_sub, hf2_split, hf1_split]
  calc
    K₃ * (α * y ^ (-1 / (β + 1)) * (β + 1) * (y ^ α - 1) ^ β) *
          ((y - a) ^ (-β - 1) * (y - a)) +
        K₃ * ((y ^ α - 1) ^ β * (y ^ α - 1)) * (1 * -β * (y - a) ^ (-β - 1))
      = K₃ * (α * (β + 1)) * (y ^ α - 1) ^ β * (y - a) ^ (-β - 1) *
          (y ^ (-1 / (β + 1)) * (y - a)) -
        K₃ * β * (y ^ α - 1) ^ β * (y - a) ^ (-β - 1) * (y ^ α - 1) := by ring
    _ = K₃ * β * (y ^ α - 1) ^ β * (y - a) ^ (-β - 1) *
          (y ^ (-1 / (β + 1)) * y - a * y ^ (-1 / (β + 1)) - (y ^ α - 1)) := by
      rw [hα_mul]
      ring
    _ = K₃ * β * (y ^ α - 1) ^ β * (y - a) ^ (-β - 1) *
          (1 - a * y ^ (-1 / (β + 1))) := by
      rw [hy_prod]
      ring

/-- As `y → +∞`, `stepCountObjective K₃ β a y` tends to `K₃` for any `β > 0`. -/
theorem tendsto_stepCountObjective_atTop (K₃ : ℝ) {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Filter.Tendsto (stepCountObjective K₃ β a) Filter.atTop (𝓝 K₃) := by
  set α : ℝ := β / (β + 1)
  have hβ1 : 0 < β + 1 := by linarith
  have hα : 0 < α := div_pos hβ hβ1
  have h1 : Filter.Tendsto (fun y : ℝ ↦ (1 - y ^ (-α)) ^ (β + 1)) Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun y : ℝ ↦ 1 - y ^ (-α)) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_rpow_neg_atTop hα)
    rw [sub_zero] at h0
    simpa using h0.rpow_const (Or.inl one_ne_zero)
  have h2 : Filter.Tendsto (fun y : ℝ ↦ (1 - a * y⁻¹) ^ (-β)) Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun y : ℝ ↦ 1 - a * y⁻¹) Filter.atTop (𝓝 (1 - a * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, sub_zero] at h0
    simpa using h0.rpow_const (Or.inl one_ne_zero)
  have hlim :
      Filter.Tendsto
        (fun y : ℝ ↦ K₃ * (1 - y ^ (-α)) ^ (β + 1) * (1 - a * y⁻¹) ^ (-β))
        Filter.atTop (𝓝 K₃) := by
    simpa using (tendsto_const_nhds.mul h1).mul h2
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max a 1)] with y hy
  have hya : a < y := (le_max_left a 1).trans_lt hy
  have hy1 : 1 < y := (le_max_right a 1).trans_lt hy
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have h1_sub_α : 0 < 1 - y ^ (-α) := by
    rw [sub_pos, Real.rpow_neg hy0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hy1 hα)
  have h1_sub_ay : 0 < 1 - a * y⁻¹ := by
    have hdiv : a * y⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hy0]
      exact hya
    exact sub_pos.mpr hdiv
  have hyα_factor : y ^ α - 1 = y ^ α * (1 - y ^ (-α)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]
  have hya_factor : y - a = y * (1 - a * y⁻¹) := by
    field_simp [hy0.ne']
  have hf1_eq : (y ^ α - 1) ^ (β + 1) = y ^ β * (1 - y ^ (-α)) ^ (β + 1) := by
    rw [hyα_factor, Real.mul_rpow (Real.rpow_nonneg hy0.le α) h1_sub_α.le,
      ← Real.rpow_mul hy0.le, div_mul_cancel₀ β hβ1.ne']
  have hf2_eq : (y - a) ^ (-β) = y ^ (-β) * (1 - a * y⁻¹) ^ (-β) := by
    rw [hya_factor, Real.rpow_neg (mul_pos hy0 h1_sub_ay).le,
      Real.mul_rpow hy0.le h1_sub_ay.le, mul_inv,
      ← Real.rpow_neg hy0.le, ← Real.rpow_neg h1_sub_ay.le]
  dsimp [stepCountObjective]
  change K₃ * (1 - y ^ (-α)) ^ (β + 1) * (1 - a * y⁻¹) ^ (-β) =
    K₃ * (y ^ α - 1) ^ (β + 1) * (y - a) ^ (-β)
  rw [hf1_eq, hf2_eq]
  have hyβ_cancel : y ^ β * y ^ (-β) = 1 := by
    rw [← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]
  calc
    K₃ * (1 - y ^ (-α)) ^ (β + 1) * (1 - a * y⁻¹) ^ (-β)
      = K₃ * (y ^ β * y ^ (-β)) * (1 - y ^ (-α)) ^ (β + 1) * (1 - a * y⁻¹) ^ (-β) := by
        rw [hyβ_cancel, mul_one]
    _ = K₃ * (y ^ β * (1 - y ^ (-α)) ^ (β + 1)) * (y ^ (-β) * (1 - a * y⁻¹) ^ (-β)) := by
        ring

/-- As `y → a⁺`, `stepCountObjective K₃ β a y` diverges to `+∞` when `K₃ > 0`, `β > 0`, and
`a > 1`. -/
theorem tendsto_stepCountObjective_nhdsGT {K₃ β a : ℝ} (hK₃ : 0 < K₃) (hβ : 0 < β) (ha : 1 < a) :
    Filter.Tendsto (stepCountObjective K₃ β a) (𝓝[>] a) Filter.atTop := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  set α : ℝ := β / (β + 1)
  have hα : 0 < α := div_pos hβ (by linarith)
  have haα1 : 0 < a ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow ha hα)
  have hL_pos : 0 < K₃ * (a ^ α - 1) ^ (β + 1) :=
    mul_pos hK₃ (Real.rpow_pos_of_pos haα1 _)
  have hleft :
      Filter.Tendsto (fun y : ℝ ↦ K₃ * (y ^ α - 1) ^ (β + 1))
        (𝓝[>] a) (𝓝 (K₃ * (a ^ α - 1) ^ (β + 1))) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ K₃ * (y ^ α - 1) ^ (β + 1)) a :=
      continuousAt_const.mul
        (((continuousAt_id.rpow_const (Or.inl ha0.ne')).sub continuousAt_const).rpow_const
          (Or.inl haα1.ne'))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Filter.Tendsto (fun y : ℝ ↦ y - a) (𝓝[>] a) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ ↦ y - a) a := continuousAt_id.sub continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : a < y)
      exact sub_pos.mpr hy
  have hright : Filter.Tendsto (fun y : ℝ ↦ (y - a) ^ (-β)) (𝓝[>] a) Filter.atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hβ)).comp hsub
  exact Filter.Tendsto.pos_mul_atTop hL_pos hleft hright

/-- For `β > 0` and `a > 1`, the minimizer `a^{β + 1}` lies strictly inside `(a, ∞)`. -/
theorem rpow_add_one_gt_self {β a : ℝ} (hβ : 0 < β) (ha : 1 < a) :
    a < a ^ (β + 1) := by
  calc
    a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
    _ < a ^ (β + 1) := Real.rpow_lt_rpow_of_exponent_lt ha (by linarith)

/-- Closed-form value `K₃ (a^β - 1) / a^β` of `stepCountObjective K₃ β a` at `y = a^{β + 1}`. -/
theorem stepCountObjective_min_val (K₃ : ℝ) {β a : ℝ} (hβ : 0 < β) (ha : 1 < a) :
    stepCountObjective K₃ β a (a ^ (β + 1)) = K₃ * ((a ^ β - 1) / a ^ β) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hβ1 : 0 < β + 1 := by linarith
  have haβ1 : 0 < a ^ β - 1 := sub_pos.mpr (Real.one_lt_rpow ha hβ)
  unfold stepCountObjective
  have hterm1 : (a ^ (β + 1)) ^ (β / (β + 1)) = a ^ β := by
    rw [← Real.rpow_mul ha0.le, mul_div_cancel₀ β hβ1.ne']
  have hterm2 : a ^ (β + 1) - a = a * (a ^ β - 1) := by
    rw [Real.rpow_add_one ha0.ne' β]
    ring
  rw [hterm1, hterm2, Real.rpow_neg (mul_pos ha0 haβ1).le,
    Real.mul_rpow ha0.le haβ1.le, mul_inv,
    ← Real.rpow_neg ha0.le, ← Real.rpow_neg haβ1.le,
    Real.rpow_add_one haβ1.ne' β]
  have hcancel : (a ^ β - 1) ^ β * (a ^ β - 1) ^ (-β) = 1 := by
    rw [← Real.rpow_add haβ1, add_neg_cancel, Real.rpow_zero]
  have ha_inv : a ^ (-β) = (a ^ β)⁻¹ := Real.rpow_neg ha0.le β
  rw [ha_inv]
  calc
    K₃ * ((a ^ β - 1) ^ β * (a ^ β - 1)) * ((a ^ β)⁻¹ * (a ^ β - 1) ^ (-β))
      = K₃ * ((a ^ β - 1) ^ β * (a ^ β - 1) ^ (-β)) * ((a ^ β - 1) * (a ^ β)⁻¹) := by ring
    _ = K₃ * ((a ^ β - 1) / a ^ β) := by rw [hcancel, mul_one, div_eq_mul_inv]

/-- Strict global optimality of `a^{β + 1}` for `stepCountObjective K₃ β a` on `(a, ∞)` when
`K₃ > 0`, `β > 0`, and `a > 1`. -/
theorem stepCountObjective_min_lt {K₃ β a : ℝ} (hK₃ : 0 < K₃) (hβ : 0 < β) (ha : 1 < a)
    {y : ℝ} (hy : a < y) (hne : y ≠ a ^ (β + 1)) :
    stepCountObjective K₃ β a (a ^ (β + 1)) < stepCountObjective K₃ β a y := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hβ1 : 0 < β + 1 := by linarith
  set f' : ℝ → ℝ := fun z ↦
    K₃ * β * (z ^ (β / (β + 1)) - 1) ^ β * (z - a) ^ (-β - 1) *
      (1 - a * z ^ (-1 / (β + 1)))
  have hf'_pref_pos : ∀ {z : ℝ}, a < z →
      0 < K₃ * β * (z ^ (β / (β + 1)) - 1) ^ β * (z - a) ^ (-β - 1) := by
    intro z hz
    have hz1 : 1 < z := ha.trans hz
    have hzα1 : 0 < z ^ (β / (β + 1)) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow hz1 (div_pos hβ hβ1))
    exact mul_pos
      (mul_pos (mul_pos hK₃ hβ) (Real.rpow_pos_of_pos hzα1 β))
      (Real.rpow_pos_of_pos (sub_pos.mpr hz) (-β - 1))
  have ha_inv_rpow : a * (a ^ (β + 1)) ^ (-1 / (β + 1)) = 1 := by
    rw [← Real.rpow_mul ha0.le]
    have hexp : (β + 1) * (-1 / (β + 1)) = -1 := by
      field_simp [hβ1.ne']
    rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ ha0.ne']
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set D : Set ℝ := Set.Icc y (a ^ (β + 1))
    have hD_sub : ∀ z ∈ D, a < z := fun z hz ↦ hy.trans_le hz.1
    have hcont : ContinuousOn (stepCountObjective K₃ β a) D := fun z hz ↦
      (hasDerivAt_stepCountObjective K₃ hβ ha (hD_sub z hz)).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ interior D,
        HasDerivWithinAt (stepCountObjective K₃ β a) (f' z) (interior D) z := fun z hz ↦ by
      rw [interior_Icc] at hz
      exact (hasDerivAt_stepCountObjective K₃ hβ ha (hy.trans hz.1)).hasDerivWithinAt
    have hneg : ∀ z ∈ interior D, f' z < 0 := fun z hz ↦ by
      rw [interior_Icc] at hz
      have hz0 : 0 < z := zero_lt_one.trans (ha.trans (hy.trans hz.1))
      have hpow_gt : (a ^ (β + 1)) ^ (-1 / (β + 1)) < z ^ (-1 / (β + 1)) :=
        Real.rpow_lt_rpow_of_neg hz0 hz.2 (by exact div_neg_of_neg_of_pos neg_one_lt_zero hβ1)
      have hmul_gt : 1 < a * z ^ (-1 / (β + 1)) := by
        calc
          1 = a * (a ^ (β + 1)) ^ (-1 / (β + 1)) := ha_inv_rpow.symm
          _ < a * z ^ (-1 / (β + 1)) := mul_lt_mul_of_pos_left hpow_gt ha0
      exact mul_neg_of_pos_of_neg (hf'_pref_pos (hy.trans hz.1)) (sub_neg.mpr hmul_gt)
    have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc y (a ^ (β + 1)))
      hcont hderiv hneg
    exact hanti (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
  · set D : Set ℝ := Set.Icc (a ^ (β + 1)) y
    have ha_min : a < a ^ (β + 1) := rpow_add_one_gt_self hβ ha
    have hD_sub : ∀ z ∈ D, a < z := fun z hz ↦ ha_min.trans_le hz.1
    have hcont : ContinuousOn (stepCountObjective K₃ β a) D := fun z hz ↦
      (hasDerivAt_stepCountObjective K₃ hβ ha (hD_sub z hz)).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ interior D,
        HasDerivWithinAt (stepCountObjective K₃ β a) (f' z) (interior D) z := fun z hz ↦ by
      rw [interior_Icc] at hz
      exact (hasDerivAt_stepCountObjective K₃ hβ ha (ha_min.trans hz.1)).hasDerivWithinAt
    have hpos_f' : ∀ z ∈ interior D, 0 < f' z := fun z hz ↦ by
      rw [interior_Icc] at hz
      have ha_pow0 : 0 < a ^ (β + 1) := Real.rpow_pos_of_pos ha0 (β + 1)
      have hpow_lt : z ^ (-1 / (β + 1)) < (a ^ (β + 1)) ^ (-1 / (β + 1)) :=
        Real.rpow_lt_rpow_of_neg ha_pow0 hz.1
          (div_neg_of_neg_of_pos neg_one_lt_zero hβ1)
      have hmul_lt : a * z ^ (-1 / (β + 1)) < 1 := by
        calc
          a * z ^ (-1 / (β + 1)) < a * (a ^ (β + 1)) ^ (-1 / (β + 1)) :=
            mul_lt_mul_of_pos_left hpow_lt ha0
          _ = 1 := ha_inv_rpow
      exact mul_pos (hf'_pref_pos (ha_min.trans hz.1)) (sub_pos.mpr hmul_lt)
    have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (a ^ (β + 1)) y)
      hcont hderiv hpos_f'
    exact hmono (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt

/-- Global minimization of `stepCountObjective K₃ β a` on `(a, ∞)` at `y = a^{β + 1}` when
`K₃ > 0`, `β > 0`, and `a > 1`. -/
theorem stepCountObjective_min_le {K₃ β a : ℝ} (hK₃ : 0 < K₃) (hβ : 0 < β) (ha : 1 < a)
    {y : ℝ} (hy : a < y) :
    stepCountObjective K₃ β a (a ^ (β + 1)) ≤ stepCountObjective K₃ β a y := by
  rcases eq_or_ne y (a ^ (β + 1)) with rfl | hne
  · exact le_rfl
  · exact (stepCountObjective_min_lt hK₃ hβ ha hy hne).le

/-- Asymptotic complexity function `(1 - C^{pM / (pM + 1)})^{-(pM + 1)} (1 / ε)^{pM}` of the grid
algorithm for a GIFS of order `p` on `[0, D]^M` with contraction factor `C`. -/
@[expose]
noncomputable def complexityGrid (p M : ℕ) (C ε : ℝ) : ℝ :=
  (1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1)) * (1 / ε) ^ (p * M)

theorem complexityGrid_def (p M : ℕ) (C ε : ℝ) :
    complexityGrid p M C ε =
      (1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1)) *
        (1 / ε) ^ (p * M) :=
  rfl

/-- `complexityGrid p M C ε` is strictly positive for `p > 0`, `M > 0`, `0 < C < 1`, and `ε > 0`. -/
theorem complexityGrid_pos {p M : ℕ} (hp : 0 < p) (hM : 0 < M) {C ε : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hε : 0 < ε) :
    0 < complexityGrid p M C ε := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  have hα : 0 < (p * M : ℝ) / ((p * M : ℝ) + 1) := div_pos hβ (by linarith)
  have hK1 : 0 < 1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1)) :=
    sub_pos.mpr (Real.rpow_lt_one hC0.le hC1 hα)
  unfold complexityGrid
  exact mul_pos (Real.rpow_pos_of_pos hK1 _) (pow_pos (one_div_pos.mpr hε) _)

/-- Exact minimal value of the continuous relaxed grid objective over `(D √M / ε, ∞)`. -/
@[expose]
noncomputable def minGridObjective (D : ℝ) (M p : ℕ) (C ε : ℝ) : ℝ :=
  ε ^ (-(p * M : ℝ)) *
    (1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1)) *
    (((D * Real.sqrt M / ε) ^ (p * M : ℝ) - 1) / (D * Real.sqrt M / ε) ^ (p * M : ℝ))

theorem minGridObjective_def (D : ℝ) (M p : ℕ) (C ε : ℝ) :
    minGridObjective D M p C ε =
      ε ^ (-(p * M : ℝ)) *
        (1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1)) *
        (((D * Real.sqrt M / ε) ^ (p * M : ℝ) - 1) /
          (D * Real.sqrt M / ε) ^ (p * M : ℝ)) :=
  rfl

/-- Agreement between `stepCountObjective` evaluated at `y = (D √M / ε)^{pM + 1}` and
`minGridObjective D M p C ε` when `0 < ε < D √M`. -/
theorem stepCountObjective_eq_minGridObjective {D : ℝ} {M p : ℕ} (C : ℝ) {ε : ℝ}
    (hp : 0 < p) (hM : 0 < M) (hε0 : 0 < ε) (hεD : ε < D * Real.sqrt M) :
    stepCountObjective
      ((1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1)) *
        ε ^ (-(p * M : ℝ)))
      (p * M : ℝ) (D * Real.sqrt M / ε)
      ((D * Real.sqrt M / ε) ^ ((p * M : ℝ) + 1)) =
      minGridObjective D M p C ε := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  have ha : 1 < D * Real.sqrt M / ε := (one_lt_div hε0).mpr hεD
  rw [stepCountObjective_min_val _ hβ ha]
  unfold minGridObjective
  ring

/-- Asymptotic equivalence `minGridObjective D M p C ε / complexityGrid p M C ε → 1` as
`ε → 0⁺`. -/
theorem tendsto_minGridObjective_div_complexityGrid {D C : ℝ} {M p : ℕ}
    (hD : 0 < D) (hM : 0 < M) (hp : 0 < p) (hC0 : 0 < C) (hC1 : C < 1) :
    Filter.Tendsto
      (fun ε : ℝ ↦ minGridObjective D M p C ε / complexityGrid p M C ε)
      (𝓝[>] 0) (𝓝 1) := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  have hDM : 0 < D * Real.sqrt M :=
    mul_pos hD (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))
  have hα : 0 < (p * M : ℝ) / ((p * M : ℝ) + 1) := div_pos hβ (by linarith)
  set K₂ : ℝ := (1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1))
  have hK₂_pos : 0 < K₂ :=
    Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one hC0.le hC1 hα)) _
  have h_inv_atTop :
      Filter.Tendsto (fun ε : ℝ ↦ D * Real.sqrt M / ε) (𝓝[>] 0) Filter.atTop := by
    have hmul :
        Filter.Tendsto (fun ε : ℝ ↦ D * Real.sqrt M * ε⁻¹) (𝓝[>] 0) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hDM tendsto_inv_nhdsGT_zero
    exact hmul.congr fun ε ↦ (div_eq_mul_inv _ _).symm
  have h_rpow_zero :
      Filter.Tendsto (fun ε : ℝ ↦ (D * Real.sqrt M / ε) ^ (-(p * M : ℝ)))
        (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hβ).comp h_inv_atTop
  have h_one_sub :
      Filter.Tendsto (fun ε : ℝ ↦ 1 - (D * Real.sqrt M / ε) ^ (-(p * M : ℝ)))
        (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h_rpow_zero
  refine h_one_sub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε_pow : ε ^ (-(p * M : ℝ)) = (1 / ε) ^ (p * M) := by
    rw [Real.rpow_neg hε.le, ← Nat.cast_mul, Real.rpow_natCast, one_div, inv_pow]
  have hpow_ne : (1 / ε) ^ (p * M) ≠ 0 := pow_ne_zero _ (one_div_pos.mpr hε).ne'
  have ha_pos : 0 < D * Real.sqrt M / ε := div_pos hDM hε
  have haβ_ne : (D * Real.sqrt M / ε) ^ (p * M : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos ha_pos _).ne'
  unfold minGridObjective complexityGrid
  change 1 - (D * Real.sqrt M / ε) ^ (-(p * M : ℝ)) =
    ε ^ (-(p * M : ℝ)) * K₂ *
      (((D * Real.sqrt M / ε) ^ (p * M : ℝ) - 1) / (D * Real.sqrt M / ε) ^ (p * M : ℝ)) /
      (K₂ * (1 / ε) ^ (p * M))
  rw [hε_pow, Real.rpow_neg ha_pos.le]
  field_simp [hK₂_pos.ne', hpow_ne, haβ_ne]

/-! ### Constructive integer rounding of step counts and grid subdivisions -/

/-- Integer step count `N = ⌊(pM + 1) \log(ε / (D √M)) / \log C⌋₊ + 1` obtained by rounding up the
continuous optimal step count. -/
@[expose]
noncomputable def optIntSteps (C D : ℝ) (M p : ℕ) (ε : ℝ) : ℕ :=
  ⌊((p * M : ℝ) + 1) * (Real.log (ε / (D * Real.sqrt M)) / Real.log C)⌋₊ + 1

theorem optIntSteps_def (C D : ℝ) (M p : ℕ) (ε : ℝ) :
    optIntSteps C D M p ε =
      ⌊((p * M : ℝ) + 1) * (Real.log (ε / (D * Real.sqrt M)) / Real.log C)⌋₊ + 1 :=
  rfl

/-- `optIntSteps C D M p ε` is always a positive integer. -/
@[simp]
theorem optIntSteps_pos (C D : ℝ) (M p : ℕ) (ε : ℝ) :
    0 < optIntSteps C D M p ε :=
  Nat.succ_pos _

/-- Integer grid subdivision parameter `n_k = ⌊D √M / ε_k^0⌋₊ + 1` at step `k` associated with
`N = optIntSteps C D M p ε`. -/
@[expose]
noncomputable def optIntSubdiv (C D : ℝ) (M p : ℕ) (ε : ℝ) (k : ℕ) : ℕ :=
  ⌊D * Real.sqrt M / optStepError C D M p (optIntSteps C D M p ε) ε k⌋₊ + 1

theorem optIntSubdiv_def (C D : ℝ) (M p : ℕ) (ε : ℝ) (k : ℕ) :
    optIntSubdiv C D M p ε k =
      ⌊D * Real.sqrt M / optStepError C D M p (optIntSteps C D M p ε) ε k⌋₊ + 1 :=
  rfl

/-- `optIntSubdiv C D M p ε k` is always a positive integer. -/
@[simp]
theorem optIntSubdiv_pos (C D : ℝ) (M p : ℕ) (ε : ℝ) (k : ℕ) :
    0 < optIntSubdiv C D M p ε k :=
  Nat.succ_pos _

/-- When `D > 0`, `M > 0`, `0 < C < 1`, and `0 < ε < D √M`, the rounded integer step count
`N = optIntSteps C D M p ε` strictly satisfies the feasibility condition
`ε / C^N - D √M > 0`. -/
theorem feasibility_optIntSteps {C D : ℝ} {M p : ℕ} {ε : ℝ}
    (hD : 0 < D) (hM : 0 < M) (hC0 : 0 < C) (hC1 : C < 1)
    (hε0 : 0 < ε) (hεD : ε < D * Real.sqrt M) :
    0 < ε / C ^ (optIntSteps C D M p ε) - D * Real.sqrt M := by
  have hDM : 0 < D * Real.sqrt M :=
    mul_pos hD (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))
  set u : ℝ := ε / (D * Real.sqrt M)
  have hu0 : 0 < u := div_pos hε0 hDM
  have hu1 : u < 1 := (div_lt_one hDM).mpr hεD
  have hlogu : Real.log u < 0 := Real.log_neg hu0 hu1
  have hlogC : Real.log C < 0 := Real.log_neg hC0 hC1
  have hquot_pos : 0 < Real.log u / Real.log C := div_pos_of_neg_of_neg hlogu hlogC
  have hβ_nn : 0 ≤ (p * M : ℝ) := by positivity
  set N : ℕ := optIntSteps C D M p ε
  have hN_gt : Real.log u / Real.log C < (N : ℝ) := by
    have hfloor :
        ((p * M : ℝ) + 1) * (Real.log u / Real.log C) < (N : ℝ) := by
      dsimp [N, optIntSteps]
      exact_mod_cast Nat.lt_floor_add_one (((p * M : ℝ) + 1) * (Real.log u / Real.log C))
    have hle : Real.log u / Real.log C ≤ ((p * M : ℝ) + 1) * (Real.log u / Real.log C) := by
      nlinarith
    exact hle.trans_lt hfloor
  have hlog_lt : (N : ℝ) * Real.log C < Real.log u :=
    (div_lt_iff_of_neg hlogC).mp hN_gt
  have hexp_lt : C ^ N < u := by
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rwa [mul_comm, ← Real.rpow_def_of_pos hC0, Real.rpow_natCast, Real.exp_log hu0] at hexp
  have hCN_pos : 0 < C ^ N := pow_pos hC0 N
  have hmul_lt : C ^ N * (D * Real.sqrt M) < ε := (lt_div_iff₀ hDM).mp hexp_lt
  have hdiv_gt : D * Real.sqrt M < ε / C ^ N := (lt_div_iff₀' hCN_pos).mpr hmul_lt
  exact sub_pos.mpr hdiv_gt

/-- With `N = optIntSteps C D M p ε` and `n_k = optIntSubdiv C D M p ε k`, the discretized step
tolerances `D √M / n_k` achieve cumulative Hausdorff error strictly less than `ε`. -/
theorem gridConstraintLHS_optIntSubdiv_lt {C D : ℝ} {M p : ℕ} {ε : ℝ}
    (hD : 0 < D) (hM : 0 < M) (hp : 0 < p) (hC0 : 0 < C) (hC1 : C < 1)
    (hε0 : 0 < ε) (hεD : ε < D * Real.sqrt M) :
    gridConstraintLHS C D M (optIntSteps C D M p ε)
      (fun k ↦ D * Real.sqrt M / (optIntSubdiv C D M p ε k : ℝ)) < ε := by
  have hDM : 0 < D * Real.sqrt M :=
    mul_pos hD (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))
  set N : ℕ := optIntSteps C D M p ε
  have hN : 0 < N := optIntSteps_pos C D M p ε
  have hfeas : 0 < ε / C ^ N - D * Real.sqrt M :=
    feasibility_optIntSteps hD hM hC0 hC1 hε0 hεD
  have hterm_lt :
      ∀ k ∈ Finset.Icc 1 N,
        C ^ (N - k) * (D * Real.sqrt M / (optIntSubdiv C D M p ε k : ℝ)) <
          C ^ (N - k) * optStepError C D M p N ε k := by
    intro k _
    have hek : 0 < optStepError C D M p N ε k :=
      optStepError_pos hC0 hC1 hp hM hN hfeas k
    have hnk_pos : 0 < (optIntSubdiv C D M p ε k : ℝ) :=
      Nat.cast_pos.mpr (optIntSubdiv_pos C D M p ε k)
    have hfloor : D * Real.sqrt M / optStepError C D M p N ε k <
        (optIntSubdiv C D M p ε k : ℝ) := by
      unfold optIntSubdiv
      exact_mod_cast Nat.lt_floor_add_one (D * Real.sqrt M / optStepError C D M p N ε k)
    have hdiv_lt :
        D * Real.sqrt M / (optIntSubdiv C D M p ε k : ℝ) < optStepError C D M p N ε k := by
      rw [div_lt_iff₀ hnk_pos]
      have hm := (div_lt_iff₀ hek).mp hfloor
      linarith
    exact mul_lt_mul_of_pos_left hdiv_lt (pow_pos hC0 (N - k))
  have hne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.mpr hN
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hterm_lt
  exact (add_lt_add_of_lt_of_le hsum_lt le_rfl).trans_eq
    (gridConstraintLHS_optStepError hC0 hC1 hp hM hN)

/-! ### Asymptotic efficiency comparison as `ε → 0⁺` and `L = 1, x₀ = 1` boundary -/

/-- When `p ≥ 2`, `M > 0`, `0 < C < 1`, and the non-degeneracy condition
`1 < x₀ L^{1 / (p - 1)}` holds, the complexity ratio `complexityGrid / complexityDet` tends to
`0` as `ε → 0⁺`. -/
theorem tendsto_complexityGrid_div_complexityDet_nhdsGT_zero {x₀ C : ℝ} {L p M : ℕ}
    (hp : 2 ≤ p) (hM : 0 < M) (hC0 : 0 < C) (hC1 : C < 1)
    (hB : 1 < x₀ * (L : ℝ) ^ (1 / ((p : ℝ) - 1))) :
    Filter.Tendsto
      (fun ε : ℝ ↦ complexityGrid p M C ε / complexityDet x₀ L p C ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hp_pos : 0 < p := by omega
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp
  set B : ℝ := x₀ * (L : ℝ) ^ (1 / ((p : ℝ) - 1))
  have hB0 : 0 < B := zero_lt_one.trans hB
  set b : ℝ := Real.log B
  have hb : 0 < b := Real.log_pos hB
  set γ : ℝ := Real.log p / Real.log (1 / C)
  have hγ : 0 < γ :=
    div_pos (Real.log_pos hp1) (Real.log_pos (one_lt_one_div hC0 hC1))
  set K₂ : ℝ := (1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1))
  set s : ℝ := ((p * M : ℕ) : ℝ) / γ
  have hu_atTop :
      Filter.Tendsto (fun ε : ℝ ↦ (1 / ε) ^ γ) (𝓝[>] 0) Filter.atTop := by
    have hinv : Filter.Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.congr fun ε ↦ (one_div ε).symm
    exact (tendsto_rpow_atTop hγ).comp hinv
  have hdecay :
      Filter.Tendsto (fun u : ℝ ↦ K₂ * (u ^ s * Real.exp (-b * u))) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).const_mul K₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hdecay.comp hu_atTop) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_nonneg (complexityGrid_pos hp_pos hM hC0 hC1 hε).le
      (Real.rpow_pos_of_pos hB0 _).le
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1ε : 0 < 1 / ε := one_div_pos.mpr hε
    have hpow_eq : (1 / ε) ^ (p * M) = ((1 / ε) ^ γ) ^ s := by
      dsimp [s]
      rw [← Real.rpow_mul h1ε.le, mul_div_cancel₀ _ hγ.ne', Real.rpow_natCast]
    have hdet_eq :
        complexityDet x₀ L p C ε = Real.exp (b * (1 / ε) ^ γ) := by
      unfold complexityDet
      exact Real.rpow_def_of_pos hB0 ((1 / ε) ^ γ)
    unfold complexityGrid
    change K₂ * (1 / ε) ^ (p * M) / complexityDet x₀ L p C ε ≤
      K₂ * (((1 / ε) ^ γ) ^ s * Real.exp (-b * (1 / ε) ^ γ))
    rw [hpow_eq, hdet_eq, neg_mul, Real.exp_neg, div_eq_mul_inv, mul_assoc]

private lemma one_lt_seed_mul_rpow_of_two_le_L {x₀ : ℝ} {L p : ℕ}
    (hx₀ : 1 ≤ x₀) (hL : 2 ≤ L) (hp : 2 ≤ p) :
    1 < x₀ * (L : ℝ) ^ (1 / ((p : ℝ) - 1)) := by
  have hp_cast : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hr_pos : 0 < 1 / ((p : ℝ) - 1) := div_pos one_pos (by linarith)
  have hL_gt : 1 < (L : ℝ) := by exact_mod_cast hL
  have hLr_gt : 1 < (L : ℝ) ^ (1 / ((p : ℝ) - 1)) := Real.one_lt_rpow hL_gt hr_pos
  nlinarith

private lemma one_lt_seed_mul_rpow_of_two_le_seed {x₀ : ℝ} {L p : ℕ}
    (hx₀ : 2 ≤ x₀) (hL : 1 ≤ L) (hp : 2 ≤ p) :
    1 < x₀ * (L : ℝ) ^ (1 / ((p : ℝ) - 1)) := by
  have hp_cast : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hr_nn : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have hL_ge : 1 ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have hLr_ge : 1 ≤ (L : ℝ) ^ (1 / ((p : ℝ) - 1)) := Real.one_le_rpow hL_ge hr_nn
  nlinarith

/-- Corollary of `tendsto_complexityGrid_div_complexityDet_nhdsGT_zero` for `L ≥ 2` and initial
seed size `x₀ ≥ 1`. -/
theorem tendsto_complexityGrid_div_complexityDet_nhdsGT_zero_of_two_le_L
    {x₀ C : ℝ} {L p M : ℕ} (hx₀ : 1 ≤ x₀) (hL : 2 ≤ L) (hp : 2 ≤ p) (hM : 0 < M)
    (hC0 : 0 < C) (hC1 : C < 1) :
    Filter.Tendsto
      (fun ε : ℝ ↦ complexityGrid p M C ε / complexityDet x₀ L p C ε)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_complexityGrid_div_complexityDet_nhdsGT_zero hp hM hC0 hC1
    (one_lt_seed_mul_rpow_of_two_le_L hx₀ hL hp)

/-- Corollary of `tendsto_complexityGrid_div_complexityDet_nhdsGT_zero` for initial seed size
`x₀ ≥ 2` and `L ≥ 1`. -/
theorem tendsto_complexityGrid_div_complexityDet_nhdsGT_zero_of_two_le_seed
    {x₀ C : ℝ} {L p M : ℕ} (hx₀ : 2 ≤ x₀) (hL : 1 ≤ L) (hp : 2 ≤ p) (hM : 0 < M)
    (hC0 : 0 < C) (hC1 : C < 1) :
    Filter.Tendsto
      (fun ε : ℝ ↦ complexityGrid p M C ε / complexityDet x₀ L p C ε)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_complexityGrid_div_complexityDet_nhdsGT_zero hp hM hC0 hC1
    (one_lt_seed_mul_rpow_of_two_le_seed hx₀ hL hp)

/-- In the single-map singleton-seed case `x₀ = 1` and `L = 1`, `complexityDet 1 1 p C ε = 1`
identically. -/
@[simp, grind =]
theorem complexityDet_one_one (p : ℕ) (C ε : ℝ) :
    complexityDet 1 1 p C ε = 1 := by
  simp [complexityDet]

/-- When `x₀ = 1` and `L = 1`, the ratio `complexityGrid p M C ε / complexityDet 1 1 p C ε`
diverges to `+∞` as `ε → 0⁺` for any `p > 0`, `M > 0`, and `0 < C < 1`. -/
theorem tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero_atTop
    {p M : ℕ} (hp : 0 < p) (hM : 0 < M) {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    Filter.Tendsto
      (fun ε : ℝ ↦ complexityGrid p M C ε / complexityDet 1 1 p C ε)
      (𝓝[>] 0) Filter.atTop := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  have hα : 0 < (p * M : ℝ) / ((p * M : ℝ) + 1) := div_pos hβ (by linarith)
  set K₂ : ℝ := (1 - C ^ ((p * M : ℝ) / ((p * M : ℝ) + 1))) ^ (-((p * M : ℝ) + 1))
  have hK₂_pos : 0 < K₂ :=
    Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one hC0.le hC1 hα)) _
  have hinv : Filter.Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.congr fun ε ↦ (one_div ε).symm
  have hpow : Filter.Tendsto (fun ε : ℝ ↦ (1 / ε) ^ (p * M)) (𝓝[>] 0) Filter.atTop :=
    hinv.atTop_pow₀ (Nat.mul_pos hp hM).ne'
  have hmul : Filter.Tendsto (fun ε : ℝ ↦ K₂ * (1 / ε) ^ (p * M)) (𝓝[>] 0) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hK₂_pos hpow
  refine hmul.congr fun ε ↦ ?_
  simp [complexityGrid, K₂]

/-- Counterexample in the `x₀ = 1, L = 1` case: the ratio
`complexityGrid p M C ε / complexityDet 1 1 p C ε` does not converge to `0` as `ε → 0⁺`. -/
theorem not_tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero
    {p M : ℕ} (hp : 0 < p) (hM : 0 < M) {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    ¬ Filter.Tendsto
      (fun ε : ℝ ↦ complexityGrid p M C ε / complexityDet 1 1 p C ε)
      (𝓝[>] 0) (𝓝 0) := by
  intro h0
  have hatTop :=
    tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero_atTop hp hM hC0 hC1
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      complexityGrid p M C ε / complexityDet 1 1 p C ε < 1 :=
    h0.eventually (gt_mem_nhds zero_lt_one)
  have hge : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 ≤ complexityGrid p M C ε / complexityDet 1 1 p C ε :=
    hatTop.eventually_ge_atTop 1
  obtain ⟨ε, hε_lt, hε_ge⟩ := (hlt.and hge).exists
  exact not_lt_of_ge hε_ge hε_lt

/-! ### Classical IFS (`p = 1`) complexity and `C → 1⁻` asymptotics -/

/-- Complexity function `(1 / ε)^{\log L / \log(1 / C)}` of the deterministic algorithm for a
classical iterated function system (`p = 1`) with `L` contractions and contraction factor `C`. -/
@[expose]
noncomputable def complexityIFS (L : ℕ) (C ε : ℝ) : ℝ :=
  (1 / ε) ^ (Real.log L / Real.log (1 / C))

theorem complexityIFS_def (L : ℕ) (C ε : ℝ) :
    complexityIFS L C ε = (1 / ε) ^ (Real.log L / Real.log (1 / C)) :=
  rfl

/-- `complexityIFS L C ε` is strictly positive whenever `ε > 0`. -/
theorem complexityIFS_pos (L : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < complexityIFS L C ε :=
  Real.rpow_pos_of_pos (one_div_pos.mpr hε) _

/-- Linear point-count recurrence bound `x_{k + 1} ≤ L x_k ⇒ x_k ≤ L^k x_0` for a classical IFS
(`p = 1`). -/
theorem ifsRecurrence_bound {L : ℕ} {x : ℕ → ℝ}
    (hstep : ∀ k, x (k + 1) ≤ (L : ℝ) * x k) (k : ℕ) :
    x k ≤ (L : ℝ) ^ k * x 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      x (k + 1) ≤ (L : ℝ) * x k := hstep k
      _ ≤ (L : ℝ) * ((L : ℝ) ^ k * x 0) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg L)
      _ = (L : ℝ) ^ (k + 1) * x 0 := by
        rw [pow_succ]
        ring

/-- Change-of-base identity `L^{\log(1 / ε) / \log(1 / C)} = complexityIFS L C ε` for `L > 0`,
`0 < C < 1`, and `ε > 0`. -/
theorem rpow_log_inv_eq_complexityIFS {L : ℕ} (hL : 0 < L) {C ε : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hε : 0 < ε) :
    (L : ℝ) ^ (Real.log (1 / ε) / Real.log (1 / C)) = complexityIFS L C ε :=
  rpow_log_inv_eq (Nat.cast_pos.mpr hL) hC0 hC1 hε

/-- As `C → 1⁻`, `1 / \log(1 / C)` diverges to `+∞`. -/
theorem tendsto_inv_log_inv_nhdsLT_one :
    Filter.Tendsto (fun C : ℝ ↦ 1 / Real.log (1 / C)) (𝓝[<] 1) Filter.atTop := by
  have hlog : Filter.Tendsto (fun C : ℝ ↦ Real.log (1 / C)) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun C : ℝ ↦ Real.log (1 / C)) 1 := by
        have h1 : ContinuousAt (fun C : ℝ ↦ 1 / C) 1 :=
          continuousAt_const.div continuousAt_id one_ne_zero
        exact (Real.continuousAt_log (by norm_num : (1 : ℝ) / 1 ≠ 0)).comp h1
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with C ⟨hC0, hC1⟩
      exact Real.log_pos (one_lt_one_div hC0 hC1)
  have hinv : Filter.Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[>] 0) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.congr fun t ↦ (one_div t).symm
  exact hinv.comp hlog

/-- As `C → 1⁻`, for any fixed `ε ∈ (0, 1)`, `p ≥ 2`, `M > 0`, and non-degenerate base
`1 < x₀ L^{1 / (p - 1)}`, the complexity ratio `complexityGrid p M C ε / complexityDet x₀ L p C ε`
tends to `0`. -/
theorem tendsto_complexityGrid_div_complexityDet_nhdsLT_one {x₀ ε : ℝ} {L p M : ℕ}
    (hp : 2 ≤ p) (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hB : 1 < x₀ * (L : ℝ) ^ (1 / ((p : ℝ) - 1))) :
    Filter.Tendsto
      (fun C : ℝ ↦ complexityGrid p M C ε / complexityDet x₀ L p C ε)
      (𝓝[<] 1) (𝓝 0) := by
  have hp_pos : 0 < p := by omega
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hM)
  have hβ1 : 0 < (p * M : ℝ) + 1 := by linarith
  set β : ℝ := (p * M : ℝ)
  set α : ℝ := β / (β + 1)
  have hα0 : 0 < α := div_pos hβ hβ1
  have hα1 : α < 1 := (div_lt_one hβ1).mpr (by linarith)
  set B : ℝ := x₀ * (L : ℝ) ^ (1 / ((p : ℝ) - 1))
  have hB0 : 0 < B := zero_lt_one.trans hB
  set b : ℝ := Real.log B
  have hb : 0 < b := Real.log_pos hB
  set c : ℝ := Real.log (1 / ε) * Real.log p
  have hc : 0 < c :=
    mul_pos (Real.log_pos (one_lt_one_div hε0 hε1)) (Real.log_pos hp1)
  set M_const : ℝ := (1 / ε) ^ (p * M) * (2 / α) ^ (β + 1)
  have hdecay :
      Filter.Tendsto
        (fun w : ℝ ↦ M_const * (w ^ (β + 1) * Real.exp (-(b * c) * w)))
        Filter.atTop (𝓝 0) := by
    simpa using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β + 1) (b * c) (mul_pos hb hc)).const_mul
        M_const
  have hexp_neg1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hdecay.comp tendsto_inv_log_inv_nhdsLT_one) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with C ⟨hC0, hC1⟩
    exact div_nonneg (complexityGrid_pos hp_pos hM hC0 hC1 hε0).le
      (Real.rpow_pos_of_pos hB0 _).le
  · filter_upwards [Ioo_mem_nhdsLT hexp_neg1_lt] with C ⟨hC_low, hC1⟩
    have hC0 : 0 < C := (Real.exp_pos (-1)).trans hC_low
    set t : ℝ := Real.log (1 / C)
    have ht0 : 0 < t := Real.log_pos (one_lt_one_div hC0 hC1)
    have ht1 : t < 1 := by
      dsimp [t]
      rw [one_div, Real.log_inv]
      have hlogC : -1 < Real.log C := by
        have := Real.log_lt_log (Real.exp_pos (-1)) hC_low
        rwa [Real.log_exp] at this
      linarith
    set w : ℝ := 1 / t
    have hw0 : 0 < w := one_div_pos.mpr ht0
    have hCα_eq : C ^ α = Real.exp (-α * t) := by
      rw [Real.rpow_def_of_pos hC0]
      congr 1
      dsimp [t]
      rw [one_div, Real.log_inv]
      ring
    have h1_sub_ge : α / (2 * w) ≤ 1 - C ^ α := by
      have hexp_ge : 1 + α * t ≤ Real.exp (α * t) := by
        linarith [Real.add_one_le_exp (α * t)]
      have hpos_1at : 0 < 1 + α * t := by positivity
      have hexp_neg_le : Real.exp (-α * t) ≤ 1 / (1 + α * t) := by
        rw [neg_mul, Real.exp_neg, one_div]
        exact inv_anti₀ hpos_1at hexp_ge
      have hsub1 : α * t / (1 + α * t) ≤ 1 - C ^ α := by
        rw [hCα_eq]
        have hident : 1 - 1 / (1 + α * t) = α * t / (1 + α * t) := by
          field_simp [hpos_1at.ne']
          ring
        linarith
      have h1at_le : 1 + α * t ≤ 2 := by nlinarith
      have hdiv_le : α * t / 2 ≤ α * t / (1 + α * t) :=
        div_le_div_of_nonneg_left (mul_pos hα0 ht0).le hpos_1at h1at_le
      have hrew : α / (2 * w) = α * t / 2 := by
        dsimp [w]
        field_simp [ht0.ne']
      exact (hrew ▸ hdiv_le).trans hsub1
    have hK2_le :
        (1 - C ^ α) ^ (-(β + 1)) ≤ (2 / α) ^ (β + 1) * w ^ (β + 1) := by
      have hlow_pos : 0 < α / (2 * w) := div_pos hα0 (mul_pos two_pos hw0)
      have hinv_le : (1 - C ^ α) ^ (-(β + 1)) ≤ (α / (2 * w)) ^ (-(β + 1)) := by
        rw [Real.rpow_neg (hlow_pos.trans_le h1_sub_ge).le, Real.rpow_neg hlow_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlow_pos _)
          (Real.rpow_le_rpow hlow_pos.le h1_sub_ge hβ1.le)
      have hrhs_eq : (α / (2 * w)) ^ (-(β + 1)) = (2 / α) ^ (β + 1) * w ^ (β + 1) := by
        rw [Real.rpow_neg hlow_pos.le, ← Real.inv_rpow hlow_pos.le]
        have hinv_frac : (α / (2 * w))⁻¹ = (2 / α) * w := by
          field_simp [hα0.ne', hw0.ne']
        rw [hinv_frac, Real.mul_rpow (div_pos two_pos hα0).le hw0.le]
      exact hrhs_eq ▸ hinv_le
    have hdet_ge : Real.exp ((b * c) * w) ≤ complexityDet x₀ L p C ε := by
      have hexp_u : (1 / ε) ^ (Real.log p / t) = Real.exp (c * w) := by
        rw [Real.rpow_def_of_pos (one_div_pos.mpr hε0)]
        congr 1
        dsimp [c, w]
        ring
      have hcw_le : c * w ≤ Real.exp (c * w) := by
        linarith [Real.add_one_le_exp (c * w)]
      unfold complexityDet
      change Real.exp ((b * c) * w) ≤ B ^ ((1 / ε) ^ (Real.log p / t))
      rw [hexp_u, Real.rpow_def_of_pos hB0]
      exact Real.exp_le_exp.mpr (by
        calc
          b * c * w = b * (c * w) := by ring
          _ ≤ b * Real.exp (c * w) := mul_le_mul_of_nonneg_left hcw_le hb.le)
    have hdet_inv_le :
        (complexityDet x₀ L p C ε)⁻¹ ≤ Real.exp (-(b * c) * w) := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hdet_ge
    unfold complexityGrid
    change (1 - C ^ α) ^ (-(β + 1)) * (1 / ε) ^ (p * M) / complexityDet x₀ L p C ε ≤
      M_const * (w ^ (β + 1) * Real.exp (-(b * c) * w))
    rw [div_eq_mul_inv]
    have hnum_nn : 0 ≤ (1 / ε) ^ (p * M) := pow_nonneg (one_div_pos.mpr hε0).le _
    calc
      (1 - C ^ α) ^ (-(β + 1)) * (1 / ε) ^ (p * M) * (complexityDet x₀ L p C ε)⁻¹
        ≤ ((2 / α) ^ (β + 1) * w ^ (β + 1)) * (1 / ε) ^ (p * M) *
            Real.exp (-(b * c) * w) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right hK2_le hnum_nn)
            hdet_inv_le
            (inv_nonneg.mpr (Real.rpow_pos_of_pos hB0 _).le)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos two_pos hα0).le _)
              (Real.rpow_nonneg hw0.le _)) hnum_nn)
      _ = M_const * (w ^ (β + 1) * Real.exp (-(b * c) * w)) := by
        dsimp [M_const]
        ring

/-- Corollary of `tendsto_complexityGrid_div_complexityDet_nhdsLT_one` for `L ≥ 2` and `x₀ ≥ 1`. -/
theorem tendsto_complexityGrid_div_complexityDet_nhdsLT_one_of_two_le_L
    {x₀ ε : ℝ} {L p M : ℕ} (hx₀ : 1 ≤ x₀) (hL : 2 ≤ L) (hp : 2 ≤ p) (hM : 0 < M)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto
      (fun C : ℝ ↦ complexityGrid p M C ε / complexityDet x₀ L p C ε)
      (𝓝[<] 1) (𝓝 0) :=
  tendsto_complexityGrid_div_complexityDet_nhdsLT_one hp hM hε0 hε1
    (one_lt_seed_mul_rpow_of_two_le_L hx₀ hL hp)

/-- Corollary of `tendsto_complexityGrid_div_complexityDet_nhdsLT_one` for `x₀ ≥ 2` and `L ≥ 1`. -/
theorem tendsto_complexityGrid_div_complexityDet_nhdsLT_one_of_two_le_seed
    {x₀ ε : ℝ} {L p M : ℕ} (hx₀ : 2 ≤ x₀) (hL : 1 ≤ L) (hp : 2 ≤ p) (hM : 0 < M)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto
      (fun C : ℝ ↦ complexityGrid p M C ε / complexityDet x₀ L p C ε)
      (𝓝[<] 1) (𝓝 0) :=
  tendsto_complexityGrid_div_complexityDet_nhdsLT_one hp hM hε0 hε1
    (one_lt_seed_mul_rpow_of_two_le_seed hx₀ hL hp)

/-- When `x₀ = 1` and `L = 1`, the ratio `complexityGrid p M C ε / complexityDet 1 1 p C ε`
diverges to `+∞` as `C → 1⁻` for any `p > 0`, `M > 0`, and `ε > 0`. -/
theorem tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one_atTop
    {p M : ℕ} (hp : 0 < p) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun C : ℝ ↦ complexityGrid p M C ε / complexityDet 1 1 p C ε)
      (𝓝[<] 1) Filter.atTop := by
  have hβ : 0 < (p * M : ℝ) := mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hM)
  have hβ1 : 0 < (p * M : ℝ) + 1 := by linarith
  set α : ℝ := (p * M : ℝ) / ((p * M : ℝ) + 1)
  have hα : 0 < α := div_pos hβ hβ1
  have hsub : Filter.Tendsto (fun C : ℝ ↦ 1 - C ^ α) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun C : ℝ ↦ 1 - C ^ α) 1 :=
        continuousAt_const.sub (continuousAt_id.rpow_const (Or.inl one_ne_zero))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with C ⟨hC0, hC1⟩
      exact sub_pos.mpr (Real.rpow_lt_one hC0.le hC1 hα)
  have hrpow :
      Filter.Tendsto (fun C : ℝ ↦ (1 - C ^ α) ^ (-((p * M : ℝ) + 1))) (𝓝[<] 1) Filter.atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hβ1)).comp hsub
  have hpow_pos : 0 < (1 / ε) ^ (p * M) := pow_pos (one_div_pos.mpr hε) _
  have hmul :
      Filter.Tendsto
        (fun C : ℝ ↦ (1 - C ^ α) ^ (-((p * M : ℝ) + 1)) * (1 / ε) ^ (p * M))
        (𝓝[<] 1) Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hpow_pos hrpow
  refine hmul.congr fun C ↦ ?_
  simp [complexityGrid, α]

/-- Counterexample in the `x₀ = 1, L = 1` case as `C → 1⁻`: the ratio
`complexityGrid p M C ε / complexityDet 1 1 p C ε` does not converge to `0`. -/
theorem not_tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one
    {p M : ℕ} (hp : 0 < p) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ¬ Filter.Tendsto
      (fun C : ℝ ↦ complexityGrid p M C ε / complexityDet 1 1 p C ε)
      (𝓝[<] 1) (𝓝 0) := by
  intro h0
  have hatTop :=
    tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one_atTop hp hM hε
  have hlt : ∀ᶠ C : ℝ in 𝓝[<] 1,
      complexityGrid p M C ε / complexityDet 1 1 p C ε < 1 :=
    h0.eventually (gt_mem_nhds zero_lt_one)
  have hge : ∀ᶠ C : ℝ in 𝓝[<] 1,
      1 ≤ complexityGrid p M C ε / complexityDet 1 1 p C ε :=
    hatTop.eventually_ge_atTop 1
  obtain ⟨C, hC_lt, hC_ge⟩ := (hlt.and hge).exists
  exact not_lt_of_ge hC_ge hC_lt

end Papers.arxiv_1905_09725
