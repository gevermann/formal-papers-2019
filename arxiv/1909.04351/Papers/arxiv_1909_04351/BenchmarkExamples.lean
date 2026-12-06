module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Licio Romao, Kostas Margellos, Giuseppe
   Notarstefano, Antonis Papachristodoulou, "Subgradient averaging for multi-agent optimisation
   with different constraint sets", arXiv:1909.04351v2, https://arxiv.org/abs/1909.04351. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1909_04351.Counterexample
public import Papers.arxiv_1909_04351.NetworkExamples

/-!
# Quadratic Benchmark Convergence, Formalization Notes Checks, and Robust Regression

This module formalizes the explicit Algorithm 1 run on the two-agent quadratic benchmark,
companion discrepancy counterexamples/checks, and the robust `ℓ₁` linear regression problem:

1. Quadratic benchmark convergence and discrepancy checks (`alg1Ex1State`, `alg1Ex1X`, `alg1Ex1Z`,
   `alg1Ex1G`, `alg1Ex1D`, `isAlg1Trajectory_alg1Ex1`, `ex1_alg1_convergence_rate`,
   `ex1_alg1_iterate_convergence`, `gradEx1_xHat_exact_vs_app73`,
   `norm_equiv_convergence_counterexample`, `sqrtStepSize_weight_zero_vs_pos`).
2. Robust linear regression (`robustRegObj`, `convexOn_robustRegObj`, `subgradBoundOn_robustRegObj`,
   `robustReg_convexCompactProblem`, `robustReg_convergence`, `robustReg_example2_30_4`).

## Main declarations

* `alg1Ex1State`, `alg1Ex1X`, `alg1Ex1Z`, `alg1Ex1G`, `alg1Ex1D`, `isAlg1Trajectory_alg1Ex1`,
  `ex1_alg1_convergence_rate`, `ex1_alg1_iterate_convergence`, `gradEx1_xHat_exact_vs_app73`,
  `norm_equiv_convergence_counterexample`, `sqrtStepSize_weight_zero_vs_pos`.
* `robustRegObj`, `robustRegObj_def`, `robustRegObj_apply`, `convexOn_robustRegObj`,
  `subgradBoundOn_robustRegObj`, `robustReg_convexCompactProblem`, `robustReg_convergence`,
  `robustReg_example2_30_4`.

## Source correspondence

Formalizes Section 5.1 and Section 5.2 (Equation (6)), together with numerical discrepancy
witnesses for Appendices 7.3, 7.5, and 7.6 of Romao, Margellos, Notarstefano, and
Papachristodoulou (`arXiv:1909.04351v2`).

## Formalization notes

* Appendix 7.3: lists `\nabla f_1(\hat{x}_1^\star) = [12, -4]^T` and
  `\nabla f_2(\hat{x}_2^\star) = [13.68, -3.94]^T`, whereas exact differentiation yields
  `[6.4, -1.2]^T` and `[6.13, -2.06]^T` (`gradEx1_xHat_exact_vs_app73`).
* Appendix 7.5: deduces convergence of `\sum_i \|x_i(k) - x^\star\|_2` from convergence of
  `\sum_i \|x_i(k) - x^\star\|_2^2` via norm equivalence on `\mathbb{R}^{n\times m}`, which fails
  when the limit is nonzero (`norm_equiv_convergence_counterexample`).
* Appendix 7.6: uses `\alpha(r) = a(1 - 1/\sqrt{r + 1})` as a denominator for `r = 0, \dots, k`,
  even though `\alpha(0) = 0 \notin (0, 1)` while the ratio bound holds for `r \ge 1`
  (`sqrtStepSize_weight_zero_vs_pos`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1909_04351

/-! ### 1. Quadratic Benchmark Convergence and Formalization Notes Witnesses -/

section Ex1AndNotes

/-- Explicit subgradient averaging primal iterate sequence for the two-agent quadratic benchmark
initialized at `![xHat1Ex1, xHat2Ex1]` using `avgMatrixTwo` and exact gradients `gradEx1`. -/
@[expose] noncomputable def alg1Ex1State (c : ℕ → ℝ) : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  Nat.rec ![xHat1Ex1, xHat2Ex1] fun k xk ↦
    let zk : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ∑ j, avgMatrixTwo i j • xk j
    let gk : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ gradEx1 i (zk i)
    let dk : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ∑ j, avgMatrixTwo i j • gk j
    fun i ↦ Optimization.metricProj (XEx1 i) (zk i - c k • dk i)

/-- Definitional unfolding of `alg1Ex1State`. -/
theorem alg1Ex1State_def (c : ℕ → ℝ) :
    alg1Ex1State c = Nat.rec ![xHat1Ex1, xHat2Ex1] (fun k xk ↦
      let zk : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ∑ j, avgMatrixTwo i j • xk j
      let gk : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ gradEx1 i (zk i)
      let dk : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ∑ j, avgMatrixTwo i j • gk j
      fun i ↦ Optimization.metricProj (XEx1 i) (zk i - c k • dk i)) := rfl

/-- Initial value of `alg1Ex1State`. -/
@[simp, grind =]
theorem alg1Ex1State_zero (c : ℕ → ℝ) :
    alg1Ex1State c 0 = ![xHat1Ex1, xHat2Ex1] := rfl

/-- Primal sequence for the explicit subgradient averaging run on the two-agent quadratic
benchmark. -/
@[expose] noncomputable def alg1Ex1X (c : ℕ → ℝ) (k : ℕ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  alg1Ex1State c k

/-- Consensus-averaged state sequence for the explicit subgradient averaging run on the two-agent
quadratic benchmark. -/
@[expose] noncomputable def alg1Ex1Z (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  ∑ j, avgMatrixTwo i j • alg1Ex1X c k j

/-- Exact gradient sequence evaluated along `alg1Ex1Z`. -/
@[expose] noncomputable def alg1Ex1G (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  gradEx1 i (alg1Ex1Z c k i)

/-- Averaged gradient sequence for the explicit subgradient averaging run on the two-agent
quadratic benchmark. -/
@[expose] noncomputable def alg1Ex1D (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  ∑ j, avgMatrixTwo i j • alg1Ex1G c k j

/-- Definitional unfolding of `alg1Ex1X`. -/
theorem alg1Ex1X_def (c : ℕ → ℝ) : alg1Ex1X c = alg1Ex1State c := rfl

/-- Definitional unfolding of `alg1Ex1Z`. -/
theorem alg1Ex1Z_def (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) :
    alg1Ex1Z c k i = ∑ j, avgMatrixTwo i j • alg1Ex1X c k j := rfl

/-- Definitional unfolding of `alg1Ex1G`. -/
theorem alg1Ex1G_def (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) :
    alg1Ex1G c k i = gradEx1 i (alg1Ex1Z c k i) := rfl

/-- Definitional unfolding of `alg1Ex1D`. -/
theorem alg1Ex1D_def (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) :
    alg1Ex1D c k i = ∑ j, avgMatrixTwo i j • alg1Ex1G c k j := rfl

/-- Recursive step of `alg1Ex1State`. -/
@[simp, grind =]
theorem alg1Ex1State_succ (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) :
    alg1Ex1State c (k + 1) i =
      Optimization.metricProj (XEx1 i) (alg1Ex1Z c k i - c k • alg1Ex1D c k i) := rfl

/-- Initial primal iterate of `alg1Ex1X`. -/
@[simp, grind =]
theorem alg1Ex1X_zero (c : ℕ → ℝ) : alg1Ex1X c 0 = ![xHat1Ex1, xHat2Ex1] := rfl

/-- Projected primal update of `alg1Ex1X`. -/
@[simp, grind =]
theorem alg1Ex1X_succ (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) :
    alg1Ex1X c (k + 1) i =
      Optimization.metricProj (XEx1 i) (alg1Ex1Z c k i - c k • alg1Ex1D c k i) := rfl

/-- Evaluation formula for `alg1Ex1Z`. -/
@[simp, grind =]
theorem alg1Ex1Z_apply (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) :
    alg1Ex1Z c k i = ∑ j, avgMatrixTwo i j • alg1Ex1X c k j := rfl

/-- Evaluation formula for `alg1Ex1G`. -/
@[simp, grind =]
theorem alg1Ex1G_apply (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) :
    alg1Ex1G c k i = gradEx1 i (alg1Ex1Z c k i) := rfl

/-- Evaluation formula for `alg1Ex1D`. -/
@[simp, grind =]
theorem alg1Ex1D_apply (c : ℕ → ℝ) (k : ℕ) (i : Fin 2) :
    alg1Ex1D c k i = ∑ j, avgMatrixTwo i j • alg1Ex1G c k j := rfl

/-- The explicit sequences `(alg1Ex1X c, alg1Ex1Z c, alg1Ex1G c, alg1Ex1D c)` satisfy
`IsAlg1Trajectory` for the two-agent quadratic benchmark and `fun _ ↦ avgMatrixTwo`. -/
theorem isAlg1Trajectory_alg1Ex1 (c : ℕ → ℝ) :
    IsAlg1Trajectory fEx1 XEx1 (fun _ ↦ avgMatrixTwo) c
      (alg1Ex1X c) (alg1Ex1Z c) (alg1Ex1G c) (alg1Ex1D c) := by
  refine ⟨fun i ↦ ?_, fun _ _ ↦ rfl,
    fun k i ↦ gradEx1_mem_hilbertSubdiff i (alg1Ex1Z c k i),
    fun _ _ ↦ rfl, fun k i ↦ alg1Ex1X_succ c k i⟩
  fin_cases i
  · exact xHat1Ex1_isMinOn.1
  · exact xHat2Ex1_isMinOn.1

/-- Running-average `O(log k / √k)` convergence rate for the subgradient averaging trajectory on
the two-agent quadratic benchmark under step size `sqrtStepSize 1`, specialized at `xStarEx1`. -/
theorem ex1_alg1_convergence_rate :
    (∃ C > 0, ∀ i j : Fin 2, ∀ k ≥ 2,
      ‖runningAvg (sqrtStepSize 1) (alg1Ex1X (sqrtStepSize 1)) k i -
          runningAvg (sqrtStepSize 1) (alg1Ex1X (sqrtStepSize 1)) k j‖ ≤
        C * (Real.log k / Real.sqrt k)) ∧
    (∀ i j : Fin 2,
      Filter.Tendsto
        (fun k ↦ ‖runningAvg (sqrtStepSize 1) (alg1Ex1X (sqrtStepSize 1)) k i -
          runningAvg (sqrtStepSize 1) (alg1Ex1X (sqrtStepSize 1)) k j‖)
        Filter.atTop (nhds 0)) ∧
    (∀ i : Fin 2, ∀ a : EuclideanSpace ℝ (Fin 2),
      MapClusterPt a Filter.atTop
          (fun k ↦ runningAvg (sqrtStepSize 1) (alg1Ex1X (sqrtStepSize 1)) k i) →
        a ∈ feasibleSet XEx1) ∧
    (∃ B₁ > 0, ∃ B₂ > 0, ∀ k ≥ 1,
      |∑ i, fEx1 i (runningAvg (sqrtStepSize 1) (alg1Ex1X (sqrtStepSize 1)) k i) -
          totalObj fEx1 xStarEx1| ≤
        B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k)) := by
  obtain ⟨h1, h2, h3, B₁, hB₁, B₂, hB₂, h4⟩ :=
    theo2_convergence_rate convexCompactProblem_ex1 networkWeightAssump_avgMatrixTwo
      (by norm_num : (0 : ℝ) < 1) (isAlg1Trajectory_alg1Ex1 (sqrtStepSize 1))
  exact ⟨h1, h2, h3, B₁, hB₁, B₂, hB₂, fun k hk ↦ h4 xStarEx1_isMinimizer k hk⟩

/-- Asymptotic convergence of all subgradient averaging iterates `alg1Ex1X c k i` to the unique
global minimizer `xStarEx1` under harmonic step sizes `c k = ηStep / (k + 1)` with `ηStep > 0`. -/
theorem ex1_alg1_iterate_convergence {ηStep : ℝ} (hηStep : 0 < ηStep) :
    let c : ℕ → ℝ := fun k ↦ ηStep / ((k : ℝ) + 1)
    ∀ i : Fin 2, Filter.Tendsto (fun k ↦ ‖alg1Ex1X c k i - xStarEx1‖) Filter.atTop (nhds 0) := by
  intro c
  obtain ⟨xStar, hxStar, hlim⟩ :=
    theo1_convergence_eta_div convexCompactProblem_ex1 networkWeightAssump_avgMatrixTwo hηStep
      (isAlg1Trajectory_alg1Ex1 c)
  rw [eq_xStarEx1_of_isMinimizer hxStar] at hlim
  exact hlim

/-- Exact gradients of `fEx1 0` at `xHat1Ex1` and `fEx1 1` at `xHat2Ex1`, demonstrating their
inequality with `[12, -4]ᵀ` and `[13.68, -3.94]ᵀ`. -/
theorem gradEx1_xHat_exact_vs_app73 :
    gradEx1 0 xHat1Ex1 = !₂[32 / 5, -6 / 5] ∧
      gradEx1 1 xHat2Ex1 = !₂[613 / 100, -103 / 50] ∧
      gradEx1 0 xHat1Ex1 ≠ !₂[12, -4] ∧
      gradEx1 1 xHat2Ex1 ≠ !₂[1368 / 100, -394 / 100] := by
  have hx10 : xHat1Ex1 0 = -1 := rfl
  have hx11 : xHat1Ex1 1 = 1 := rfl
  have hx20 : xHat2Ex1 0 = 1 / 2 := rfl
  have hx21 : xHat2Ex1 1 = 5 / 2 := rfl
  have hg0 : gradEx1 0 xHat1Ex1 = !₂[32 / 5, -6 / 5] := by
    ext j
    rw [gradEx1_apply]
    fin_cases j
    · simp only [Fin.isValue, ↓reduceIte, hx10, hx11]; norm_num
    · simp only [Fin.isValue, ↓reduceIte, hx10, hx11]
      norm_num
  have hg1 : gradEx1 1 xHat2Ex1 = !₂[613 / 100, -103 / 50] := by
    ext j
    rw [gradEx1_apply]
    fin_cases j
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hx20, hx21]
      norm_num
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hx20, hx21]
      norm_num
  refine ⟨hg0, hg1, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hg0.symm.trans h)
    simp only [Fin.isValue, Matrix.cons_val_zero] at h0
    norm_num at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hg1.symm.trans h)
    simp only [Fin.isValue, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- Counterexample showing that convergence of `∑ i, ‖Y k i‖ ^ 2` (and hence of the Frobenius norm)
to a nonzero constant `1` does not imply convergence of `∑ i, ‖Y k i‖`: the alternating sequence
keeps squared-norm sum identically `1` while the norm sum oscillates between `1` and `√2`. -/
theorem norm_equiv_convergence_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let Y : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k i ↦
      if Even k then (if i = 0 then e else 0) else (1 / Real.sqrt 2) • e
    (∀ k, ∑ i, ‖Y k i‖ ^ 2 = 1) ∧
      Filter.Tendsto (fun k ↦ Real.sqrt (∑ i, ‖Y k i‖ ^ 2)) Filter.atTop (nhds 1) ∧
      ¬ ∃ l, Filter.Tendsto (fun k ↦ ∑ i, ‖Y k i‖) Filter.atTop (nhds l) := by
  intro e Y
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e]
    nlinarith [norm_nonneg e]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heven_sq : ∀ t : ℕ, ∑ i, ‖Y (2 * t) i‖ ^ 2 = 1 := fun t ↦ by
    have hev : Even (2 * t) := even_two_mul t
    simp [Y, hev, Fin.sum_univ_two, he_norm]
  have hodd_sq : ∀ t : ℕ, ∑ i, ‖Y (2 * t + 1) i‖ ^ 2 = 1 := fun t ↦ by
    have hodd : ¬ Even (2 * t + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr (even_two_mul t)
    simp only [Y, hodd, ↓reduceIte, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg
      (by positivity : 0 ≤ 1 / Real.sqrt 2), he_norm, mul_one, div_pow, one_pow, hs2_sq]
    norm_num
  have hsq_eq : ∀ k, ∑ i, ‖Y k i‖ ^ 2 = 1 := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · exact heven_sq t
    · exact hodd_sq t
  have heven_sum : ∀ t : ℕ, ∑ i, ‖Y (2 * t) i‖ = 1 := fun t ↦ by
    have hev : Even (2 * t) := even_two_mul t
    simp [Y, hev, Fin.sum_univ_two, he_norm]
  have hodd_sum : ∀ t : ℕ, ∑ i, ‖Y (2 * t + 1) i‖ = Real.sqrt 2 := fun t ↦ by
    have hodd : ¬ Even (2 * t + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr (even_two_mul t)
    simp only [Y, hodd, ↓reduceIte, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg
      (by positivity : 0 ≤ 1 / Real.sqrt 2), he_norm, mul_one]
    field_simp [hs2_pos.ne']
    linarith [hs2_sq]
  refine ⟨hsq_eq, ?_, ?_⟩
  · simp_rw [hsq_eq, Real.sqrt_one]
    exact tendsto_const_nhds
  · rintro ⟨l, hlim⟩
    have h2 : Filter.Tendsto (fun t : ℕ ↦ 2 * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun t ht ↦ by omega⟩
    have h21 : Filter.Tendsto (fun t : ℕ ↦ 2 * t + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun t ht ↦ by omega⟩
    have hl1 : l = 1 := tendsto_nhds_unique (hlim.comp h2) (by
      simpa only [Function.comp_def, heven_sum] using tendsto_const_nhds)
    have hl2 : l = Real.sqrt 2 := tendsto_nhds_unique (hlim.comp h21) (by
      simpa only [Function.comp_def, hodd_sum] using tendsto_const_nhds)
    have hsq12 : (1 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := by rw [← hl1, hl2]
    rw [one_pow, hs2_sq] at hsq12
    norm_num at hsq12

/-- For `β₁ ∈ (0, 1)` and `α r = ((1 - β₁) / 2) * (1 - sqrtStepSize 1 r)`, the identity
`1 - β₁ - 2 * α k = (1 - β₁) * sqrtStepSize 1 k` holds for all `k`, the initial weight `α 0 = 0`
lies outside `(0, 1)`, and for every `r ≥ 1` one has `α r ∈ (0, 1)` together with the ratio bound
`sqrtStepSize 1 r ^ 2 / α r ≤ (4 / ((1 - β₁) / 2)) * sqrtStepSize 1 r ^ 2`. -/
theorem sqrtStepSize_weight_zero_vs_pos {β₁ : ℝ} (hβ₁ : β₁ ∈ Set.Ioo 0 1) :
    let a : ℝ := (1 - β₁) / 2
    let α : ℕ → ℝ := fun r ↦ a * (1 - sqrtStepSize 1 r)
    (∀ k : ℕ, 1 - β₁ - 2 * α k = (1 - β₁) * sqrtStepSize 1 k) ∧
      α 0 = 0 ∧
      α 0 ∉ Set.Ioo (0 : ℝ) 1 ∧
      ∀ r ≥ 1, α r ∈ Set.Ioo (0 : ℝ) 1 ∧
        sqrtStepSize 1 r ^ 2 / α r ≤ (4 / a) * sqrtStepSize 1 r ^ 2 := by
  intro a α
  have ha_pos : 0 < a := by dsimp only [a]; linarith [hβ₁.2]
  have ha_lt : a < 1 / 2 := by dsimp only [a]; linarith [hβ₁.1]
  have hid : ∀ k : ℕ, 1 - β₁ - 2 * α k = (1 - β₁) * sqrtStepSize 1 k := fun k ↦ by
    dsimp only [α, a]
    ring
  have hα0 : α 0 = 0 := by
    dsimp only [α]
    rw [sqrtStepSize_apply]
    norm_num
  refine ⟨hid, hα0, fun hmem ↦ by linarith [hmem.1, hα0], fun r hr ↦ ?_⟩
  have hr_cast : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set s : ℝ := Real.sqrt ((r : ℝ) + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = (r : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hs_ge : 4 / 3 ≤ s := by
    by_contra hlt
    have hprod : 0 < (4 / 3 - s) * (4 / 3 + s) := mul_pos (by linarith) (by linarith)
    nlinarith [hs_sq, hr_cast]
  have hc_le : sqrtStepSize 1 r ≤ 3 / 4 := by
    rw [sqrtStepSize_apply]
    change 1 / s ≤ 3 / 4
    rw [div_le_iff₀ hs_pos]
    linarith
  have hc_pos : 0 < sqrtStepSize 1 r := sqrtStepSize_pos zero_lt_one r
  have hα_ge : a / 4 ≤ α r := by
    dsimp only [α]
    nlinarith [ha_pos, hc_le]
  have hα_pos : 0 < α r := by linarith
  have hα_lt : α r < 1 := by
    dsimp only [α]
    nlinarith [ha_pos, ha_lt, hc_pos]
  refine ⟨⟨hα_pos, hα_lt⟩, ?_⟩
  have hinv : 1 / α r ≤ 4 / a := by
    rw [div_le_div_iff₀ hα_pos ha_pos]
    linarith
  have hsq_nn : 0 ≤ sqrtStepSize 1 r ^ 2 := sq_nonneg _
  calc sqrtStepSize 1 r ^ 2 / α r
      = (1 / α r) * sqrtStepSize 1 r ^ 2 := by ring
    _ ≤ (4 / a) * sqrtStepSize 1 r ^ 2 := mul_le_mul_of_nonneg_right hinv hsq_nn

end Ex1AndNotes

/-! ### 2. Robust Linear Regression (`ℓ₁` Loss on Euclidean Balls) -/

section Example2

/-- Local robust linear regression objective `|y i - ⟪b i, x⟫_ℝ|` for agent `i`. -/
@[expose] noncomputable def robustRegObj {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |y i - ⟪b i, x⟫_ℝ|

/-- Definitional unfolding of `robustRegObj`. -/
theorem robustRegObj_def {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    robustRegObj y b i x = |y i - ⟪b i, x⟫_ℝ| := rfl

/-- Evaluation formula for `robustRegObj`. -/
@[simp, grind =]
theorem robustRegObj_apply {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    robustRegObj y b i x = |y i - ⟪b i, x⟫_ℝ| := rfl

/-- Each local robust linear regression objective `robustRegObj y b i` is convex on `ℝⁿ`. -/
theorem convexOn_robustRegObj {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ConvexOn ℝ Set.univ (robustRegObj y b i) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  simp only [robustRegObj_apply, smul_eq_mul]
  have hid : y i - ⟪b i, s • u + t • v⟫_ℝ =
      s * (y i - ⟪b i, u⟫_ℝ) + t * (y i - ⟪b i, v⟫_ℝ) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hy : y i = s * y i + t * y i := by rw [← add_mul, hst, one_mul]
    linarith
  rw [hid]
  calc |s * (y i - ⟪b i, u⟫_ℝ) + t * (y i - ⟪b i, v⟫_ℝ)|
      ≤ |s * (y i - ⟪b i, u⟫_ℝ)| + |t * (y i - ⟪b i, v⟫_ℝ)| := abs_add_le _ _
    _ = s * |y i - ⟪b i, u⟫_ℝ| + t * |y i - ⟪b i, v⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]

/-- Every Hilbert subgradient of `robustRegObj y b i` has norm at most `‖b i‖`. -/
theorem subgradBoundOn_robustRegObj {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    SubgradBoundOn (robustRegObj y b i) Set.univ ‖b i‖ := by
  refine ⟨norm_nonneg (b i), fun x _ ξ hξ ↦ ?_⟩
  rw [Optimization.mem_hilbertSubdiff_iff] at hξ
  have hstep := hξ (x + ξ)
  simp only [robustRegObj_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hstep
  have hcs : |y i - ⟪b i, x + ξ⟫_ℝ| - |y i - ⟪b i, x⟫_ℝ| ≤ ‖b i‖ * ‖ξ‖ := by
    have hdiff : (y i - ⟪b i, x + ξ⟫_ℝ) - (y i - ⟪b i, x⟫_ℝ) = -⟪b i, ξ⟫_ℝ := by
      rw [inner_add_right]
      ring
    calc |y i - ⟪b i, x + ξ⟫_ℝ| - |y i - ⟪b i, x⟫_ℝ|
        ≤ |(y i - ⟪b i, x + ξ⟫_ℝ) - (y i - ⟪b i, x⟫_ℝ)| := abs_sub_abs_le_abs_sub _ _
      _ = |⟪b i, ξ⟫_ℝ| := by rw [hdiff, abs_neg]
      _ ≤ ‖b i‖ * ‖ξ‖ := abs_real_inner_le_norm (b i) ξ
  have hquad : ‖ξ‖ ^ 2 ≤ ‖b i‖ * ‖ξ‖ := by linarith
  by_cases h0 : ‖ξ‖ = 0
  · rw [h0]
    exact norm_nonneg (b i)
  · have hpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by linarith [show ‖ξ‖ * ‖ξ‖ = ‖ξ‖ ^ 2 from (sq ‖ξ‖).symm]) hpos

/-- For `c > 0`, robust linear regression over `Metric.closedBall 0 c` satisfies
`ConvexCompactProblem`. -/
theorem robustReg_convexCompactProblem {m n : ℕ} (y : Fin m → ℝ)
    (b : Fin m → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c) :
    ConvexCompactProblem (robustRegObj y b) (fun _ : Fin m ↦ Metric.closedBall 0 c) := by
  refine ⟨fun i ↦ convexOn_robustRegObj y b i,
    fun _ ↦ ⟨isCompact_closedBall 0 c, convex_closedBall 0 c⟩, ⟨0, mem_interior.mpr ?_⟩⟩
  refine ⟨Metric.ball 0 c, fun _ hz ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hc⟩
  exact mem_feasibleSet_iff.mpr fun _ ↦ Metric.ball_subset_closedBall hz

/-- Convergence and `O(log k / √k)` convergence rate for distributed subgradient averaging
trajectories initialized at `0` on the robust linear regression problem over
`Metric.closedBall 0 c`. -/
theorem robustReg_convergence {m n T : ℕ} [NeZero m]
    (y : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 < c) {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    (hA : NetworkWeightAssump A T η) {step : ℕ → ℝ} (hstep : IsIterateStepSize step)
    {ηStep : ℝ} (hηStep : 0 < ηStep) :
    (∃ x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n),
      x 0 = 0 ∧ IsAlg1Trajectory (robustRegObj y b) (fun _ ↦ Metric.closedBall 0 c) A step
        x z g d ∧
      ∃ xStar, IsMinimizer (robustRegObj y b) (fun _ ↦ Metric.closedBall 0 c) xStar ∧
        ∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0)) ∧
    (∃ x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n),
      x 0 = 0 ∧ IsAlg1Trajectory (robustRegObj y b) (fun _ ↦ Metric.closedBall 0 c) A
        (sqrtStepSize ηStep) x z g d ∧
      (∃ C > 0, ∀ i j : Fin m, ∀ k ≥ 2,
        ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
          C * (Real.log k / Real.sqrt k)) ∧
      (∀ i j : Fin m,
        Filter.Tendsto
          (fun k ↦ ‖runningAvg (sqrtStepSize ηStep) x k i -
            runningAvg (sqrtStepSize ηStep) x k j‖)
          Filter.atTop (nhds 0)) ∧
      (∀ i : Fin m, ∀ a : EuclideanSpace ℝ (Fin n),
        MapClusterPt a Filter.atTop (fun k ↦ runningAvg (sqrtStepSize ηStep) x k i) →
          a ∈ feasibleSet (fun _ : Fin m ↦ Metric.closedBall 0 c)) ∧
      (∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinimizer (robustRegObj y b) (fun _ ↦ Metric.closedBall 0 c) xStar →
        ∀ k ≥ 1,
          |∑ i, robustRegObj y b i (runningAvg (sqrtStepSize ηStep) x k i) -
              totalObj (robustRegObj y b) xStar| ≤
            B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k))) := by
  have hprob := robustReg_convexCompactProblem y b hc
  have hx₀ : ∀ i : Fin m, (0 : Fin m → EuclideanSpace ℝ (Fin n)) i ∈ Metric.closedBall 0 c :=
    fun _ ↦ Metric.mem_closedBall_self hc.le
  obtain ⟨x₁, z₁, g₁, d₁, hx₁0, htraj₁⟩ := exists_alg1Trajectory A step hprob hx₀
  obtain ⟨x₂, z₂, g₂, d₂, hx₂0, htraj₂⟩ :=
    exists_alg1Trajectory A (sqrtStepSize ηStep) hprob hx₀
  exact ⟨⟨x₁, z₁, g₁, d₁, hx₁0, htraj₁, theo1_convergence hprob hA hstep htraj₁⟩,
    ⟨x₂, z₂, g₂, d₂, hx₂0, htraj₂, theo2_convergence_rate hprob hA hηStep htraj₂⟩⟩

/-- Concrete `m = 30, n = 4, c = 5` robust linear regression instantiation over the complete
averaging network `fun _ ↦ completeAvgMatrix 30`. -/
theorem robustReg_example2_30_4 (y : Fin 30 → ℝ)
    (b : Fin 30 → EuclideanSpace ℝ (Fin 4))
    {step : ℕ → ℝ} (hstep : IsIterateStepSize step)
    {ηStep : ℝ} (hηStep : 0 < ηStep) :
    (∃ x z g d : ℕ → Fin 30 → EuclideanSpace ℝ (Fin 4),
      x 0 = 0 ∧ IsAlg1Trajectory (robustRegObj y b) (fun _ ↦ Metric.closedBall 0 5)
        (fun _ ↦ completeAvgMatrix 30) step x z g d ∧
      ∃ xStar, IsMinimizer (robustRegObj y b) (fun _ ↦ Metric.closedBall 0 5) xStar ∧
        ∀ i : Fin 30, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0)) ∧
    (∃ x z g d : ℕ → Fin 30 → EuclideanSpace ℝ (Fin 4),
      x 0 = 0 ∧ IsAlg1Trajectory (robustRegObj y b) (fun _ ↦ Metric.closedBall 0 5)
        (fun _ ↦ completeAvgMatrix 30) (sqrtStepSize ηStep) x z g d ∧
      (∃ C > 0, ∀ i j : Fin 30, ∀ k ≥ 2,
        ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
          C * (Real.log k / Real.sqrt k)) ∧
      (∀ i j : Fin 30,
        Filter.Tendsto
          (fun k ↦ ‖runningAvg (sqrtStepSize ηStep) x k i -
            runningAvg (sqrtStepSize ηStep) x k j‖)
          Filter.atTop (nhds 0)) ∧
      (∀ i : Fin 30, ∀ a : EuclideanSpace ℝ (Fin 4),
        MapClusterPt a Filter.atTop (fun k ↦ runningAvg (sqrtStepSize ηStep) x k i) →
          a ∈ feasibleSet (fun _ : Fin 30 ↦ Metric.closedBall 0 5)) ∧
      (∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin 4)},
        IsMinimizer (robustRegObj y b) (fun _ ↦ Metric.closedBall 0 5) xStar →
        ∀ k ≥ 1,
          |∑ i, robustRegObj y b i (runningAvg (sqrtStepSize ηStep) x k i) -
              totalObj (robustRegObj y b) xStar| ≤
            B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k))) :=
  robustReg_convergence y b (by norm_num : (0 : ℝ) < 5)
    (networkWeightAssump_completeAvgMatrix (by norm_num : 2 ≤ 30)) hstep hηStep

end Example2

end Papers.arxiv_1909_04351
