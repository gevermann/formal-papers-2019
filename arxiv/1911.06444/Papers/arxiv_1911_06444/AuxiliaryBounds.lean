module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "Bounds to the Normal
   Approximation for Linear Recursions with Two Effects", arXiv:1911.06444v1,
   https://arxiv.org/abs/1911.06444. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_06444.Defs

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Auxiliary Ratio, Moment, and Stein Remainder Bounds

Variance positivity, ratio bounds for `r_{X,n}` and `r_{Y,n}` (Lemma 2.1), and second and fourth
moment bounds for `U_{X,n+1}`, `U_{Y,n+1}`, `Γ_{X,Δ,n}`, and `Γ_{Y,Λ,n}` for two-effect linear
recursions (`arXiv:1911.06444v1`).

## Main declarations

* `Papers.arxiv_1911_06444.lambdaSq_pos_of_cond1`,
  `Papers.arxiv_1911_06444.variance_pos_of_cond1`: variance positivity under Condition 1.1.
* `Papers.arxiv_1911_06444.bound_rRatioX_pow_sub_one`,
  `Papers.arxiv_1911_06444.bound_rRatioY_pow_sub_one`: Lemma 2.1 ratio bounds for
  `|r_{X,n}^p - 1|` and `|r_{Y,n}^p - 1|`.
* `Papers.arxiv_1911_06444.bound_std_X_div_succ`,
  `Papers.arxiv_1911_06444.bound_gammaTermX_sq`,
  `Papers.arxiv_1911_06444.bound_gammaTermY_sq`,
  `Papers.arxiv_1911_06444.bound_gammaTermX_fourth`,
  `Papers.arxiv_1911_06444.bound_gammaTermY_fourth`,
  `Papers.arxiv_1911_06444.integral_uTermX_sq_le_one`,
  `Papers.arxiv_1911_06444.integral_uTermY_sq_le_one`,
  `Papers.arxiv_1911_06444.bound_uTermX_fourth`,
  `Papers.arxiv_1911_06444.bound_uTermY_fourth`: moment bounds for `Γ` and `U`.

## Source correspondence

* Section 2 (`arXiv:1911.06444v1`): Lemma 2.1
  (`bound_rRatioX_pow_sub_one`, `bound_rRatioY_pow_sub_one`).
* Section 3 (`arXiv:1911.06444v1`): moment bounds for `Γ_{X,Δ,n}`, `Γ_{Y,Λ,n}`, `U_{X,n+1}`,
  and `U_{Y,n+1}`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_06444

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

section VariancePositivity

/-- Positivity of `λ_a^2` from `HasLinearLimit a aLim`. -/
private lemma lambdaSq_pos_of_hasLinearLimit {k : ℕ} {a : ℕ → Fin k → ℝ} {aLim : Fin k → ℝ}
    (hlim : HasLinearLimit a aLim) : 0 < lambdaSq aLim := by
  obtain ⟨_, i, _, _, hi0, _⟩ := hasLinearLimit_iff.mp hlim
  rw [lambdaSq_def]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi0)
    (Finset.single_le_sum (fun m _ ↦ sq_nonneg (aLim m)) (Finset.mem_univ i))

/-- Positivity of `λ_a^2` under Condition 1.1. -/
theorem lambdaSq_pos_of_cond1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {X : ℕ → Ω → ℝ} {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 : ℝ}
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2) :
    0 < lambdaSq aLim :=
  lambdaSq_pos_of_hasLinearLimit (linearRecursionCond1_iff.mp hc1).1

/-- Positivity of `Var(X_n)` for all `n ≥ 0` under Condition 1.1. -/
theorem variance_pos_of_cond1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {X : ℕ → Ω → ℝ} {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 : ℝ}
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2) (n : ℕ) :
    0 < variance (X n) P := by
  have hlam : 0 < lambdaSq aLim := lambdaSq_pos_of_cond1 hc1
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, hCX2, _, hbound⟩ := linearRecursionCond1_iff.mp hc1
  have h1m : 0 < 1 - δX2 := by linarith
  have hpos : 0 < CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n) :=
    mul_pos (mul_pos (sq_pos_of_pos hCX2) (pow_pos hlam n)) (pow_pos h1m (2 * n))
  exact lt_of_lt_of_le hpos (hbound n).2.2.1

/-- `MemLp` property for the linear combination `∑ i, a_{n,i} X_{n,i}`. -/
private lemma memLp_linComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ) {n : ℕ} {p : ℝ≥0∞}
    (hXm : MemLp (X n) p P) :
    MemLp (fun ω ↦ ∑ i : Fin k, a n i * Xcopy n i ω) p P := by
  have hcopy : ∀ i : Fin k, MemLp (fun ω ↦ a n i * Xcopy n i ω) p P := fun i ↦
    (((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n i).memLp_iff (p := p)).2 hXm |>.const_mul _
  have heq : (fun ω ↦ ∑ i : Fin k, a n i * Xcopy n i ω) =
      ∑ i ∈ Finset.univ, fun ω ↦ a n i * Xcopy n i ω := by
    ext ω; simp
  rw [heq]
  exact Finset.sum_induction _ (fun f ↦ MemLp f p P) (fun _ _ hf hg ↦ hf.add hg)
    (by simp) (fun i _ ↦ hcopy i)

/-- Variance of the independent linear combination `∑ i, a_{n,i} X_{n,i}` equals
`λ_{a,n}^2 Var(X_n)`. -/
theorem variance_linComb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ) (hXm : ∀ n, MemLp (X n) 2 P) (n : ℕ) :
    variance (fun ω ↦ ∑ i : Fin k, a n i * Xcopy n i ω) P = lambdaSq (a n) * variance (X n) P := by
  have hind := (isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.1 n
  have hcopy_mem : ∀ i : Fin k, MemLp (fun ω ↦ a n i * Xcopy n i ω) 2 P := fun i ↦
    (((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n i).memLp_iff (p := 2)).2 (hXm n)
      |>.const_mul _
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin k)))
      fun i j ↦ IndepFun (fun ω ↦ a n i * Xcopy n i ω) (fun ω ↦ a n j * Xcopy n j ω) P := by
    intro i _ j _ hij
    exact (hind.indepFun ((Option.some_injective (Fin k)).ne hij)).comp
      (measurable_const_mul _) (measurable_const_mul _)
  have hsum_eq : (fun ω ↦ ∑ i : Fin k, a n i * Xcopy n i ω) =
      ∑ i : Fin k, fun ω ↦ a n i * Xcopy n i ω := by
    ext ω; simp
  rw [hsum_eq, IndepFun.variance_sum (fun i _ ↦ hcopy_mem i) hpair, lambdaSq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_const_mul,
    ((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n i).variance_eq]

/-- `L^2` triangle inequality for standard deviations of sums of square-integrable variables. -/
private lemma abs_sqrt_variance_add_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    |√(variance (fun ω ↦ U ω + V ω) P) - √(variance U P)| ≤ √(variance V P) := by
  have hsub_le : ∀ {A B : Ω → ℝ}, MemLp A 2 P → MemLp B 2 P →
      √(variance (fun ω ↦ A ω + B ω) P) ≤ √(variance A P) + √(variance B P) := by
    intro A B hA hB
    set A0 : Ω → ℝ := fun ω ↦ A ω - ∫ ω', A ω' ∂P
    set B0 : Ω → ℝ := fun ω ↦ B ω - ∫ ω', B ω' ∂P
    have hA0 : MemLp A0 2 P := hA.sub (memLp_const _)
    have hB0 : MemLp B0 2 P := hB.sub (memLp_const _)
    have hAB : MemLp (fun ω ↦ A ω + B ω) 2 P := hA.add hB
    have hAB_int : ∫ ω', (A ω' + B ω') ∂P = (∫ ω', A ω' ∂P) + ∫ ω', B ω' ∂P :=
      integral_add (hA.integrable one_le_two) (hB.integrable one_le_two)
    have hvarA : ∫ ω, A0 ω ^ 2 ∂P = variance A P :=
      (variance_eq_integral hA.aemeasurable).symm
    have hvarB : ∫ ω, B0 ω ^ 2 ∂P = variance B P :=
      (variance_eq_integral hB.aemeasurable).symm
    have hvarAB : variance (fun ω ↦ A ω + B ω) P = ∫ ω, (A0 ω + B0 ω) ^ 2 ∂P := by
      rw [variance_eq_integral hAB.aemeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [A0, B0, hAB_int]
      ring
    have hcs : (∫ ω, A0 ω * B0 ω ∂P) ^ 2 ≤ variance A P * variance B P := by
      rw [← hvarA, ← hvarB]
      exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA0 hB0
    have hcs_le : ∫ ω, A0 ω * B0 ω ∂P ≤ √(variance A P) * √(variance B P) := by
      rw [← sqrt_mul (variance_nonneg A P)]
      exact Real.le_sqrt_of_sq_le hcs
    have hexp : ∫ ω, (A0 ω + B0 ω) ^ 2 ∂P =
        (∫ ω, A0 ω ^ 2 ∂P) + 2 * (∫ ω, A0 ω * B0 ω ∂P) + ∫ ω, B0 ω ^ 2 ∂P := by
      have hi1 : Integrable (fun ω ↦ A0 ω ^ 2) P := hA0.integrable_sq
      have hi2 : Integrable (fun ω ↦ 2 * (A0 ω * B0 ω)) P :=
        ((hA0.fun_mul hB0).integrable le_rfl).const_mul 2
      have hi3 : Integrable (fun ω ↦ B0 ω ^ 2) P := hB0.integrable_sq
      calc
        ∫ ω, (A0 ω + B0 ω) ^ 2 ∂P =
            ∫ ω, (A0 ω ^ 2 + 2 * (A0 ω * B0 ω) + B0 ω ^ 2) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
        _ = (∫ ω, (A0 ω ^ 2 + 2 * (A0 ω * B0 ω)) ∂P) + ∫ ω, B0 ω ^ 2 ∂P :=
          integral_add (hi1.add hi2) hi3
        _ = (∫ ω, A0 ω ^ 2 ∂P) + (∫ ω, 2 * (A0 ω * B0 ω) ∂P) + ∫ ω, B0 ω ^ 2 ∂P := by
          rw [integral_add hi1 hi2]
        _ = (∫ ω, A0 ω ^ 2 ∂P) + 2 * (∫ ω, A0 ω * B0 ω ∂P) + ∫ ω, B0 ω ^ 2 ∂P := by
          rw [integral_const_mul]
    rw [hvarAB]
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), ?_⟩
    rw [hexp, hvarA, hvarB]
    have hsq : (√(variance A P) + √(variance B P)) ^ 2 =
        variance A P + 2 * (√(variance A P) * √(variance B P)) + variance B P := by
      calc
        (√(variance A P) + √(variance B P)) ^ 2 =
            √(variance A P) ^ 2 + 2 * (√(variance A P) * √(variance B P)) +
              √(variance B P) ^ 2 := by ring
        _ = variance A P + 2 * (√(variance A P) * √(variance B P)) + variance B P := by
          rw [sq_sqrt (variance_nonneg A P), sq_sqrt (variance_nonneg B P)]
    linarith
  have h1 : √(variance (fun ω ↦ U ω + V ω) P) ≤ √(variance U P) + √(variance V P) :=
    hsub_le hU hV
  have h2 : √(variance U P) ≤ √(variance (fun ω ↦ U ω + V ω) P) + √(variance V P) := by
    have hUeq : U = fun ω ↦ (U + V) ω + (-V) ω := by ext ω; simp
    have hnegV : variance (-V) P = variance V P := by
      have hneg : (-V : Ω → ℝ) = fun ω ↦ (-1 : ℝ) * V ω := by ext ω; simp
      rw [hneg, variance_const_mul]
      norm_num
    have h := hsub_le (hU.add hV) hV.neg
    rw [← hUeq, hnegV] at h
    exact h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Standard deviation perturbation bound `|σ_{X,n+1} - λ_{a,n} σ_{X,n}| ≤ √(Var(Δ_n))`. -/
theorem abs_sqrt_variance_succ_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hXm : ∀ n, MemLp (X n) 2 P) (hΔm : ∀ n, MemLp (Δ n) 2 P) (n : ℕ) :
    |√(variance (X (n + 1)) P) - lambda (a n) * √(variance (X n) P)| ≤ √(variance (Δ n) P) := by
  have hsucc : X (n + 1) = fun ω ↦ (∑ i : Fin k, a n i * Xcopy n i ω) + Δ n ω :=
    funext ((isApproxLinearRecursion_iff.mp hX).2.2.2.2.1 n)
  have hlin_var : variance (fun ω ↦ ∑ i : Fin k, a n i * Xcopy n i ω) P =
      lambdaSq (a n) * variance (X n) P := variance_linComb_eq hX hXm n
  have hlin_sqrt : √(variance (fun ω ↦ ∑ i : Fin k, a n i * Xcopy n i ω) P) =
      lambda (a n) * √(variance (X n) P) := by
    rw [hlin_var, sqrt_mul (lambdaSq_nonneg _), lambda_def]
  rw [hsucc, ← hlin_sqrt]
  exact abs_sqrt_variance_add_sub_le (memLp_linComb hX (hXm n)) (hΔm n)

/-- Independence of `X_{n+1}` and `Y_{n+1}` under `IndepTwoRecursions`. -/
private lemma indepFun_X_succ_Y_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ) (n : ℕ) :
    IndepFun (X (n + 1)) (Y (n + 1)) P := by
  have hXeq : X (n + 1) =
      (fun t : ℝ × (Fin k → ℝ) × ℝ ↦ (∑ i : Fin k, a n i * t.2.1 i) + t.2.2) ∘
        (fun ω ↦ (X n ω, (fun i ↦ Xcopy n i ω), Δ n ω)) := by
    ext ω; exact (isApproxLinearRecursion_iff.mp hX).2.2.2.2.1 n ω
  have hYeq : Y (n + 1) =
      (fun t : ℝ × (Fin l → ℝ) × ℝ ↦ (∑ j : Fin l, b n j * t.2.1 j) + t.2.2) ∘
        (fun ω ↦ (Y n ω, (fun j ↦ Ycopy n j ω), Λ n ω)) := by
    ext ω; exact (isApproxLinearRecursion_iff.mp hY).2.2.2.2.1 n ω
  rw [hXeq, hYeq]
  exact (indepTwoRecursions_iff.mp hindep n).comp (by fun_prop) (by fun_prop)

/-- Variance additivity `Var(Z_{n+1}) = Var(X_{n+1}) + Var(Y_{n+1})`. -/
theorem variance_twoEffectSum_succ_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hXm : ∀ n, MemLp (X n) 2 P) (hYm : ∀ n, MemLp (Y n) 2 P) (n : ℕ) :
    variance (twoEffectSum X Y (n + 1)) P = variance (X (n + 1)) P + variance (Y (n + 1)) P := by
  have hZ : twoEffectSum X Y (n + 1) = X (n + 1) + Y (n + 1) :=
    funext (twoEffectSum_def X Y (n + 1))
  rw [hZ]
  exact (indepFun_X_succ_Y_succ hX hY hindep n).variance_add (hXm (n + 1)) (hYm (n + 1))

/-- Positivity of `Var(Z_{n+1})` for all `n ≥ 0` under Condition 1.1 for both effects. -/
theorem variance_twoEffectSum_pos_of_cond1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2) (n : ℕ) :
    0 < variance (twoEffectSum X Y (n + 1)) P := by
  have hXm : ∀ m, MemLp (X m) 2 P := fun m ↦ (linearRecursionCond1_iff.mp hc1X).2.2.2.2.2.2 m |>.1
  have hYm : ∀ m, MemLp (Y m) 2 P := fun m ↦ (linearRecursionCond1_iff.mp hc1Y).2.2.2.2.2.2 m |>.1
  rw [variance_twoEffectSum_succ_eq hX hY hindep hXm hYm n]
  exact add_pos (variance_pos_of_cond1 hc1X (n + 1)) (variance_pos_of_cond1 hc1Y (n + 1))

end VariancePositivity

section RatioBounds

/-- For nonnegative `u, v`, `|√u - √v| ≤ √|u - v|`. -/
private lemma abs_sqrt_sub_sqrt_le_sqrt_abs_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |√u - √v| ≤ √(|u - v|) := by
  have hsq : |√u - √v| ^ 2 ≤ |u - v| := by
    rw [sq_abs]
    rcases le_total (√u) (√v) with h | h
    · have h1 : (√u - √v) ^ 2 = (√v - √u) * (√v - √u) := by ring
      have h2 : √v - √u ≤ √v + √u := by linarith [sqrt_nonneg u]
      have h3 : (√v - √u) * (√v - √u) ≤ (√v - √u) * (√v + √u) :=
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h)
      have h4 : (√v - √u) * (√v + √u) = v - u := by
        calc
          (√v - √u) * (√v + √u) = √v ^ 2 - √u ^ 2 := by ring
          _ = v - u := by rw [sq_sqrt hv, sq_sqrt hu]
      have h5 : v - u ≤ |u - v| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · have h1 : (√u - √v) ^ 2 = (√u - √v) * (√u - √v) := by ring
      have h2 : √u - √v ≤ √u + √v := by linarith [sqrt_nonneg v]
      have h3 : (√u - √v) * (√u - √v) ≤ (√u - √v) * (√u + √v) :=
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h)
      have h4 : (√u - √v) * (√u + √v) = u - v := by
        calc
          (√u - √v) * (√u + √v) = √u ^ 2 - √v ^ 2 := by ring
          _ = u - v := by rw [sq_sqrt hu, sq_sqrt hv]
      have h5 : u - v ≤ |u - v| := le_abs_self _
      linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Bound `|λ_n σ_{X,n} - σ_{n+1}| ≤ 2 √(Var(Δ_n) + Var(Λ_n))` in the proof of Lemma 2.1. -/
private lemma abs_twoEffectLambda_mul_stdX_sub_stdZ_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hbal : ∀ n, |variance (X n) P - variance (Y n) P| ≤
      (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n)))
    (n : ℕ) :
    |twoEffectLambda a b n * √(variance (X n) P) -
        √(variance (twoEffectSum X Y (n + 1)) P)| ≤
      2 * √(variance (Δ n) P + variance (Λ n) P) := by
  have hXm : ∀ m, MemLp (X m) 2 P := fun m ↦ (linearRecursionCond1_iff.mp hc1X).2.2.2.2.2.2 m |>.1
  have hΔm : ∀ m, MemLp (Δ m) 2 P := fun m ↦ (linearRecursionCond1_iff.mp hc1X).2.2.2.2.2.2 m |>.2.1
  have hYm : ∀ m, MemLp (Y m) 2 P := fun m ↦ (linearRecursionCond1_iff.mp hc1Y).2.2.2.2.2.2 m |>.1
  have hΛm : ∀ m, MemLp (Λ m) 2 P := fun m ↦ (linearRecursionCond1_iff.mp hc1Y).2.2.2.2.2.2 m |>.2.1
  set SX : Ω → ℝ := fun ω ↦ ∑ i : Fin k, a n i * Xcopy n i ω
  set SY : Ω → ℝ := fun ω ↦ ∑ j : Fin l, b n j * Ycopy n j ω
  set S : Ω → ℝ := fun ω ↦ SX ω + SY ω
  set D : Ω → ℝ := fun ω ↦ Δ n ω + Λ n ω
  have hZeq : twoEffectSum X Y (n + 1) = fun ω ↦ S ω + D ω := by
    ext ω
    simp only [twoEffectSum_def, S, SX, SY, D,
      (isApproxLinearRecursion_iff.mp hX).2.2.2.2.1 n ω,
      (isApproxLinearRecursion_iff.mp hY).2.2.2.2.1 n ω]
    ring
  have hSX_mem : MemLp SX 2 P := memLp_linComb hX (hXm n)
  have hSY_mem : MemLp SY 2 P := memLp_linComb hY (hYm n)
  have hindS : IndepFun SX SY P := by
    have hSXc : SX = (fun t : ℝ × (Fin k → ℝ) × ℝ ↦ ∑ i : Fin k, a n i * t.2.1 i) ∘
        (fun ω ↦ (X n ω, (fun i ↦ Xcopy n i ω), Δ n ω)) := rfl
    have hSYc : SY = (fun t : ℝ × (Fin l → ℝ) × ℝ ↦ ∑ j : Fin l, b n j * t.2.1 j) ∘
        (fun ω ↦ (Y n ω, (fun j ↦ Ycopy n j ω), Λ n ω)) := rfl
    rw [hSXc, hSYc]
    exact (indepTwoRecursions_iff.mp hindep n).comp (by fun_prop) (by fun_prop)
  have hindD : IndepFun (Δ n) (Λ n) P :=
    (indepTwoRecursions_iff.mp hindep n).comp
      (φ := fun t : ℝ × (Fin k → ℝ) × ℝ ↦ t.2.2)
      (ψ := fun t : ℝ × (Fin l → ℝ) × ℝ ↦ t.2.2) (by fun_prop) (by fun_prop)
  have hvarS : variance S P =
      lambdaSq (a n) * variance (X n) P + lambdaSq (b n) * variance (Y n) P := by
    rw [hindS.variance_fun_add hSX_mem hSY_mem,
      variance_linComb_eq hX hXm n, variance_linComb_eq hY hYm n]
  have hvarD : variance D P = variance (Δ n) P + variance (Λ n) P :=
    hindD.variance_fun_add (hΔm n) (hΛm n)
  have hstep1 : |√(variance (twoEffectSum X Y (n + 1)) P) - √(variance S P)| ≤
      √(variance (Δ n) P + variance (Λ n) P) := by
    rw [hZeq, ← hvarD]
    exact abs_sqrt_variance_add_sub_le (hSX_mem.add hSY_mem) ((hΔm n).add (hΛm n))
  have hBeq : twoEffectLambda a b n * √(variance (X n) P) =
      √(twoEffectLambdaSq a b n * variance (X n) P) := by
    rw [twoEffectLambda_def, sqrt_mul (twoEffectLambdaSq_nonneg a b n)]
  have hdiff : |(lambdaSq (a n) * variance (X n) P + lambdaSq (b n) * variance (Y n) P) -
      twoEffectLambdaSq a b n * variance (X n) P| ≤ variance (Δ n) P + variance (Λ n) P := by
    have hsub : (lambdaSq (a n) * variance (X n) P + lambdaSq (b n) * variance (Y n) P) -
        twoEffectLambdaSq a b n * variance (X n) P =
        lambdaSq (b n) * (variance (Y n) P - variance (X n) P) := by
      rw [twoEffectLambdaSq_def]; ring
    rw [hsub, abs_mul, abs_of_nonneg (lambdaSq_nonneg _), abs_sub_comm]
    have hnonneg : 0 ≤ variance (Δ n) P + variance (Λ n) P :=
      add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
    by_cases hb0 : lambdaSq (b n) = 0
    · simp [hb0, hnonneg]
    · have hbpos : 0 < lambdaSq (b n) := lt_of_le_of_ne (lambdaSq_nonneg _) (Ne.symm hb0)
      have hmax : lambdaSq (b n) ≤ max (lambdaSq (a n)) (lambdaSq (b n)) := le_max_right _ _
      have hmaxpos : 0 < max (lambdaSq (a n)) (lambdaSq (b n)) := lt_of_lt_of_le hbpos hmax
      calc
        lambdaSq (b n) * |variance (X n) P - variance (Y n) P| ≤
            lambdaSq (b n) * ((variance (Δ n) P + variance (Λ n) P) /
              max (lambdaSq (a n)) (lambdaSq (b n))) :=
          mul_le_mul_of_nonneg_left (hbal n) hbpos.le
        _ = (lambdaSq (b n) / max (lambdaSq (a n)) (lambdaSq (b n))) *
              (variance (Δ n) P + variance (Λ n) P) := by ring
        _ ≤ 1 * (variance (Δ n) P + variance (Λ n) P) :=
          mul_le_mul_of_nonneg_right ((div_le_one hmaxpos).mpr hmax) hnonneg
        _ = variance (Δ n) P + variance (Λ n) P := one_mul _
  have hstep2 : |√(variance S P) - twoEffectLambda a b n * √(variance (X n) P)| ≤
      √(variance (Δ n) P + variance (Λ n) P) := by
    rw [hvarS, hBeq]
    refine le_trans (abs_sqrt_sub_sqrt_le_sqrt_abs_sub ?_ ?_) (Real.sqrt_le_sqrt hdiff)
    · exact add_nonneg (mul_nonneg (lambdaSq_nonneg _) (variance_nonneg _ _))
        (mul_nonneg (lambdaSq_nonneg _) (variance_nonneg _ _))
    · exact mul_nonneg (twoEffectLambdaSq_nonneg a b n) (variance_nonneg _ _)
  have htri : |twoEffectLambda a b n * √(variance (X n) P) -
      √(variance (twoEffectSum X Y (n + 1)) P)| ≤
      |√(variance S P) - twoEffectLambda a b n * √(variance (X n) P)| +
        |√(variance (twoEffectSum X Y (n + 1)) P) - √(variance S P)| := by
    have h1 := abs_sub_le (twoEffectLambda a b n * √(variance (X n) P)) (√(variance S P))
      (√(variance (twoEffectSum X Y (n + 1)) P))
    rw [abs_sub_comm (twoEffectLambda a b n * √(variance (X n) P)) (√(variance S P)),
      abs_sub_comm (√(variance S P)) (√(variance (twoEffectSum X Y (n + 1)) P))] at h1
    exact h1
  linarith

/-- Base case `p = 1` of Lemma 2.1 for `r_{X,n}`. -/
private lemma bound_rRatioX_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hbal : ∀ n, |variance (X n) P - variance (Y n) P| ≤
      (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n))) :
    ∃ Cr1 > 0, ∀ n, |rRatioX P X Y a b n - 1| ≤
      Cr1 * (((1 - δΔ2) / (1 - δX2)) ^ n + ((1 - δΛ2) / (1 - δY2)) ^ n) := by
  have hlamX_sq : 0 < lambdaSq aLim := lambdaSq_pos_of_cond1 hc1X
  have hlamY_sq : 0 < lambdaSq bLim := lambdaSq_pos_of_cond1 hc1Y
  have hlamX : 0 < lambda aLim := by rw [lambda_def]; exact sqrt_pos.mpr hlamX_sq
  have hlamY : 0 < lambda bLim := by rw [lambda_def]; exact sqrt_pos.mpr hlamY_sq
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, hCX2, hCΔ2, hbX⟩ := linearRecursionCond1_iff.mp hc1X
  obtain ⟨_, hδY2, hδYΛ, hδΛ1, hCY2, hCΛ2, hbY⟩ := linearRecursionCond1_iff.mp hc1Y
  have h1mX : 0 < 1 - δX2 := by linarith
  have h1mΔ : 0 < 1 - δΔ2 := by linarith
  have h1mY : 0 < 1 - δY2 := by linarith
  have h1mΛ : 0 < 1 - δΛ2 := by linarith
  set C1 : ℝ := (2 * CΔ2) / (CX2 * lambda aLim * (1 - δX2))
  set C2 : ℝ := (2 * CΛ2) / (CY2 * lambda bLim * (1 - δY2))
  have hC1 : 0 < C1 := div_pos (by linarith) (mul_pos (mul_pos hCX2 hlamX) h1mX)
  have hC2 : 0 < C2 := div_pos (by linarith) (mul_pos (mul_pos hCY2 hlamY) h1mY)
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun n ↦ ?_⟩
  have hσZ_pos : 0 < √(variance (twoEffectSum X Y (n + 1)) P) :=
    sqrt_pos.mpr (variance_twoEffectSum_pos_of_cond1 hX hY hindep hc1X hc1Y n)
  have hr_eq : |rRatioX P X Y a b n - 1| =
      |twoEffectLambda a b n * √(variance (X n) P) -
          √(variance (twoEffectSum X Y (n + 1)) P)| /
        √(variance (twoEffectSum X Y (n + 1)) P) := by
    rw [rRatioX_def, div_sub_one hσZ_pos.ne', abs_div, abs_of_pos hσZ_pos]
  have hnum_le : 2 * √(variance (Δ n) P + variance (Λ n) P) ≤
      2 * √(variance (Δ n) P) + 2 * √(variance (Λ n) P) := by
    have hsq : √(variance (Δ n) P + variance (Λ n) P) ≤
        √(variance (Δ n) P) + √(variance (Λ n) P) := by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), ?_⟩
      calc
        variance (Δ n) P + variance (Λ n) P ≤
            variance (Δ n) P + 2 * (√(variance (Δ n) P) * √(variance (Λ n) P)) +
              variance (Λ n) P := by
          linarith [mul_nonneg (sqrt_nonneg (variance (Δ n) P)) (sqrt_nonneg (variance (Λ n) P))]
        _ = (√(variance (Δ n) P) + √(variance (Λ n) P)) ^ 2 := by
          calc
            variance (Δ n) P + 2 * (√(variance (Δ n) P) * √(variance (Λ n) P)) +
                variance (Λ n) P =
                √(variance (Δ n) P) ^ 2 + 2 * (√(variance (Δ n) P) * √(variance (Λ n) P)) +
                  √(variance (Λ n) P) ^ 2 := by
              rw [sq_sqrt (variance_nonneg _ _), sq_sqrt (variance_nonneg _ _)]
            _ = (√(variance (Δ n) P) + √(variance (Λ n) P)) ^ 2 := by ring
    linarith
  have hσZ_ge_X : CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1) ≤
      √(variance (twoEffectSum X Y (n + 1)) P) := by
    have hXm : ∀ m, MemLp (X m) 2 P := fun m ↦ (hbX m).1
    have hYm : ∀ m, MemLp (Y m) 2 P := fun m ↦ (hbY m).1
    have hlow : (CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1)) ^ 2 ≤
        variance (twoEffectSum X Y (n + 1)) P := by
      rw [variance_twoEffectSum_succ_eq hX hY hindep hXm hYm n]
      have hsq : (CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1)) ^ 2 =
          CX2 ^ 2 * lambdaSq aLim ^ (n + 1) * (1 - δX2) ^ (2 * (n + 1)) := by
        rw [← lambda_pow_two_mul]
        ring
      rw [hsq]
      linarith [(hbX (n + 1)).2.2.1, variance_nonneg (Y (n + 1)) P]
    exact Real.le_sqrt_of_sq_le hlow
  have hσZ_ge_Y : CY2 * lambda bLim ^ (n + 1) * (1 - δY2) ^ (n + 1) ≤
      √(variance (twoEffectSum X Y (n + 1)) P) := by
    have hXm : ∀ m, MemLp (X m) 2 P := fun m ↦ (hbX m).1
    have hYm : ∀ m, MemLp (Y m) 2 P := fun m ↦ (hbY m).1
    have hlow : (CY2 * lambda bLim ^ (n + 1) * (1 - δY2) ^ (n + 1)) ^ 2 ≤
        variance (twoEffectSum X Y (n + 1)) P := by
      rw [variance_twoEffectSum_succ_eq hX hY hindep hXm hYm n]
      have hsq : (CY2 * lambda bLim ^ (n + 1) * (1 - δY2) ^ (n + 1)) ^ 2 =
          CY2 ^ 2 * lambdaSq bLim ^ (n + 1) * (1 - δY2) ^ (2 * (n + 1)) := by
        rw [← lambda_pow_two_mul]
        ring
      rw [hsq]
      linarith [(hbY (n + 1)).2.2.1, variance_nonneg (X (n + 1)) P]
    exact Real.le_sqrt_of_sq_le hlow
  have hΔ_le : √(variance (Δ n) P) ≤ CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n := by
    refine Real.sqrt_le_iff.mpr
      ⟨mul_nonneg (mul_nonneg hCΔ2.le (pow_nonneg hlamX.le n)) (pow_nonneg h1mΔ.le n), ?_⟩
    have hsq : (CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n) ^ 2 =
        CΔ2 ^ 2 * lambdaSq aLim ^ n * (1 - δΔ2) ^ (2 * n) := by
      rw [← lambda_pow_two_mul]; ring
    rw [hsq]
    exact (hbX n).2.2.2
  have hΛ_le : √(variance (Λ n) P) ≤ CΛ2 * lambda bLim ^ n * (1 - δΛ2) ^ n := by
    refine Real.sqrt_le_iff.mpr
      ⟨mul_nonneg (mul_nonneg hCΛ2.le (pow_nonneg hlamY.le n)) (pow_nonneg h1mΛ.le n), ?_⟩
    have hsq : (CΛ2 * lambda bLim ^ n * (1 - δΛ2) ^ n) ^ 2 =
        CΛ2 ^ 2 * lambdaSq bLim ^ n * (1 - δΛ2) ^ (2 * n) := by
      rw [← lambda_pow_two_mul]; ring
    rw [hsq]
    exact (hbY n).2.2.2
  have hterm1 : (2 * √(variance (Δ n) P)) / √(variance (twoEffectSum X Y (n + 1)) P) ≤
      C1 * ((1 - δΔ2) / (1 - δX2)) ^ n := by
    have hden_pos : 0 < CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1) :=
      mul_pos (mul_pos hCX2 (pow_pos hlamX (n + 1))) (pow_pos h1mX (n + 1))
    calc
      (2 * √(variance (Δ n) P)) / √(variance (twoEffectSum X Y (n + 1)) P) ≤
          (2 * (CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n)) /
            (CX2 * lambda aLim ^ (n + 1) * (1 - δX2) ^ (n + 1)) :=
        div_le_div₀ (by positivity) (by linarith) hden_pos hσZ_ge_X
      _ = C1 * ((1 - δΔ2) / (1 - δX2)) ^ n := by
        simp only [C1, pow_succ, div_pow]
        field_simp [hCX2.ne', hlamX.ne', h1mX.ne']
  have hterm2 : (2 * √(variance (Λ n) P)) / √(variance (twoEffectSum X Y (n + 1)) P) ≤
      C2 * ((1 - δΛ2) / (1 - δY2)) ^ n := by
    have hden_pos : 0 < CY2 * lambda bLim ^ (n + 1) * (1 - δY2) ^ (n + 1) :=
      mul_pos (mul_pos hCY2 (pow_pos hlamY (n + 1))) (pow_pos h1mY (n + 1))
    calc
      (2 * √(variance (Λ n) P)) / √(variance (twoEffectSum X Y (n + 1)) P) ≤
          (2 * (CΛ2 * lambda bLim ^ n * (1 - δΛ2) ^ n)) /
            (CY2 * lambda bLim ^ (n + 1) * (1 - δY2) ^ (n + 1)) :=
        div_le_div₀ (by positivity) (by linarith) hden_pos hσZ_ge_Y
      _ = C2 * ((1 - δΛ2) / (1 - δY2)) ^ n := by
        simp only [C2, pow_succ, div_pow]
        field_simp [hCY2.ne', hlamY.ne', h1mY.ne']
  calc
    |rRatioX P X Y a b n - 1| =
        |twoEffectLambda a b n * √(variance (X n) P) -
            √(variance (twoEffectSum X Y (n + 1)) P)| /
          √(variance (twoEffectSum X Y (n + 1)) P) := hr_eq
    _ ≤ (2 * √(variance (Δ n) P + variance (Λ n) P)) /
          √(variance (twoEffectSum X Y (n + 1)) P) :=
      div_le_div_of_nonneg_right
        (abs_twoEffectLambda_mul_stdX_sub_stdZ_le hX hY hindep hc1X hc1Y hbal n) hσZ_pos.le
    _ ≤ (2 * √(variance (Δ n) P) + 2 * √(variance (Λ n) P)) /
          √(variance (twoEffectSum X Y (n + 1)) P) :=
      div_le_div_of_nonneg_right hnum_le hσZ_pos.le
    _ = (2 * √(variance (Δ n) P)) / √(variance (twoEffectSum X Y (n + 1)) P) +
          (2 * √(variance (Λ n) P)) / √(variance (twoEffectSum X Y (n + 1)) P) :=
      add_div _ _ _
    _ ≤ C1 * ((1 - δΔ2) / (1 - δX2)) ^ n + C2 * ((1 - δΛ2) / (1 - δY2)) ^ n :=
      add_le_add hterm1 hterm2
    _ ≤ max C1 C2 * (((1 - δΔ2) / (1 - δX2)) ^ n + ((1 - δΛ2) / (1 - δY2)) ^ n) := by
      have hp1 : 0 ≤ ((1 - δΔ2) / (1 - δX2)) ^ n := pow_nonneg (div_nonneg h1mΔ.le h1mX.le) n
      have hp2 : 0 ≤ ((1 - δΛ2) / (1 - δY2)) ^ n := pow_nonneg (div_nonneg h1mΛ.le h1mY.le) n
      nlinarith [le_max_left C1 C2, le_max_right C1 C2]

/-- Lemma 2.1 for `r_{X,n}`: for every integer `p ≥ 1`,
`|r_{X,n}^p - 1| ≤ C_{r,p} (((1 - δ_{Δ,2}) / (1 - δ_{X,2}))^n + ((1 - δ_{Λ,2}) / (1 - δ_{Y,2}))^n)`.
-/
theorem bound_rRatioX_pow_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hbal : ∀ n, |variance (X n) P - variance (Y n) P| ≤
      (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n)))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ Cr > 0, ∀ n, |rRatioX P X Y a b n ^ p - 1| ≤
      Cr * (((1 - δΔ2) / (1 - δX2)) ^ n + ((1 - δΛ2) / (1 - δY2)) ^ n) := by
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, _, _, _⟩ := linearRecursionCond1_iff.mp hc1X
  obtain ⟨_, hδY2, hδYΛ, hδΛ1, _, _, _⟩ := linearRecursionCond1_iff.mp hc1Y
  obtain ⟨Cr1, hCr1_pos, hbase⟩ := bound_rRatioX_sub_one hX hY hindep hc1X hc1Y hbal
  have hu_le_two : ∀ n, ((1 - δΔ2) / (1 - δX2)) ^ n + ((1 - δΛ2) / (1 - δY2)) ^ n ≤ 2 := by
    intro n
    have hq1 : ((1 - δΔ2) / (1 - δX2)) ^ n ≤ 1 :=
      pow_le_one₀ (div_nonneg (by linarith) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith))
    have hq2 : ((1 - δΛ2) / (1 - δY2)) ^ n ≤ 1 :=
      pow_le_one₀ (div_nonneg (by linarith) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith))
    linarith
  induction p, hp using Nat.le_induction with
  | base =>
    exact ⟨Cr1, hCr1_pos, fun n ↦ by simpa using hbase n⟩
  | succ m hm ih =>
    obtain ⟨Crm, hCrm_pos, hih⟩ := ih
    refine ⟨(1 + 2 * Cr1) * Crm + Cr1, by positivity, fun n ↦ ?_⟩
    set r : ℝ := rRatioX P X Y a b n
    set u : ℝ := ((1 - δΔ2) / (1 - δX2)) ^ n + ((1 - δΛ2) / (1 - δY2)) ^ n
    have hu_nonneg : 0 ≤ u := add_nonneg
      (pow_nonneg (div_nonneg (by linarith) (by linarith)) n)
      (pow_nonneg (div_nonneg (by linarith) (by linarith)) n)
    have hr1 : |r - 1| ≤ Cr1 * u := hbase n
    have hr_abs : |r| ≤ 1 + 2 * Cr1 := by
      have h1 : |r - 1| ≤ 2 * Cr1 := by nlinarith [hu_le_two n]
      have h2 : |r| ≤ |r - 1| + 1 := by
        simpa using abs_add_le (r - 1) 1
      linarith
    have hid : r ^ (m + 1) - 1 = r * (r ^ m - 1) + (r - 1) := by ring
    calc
      |r ^ (m + 1) - 1| = |r * (r ^ m - 1) + (r - 1)| := by rw [hid]
      _ ≤ |r * (r ^ m - 1)| + |r - 1| := abs_add_le _ _
      _ = |r| * |r ^ m - 1| + |r - 1| := by rw [abs_mul]
      _ ≤ (1 + 2 * Cr1) * (Crm * u) + Cr1 * u :=
        add_le_add (mul_le_mul hr_abs (hih n) (abs_nonneg _) (by positivity)) hr1
      _ = ((1 + 2 * Cr1) * Crm + Cr1) * u := by ring

/-- Lemma 2.1 for `r_{Y,n}`: for every integer `p ≥ 1`,
`|r_{Y,n}^p - 1| ≤ C_{r,p} (((1 - δ_{Δ,2}) / (1 - δ_{X,2}))^n + ((1 - δ_{Λ,2}) / (1 - δ_{Y,2}))^n)`.
-/
theorem bound_rRatioY_pow_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hbal : ∀ n, |variance (X n) P - variance (Y n) P| ≤
      (variance (Δ n) P + variance (Λ n) P) / max (lambdaSq (a n)) (lambdaSq (b n)))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ Cr > 0, ∀ n, |rRatioY P X Y a b n ^ p - 1| ≤
      Cr * (((1 - δΔ2) / (1 - δX2)) ^ n + ((1 - δΛ2) / (1 - δY2)) ^ n) := by
  have hindep' : IndepTwoRecursions P Y Ycopy Λ X Xcopy Δ :=
    indepTwoRecursions_iff.mpr fun n ↦ (indepTwoRecursions_iff.mp hindep n).symm
  have hbal' : ∀ n, |variance (Y n) P - variance (X n) P| ≤
      (variance (Λ n) P + variance (Δ n) P) / max (lambdaSq (b n)) (lambdaSq (a n)) := by
    intro n
    rw [abs_sub_comm, add_comm (variance (Λ n) P), max_comm]
    exact hbal n
  obtain ⟨Cr, hCr_pos, hb⟩ := bound_rRatioX_pow_sub_one hY hX hindep' hc1Y hc1X hbal' hp
  refine ⟨Cr, hCr_pos, fun n ↦ ?_⟩
  have hreq : rRatioY P X Y a b n = rRatioX P Y X b a n := by
    have hlam : twoEffectLambda a b n = twoEffectLambda b a n := by
      simp only [twoEffectLambda_def, twoEffectLambdaSq_def, add_comm]
    have hsum : twoEffectSum X Y (n + 1) = twoEffectSum Y X (n + 1) := by
      ext ω; simp [twoEffectSum_def, add_comm]
    simp only [rRatioY_def, rRatioX_def, hlam, hsum]
  rw [hreq, add_comm (((1 - δΔ2) / (1 - δX2)) ^ n)]
  exact hb n

end RatioBounds

section GammaAndUBounds

/-- Uniform upper bound on `σ_{X,n} / σ_{X,n+1}` under Condition 1. -/
theorem bound_std_X_div_succ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2) :
    ∃ M > 0, ∀ n, √(variance (X n) P) / √(variance (X (n + 1)) P) ≤ M := by
  have hlam_sq : 0 < lambdaSq aLim := lambdaSq_pos_of_cond1 hc1
  have hlam : 0 < lambda aLim := by rw [lambda_def]; exact sqrt_pos.mpr hlam_sq
  obtain ⟨hlim, hδX2, hδXΔ, hδΔ1, hCX2, hCΔ2, hbX⟩ := linearRecursionCond1_iff.mp hc1
  have h1mX : 0 < 1 - δX2 := by linarith
  have h1mΔ : 0 < 1 - δΔ2 := by linarith
  have htend_lam : Tendsto (fun n ↦ lambda (a n)) atTop (𝓝 (lambda aLim)) := by
    have hcoord : ∀ i : Fin k, Tendsto (fun n ↦ a n i ^ 2) atTop (𝓝 (aLim i ^ 2)) := fun i ↦
      ((hasLinearLimit_iff.mp hlim).1 i).pow 2
    have hsum : Tendsto (fun n ↦ lambdaSq (a n)) atTop (𝓝 (lambdaSq aLim)) := by
      simp only [lambdaSq_def]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hcoord i).add ih
    simp only [lambda_def]
    exact (continuous_sqrt.tendsto _).comp hsum
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (htend_lam (Ioi_mem_nhds (by linarith : lambda aLim / 2 < lambda aLim)))
  set q : ℝ := (1 - δΔ2) / (1 - δX2)
  have hq_nonneg : 0 ≤ q := div_nonneg h1mΔ.le h1mX.le
  have hq_lt_one : q < 1 := (div_lt_one h1mX).mpr (by linarith)
  have htend_q : Tendsto (fun n ↦ (CΔ2 / CX2) * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul (CΔ2 / CX2)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp
    (htend_q (Iio_mem_nhds (by positivity : (0 : ℝ) < lambda aLim / 4)))
  set N : ℕ := max N1 N2
  have htail : ∀ n, N ≤ n → √(variance (X n) P) / √(variance (X (n + 1)) P) ≤ 4 / lambda aLim := by
    intro n hn
    have hlam_ge : lambda aLim / 2 ≤ lambda (a n) := (hN1 n (le_trans (le_max_left _ _) hn)).le
    have hq_le : (CΔ2 / CX2) * q ^ n ≤ lambda aLim / 4 :=
      (hN2 n (le_trans (le_max_right _ _) hn)).le
    have hσX_ge : CX2 * lambda aLim ^ n * (1 - δX2) ^ n ≤ √(variance (X n) P) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : (CX2 * lambda aLim ^ n * (1 - δX2) ^ n) ^ 2 =
          CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n) := by
        rw [← lambda_pow_two_mul]; ring
      rw [hsq]
      exact (hbX n).2.2.1
    have hΔ_le : √(variance (Δ n) P) ≤ CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n := by
      refine Real.sqrt_le_iff.mpr
        ⟨mul_nonneg (mul_nonneg hCΔ2.le (pow_nonneg hlam.le n)) (pow_nonneg h1mΔ.le n), ?_⟩
      have hsq : (CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n) ^ 2 =
          CΔ2 ^ 2 * lambdaSq aLim ^ n * (1 - δΔ2) ^ (2 * n) := by
        rw [← lambda_pow_two_mul]; ring
      rw [hsq]
      exact (hbX n).2.2.2
    have hΔ_rel : √(variance (Δ n) P) ≤ (lambda aLim / 4) * √(variance (X n) P) := by
      have h1 : CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n =
          ((CΔ2 / CX2) * q ^ n) * (CX2 * lambda aLim ^ n * (1 - δX2) ^ n) := by
        simp only [q, div_pow]
        field_simp [hCX2.ne', h1mX.ne']
      calc
        √(variance (Δ n) P) ≤ CΔ2 * lambda aLim ^ n * (1 - δΔ2) ^ n := hΔ_le
        _ = ((CΔ2 / CX2) * q ^ n) * (CX2 * lambda aLim ^ n * (1 - δX2) ^ n) := h1
        _ ≤ (lambda aLim / 4) * √(variance (X n) P) :=
          mul_le_mul hq_le hσX_ge (by positivity) (by positivity)
    have hpert := abs_sqrt_variance_succ_sub_le hX (fun m ↦ (hbX m).1) (fun m ↦ (hbX m).2.1) n
    have hsub : lambda (a n) * √(variance (X n) P) - √(variance (X (n + 1)) P) ≤
        √(variance (Δ n) P) := (abs_sub_le_iff.mp hpert).2
    have hσX_pos : 0 < √(variance (X n) P) := sqrt_pos.mpr (variance_pos_of_cond1 hc1 n)
    have hsucc_ge : (lambda aLim / 4) * √(variance (X n) P) ≤ √(variance (X (n + 1)) P) := by
      have hmul : (lambda aLim / 2) * √(variance (X n) P) ≤
          lambda (a n) * √(variance (X n) P) :=
        mul_le_mul_of_nonneg_right hlam_ge hσX_pos.le
      linarith
    rw [div_le_iff₀ (sqrt_pos.mpr (variance_pos_of_cond1 hc1 (n + 1)))]
    calc
      √(variance (X n) P) = (4 / lambda aLim) * ((lambda aLim / 4) * √(variance (X n) P)) := by
        field_simp [hlam.ne']
      _ ≤ (4 / lambda aLim) * √(variance (X (n + 1)) P) :=
        mul_le_mul_of_nonneg_left hsucc_ge (by positivity)
  set M : ℝ := 4 / lambda aLim +
    ∑ m ∈ Finset.range N, √(variance (X m) P) / √(variance (X (m + 1)) P)
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range N, √(variance (X m) P) / √(variance (X (m + 1)) P) :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  refine ⟨M, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hle := Finset.single_le_sum
      (fun m _ ↦ div_nonneg (sqrt_nonneg (variance (X m) P)) (sqrt_nonneg (variance (X (m + 1)) P)))
      hmem
    linarith [show 0 < 4 / lambda aLim by positivity]
  · push Not at hn
    linarith [htail n hn]

/-- Second moment bound for `Γ_{X,Δ,n}`. -/
theorem bound_gammaTermX_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2) :
    ∃ C2 > 0, ∀ n, ∫ ω, gammaTermX P X Y Δ n ω ^ 2 ∂P ≤
      C2 ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n) := by
  have hlamX_sq : 0 < lambdaSq aLim := lambdaSq_pos_of_cond1 hc1X
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, hCX2, hCΔ2, hbX⟩ := linearRecursionCond1_iff.mp hc1X
  obtain ⟨_, _, _, _, _, _, hbY⟩ := linearRecursionCond1_iff.mp hc1Y
  obtain ⟨M, hM_pos, hM⟩ := bound_std_X_div_succ hX hc1X
  have h1mX : 0 < 1 - δX2 := by linarith
  have h1mΔ : 0 < 1 - δΔ2 := by linarith
  refine ⟨M * (CΔ2 / CX2), by positivity, fun n ↦ ?_⟩
  have hXm : ∀ m, MemLp (X m) 2 P := fun m ↦ (hbX m).1
  have hYm : ∀ m, MemLp (Y m) 2 P := fun m ↦ (hbY m).1
  have hint_eq : ∫ ω, gammaTermX P X Y Δ n ω ^ 2 ∂P =
      variance (Δ n) P / variance (twoEffectSum X Y (n + 1)) P := by
    have hfn : (fun ω ↦ gammaTermX P X Y Δ n ω ^ 2) =
        fun ω ↦ (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 2 / variance (twoEffectSum X Y (n + 1)) P := by
      ext ω
      rw [gammaTermX_def, div_pow, sq_sqrt (variance_nonneg _ _)]
    rw [hfn, integral_div, ← variance_eq_integral (hbX n).2.1.aemeasurable]
  have hvarZ_ge : variance (X (n + 1)) P ≤ variance (twoEffectSum X Y (n + 1)) P := by
    rw [variance_twoEffectSum_succ_eq hX hY hindep hXm hYm n]
    linarith [variance_nonneg (Y (n + 1)) P]
  have hvarX1_pos : 0 < variance (X (n + 1)) P := variance_pos_of_cond1 hc1X (n + 1)
  have hvarX_pos : 0 < variance (X n) P := variance_pos_of_cond1 hc1X n
  have hratio_sq : variance (X n) P / variance (X (n + 1)) P ≤ M ^ 2 := by
    have hsq : (√(variance (X n) P) / √(variance (X (n + 1)) P)) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (hM n) 2
    rwa [div_pow, sq_sqrt (variance_nonneg _ _), sq_sqrt (variance_nonneg _ _)] at hsq
  have hΔ_div_X : variance (Δ n) P / variance (X n) P ≤
      (CΔ2 / CX2) ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n) := by
    have hden_pos : 0 < CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n) :=
      mul_pos (mul_pos (sq_pos_of_pos hCX2) (pow_pos hlamX_sq n)) (pow_pos h1mX (2 * n))
    calc
      variance (Δ n) P / variance (X n) P ≤
          (CΔ2 ^ 2 * lambdaSq aLim ^ n * (1 - δΔ2) ^ (2 * n)) /
            (CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n)) :=
        div_le_div₀ (by positivity) (hbX n).2.2.2 hden_pos (hbX n).2.2.1
      _ = (CΔ2 / CX2) ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n) := by
        simp only [div_pow]
        field_simp [hCX2.ne', hlamX_sq.ne', h1mX.ne']
  calc
    ∫ ω, gammaTermX P X Y Δ n ω ^ 2 ∂P =
        variance (Δ n) P / variance (twoEffectSum X Y (n + 1)) P := hint_eq
    _ ≤ variance (Δ n) P / variance (X (n + 1)) P :=
      div_le_div_of_nonneg_left (variance_nonneg _ _) hvarX1_pos hvarZ_ge
    _ = (variance (X n) P / variance (X (n + 1)) P) * (variance (Δ n) P / variance (X n) P) := by
      field_simp [hvarX_pos.ne']
    _ ≤ M ^ 2 * ((CΔ2 / CX2) ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n)) :=
      mul_le_mul hratio_sq hΔ_div_X (div_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
        (sq_nonneg M)
    _ = (M * (CΔ2 / CX2)) ^ 2 * ((1 - δΔ2) / (1 - δX2)) ^ (2 * n) := by ring

/-- Second moment bound for `Γ_{Y,Λ,n}`. -/
theorem bound_gammaTermY_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2) :
    ∃ C2 > 0, ∀ n, ∫ ω, gammaTermY P X Y Λ n ω ^ 2 ∂P ≤
      C2 ^ 2 * ((1 - δΛ2) / (1 - δY2)) ^ (2 * n) := by
  have hindep' : IndepTwoRecursions P Y Ycopy Λ X Xcopy Δ :=
    indepTwoRecursions_iff.mpr fun n ↦ (indepTwoRecursions_iff.mp hindep n).symm
  obtain ⟨C2, hC2_pos, hb⟩ := bound_gammaTermX_sq hY hX hindep' hc1Y hc1X
  refine ⟨C2, hC2_pos, fun n ↦ ?_⟩
  have hsum : twoEffectSum X Y (n + 1) = twoEffectSum Y X (n + 1) := by
    ext ω; simp [twoEffectSum_def, add_comm]
  have hgeq : gammaTermY P X Y Λ n = gammaTermX P Y X Λ n := by
    ext ω; simp [gammaTermY_def, gammaTermX_def, hsum]
  rw [hgeq]
  exact hb n

/-- Fourth moment bound for `Γ_{X,Δ,n}`. -/
theorem bound_gammaTermX_fourth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2X : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2) :
    ∃ C4 > 0, ∀ n, ∫ ω, gammaTermX P X Y Δ n ω ^ 4 ∂P ≤
      C4 ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) := by
  have hlamX_sq : 0 < lambdaSq aLim := lambdaSq_pos_of_cond1 hc1X
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, hCX2, _, hbX1⟩ := linearRecursionCond1_iff.mp hc1X
  obtain ⟨_, _, _, _, _, hCΔ4, hbX2⟩ := linearRecursionCond2_iff.mp hc2X
  obtain ⟨_, _, _, _, _, _, hbY1⟩ := linearRecursionCond1_iff.mp hc1Y
  obtain ⟨M, hM_pos, hM⟩ := bound_std_X_div_succ hX hc1X
  have h1mX : 0 < 1 - δX2 := by linarith
  refine ⟨M * (CΔ4 / CX2), by positivity, fun n ↦ ?_⟩
  have hXm : ∀ m, MemLp (X m) 2 P := fun m ↦ (hbX1 m).1
  have hYm : ∀ m, MemLp (Y m) 2 P := fun m ↦ (hbY1 m).1
  have hint_eq : ∫ ω, gammaTermX P X Y Δ n ω ^ 4 ∂P =
      (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (twoEffectSum X Y (n + 1)) P ^ 2 := by
    have hfn : (fun ω ↦ gammaTermX P X Y Δ n ω ^ 4) =
        fun ω ↦ (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 / variance (twoEffectSum X Y (n + 1)) P ^ 2 := by
      ext ω
      rw [gammaTermX_def, div_pow,
        show √(variance (twoEffectSum X Y (n + 1)) P) ^ 4 =
            (√(variance (twoEffectSum X Y (n + 1)) P) ^ 2) ^ 2 by ring,
        sq_sqrt (variance_nonneg _ _)]
    rw [hfn, integral_div]
  have hvarZ_sq_ge : variance (X (n + 1)) P ^ 2 ≤ variance (twoEffectSum X Y (n + 1)) P ^ 2 := by
    have hle : variance (X (n + 1)) P ≤ variance (twoEffectSum X Y (n + 1)) P := by
      rw [variance_twoEffectSum_succ_eq hX hY hindep hXm hYm n]
      linarith [variance_nonneg (Y (n + 1)) P]
    exact pow_le_pow_left₀ (variance_nonneg _ _) hle 2
  have hvarX1_pos : 0 < variance (X (n + 1)) P ^ 2 :=
    sq_pos_of_pos (variance_pos_of_cond1 hc1X (n + 1))
  have hvarX_pos : 0 < variance (X n) P ^ 2 := sq_pos_of_pos (variance_pos_of_cond1 hc1X n)
  have hnum_nonneg : 0 ≤ ∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P :=
    integral_nonneg fun ω ↦ by positivity
  have hratio_4 : variance (X n) P ^ 2 / variance (X (n + 1)) P ^ 2 ≤ M ^ 4 := by
    have h4 : (√(variance (X n) P) / √(variance (X (n + 1)) P)) ^ 4 ≤ M ^ 4 :=
      pow_le_pow_left₀ (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (hM n) 4
    have hrewrite : (√(variance (X n) P) / √(variance (X (n + 1)) P)) ^ 4 =
        variance (X n) P ^ 2 / variance (X (n + 1)) P ^ 2 := by
      rw [div_pow,
        show √(variance (X n) P) ^ 4 = (√(variance (X n) P) ^ 2) ^ 2 by ring,
        show √(variance (X (n + 1)) P) ^ 4 = (√(variance (X (n + 1)) P) ^ 2) ^ 2 by ring,
        sq_sqrt (variance_nonneg _ _), sq_sqrt (variance_nonneg _ _)]
    rwa [hrewrite] at h4
  have hvarX_sq_low : CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) ≤
      variance (X n) P ^ 2 := by
    have hlow := (hbX1 n).2.2.1
    have hpow := pow_le_pow_left₀ (by positivity) hlow 2
    have hrewrite : (CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n)) ^ 2 =
        CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) := by
      rw [show 2 * n = n + n by ring, show 4 * n = 2 * n + 2 * n by ring, pow_add, pow_add]
      ring
    linarith
  have hΔ4_div : (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2 ≤
      (CΔ4 / CX2) ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) := by
    have hden_pos : 0 < CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) :=
      mul_pos (mul_pos (pow_pos hCX2 4) (pow_pos hlamX_sq (2 * n))) (pow_pos h1mX (4 * n))
    have hnum_rhs_nonneg : 0 ≤ CΔ4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δΔ4) ^ (4 * n) :=
      mul_nonneg (mul_nonneg (pow_nonneg hCΔ4.le 4) (pow_nonneg hlamX_sq.le (2 * n)))
        (by rw [show 4 * n = 2 * (2 * n) by ring]; exact (even_two_mul (2 * n)).pow_nonneg _)
    calc
      (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2 ≤
          (CΔ4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δΔ4) ^ (4 * n)) /
            (CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n)) :=
        div_le_div₀ hnum_rhs_nonneg (hbX2 n).2.2.2 hden_pos hvarX_sq_low
      _ = (CΔ4 / CX2) ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) := by
        simp only [div_pow]
        field_simp [hCX2.ne', hlamX_sq.ne', h1mX.ne']
  calc
    ∫ ω, gammaTermX P X Y Δ n ω ^ 4 ∂P =
        (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (twoEffectSum X Y (n + 1)) P ^ 2 :=
      hint_eq
    _ ≤ (∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (X (n + 1)) P ^ 2 :=
      div_le_div_of_nonneg_left hnum_nonneg hvarX1_pos hvarZ_sq_ge
    _ = (variance (X n) P ^ 2 / variance (X (n + 1)) P ^ 2) *
          ((∫ ω, (Δ n ω - ∫ ω', Δ n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2) := by
      rw [mul_comm, div_mul_div_cancel₀ hvarX_pos.ne']
    _ ≤ M ^ 4 * ((CΔ4 / CX2) ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n)) :=
      mul_le_mul hratio_4 hΔ4_div (div_nonneg hnum_nonneg (sq_nonneg _)) (pow_nonneg hM_pos.le 4)
    _ = (M * (CΔ4 / CX2)) ^ 4 * ((1 - δΔ4) / (1 - δX2)) ^ (4 * n) := by ring

/-- Fourth moment bound for `Γ_{Y,Λ,n}`. -/
theorem bound_gammaTermY_fourth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X Y : ℕ → Ω → ℝ}
    {Xcopy : ℕ → Fin k → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ Λ : ℕ → Ω → ℝ}
    {aLim : Fin k → ℝ} {bLim : Fin l → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hindep : IndepTwoRecursions P X Xcopy Δ Y Ycopy Λ)
    (hc1X : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc1Y : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hc2Y : LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4) :
    ∃ C4 > 0, ∀ n, ∫ ω, gammaTermY P X Y Λ n ω ^ 4 ∂P ≤
      C4 ^ 4 * ((1 - δΛ4) / (1 - δY2)) ^ (4 * n) := by
  have hindep' : IndepTwoRecursions P Y Ycopy Λ X Xcopy Δ :=
    indepTwoRecursions_iff.mpr fun n ↦ (indepTwoRecursions_iff.mp hindep n).symm
  obtain ⟨C4, hC4_pos, hb⟩ := bound_gammaTermX_fourth hY hX hindep' hc1Y hc2Y hc1X
  refine ⟨C4, hC4_pos, fun n ↦ ?_⟩
  have hsum : twoEffectSum X Y (n + 1) = twoEffectSum Y X (n + 1) := by
    ext ω; simp [twoEffectSum_def, add_comm]
  have hgeq : gammaTermY P X Y Λ n = gammaTermX P Y X Λ n := by
    ext ω; simp [gammaTermY_def, gammaTermX_def, hsum]
  rw [hgeq]
  exact hb n

/-- Second moment bound `E[U_{X,n+1}^2] ≤ 1`. -/
theorem integral_uTermX_sq_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2) (n : ℕ) :
    ∫ ω, uTermX P Xcopy a b n ω ^ 2 ∂P ≤ 1 := by
  have hXm : MemLp (X n) 2 P := (linearRecursionCond1_iff.mp hc1).2.2.2.2.2.2 n |>.1
  have hvarX : 0 < variance (X n) P := variance_pos_of_cond1 hc1 n
  have hcopy_mem : ∀ i : Fin k, MemLp (Xcopy n i) 2 P := fun i ↦
    (((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n i).memLp_iff (p := 2)).2 hXm
  have hcopy_var : ∀ i : Fin k, variance (Xcopy n i) P = variance (X n) P := fun i ↦
    ((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n i).variance_eq
  set f : Fin k → Ω → ℝ := fun i ω ↦
    (a n i / twoEffectLambda a b n) * stdize P (Xcopy n i) ω
  have hf_mem : ∀ i : Fin k, MemLp (f i) 2 P := fun i ↦
    (memLp_stdize P (hcopy_mem i)).const_mul _
  have hf_int : ∀ i : Fin k, ∫ ω, f i ω ∂P = 0 := fun i ↦ by
    simp only [f, integral_const_mul, integral_stdize P (hcopy_mem i), mul_zero]
  have hf_var : ∀ i : Fin k, variance (f i) P = (a n i / twoEffectLambda a b n) ^ 2 := fun i ↦ by
    simp only [f]
    rw [variance_const_mul, variance_stdize P (hcopy_mem i) (by rwa [hcopy_var i]), mul_one]
  have hind := (isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.1 n
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin k)))
      fun i j ↦ IndepFun (f i) (f j) P := by
    intro i _ j _ hij
    have hcomp_i : f i =
        (fun x ↦ (a n i / twoEffectLambda a b n) *
          ((x - ∫ ω', Xcopy n i ω' ∂P) / √(variance (Xcopy n i) P))) ∘ Xcopy n i := by
      ext ω; simp [f, stdize_def]
    have hcomp_j : f j =
        (fun x ↦ (a n j / twoEffectLambda a b n) *
          ((x - ∫ ω', Xcopy n j ω' ∂P) / √(variance (Xcopy n j) P))) ∘ Xcopy n j := by
      ext ω; simp [f, stdize_def]
    rw [hcomp_i, hcomp_j]
    exact (hind.indepFun ((Option.some_injective (Fin k)).ne hij)).comp (by fun_prop) (by fun_prop)
  have hu_eq : uTermX P Xcopy a b n = ∑ i : Fin k, f i := by
    ext ω; simp [uTermX_def, f]
  have hu_mem : MemLp (uTermX P Xcopy a b n) 2 P := by
    rw [hu_eq]
    exact Finset.sum_induction _ (fun g ↦ MemLp g 2 P) (fun _ _ hg1 hg2 ↦ hg1.add hg2)
      (by simp) (fun i _ ↦ hf_mem i)
  have hu_int : ∫ ω, uTermX P Xcopy a b n ω ∂P = 0 := by
    rw [hu_eq]
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hf_mem i).integrable one_le_two]
    simp [hf_int]
  have hu_sq : ∫ ω, uTermX P Xcopy a b n ω ^ 2 ∂P = variance (uTermX P Xcopy a b n) P := by
    rw [variance_eq_sub hu_mem, hu_int]
    simp
  rw [hu_sq, hu_eq, IndepFun.variance_sum (fun i _ ↦ hf_mem i) hpair]
  simp_rw [hf_var, div_pow, twoEffectLambda_sq, ← Finset.sum_div, ← lambdaSq_def]
  rw [twoEffectLambdaSq_def]
  exact div_le_one_of_le₀ (by linarith [lambdaSq_nonneg (b n)])
    (add_nonneg (lambdaSq_nonneg _) (lambdaSq_nonneg _))

/-- Second moment bound `E[U_{Y,n+1}^2] ≤ 1`. -/
theorem integral_uTermY_sq_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {Y : ℕ → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Λ : ℕ → Ω → ℝ} {bLim : Fin l → ℝ}
    {δY2 δΛ2 CY2 CΛ2 : ℝ}
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hc1 : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2) (n : ℕ) :
    ∫ ω, uTermY P Ycopy a b n ω ^ 2 ∂P ≤ 1 := by
  have hueq : uTermY P Ycopy a b n = uTermX P Ycopy b a n := by
    have hlam : twoEffectLambda a b n = twoEffectLambda b a n := by
      simp only [twoEffectLambda_def, twoEffectLambdaSq_def, add_comm]
    ext ω; simp [uTermY_def, uTermX_def, hlam]
  rw [hueq]
  exact integral_uTermX_sq_le_one hY hc1 n

/-- Fourth moment bound for `U_{X,n+1}`. -/
theorem bound_uTermX_fourth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {X : ℕ → Ω → ℝ} {Xcopy : ℕ → Fin k → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Δ : ℕ → Ω → ℝ} {aLim : Fin k → ℝ}
    {δX2 δΔ2 CX2 CΔ2 δX4 δΔ4 CX4 CΔ4 : ℝ}
    (hX : IsApproxLinearRecursion P X Xcopy a Δ)
    (hc1 : LinearRecursionCond1 P X a Δ aLim δX2 δΔ2 CX2 CΔ2)
    (hc2 : LinearRecursionCond2 P X Δ aLim δX2 δΔ2 δX4 δΔ4 CX4 CΔ4) :
    ∃ CU > 0, ∀ n, ∫ ω, uTermX P Xcopy a b n ω ^ 4 ∂P ≤
      CU ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) := by
  have hk2 : 2 ≤ k := (isApproxLinearRecursion_iff.mp hX).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlamX_sq : 0 < lambdaSq aLim := lambdaSq_pos_of_cond1 hc1
  obtain ⟨_, hδX2, hδXΔ, hδΔ1, hCX2, _, hbX1⟩ := linearRecursionCond1_iff.mp hc1
  obtain ⟨hδX4, _, _, _, hCX4, _, hbX2⟩ := linearRecursionCond2_iff.mp hc2
  have h1mX : 0 < 1 - δX2 := by linarith
  refine ⟨(k : ℝ) * (CX4 / CX2), by positivity, fun n ↦ ?_⟩
  have hXm4 : MemLp (X n) 4 P := (hbX2 n).1
  have hcopy_mem4 : ∀ i : Fin k, MemLp (Xcopy n i) 4 P := fun i ↦
    (((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n i).memLp_iff (p := 4)).2 hXm4
  have hstd_mem4 : ∀ i : Fin k, MemLp (stdize P (Xcopy n i)) 4 P := fun i ↦
    memLp_stdize P (hcopy_mem4 i)
  have hstd_int4_eq : ∀ i : Fin k,
      ∫ ω, stdize P (Xcopy n i) ω ^ 4 ∂P = ∫ ω, stdize P (X n) ω ^ 4 ∂P := by
    intro i
    have hid : IdentDistrib (stdize P (Xcopy n i)) (stdize P (X n)) P P :=
      IdentDistrib.stdize_eq ((isApproxLinearRecursion_iff.mp hX).2.2.2.2.2.2 n i)
    exact (hid.comp (measurable_id.pow_const 4)).integral_eq
  have hstdX4_le : ∫ ω, stdize P (X n) ω ^ 4 ∂P ≤
      (CX4 / CX2) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) := by
    have hint_eq : ∫ ω, stdize P (X n) ω ^ 4 ∂P =
        (∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2 := by
      have hfn : (fun ω ↦ stdize P (X n) ω ^ 4) =
          fun ω ↦ (X n ω - ∫ ω', X n ω' ∂P) ^ 4 / variance (X n) P ^ 2 := by
        ext ω
        rw [stdize_def, div_pow,
          show √(variance (X n) P) ^ 4 = (√(variance (X n) P) ^ 2) ^ 2 by ring,
          sq_sqrt (variance_nonneg _ _)]
      rw [hfn, integral_div]
    have hnum_nonneg : 0 ≤ ∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 4 ∂P :=
      integral_nonneg fun ω ↦ by positivity
    have hvarX_sq_low : CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) ≤
        variance (X n) P ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) (hbX1 n).2.2.1 2
      have hrewrite : (CX2 ^ 2 * lambdaSq aLim ^ n * (1 - δX2) ^ (2 * n)) ^ 2 =
          CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) := by
        rw [show 2 * n = n + n by ring, show 4 * n = 2 * n + 2 * n by ring, pow_add, pow_add]
        ring
      linarith
    have hden_pos : 0 < CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n) :=
      mul_pos (mul_pos (pow_pos hCX2 4) (pow_pos hlamX_sq (2 * n))) (pow_pos h1mX (4 * n))
    rw [hint_eq]
    calc
      (∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 4 ∂P) / variance (X n) P ^ 2 ≤
          (CX4 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 + δX4) ^ (4 * n)) /
            (CX2 ^ 4 * lambdaSq aLim ^ (2 * n) * (1 - δX2) ^ (4 * n)) :=
        div_le_div₀ (by positivity) (hbX2 n).2.2.1 hden_pos hvarX_sq_low
      _ = (CX4 / CX2) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) := by
        simp only [div_pow]
        field_simp [hCX2.ne', hlamX_sq.ne', h1mX.ne']
  have hpointwise : ∀ ω, uTermX P Xcopy a b n ω ^ 4 ≤
      (k : ℝ) ^ 3 * ∑ i : Fin k,
        (a n i / twoEffectLambda a b n) ^ 4 * stdize P (Xcopy n i) ω ^ 4 := by
    intro ω
    rw [uTermX_def]
    set g : Fin k → ℝ := fun i ↦ (a n i / twoEffectLambda a b n) * stdize P (Xcopy n i) ω
    have h1 : (∑ i : Fin k, g i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, g i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ ↦ (1 : ℝ)) g
    have h2 : (∑ i : Fin k, g i) ^ 4 ≤ (k : ℝ) ^ 2 * (∑ i : Fin k, g i ^ 2) ^ 2 := by
      have hpow := pow_le_pow_left₀ (sq_nonneg _) h1 2
      have hrew : ((∑ i : Fin k, g i) ^ 2) ^ 2 = (∑ i : Fin k, g i) ^ 4 := by ring
      linarith [show ((k : ℝ) * ∑ i : Fin k, g i ^ 2) ^ 2 =
        (k : ℝ) ^ 2 * (∑ i : Fin k, g i ^ 2) ^ 2 by ring]
    have h3 : (∑ i : Fin k, g i ^ 2) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (g i ^ 2) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin k)) (fun _ ↦ (1 : ℝ)) (fun i ↦ g i ^ 2)
    have h4 : (∑ i : Fin k, g i) ^ 4 ≤ (k : ℝ) ^ 3 * ∑ i : Fin k, g i ^ 4 := by
      have hmul : (k : ℝ) ^ 2 * (∑ i : Fin k, g i ^ 2) ^ 2 ≤
          (k : ℝ) ^ 2 * ((k : ℝ) * ∑ i : Fin k, (g i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      have hrew : (k : ℝ) ^ 2 * ((k : ℝ) * ∑ i : Fin k, (g i ^ 2) ^ 2) =
          (k : ℝ) ^ 3 * ∑ i : Fin k, g i ^ 4 := by
        rw [show (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * (k : ℝ) by ring, mul_assoc]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    simpa only [g, mul_pow] using h4
  have : ENNReal.HolderTriple 4 4 2 :=
    ⟨by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num⟩
  have hint_rhs : ∫ ω, (k : ℝ) ^ 3 * ∑ i : Fin k,
      (a n i / twoEffectLambda a b n) ^ 4 * stdize P (Xcopy n i) ω ^ 4 ∂P =
      (k : ℝ) ^ 3 * ∑ i : Fin k,
        (a n i / twoEffectLambda a b n) ^ 4 * ∫ ω, stdize P (Xcopy n i) ω ^ 4 ∂P := by
    have hterm_int : ∀ i : Fin k,
        Integrable
          (fun ω ↦ (a n i / twoEffectLambda a b n) ^ 4 * stdize P (Xcopy n i) ω ^ 4) P := by
      intro i
      have h2 : MemLp (fun ω ↦ stdize P (Xcopy n i) ω * stdize P (Xcopy n i) ω) 2 P :=
        (hstd_mem4 i).fun_mul (hstd_mem4 i)
      have h4 : Integrable (fun ω ↦ stdize P (Xcopy n i) ω ^ 4) P := by
        have hrew : (fun ω ↦ stdize P (Xcopy n i) ω ^ 4) =
            fun ω ↦ (stdize P (Xcopy n i) ω * stdize P (Xcopy n i) ω) *
              (stdize P (Xcopy n i) ω * stdize P (Xcopy n i) ω) := by
          ext ω; ring
        rw [hrew]
        exact (h2.fun_mul h2).integrable le_rfl
      exact h4.const_mul _
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
  have hint_lhs : Integrable (fun ω ↦ uTermX P Xcopy a b n ω ^ 4) P := by
    have hmem4 : MemLp (uTermX P Xcopy a b n) 4 P := by
      have heq : uTermX P Xcopy a b n =
          ∑ i ∈ Finset.univ, fun ω ↦ (a n i / twoEffectLambda a b n) * stdize P (Xcopy n i) ω := by
        ext ω; simp [uTermX_def]
      rw [heq]
      exact Finset.sum_induction _ (fun g ↦ MemLp g 4 P) (fun _ _ hg1 hg2 ↦ hg1.add hg2)
        (by simp) (fun i _ ↦ (hstd_mem4 i).const_mul _)
    have h2 : MemLp (fun ω ↦ uTermX P Xcopy a b n ω * uTermX P Xcopy a b n ω) 2 P :=
      hmem4.fun_mul hmem4
    have hrew : (fun ω ↦ uTermX P Xcopy a b n ω ^ 4) =
        fun ω ↦ (uTermX P Xcopy a b n ω * uTermX P Xcopy a b n ω) *
          (uTermX P Xcopy a b n ω * uTermX P Xcopy a b n ω) := by
      ext ω; ring
    rw [hrew]
    exact (h2.fun_mul h2).integrable le_rfl
  have hint_rhs_int : Integrable (fun ω ↦ (k : ℝ) ^ 3 * ∑ i : Fin k,
      (a n i / twoEffectLambda a b n) ^ 4 * stdize P (Xcopy n i) ω ^ 4) P := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    have h2 : MemLp (fun ω ↦ stdize P (Xcopy n i) ω * stdize P (Xcopy n i) ω) 2 P :=
      (hstd_mem4 i).fun_mul (hstd_mem4 i)
    have h4 : Integrable (fun ω ↦ stdize P (Xcopy n i) ω ^ 4) P := by
      have hrew : (fun ω ↦ stdize P (Xcopy n i) ω ^ 4) =
          fun ω ↦ (stdize P (Xcopy n i) ω * stdize P (Xcopy n i) ω) *
            (stdize P (Xcopy n i) ω * stdize P (Xcopy n i) ω) := by
        ext ω; ring
      rw [hrew]
      exact (h2.fun_mul h2).integrable le_rfl
    exact h4.const_mul _
  have hwt_sum : ∑ i : Fin k, (a n i / twoEffectLambda a b n) ^ 4 ≤ 1 := by
    have hterm_le : ∀ i : Fin k,
        (a n i / twoEffectLambda a b n) ^ 4 ≤ (a n i / twoEffectLambda a b n) ^ 2 := by
      intro i
      have hsq_le : (a n i / twoEffectLambda a b n) ^ 2 ≤ 1 := by
        rw [div_pow, twoEffectLambda_sq, twoEffectLambdaSq_def]
        refine div_le_one_of_le₀ ?_ (add_nonneg (lambdaSq_nonneg _) (lambdaSq_nonneg _))
        have hle1 : a n i ^ 2 ≤ lambdaSq (a n) := by
          rw [lambdaSq_def]
          exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (a n m)) (Finset.mem_univ i)
        linarith [lambdaSq_nonneg (b n)]
      calc
        (a n i / twoEffectLambda a b n) ^ 4 =
            (a n i / twoEffectLambda a b n) ^ 2 * (a n i / twoEffectLambda a b n) ^ 2 := by ring
        _ ≤ (a n i / twoEffectLambda a b n) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
        _ = (a n i / twoEffectLambda a b n) ^ 2 := mul_one _
    calc
      ∑ i : Fin k, (a n i / twoEffectLambda a b n) ^ 4 ≤
          ∑ i : Fin k, (a n i / twoEffectLambda a b n) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = lambdaSq (a n) / twoEffectLambdaSq a b n := by
        simp_rw [div_pow, twoEffectLambda_sq, ← Finset.sum_div, ← lambdaSq_def]
      _ ≤ 1 := by
        rw [twoEffectLambdaSq_def]
        exact div_le_one_of_le₀ (by linarith [lambdaSq_nonneg (b n)])
          (add_nonneg (lambdaSq_nonneg _) (lambdaSq_nonneg _))
  have hk3_le_k4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hk2)
    calc
      (k : ℝ) ^ 3 = (k : ℝ) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) ^ 3 * (k : ℝ) := mul_le_mul_of_nonneg_left hk1 (pow_nonneg hk_pos.le 3)
      _ = (k : ℝ) ^ 4 := by ring
  calc
    ∫ ω, uTermX P Xcopy a b n ω ^ 4 ∂P ≤
        ∫ ω, (k : ℝ) ^ 3 * ∑ i : Fin k,
          (a n i / twoEffectLambda a b n) ^ 4 * stdize P (Xcopy n i) ω ^ 4 ∂P :=
      integral_mono hint_lhs hint_rhs_int hpointwise
    _ = (k : ℝ) ^ 3 * ∑ i : Fin k,
          (a n i / twoEffectLambda a b n) ^ 4 * ∫ ω, stdize P (Xcopy n i) ω ^ 4 ∂P := hint_rhs
    _ = (k : ℝ) ^ 3 * ((∑ i : Fin k, (a n i / twoEffectLambda a b n) ^ 4) *
          ∫ ω, stdize P (X n) ω ^ 4 ∂P) := by
      simp_rw [hstd_int4_eq, ← Finset.sum_mul]
    _ ≤ (k : ℝ) ^ 3 * (1 * ((CX4 / CX2) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n))) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hk_pos.le 3)
      exact mul_le_mul hwt_sum hstdX4_le (integral_nonneg fun ω ↦ by positivity) zero_le_one
    _ ≤ (k : ℝ) ^ 4 * ((CX4 / CX2) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n)) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right hk3_le_k4 (by positivity)
    _ = ((k : ℝ) * (CX4 / CX2)) ^ 4 * ((1 + δX4) / (1 - δX2)) ^ (4 * n) := by ring

/-- Fourth moment bound for `U_{Y,n+1}`. -/
theorem bound_uTermY_fourth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k l : ℕ} {Y : ℕ → Ω → ℝ} {Ycopy : ℕ → Fin l → Ω → ℝ}
    {a : ℕ → Fin k → ℝ} {b : ℕ → Fin l → ℝ} {Λ : ℕ → Ω → ℝ} {bLim : Fin l → ℝ}
    {δY2 δΛ2 CY2 CΛ2 δY4 δΛ4 CY4 CΛ4 : ℝ}
    (hY : IsApproxLinearRecursion P Y Ycopy b Λ)
    (hc1 : LinearRecursionCond1 P Y b Λ bLim δY2 δΛ2 CY2 CΛ2)
    (hc2 : LinearRecursionCond2 P Y Λ bLim δY2 δΛ2 δY4 δΛ4 CY4 CΛ4) :
    ∃ CU > 0, ∀ n, ∫ ω, uTermY P Ycopy a b n ω ^ 4 ∂P ≤
      CU ^ 4 * ((1 + δY4) / (1 - δY2)) ^ (4 * n) := by
  obtain ⟨CU, hCU_pos, hb⟩ := bound_uTermX_fourth hY hc1 hc2 (a := b) (b := a)
  refine ⟨CU, hCU_pos, fun n ↦ ?_⟩
  have hueq : uTermY P Ycopy a b n = uTermX P Ycopy b a n := by
    have hlam : twoEffectLambda a b n = twoEffectLambda b a n := by
      simp only [twoEffectLambda_def, twoEffectLambdaSq_def, add_comm]
    ext ω; simp [uTermY_def, uTermX_def, hlam]
  rw [hueq]
  exact hb n

end GammaAndUBounds

end Papers.arxiv_1911_06444
