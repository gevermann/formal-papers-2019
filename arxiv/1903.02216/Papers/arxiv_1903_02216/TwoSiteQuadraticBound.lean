module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, Nguyen Ngoc Tu, "Error bounds
   in normal approximation for the squared-length of total spin in the mean field classical
   $N$-vector models", arXiv:1903.02216, https://arxiv.org/abs/1903.02216, DOI:
   https://doi.org/10.1214/19-ECP218. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_02216.ExchangeableBounds

/-!
# Two-Site Quadratic Remainder Bound (–)

This module formalizes the $L^2(P_{n,\beta})$ and $L^1(P_{n,\beta})$ bounds for the off-diagonal
quadratic remainder term $R_4$ in Section 2 (–) of Lê Văn Thành
and Nguyen Ngoc Tu (`arXiv:1903.02216`) via the Shao–Zhang two-site von Mises–Fisher decoupling
estimate (`twoSite_gibbs_exchange_bound`), Lemma A.1, and Lemma A.3.

## Source correspondence

* Section 2, equations–: `remTermR4`,
  `expectation_abs_magnetization_sub_le`, `expectation_sq_remTermR4_le`,
  `expectation_abs_remTermR4_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1903_02216

section TwoSiteQuadratic

/-- Quadratic cavity-overlap remainder term $R_4(\sigma)$ in the conditional second-moment
decomposition of Section 2. -/
@[expose] def remTermR4 {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) : ℝ :=
  ∑ i : Fin n,
    (⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
      (1 - ((N : ℝ) - 1) / β) * ((n : ℝ) ^ 2 * b ^ 2 / β ^ 2))

lemma remTermR4_def {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) :
    remTermR4 β b σ =
      ∑ i : Fin n,
        (⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
          (1 - ((N : ℝ) - 1) / β) * ((n : ℝ) ^ 2 * b ^ 2 / β ^ 2)) := rfl

/-- $L^1(P_{n,\beta})$ magnetization concentration bound
$\mathbb{E}|\beta \|S_n\| / n - b| \le C n^{-1/2}$ deduced from Lemma A.1. -/
theorem expectation_abs_magnetization_sub_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, |β * ‖totalSpin σ‖ / (n : ℝ) - b| ∂gibbsMeasure N n β ≤
        C / Real.sqrt (n : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  set b := spontaneousMag hN hβ
  obtain ⟨C₁, hC₁_pos, hlemA1⟩ := expectation_sq_sub_spontaneousMag_le hN hβ
  refine ⟨Real.sqrt C₁, Real.sqrt_pos.mpr hC₁_pos, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcont : Continuous fun σ : SpinConfig N n ↦ β * ‖totalSpin σ‖ / (n : ℝ) - b := by
    have hc := continuous_totalSpin (N := N) (n := n)
    fun_prop
  let g : SpinConfig N n → ℝ := fun σ ↦ β * ‖totalSpin σ‖ / (n : ℝ) - b
  let m : ℝ := ∫ σ : SpinConfig N n, |g σ| ∂gibbsMeasure N n β
  have hi1 : Integrable (fun σ : SpinConfig N n ↦ |g σ|) (gibbsMeasure N n β) :=
    hcont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun σ : SpinConfig N n ↦ (g σ) ^ 2) (gibbsMeasure N n β) :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvar_nn : 0 ≤ ∫ σ : SpinConfig N n, (|g σ| - m) ^ 2 ∂gibbsMeasure N n β :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ σ : SpinConfig N n,
      (|g σ| - m) ^ 2 = (g σ) ^ 2 - 2 * m * |g σ| + m ^ 2 := fun σ ↦ by
    calc (|g σ| - m) ^ 2 = |g σ| ^ 2 - 2 * m * |g σ| + m ^ 2 := by ring
      _ = (g σ) ^ 2 - 2 * m * |g σ| + m ^ 2 := by rw [sq_abs]
  simp_rw [hexp] at hvar_nn
  have hsub_int : Integrable (fun σ : SpinConfig N n ↦ (g σ) ^ 2 - 2 * m * |g σ|)
      (gibbsMeasure N n β) :=
    hi2.sub (hi1.const_mul (2 * m))
  rw [integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hi2 (hi1.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hvar_nn
  have hsq_le : m ^ 2 ≤ ∫ σ : SpinConfig N n, (g σ) ^ 2 ∂gibbsMeasure N n β := by
    dsimp only [m] at hvar_nn ⊢
    linarith
  have hbound : m ^ 2 ≤ (Real.sqrt C₁ / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hC₁_pos.le, Real.sq_sqrt hn_pos.le]
    exact hsq_le.trans (hlemA1 n)
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
  have hrhs_pos : 0 < Real.sqrt C₁ / Real.sqrt (n : ℝ) := by positivity
  nlinarith

private lemma finset_sum_integrable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_integral {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (finset_sum_integrable s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma r4_twoSite_cond_sq_int_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β)
    {C_A1 C_m : ℝ} (hCm_pos : 0 < C_m)
    (hlemA1 : ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, (β * ‖totalSpin σ‖ / (n : ℝ) - spontaneousMag hN hβ) ^ 2
        ∂gibbsMeasure N n β ≤ C_A1 / (n : ℝ))
    (hmag1 : ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, |β * ‖totalSpin σ‖ / (n : ℝ) - spontaneousMag hN hβ|
        ∂gibbsMeasure N n β ≤ C_m / Real.sqrt (n : ℝ))
    {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    let b := spontaneousMag hN hβ
    let a_n := (1 - ((N : ℝ) - 1) / β) * (b ^ 2 / β ^ 2) * (n : ℝ) ^ 2
    let C_V := (1 - ((N : ℝ) - 1) / β) * (1 + b / β) + 5 * ((N : ℝ) - 1)
    ∫ σ : SpinConfig N n, (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2
      ∂gibbsMeasure N n β ≤
    C_V ^ 2 * (C_A1 + 4 * (β + 1) * C_m + 4 * (β + 1) ^ 2) * (n : ℝ) ^ 3 := by
  intro b a_n C_V
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have h1_nn : 0 ≤ 1 - ((N : ℝ) - 1) / β := by
    rw [sub_nonneg, div_le_one hβ_pos]; linarith
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hCV_nn : 0 ≤ C_V := by dsimp only [C_V]; positivity
  have hVtil_pt : ∀ σ : SpinConfig N n,
      |twoSiteConditionalSecondMoment β σ i j - a_n| ≤
        C_V * ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * (β + 1) * (n : ℝ)) := by
    intro σ
    rw [twoSiteConditionalSecondMoment_eq hN hβ_pos σ i j]
    set w := twoCavitySpin σ i j
    have hw_le : ‖w‖ ≤ (n : ℝ) := by
      dsimp only [w]
      have hvec : twoCavitySpin σ i j = cavitySpin σ i - (σ j : VecN N) := by
        rw [twoCavitySpin_def, cavitySpin_def]
      have htc2 : twoCavitySpin σ i j =
          ∑ k ∈ (Finset.univ.erase i).erase j, (σ k : VecN N) := by
        rw [hvec, cavitySpin_eq_sum_erase]
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem, add_sub_cancel_left]
      rw [htc2]
      calc ‖∑ k ∈ (Finset.univ.erase i).erase j, (σ k : VecN N)‖
          ≤ ∑ k ∈ (Finset.univ.erase i).erase j, ‖(σ k : VecN N)‖ := norm_sum_le _ _
        _ = ∑ _k ∈ (Finset.univ.erase i).erase j, (1 : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ norm_eq_of_mem_sphere (σ k)
        _ ≤ ∑ _k : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
              fun _ _ _ ↦ zero_le_one
        _ = (n : ℝ) := by simp
    have hw_S : |‖w‖ - ‖totalSpin σ‖| ≤ 2 := by
      calc |‖w‖ - ‖totalSpin σ‖| ≤ ‖w - totalSpin σ‖ := abs_norm_sub_norm_le _ _
        _ = ‖-((σ i : VecN N) + (σ j : VecN N))‖ := by
            dsimp only [w]; rw [twoCavitySpin_def]; congr 1; abel
        _ ≤ ‖(σ i : VecN N)‖ + ‖(σ j : VecN N)‖ := by rw [norm_neg]; exact norm_add_le _ _
        _ = 2 := by rw [norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere _]; norm_num
    have hqb : Real.besselIRatioDiv (besselOrder N) b = β⁻¹ := by
      rw [Real.besselIRatioDiv_eq_div (besselOrder N) hb.ne', ← besselRatio_def]
      have hb_eq := spontaneousMag_eq hN hβ
      field_simp [hb.ne', hβ_pos.ne']
      linarith
    have halg : ‖w‖ ^ 2 * (1 - ((N : ℝ) - 1) *
          Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖w‖)) - a_n =
        (1 - ((N : ℝ) - 1) / β) * (‖w‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2) +
          ((N : ℝ) - 1) *
            (Real.besselIRatioDiv (besselOrder N) b -
              Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖w‖)) * ‖w‖ ^ 2 := by
      dsimp only [a_n]
      rw [hqb]
      ring
    rw [halg]
    have ht1 : |(1 - ((N : ℝ) - 1) / β) * (‖w‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2)| ≤
        (1 - ((N : ℝ) - 1) / β) * (1 + b / β) * (n : ℝ) *
          ((n : ℝ) * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2) := by
      rw [abs_mul, abs_of_nonneg h1_nn, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h1_nn
      have hfac : ‖w‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2 =
          (‖w‖ + (n : ℝ) * b / β) * (‖w‖ - (n : ℝ) * b / β) := by ring
      rw [hfac, abs_mul]
      have hsum_le : |‖w‖ + (n : ℝ) * b / β| ≤ (1 + b / β) * (n : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        linarith [show (n : ℝ) * b / β = (b / β) * (n : ℝ) by ring]
      have hsub_le : |‖w‖ - (n : ℝ) * b / β| ≤
          (n : ℝ) * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 := by
        have htri := abs_sub_le ‖w‖ ‖totalSpin σ‖ ((n : ℝ) * b / β)
        have h2 : |‖totalSpin σ‖ - (n : ℝ) * b / β| ≤
            (n : ℝ) * |β * ‖totalSpin σ‖ / (n : ℝ) - b| := by
          have heq : ‖totalSpin σ‖ - (n : ℝ) * b / β =
              ((n : ℝ) / β) * (β * ‖totalSpin σ‖ / (n : ℝ) - b) := by
            field_simp [hn_pos.ne', hβ_pos.ne']
          rw [heq, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) / β)]
          have hβ_gt1 : 1 ≤ β := by
            have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
            linarith
          exact mul_le_mul_of_nonneg_right (div_le_self hn_pos.le hβ_gt1) (abs_nonneg _)
        linarith
      exact (mul_le_mul hsum_le hsub_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |((N : ℝ) - 1) *
          (Real.besselIRatioDiv (besselOrder N) b -
            Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖w‖)) * ‖w‖ ^ 2| ≤
        5 * ((N : ℝ) - 1) * (n : ℝ) ^ 2 *
          (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β / (n : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hN1_nn, abs_of_nonneg (sq_nonneg ‖w‖)]
      have hlip := abs_besselIRatioDiv_sub_le hN hb.le
        (by positivity : 0 ≤ (β / (n : ℝ)) * ‖w‖)
      have hdiff_b : |b - (β / (n : ℝ)) * ‖w‖| ≤
          |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β / (n : ℝ) := by
        have heq : b - (β / (n : ℝ)) * ‖w‖ =
            -(β * ‖totalSpin σ‖ / (n : ℝ) - b) + (β / (n : ℝ)) * (‖totalSpin σ‖ - ‖w‖) := by
          ring
        rw [heq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < β / (n : ℝ)),
          abs_sub_comm ‖totalSpin σ‖ ‖w‖]
        have h1 : (β / (n : ℝ)) * |‖w‖ - ‖totalSpin σ‖| ≤ (β / (n : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hw_S (by positivity)
        linarith [show (β / (n : ℝ)) * 2 = 2 * β / (n : ℝ) by ring]
      have hw2 : ‖w‖ ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      calc ((N : ℝ) - 1) *
            |Real.besselIRatioDiv (besselOrder N) b -
              Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖w‖)| * ‖w‖ ^ 2
          ≤ ((N : ℝ) - 1) * (5 * |b - (β / (n : ℝ)) * ‖w‖|) * (n : ℝ) ^ 2 := by gcongr
        _ ≤ ((N : ℝ) - 1) *
              (5 * (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β / (n : ℝ))) * (n : ℝ) ^ 2 := by
            gcongr
        _ = 5 * ((N : ℝ) - 1) * (n : ℝ) ^ 2 *
              (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β / (n : ℝ)) := by ring
    refine (abs_add_le _ _).trans ?_
    dsimp only [C_V]
    have hdm_nn : 0 ≤ |β * ‖totalSpin σ‖ / (n : ℝ) - b| := abs_nonneg _
    have h2β : (n : ℝ) ^ 2 * (2 * β / (n : ℝ)) = 2 * β * (n : ℝ) := by
      field_simp [hn_pos.ne']
    have ht1_exp : (1 - ((N : ℝ) - 1) / β) * (1 + b / β) * (n : ℝ) *
          ((n : ℝ) * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2) ≤
        ((1 - ((N : ℝ) - 1) / β) * (1 + b / β)) *
          ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * (β + 1) * (n : ℝ)) := by
      have ha : (1 - ((N : ℝ) - 1) / β) * (1 + b / β) * (n : ℝ) *
            ((n : ℝ) * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2) =
          ((1 - ((N : ℝ) - 1) / β) * (1 + b / β)) *
            ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * (n : ℝ)) := by ring
      rw [ha]
      gcongr
      linarith
    have ht2_exp : 5 * ((N : ℝ) - 1) * (n : ℝ) ^ 2 *
          (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β / (n : ℝ)) ≤
        (5 * ((N : ℝ) - 1)) *
          ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * (β + 1) * (n : ℝ)) := by
      have hb2 : 5 * ((N : ℝ) - 1) * (n : ℝ) ^ 2 *
            (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β / (n : ℝ)) =
          (5 * ((N : ℝ) - 1)) *
            ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β * (n : ℝ)) := by
        calc 5 * ((N : ℝ) - 1) * (n : ℝ) ^ 2 *
              (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β / (n : ℝ))
            = (5 * ((N : ℝ) - 1)) *
                ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
                  (n : ℝ) ^ 2 * (2 * β / (n : ℝ))) := by ring
          _ = _ := by rw [h2β]
      rw [hb2]
      gcongr
      linarith
    calc |(1 - ((N : ℝ) - 1) / β) * (‖w‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2)| +
          |((N : ℝ) - 1) *
            (Real.besselIRatioDiv (besselOrder N) b -
              Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖w‖)) * ‖w‖ ^ 2|
        ≤ (1 - ((N : ℝ) - 1) / β) * (1 + b / β) * (n : ℝ) *
            ((n : ℝ) * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2) +
          5 * ((N : ℝ) - 1) * (n : ℝ) ^ 2 *
            (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * β / (n : ℝ)) := add_le_add ht1 ht2
      _ ≤ ((1 - ((N : ℝ) - 1) / β) * (1 + b / β)) *
            ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * (β + 1) * (n : ℝ)) +
          (5 * ((N : ℝ) - 1)) *
            ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * (β + 1) * (n : ℝ)) :=
          add_le_add ht1_exp ht2_exp
      _ = ((1 - ((N : ℝ) - 1) / β) * (1 + b / β) + 5 * ((N : ℝ) - 1)) *
            ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| + 2 * (β + 1) * (n : ℝ)) := by ring
  have hsq_pt : ∀ σ : SpinConfig N n,
      (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2 ≤
        C_V ^ 2 * ((n : ℝ) ^ 4 * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 +
          4 * (β + 1) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
          4 * (β + 1) ^ 2 * (n : ℝ) ^ 2) := by
    intro σ
    have h1 := hVtil_pt σ
    calc (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2
        = |twoSiteConditionalSecondMoment β σ i j - a_n| ^ 2 := (sq_abs _).symm
      _ ≤ (C_V * ((n : ℝ) ^ 2 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
            2 * (β + 1) * (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C_V ^ 2 * ((n : ℝ) ^ 4 * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 +
            4 * (β + 1) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
            4 * (β + 1) ^ 2 * (n : ℝ) ^ 2) := by
          rw [← sq_abs (β * ‖totalSpin σ‖ / (n : ℝ) - b)]
          ring
  have hi_v : Integrable (fun σ : SpinConfig N n ↦
      (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2) (gibbsMeasure N n β) := by
    have hcont : Continuous fun σ : SpinConfig N n ↦
        (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2 := by
      simp_rw [twoSiteConditionalSecondMoment_eq hN hβ_pos]
      have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
      have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
      have htc_cont : Continuous fun σ : SpinConfig N n ↦ twoCavitySpin σ i j := by
        simp_rw [twoCavitySpin_def]
        exact (hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))).sub
          (continuous_subtype_val.comp (continuous_apply j))
      have hq_cont : Continuous (Real.besselIRatioDiv (besselOrder N)) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (Real.analyticAt_besselIRatioDiv hν1 t).continuousAt
      exact (((htc_cont.norm.pow 2).mul (continuous_const.sub
        (continuous_const.mul (hq_cont.comp (continuous_const.mul htc_cont.norm))))).sub
        continuous_const).pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_r : Integrable (fun σ : SpinConfig N n ↦
      C_V ^ 2 * ((n : ℝ) ^ 4 * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 +
        4 * (β + 1) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
        4 * (β + 1) ^ 2 * (n : ℝ) ^ 2)) (gibbsMeasure N n β) := by
    have hcont : Continuous fun σ : SpinConfig N n ↦
        C_V ^ 2 * ((n : ℝ) ^ 4 * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 +
          4 * (β + 1) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
          4 * (β + 1) ^ 2 * (n : ℝ) ^ 2) := by
      have hc := continuous_totalSpin (N := N) (n := n)
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_t1 : Integrable (fun σ : SpinConfig N n ↦
      (n : ℝ) ^ 4 * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2) (gibbsMeasure N n β) := by
    have hc := continuous_totalSpin (N := N) (n := n)
    exact ((by fun_prop : Continuous fun σ : SpinConfig N n ↦
      (n : ℝ) ^ 4 * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hi_t2 : Integrable (fun σ : SpinConfig N n ↦
      4 * (β + 1) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b|) (gibbsMeasure N n β) := by
    have hc := continuous_totalSpin (N := N) (n := n)
    exact ((by fun_prop : Continuous fun σ : SpinConfig N n ↦
      4 * (β + 1) * (n : ℝ) ^ 3 *
        |β * ‖totalSpin σ‖ / (n : ℝ) - b|)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hi12 : Integrable (fun σ : SpinConfig N n ↦
      (n : ℝ) ^ 4 * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 +
        4 * (β + 1) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b|)
      (gibbsMeasure N n β) := hi_t1.add hi_t2
  calc ∫ σ : SpinConfig N n, (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2
        ∂gibbsMeasure N n β
      ≤ ∫ σ : SpinConfig N n,
          C_V ^ 2 * ((n : ℝ) ^ 4 * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 +
            4 * (β + 1) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
            4 * (β + 1) ^ 2 * (n : ℝ) ^ 2)
          ∂gibbsMeasure N n β := integral_mono hi_v hi_r hsq_pt
    _ = C_V ^ 2 * ((n : ℝ) ^ 4 * (∫ σ : SpinConfig N n,
            (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 ∂gibbsMeasure N n β) +
          4 * (β + 1) * (n : ℝ) ^ 3 * (∫ σ : SpinConfig N n,
            |β * ‖totalSpin σ‖ / (n : ℝ) - b| ∂gibbsMeasure N n β) +
          4 * (β + 1) ^ 2 * (n : ℝ) ^ 2) := by
        rw [integral_const_mul, integral_add hi12 (integrable_const _),
          integral_add hi_t1 hi_t2, integral_const_mul, integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ C_V ^ 2 * ((n : ℝ) ^ 4 * (C_A1 / (n : ℝ)) +
          4 * (β + 1) * (n : ℝ) ^ 3 * (C_m / Real.sqrt (n : ℝ)) +
          4 * (β + 1) ^ 2 * (n : ℝ) ^ 2) := by
        gcongr
        · exact hlemA1 n
        · exact hmag1 n
    _ ≤ C_V ^ 2 * (C_A1 + 4 * (β + 1) * C_m + 4 * (β + 1) ^ 2) * (n : ℝ) ^ 3 := by
        have h1 : (n : ℝ) ^ 4 * (C_A1 / (n : ℝ)) = C_A1 * (n : ℝ) ^ 3 := by
          field_simp [hn_pos.ne']
        have h2 : (n : ℝ) ^ 3 * (C_m / Real.sqrt (n : ℝ)) ≤ C_m * (n : ℝ) ^ 3 := by
          have hsq1 : 1 ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
          have hdiv : C_m / Real.sqrt (n : ℝ) ≤ C_m := div_le_self hCm_pos.le hsq1
          calc (n : ℝ) ^ 3 * (C_m / Real.sqrt (n : ℝ))
              ≤ (n : ℝ) ^ 3 * C_m := mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = C_m * (n : ℝ) ^ 3 := mul_comm _ _
        have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
        have h4 : 4 * (β + 1) ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (β + 1) ^ 2 * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : 4 * (β + 1) * ((n : ℝ) ^ 3 * (C_m / Real.sqrt (n : ℝ))) ≤
            4 * (β + 1) * (C_m * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        rw [mul_assoc (C_V ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C_V)
        linarith

/-- Mean-square bound $\mathbb{E}[R_4^2] \le C n^5$ (–). -/
theorem expectation_sq_remTermR4_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, (remTermR4 β b σ) ^ 2 ∂gibbsMeasure N n β ≤ C * (n : ℝ) ^ 5 := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  obtain ⟨C_A1, hCA1_pos, hlemA1⟩ := expectation_sq_sub_spontaneousMag_le hN hβ
  obtain ⟨C_m, hCm_pos, hmag1⟩ := expectation_abs_magnetization_sub_le hN hβ
  let c_a : ℝ := (1 - ((N : ℝ) - 1) / β) * (b ^ 2 / β ^ 2)
  have hca_nn : 0 ≤ c_a := by
    have h1 : 0 ≤ 1 - ((N : ℝ) - 1) / β := by
      rw [sub_nonneg, div_le_one hβ_pos]; linarith
    dsimp only [c_a]; positivity
  let C_Y : ℝ := 1 + c_a
  let C_V : ℝ := (1 - ((N : ℝ) - 1) / β) * (1 + b / β) + 5 * ((N : ℝ) - 1)
  have hCV_nn : 0 ≤ C_V := by
    have h1 : 0 ≤ 1 - ((N : ℝ) - 1) / β := by
      rw [sub_nonneg, div_le_one hβ_pos]; linarith
    have hN1 : 0 ≤ (N : ℝ) - 1 := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    dsimp only [C_V]; positivity
  let C_R4 : ℝ := C_Y ^ 2 + (6 * C_Y + 9) + 4 * β * Real.exp (2 * β) * C_Y ^ 2 +
    C_V ^ 2 * (C_A1 + 4 * (β + 1) * C_m + 4 * (β + 1) ^ 2)
  have hCR4_pos : 0 < C_R4 := by dsimp only [C_R4, C_Y]; positivity
  refine ⟨C_R4, hCR4_pos, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  let a_n : ℝ := c_a * (n : ℝ) ^ 2
  let Y : Fin n → SpinConfig N n → ℝ := fun i σ ↦ ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 - a_n
  have hY_bound : ∀ (i : Fin n) (σ : SpinConfig N n), |Y i σ| ≤ C_Y * (n : ℝ) ^ 2 := by
    intro i σ
    dsimp only [Y, a_n, C_Y]
    have hin : |⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ| ≤ (n : ℝ) := by
      calc |⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ|
          ≤ ‖cavitySpin σ i‖ * ‖(σ i : VecN N)‖ := abs_real_inner_le_norm _ _
        _ ≤ (n : ℝ) * 1 := by
            rw [norm_eq_of_mem_sphere (σ i)]
            exact mul_le_mul_of_nonneg_right (norm_cavitySpin_le σ i) zero_le_one
        _ = (n : ℝ) := mul_one _
    have hsq : ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2
          = |⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hin 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ, sq_nonneg (n : ℝ)]
  have hR4_eq : ∀ σ : SpinConfig N n, remTermR4 β b σ = ∑ i : Fin n, Y i σ := by
    intro σ
    unfold remTermR4
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Y, a_n, c_a]
    ring
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn_eq1 | hn_gt1
  · have hn_r1 : (n : ℝ) = 1 := by exact_mod_cast hn_eq1.symm
    have hpt1 : ∀ σ : SpinConfig N n, (remTermR4 β b σ) ^ 2 ≤ C_Y ^ 2 * (n : ℝ) ^ 5 := by
      intro σ
      rw [hR4_eq]
      have habs : |∑ i : Fin n, Y i σ| ≤ C_Y * (n : ℝ) ^ 2 := by
        calc |∑ i : Fin n, Y i σ| ≤ ∑ i : Fin n, |Y i σ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, C_Y * (n : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hY_bound i σ
          _ = C_Y * (n : ℝ) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_r1]
              ring
      calc (∑ i : Fin n, Y i σ) ^ 2 = |∑ i : Fin n, Y i σ| ^ 2 := (sq_abs _).symm
        _ ≤ (C_Y * (n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = C_Y ^ 2 * (n : ℝ) ^ 5 := by rw [hn_r1]; ring
    have hi_lhs : Integrable (fun σ : SpinConfig N n ↦ (remTermR4 β b σ) ^ 2)
        (gibbsMeasure N n β) := by
      unfold remTermR4
      have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
      have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i := fun i ↦ by
        simp_rw [cavitySpin_def]
        exact hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))
      have hcont : Continuous fun σ : SpinConfig N n ↦
          (∑ i : Fin n, (⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
            (1 - ((N : ℝ) - 1) / β) * ((n : ℝ) ^ 2 * b ^ 2 / β ^ 2))) ^ 2 := by
        have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
            ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
              (1 - ((N : ℝ) - 1) / β) * ((n : ℝ) ^ 2 * b ^ 2 / β ^ 2) := fun i ↦
          (((hc_cont i).inner (continuous_subtype_val.comp (continuous_apply i))).pow 2).sub
            continuous_const
        fun_prop
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ∫ σ : SpinConfig N n, (remTermR4 β b σ) ^ 2 ∂gibbsMeasure N n β
        ≤ ∫ _σ : SpinConfig N n, C_Y ^ 2 * (n : ℝ) ^ 5 ∂gibbsMeasure N n β :=
          integral_mono hi_lhs (integrable_const _) hpt1
      _ = C_Y ^ 2 * (n : ℝ) ^ 5 := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ C_R4 * (n : ℝ) ^ 5 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hn_pos.le 5)
          dsimp only [C_R4]
          have hrem_nn : 0 ≤ (6 * C_Y + 9) + 4 * β * Real.exp (2 * β) * C_Y ^ 2 +
              C_V ^ 2 * (C_A1 + 4 * (β + 1) * C_m + 4 * (β + 1) ^ 2) := by positivity
          linarith
  · have hn2 : 2 ≤ n := hn_gt1
    have hsq_expand : ∀ σ : SpinConfig N n,
        (remTermR4 β b σ) ^ 2 =
          (∑ i : Fin n, (Y i σ) ^ 2) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Y i σ * Y j σ := by
      intro σ
      rw [hR4_eq, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hrow : ∀ i : Fin n,
          (∑ j : Fin n, Y i σ * Y j σ) =
            (Y i σ) ^ 2 + ∑ j ∈ Finset.univ.erase i, Y i σ * Y j σ := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      simp_rw [hrow, Finset.sum_add_distrib]
    have hY_cont : ∀ i : Fin n, Continuous (Y i) := fun i ↦ by
      dsimp only [Y]
      have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
      have hc_cont : Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i := by
        simp_rw [cavitySpin_def]
        exact hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))
      exact ((hc_cont.inner (continuous_subtype_val.comp (continuous_apply i))).pow 2).sub
        continuous_const
    have hoff_bound : ∀ (i j : Fin n) (hij : i ≠ j),
        |∫ σ : SpinConfig N n, Y i σ * Y j σ ∂gibbsMeasure N n β| ≤
          ((6 * C_Y + 9) + 4 * β * Real.exp (2 * β) * C_Y ^ 2 +
            C_V ^ 2 * (C_A1 + 4 * (β + 1) * C_m + 4 * (β + 1) ^ 2)) * (n : ℝ) ^ 3 := by
      intro i j hij
      let V1 : SpinConfig N n → ℝ := fun σ ↦ ⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ ^ 2
      let V2 : SpinConfig N n → ℝ := fun σ ↦ ⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ ^ 2
      have hV1_diff : ∀ σ : SpinConfig N n, |Y i σ - (V1 σ - a_n)| ≤ 3 * (n : ℝ) := by
        intro σ
        dsimp only [Y, V1]
        have hc_eq : ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ =
            ⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ + ⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ := by
          rw [real_inner_comm (σ i : VecN N) (cavitySpin σ i),
            real_inner_comm (σ i : VecN N) (σ j : VecN N),
            cavitySpin_def, twoCavitySpin_def, ← inner_add_right, sub_add_cancel]
        have h1 : |⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ| ≤ (n : ℝ) := by
          calc |⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ|
              ≤ ‖(σ i : VecN N)‖ * ‖twoCavitySpin σ i j‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * (n : ℝ) := by
                rw [norm_eq_of_mem_sphere (σ i)]
                have htc : ‖twoCavitySpin σ i j‖ ≤ (n : ℝ) := by
                  have hvec : twoCavitySpin σ i j = cavitySpin σ i - (σ j : VecN N) := by
                    rw [twoCavitySpin_def, cavitySpin_def]
                  have htc2 : twoCavitySpin σ i j =
                      ∑ k ∈ (Finset.univ.erase i).erase j, (σ k : VecN N) := by
                    rw [hvec, cavitySpin_eq_sum_erase]
                    have hj_mem : j ∈ Finset.univ.erase i :=
                      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
                    rw [← Finset.add_sum_erase _ _ hj_mem, add_sub_cancel_left]
                  rw [htc2]
                  calc ‖∑ k ∈ (Finset.univ.erase i).erase j, (σ k : VecN N)‖
                      ≤ ∑ k ∈ (Finset.univ.erase i).erase j, ‖(σ k : VecN N)‖ :=
                        norm_sum_le _ _
                    _ = ∑ _k ∈ (Finset.univ.erase i).erase j, (1 : ℝ) :=
                        Finset.sum_congr rfl fun k _ ↦ norm_eq_of_mem_sphere (σ k)
                    _ ≤ ∑ _k : Fin n, (1 : ℝ) :=
                        Finset.sum_le_sum_of_subset_of_nonneg
                          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
                          fun _ _ _ ↦ zero_le_one
                    _ = (n : ℝ) := by simp
                exact mul_le_mul_of_nonneg_left htc zero_le_one
            _ = (n : ℝ) := one_mul _
        have h2 : |⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ| ≤ 1 := by
          calc |⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ|
              ≤ ‖(σ j : VecN N)‖ * ‖(σ i : VecN N)‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere _, mul_one]
        rw [hc_eq]
        have hsq_diff :
            (⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ + ⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ) ^ 2 -
              a_n - (⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ ^ 2 - a_n) =
            2 * ⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ * ⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ +
              ⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ ^ 2 := by ring
        rw [hsq_diff]
        calc |2 * ⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ * ⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ +
                ⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ ^ 2|
            ≤ |2 * ⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ * ⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ| +
                |⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ ^ 2| :=
              abs_add_le _ _
          _ = |2 * ⟪(σ i : VecN N), twoCavitySpin σ i j⟫_ℝ * ⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ| +
                |⟪(σ j : VecN N), (σ i : VecN N)⟫_ℝ| ^ 2 := by rw [abs_sq, ← sq_abs]
          _ ≤ 2 * (n : ℝ) * 1 + 1 ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
              gcongr
          _ ≤ 3 * (n : ℝ) := by linarith
      have hV2_diff : ∀ σ : SpinConfig N n, |Y j σ - (V2 σ - a_n)| ≤ 3 * (n : ℝ) := by
        intro σ
        dsimp only [Y, V2]
        have hc_eq : ⟪cavitySpin σ j, (σ j : VecN N)⟫_ℝ =
            ⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ + ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ := by
          rw [real_inner_comm (σ j : VecN N) (cavitySpin σ j),
            real_inner_comm (σ j : VecN N) (σ i : VecN N),
            cavitySpin_def, twoCavitySpin_def, ← inner_add_right]
          congr 1; abel
        have h1 : |⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ| ≤ (n : ℝ) := by
          calc |⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ|
              ≤ ‖(σ j : VecN N)‖ * ‖twoCavitySpin σ i j‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * (n : ℝ) := by
                rw [norm_eq_of_mem_sphere (σ j)]
                have htc : ‖twoCavitySpin σ i j‖ ≤ (n : ℝ) := by
                  have hvec : twoCavitySpin σ i j = cavitySpin σ i - (σ j : VecN N) := by
                    rw [twoCavitySpin_def, cavitySpin_def]
                  have htc2 : twoCavitySpin σ i j =
                      ∑ k ∈ (Finset.univ.erase i).erase j, (σ k : VecN N) := by
                    rw [hvec, cavitySpin_eq_sum_erase]
                    have hj_mem : j ∈ Finset.univ.erase i :=
                      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
                    rw [← Finset.add_sum_erase _ _ hj_mem, add_sub_cancel_left]
                  rw [htc2]
                  calc ‖∑ k ∈ (Finset.univ.erase i).erase j, (σ k : VecN N)‖
                      ≤ ∑ k ∈ (Finset.univ.erase i).erase j, ‖(σ k : VecN N)‖ :=
                        norm_sum_le _ _
                    _ = ∑ _k ∈ (Finset.univ.erase i).erase j, (1 : ℝ) :=
                        Finset.sum_congr rfl fun k _ ↦ norm_eq_of_mem_sphere (σ k)
                    _ ≤ ∑ _k : Fin n, (1 : ℝ) :=
                        Finset.sum_le_sum_of_subset_of_nonneg
                          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
                          fun _ _ _ ↦ zero_le_one
                    _ = (n : ℝ) := by simp
                exact mul_le_mul_of_nonneg_left htc zero_le_one
            _ = (n : ℝ) := one_mul _
        have h2 : |⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ| ≤ 1 := by
          calc |⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ|
              ≤ ‖(σ i : VecN N)‖ * ‖(σ j : VecN N)‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere _, mul_one]
        rw [hc_eq]
        have hsq_diff :
            (⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ + ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ) ^ 2 -
              a_n - (⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ ^ 2 - a_n) =
            2 * ⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ * ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ +
              ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ ^ 2 := by ring
        rw [hsq_diff]
        calc |2 * ⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ * ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ +
                ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ ^ 2|
            ≤ |2 * ⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ * ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ| +
                |⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ ^ 2| :=
              abs_add_le _ _
          _ = |2 * ⟪(σ j : VecN N), twoCavitySpin σ i j⟫_ℝ * ⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ| +
                |⟪(σ i : VecN N), (σ j : VecN N)⟫_ℝ| ^ 2 := by rw [abs_sq, ← sq_abs]
          _ ≤ 2 * (n : ℝ) * 1 + 1 ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
              gcongr
          _ ≤ 3 * (n : ℝ) := by linarith
      have hprod_diff : ∀ σ : SpinConfig N n,
          |Y i σ * Y j σ - (V1 σ - a_n) * (V2 σ - a_n)| ≤ (6 * C_Y + 9) * (n : ℝ) ^ 3 := by
        intro σ
        have h1 : Y i σ * Y j σ - (V1 σ - a_n) * (V2 σ - a_n) =
            (Y i σ - (V1 σ - a_n)) * Y j σ +
              (V1 σ - a_n) * (Y j σ - (V2 σ - a_n)) := by ring
        have hV1a : |V1 σ - a_n| ≤ C_Y * (n : ℝ) ^ 2 + 3 * (n : ℝ) := by
          have htri := abs_sub_le (V1 σ - a_n) (Y i σ) 0
          rw [sub_zero, abs_sub_comm (V1 σ - a_n), sub_zero] at htri
          linarith [hY_bound i σ, hV1_diff σ]
        rw [h1]
        calc |(Y i σ - (V1 σ - a_n)) * Y j σ + (V1 σ - a_n) * (Y j σ - (V2 σ - a_n))|
            ≤ |(Y i σ - (V1 σ - a_n)) * Y j σ| + |(V1 σ - a_n) * (Y j σ - (V2 σ - a_n))| :=
              abs_add_le _ _
          _ ≤ (3 * (n : ℝ)) * (C_Y * (n : ℝ) ^ 2) +
                (C_Y * (n : ℝ) ^ 2 + 3 * (n : ℝ)) * (3 * (n : ℝ)) := by
              rw [abs_mul, abs_mul]
              exact add_le_add
                (mul_le_mul (hV1_diff σ) (hY_bound j σ) (abs_nonneg _) (by positivity))
                (mul_le_mul hV1a (hV2_diff σ) (abs_nonneg _) (by positivity))
          _ ≤ (6 * C_Y + 9) * (n : ℝ) ^ 3 := by
              nlinarith [sq_nonneg (n : ℝ)]
      let projN : VecN N → VecN N := fun z ↦ ((n : ℝ) / max (n : ℝ) ‖z‖) • z
      have hproj_cont : Continuous projN :=
        (continuous_const.div (continuous_const.max continuous_norm) fun z ↦ by
          linarith [le_max_left (n : ℝ) ‖z‖, hn_pos]).smul continuous_id
      have hproj_norm : ∀ z : VecN N, ‖projN z‖ ≤ (n : ℝ) := by
        intro z
        dsimp only [projN]
        have hm_pos : 0 < max (n : ℝ) ‖z‖ := lt_of_lt_of_le hn_pos (le_max_left _ _)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_le_iff₀ hm_pos]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hn_pos.le
      have hproj_tc : ∀ σ : SpinConfig N n, projN (twoCavitySpin σ i j) = twoCavitySpin σ i j := by
        intro σ
        have htc : ‖twoCavitySpin σ i j‖ ≤ (n : ℝ) := by
          have hvec : twoCavitySpin σ i j = cavitySpin σ i - (σ j : VecN N) := by
            rw [twoCavitySpin_def, cavitySpin_def]
          have htc2 : twoCavitySpin σ i j =
              ∑ k ∈ (Finset.univ.erase i).erase j, (σ k : VecN N) := by
            rw [hvec, cavitySpin_eq_sum_erase]
            have hj_mem : j ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hj_mem, add_sub_cancel_left]
          rw [htc2]
          calc ‖∑ k ∈ (Finset.univ.erase i).erase j, (σ k : VecN N)‖
              ≤ ∑ k ∈ (Finset.univ.erase i).erase j, ‖(σ k : VecN N)‖ := norm_sum_le _ _
            _ = ∑ _k ∈ (Finset.univ.erase i).erase j, (1 : ℝ) :=
                Finset.sum_congr rfl fun k _ ↦ norm_eq_of_mem_sphere (σ k)
            _ ≤ ∑ _k : Fin n, (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
                  fun _ _ _ ↦ zero_le_one
            _ = (n : ℝ) := by simp
        dsimp only [projN]
        rw [max_eq_left htc, div_self hn_pos.ne', one_smul]
      let g : SpherePoint N → SpherePoint N → VecN N → ℝ := fun x y z ↦
        (⟪(x : VecN N), projN z⟫_ℝ ^ 2 - a_n) * (⟪(y : VecN N), projN z⟫_ℝ ^ 2 - a_n)
      have hg_cont : Continuous fun p : (SpherePoint N × SpherePoint N) × VecN N ↦
          g p.1.1 p.1.2 p.2 := by
        dsimp only [g]
        have hp_cont : Continuous fun p : (SpherePoint N × SpherePoint N) × VecN N ↦
            projN p.2 := hproj_cont.comp continuous_snd
        have hx_cont : Continuous fun p : (SpherePoint N × SpherePoint N) × VecN N ↦
            (p.1.1 : VecN N) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have hy_cont : Continuous fun p : (SpherePoint N × SpherePoint N) × VecN N ↦
            (p.1.2 : VecN N) := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
        exact (((hx_cont.inner hp_cont).pow 2).sub continuous_const).mul
          (((hy_cont.inner hp_cont).pow 2).sub continuous_const)
      have hg_bound : ∀ x y z, |g x y z| ≤ C_Y ^ 2 * (n : ℝ) ^ 4 := by
        intro x y z
        dsimp only [g, a_n, C_Y]
        have hcan : 0 ≤ c_a * (n : ℝ) ^ 2 := mul_nonneg hca_nn (sq_nonneg _)
        have h1 : |⟪(x : VecN N), projN z⟫_ℝ ^ 2 - c_a * (n : ℝ) ^ 2| ≤
            (1 + c_a) * (n : ℝ) ^ 2 := by
          have hin : |⟪(x : VecN N), projN z⟫_ℝ| ≤ (n : ℝ) := by
            calc |⟪(x : VecN N), projN z⟫_ℝ|
                ≤ ‖(x : VecN N)‖ * ‖projN z‖ := abs_real_inner_le_norm _ _
              _ ≤ 1 * (n : ℝ) := by
                  rw [norm_eq_of_mem_sphere x]
                  exact mul_le_mul_of_nonneg_left (hproj_norm z) zero_le_one
              _ = (n : ℝ) := one_mul _
          have hsq : ⟪(x : VecN N), projN z⟫_ℝ ^ 2 ≤ (n : ℝ) ^ 2 := by
            calc ⟪(x : VecN N), projN z⟫_ℝ ^ 2
                = |⟪(x : VecN N), projN z⟫_ℝ| ^ 2 := (sq_abs _).symm
              _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hin 2
          rw [abs_le]
          constructor <;> linarith [sq_nonneg ⟪(x : VecN N), projN z⟫_ℝ]
        have h2 : |⟪(y : VecN N), projN z⟫_ℝ ^ 2 - c_a * (n : ℝ) ^ 2| ≤
            (1 + c_a) * (n : ℝ) ^ 2 := by
          have hin : |⟪(y : VecN N), projN z⟫_ℝ| ≤ (n : ℝ) := by
            calc |⟪(y : VecN N), projN z⟫_ℝ|
                ≤ ‖(y : VecN N)‖ * ‖projN z‖ := abs_real_inner_le_norm _ _
              _ ≤ 1 * (n : ℝ) := by
                  rw [norm_eq_of_mem_sphere y]
                  exact mul_le_mul_of_nonneg_left (hproj_norm z) zero_le_one
              _ = (n : ℝ) := one_mul _
          have hsq : ⟪(y : VecN N), projN z⟫_ℝ ^ 2 ≤ (n : ℝ) ^ 2 := by
            calc ⟪(y : VecN N), projN z⟫_ℝ ^ 2
                = |⟪(y : VecN N), projN z⟫_ℝ| ^ 2 := (sq_abs _).symm
              _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hin 2
          rw [abs_le]
          constructor <;> linarith [sq_nonneg ⟪(y : VecN N), projN z⟫_ℝ]
        rw [abs_mul]
        calc |⟪(x : VecN N), projN z⟫_ℝ ^ 2 - c_a * (n : ℝ) ^ 2| *
              |⟪(y : VecN N), projN z⟫_ℝ ^ 2 - c_a * (n : ℝ) ^ 2|
            ≤ ((1 + c_a) * (n : ℝ) ^ 2) * ((1 + c_a) * (n : ℝ) ^ 2) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (1 + c_a) ^ 2 * (n : ℝ) ^ 4 := by ring
      have hdec := twoSite_gibbs_exchange_bound (N := N) (n := n) hn2 hβ_pos hij hg_cont hg_bound
      have hg_lhs : ∀ σ : SpinConfig N n,
          g (σ i) (σ j) (twoCavitySpin σ i j) = (V1 σ - a_n) * (V2 σ - a_n) := fun σ ↦ by
        dsimp only [g, V1, V2]; rw [hproj_tc σ]
      have hg_rhs : ∀ σ : SpinConfig N n,
          (∫ x : SpherePoint N, ∫ y : SpherePoint N, g x y (twoCavitySpin σ i j)
            ∂vmfMeasure N ((β / (n : ℝ)) • twoCavitySpin σ i j)
            ∂vmfMeasure N ((β / (n : ℝ)) • twoCavitySpin σ i j)) =
          (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2 := by
        intro σ
        set μ := vmfMeasure N ((β / (n : ℝ)) • twoCavitySpin σ i j)
        have hinner_x : ∀ x : SpherePoint N,
            (∫ y : SpherePoint N, g x y (twoCavitySpin σ i j) ∂μ) =
            (⟪(x : VecN N), twoCavitySpin σ i j⟫_ℝ ^ 2 - a_n) *
              (twoSiteConditionalSecondMoment β σ i j - a_n) := by
          intro x
          dsimp only [g]
          rw [hproj_tc σ, integral_const_mul]
          congr 1
          have hi_y : Integrable (fun y : SpherePoint N ↦
              ⟪(y : VecN N), twoCavitySpin σ i j⟫_ℝ ^ 2) μ :=
            ((continuous_subtype_val.inner continuous_const).pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [integral_sub hi_y (integrable_const _), integral_const, probReal_univ, one_smul]
          rfl
        simp_rw [hinner_x, integral_mul_const]
        rw [sq]
        congr 1
        have hi_x : Integrable (fun x : SpherePoint N ↦
            ⟪(x : VecN N), twoCavitySpin σ i j⟫_ℝ ^ 2) μ :=
          ((continuous_subtype_val.inner continuous_const).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_sub hi_x (integrable_const _), integral_const, probReal_univ, one_smul]
        rfl
      simp_rw [hg_lhs, hg_rhs] at hdec
      have hVtil_sq_int : ∫ σ : SpinConfig N n,
          (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2 ∂gibbsMeasure N n β ≤
          C_V ^ 2 * (C_A1 + 4 * (β + 1) * C_m + 4 * (β + 1) ^ 2) * (n : ℝ) ^ 3 :=
        r4_twoSite_cond_sq_int_le hN hβ hCm_pos hlemA1 hmag1 hij
      have hpert_int : |∫ σ : SpinConfig N n, Y i σ * Y j σ ∂gibbsMeasure N n β -
            ∫ σ : SpinConfig N n, (V1 σ - a_n) * (V2 σ - a_n) ∂gibbsMeasure N n β| ≤
          (6 * C_Y + 9) * (n : ℝ) ^ 3 := by
        have hi_p1 : Integrable (fun σ : SpinConfig N n ↦ Y i σ * Y j σ) (gibbsMeasure N n β) :=
          ((hY_cont i).mul (hY_cont j)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi_p2 : Integrable (fun σ : SpinConfig N n ↦ (V1 σ - a_n) * (V2 σ - a_n))
            (gibbsMeasure N n β) := by
          have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
          have htc_cont : Continuous fun σ : SpinConfig N n ↦ twoCavitySpin σ i j := by
            simp_rw [twoCavitySpin_def]
            exact (hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))).sub
              (continuous_subtype_val.comp (continuous_apply j))
          have hc1 : Continuous V1 :=
            ((continuous_subtype_val.comp (continuous_apply i)).inner htc_cont).pow 2
          have hc2 : Continuous V2 :=
            ((continuous_subtype_val.comp (continuous_apply j)).inner htc_cont).pow 2
          exact ((hc1.sub continuous_const).mul
            (hc2.sub continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hi_p1 hi_p2]
        calc |∫ σ : SpinConfig N n,
                (Y i σ * Y j σ - (V1 σ - a_n) * (V2 σ - a_n)) ∂gibbsMeasure N n β|
            ≤ ∫ σ : SpinConfig N n, |Y i σ * Y j σ - (V1 σ - a_n) * (V2 σ - a_n)|
                ∂gibbsMeasure N n β :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _σ : SpinConfig N n, (6 * C_Y + 9) * (n : ℝ) ^ 3 ∂gibbsMeasure N n β :=
              integral_mono (hi_p1.sub hi_p2).abs (integrable_const _) hprod_diff
          _ = (6 * C_Y + 9) * (n : ℝ) ^ 3 := by rw [integral_const, probReal_univ, one_smul]
      have hdec_n3 : 4 * β * Real.exp (2 * β) * (C_Y ^ 2 * (n : ℝ) ^ 4) / (n : ℝ) =
          4 * β * Real.exp (2 * β) * C_Y ^ 2 * (n : ℝ) ^ 3 := by
        field_simp [hn_pos.ne']
      have hv_nn : 0 ≤ ∫ σ : SpinConfig N n,
          (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2 ∂gibbsMeasure N n β :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have htri1 := abs_sub_le
        (∫ σ : SpinConfig N n, Y i σ * Y j σ ∂gibbsMeasure N n β)
        (∫ σ : SpinConfig N n, (V1 σ - a_n) * (V2 σ - a_n) ∂gibbsMeasure N n β)
        (∫ σ : SpinConfig N n, (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2
          ∂gibbsMeasure N n β)
      have htri2 := abs_sub_le
        (∫ σ : SpinConfig N n, Y i σ * Y j σ ∂gibbsMeasure N n β)
        (∫ σ : SpinConfig N n, (twoSiteConditionalSecondMoment β σ i j - a_n) ^ 2
          ∂gibbsMeasure N n β)
        0
      rw [sub_zero, sub_zero, abs_of_nonneg hv_nn] at htri2
      linarith [hdec_n3]
    have hi_diag : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun σ : SpinConfig N n ↦ (Y i σ) ^ 2) (gibbsMeasure N n β) := fun i _ ↦
      ((hY_cont i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_off : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun σ : SpinConfig N n ↦ ∑ j ∈ Finset.univ.erase i, Y i σ * Y j σ)
          (gibbsMeasure N n β) := fun i _ ↦ by
      have hterm : ∀ j : Fin n, Continuous fun σ : SpinConfig N n ↦ Y i σ * Y j σ :=
        fun j ↦ (hY_cont i).mul (hY_cont j)
      exact (by fun_prop : Continuous fun σ : SpinConfig N n ↦
        ∑ j ∈ Finset.univ.erase i, Y i σ * Y j σ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdiag_le : (∫ σ : SpinConfig N n, ∑ i : Fin n, (Y i σ) ^ 2 ∂gibbsMeasure N n β) ≤
        C_Y ^ 2 * (n : ℝ) ^ 5 := by
      rw [finset_sum_integral _ hi_diag]
      calc ∑ i : Fin n, ∫ σ : SpinConfig N n, (Y i σ) ^ 2 ∂gibbsMeasure N n β
          ≤ ∑ _i : Fin n, C_Y ^ 2 * (n : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc ∫ σ : SpinConfig N n, (Y i σ) ^ 2 ∂gibbsMeasure N n β
                ≤ ∫ _σ : SpinConfig N n, (C_Y * (n : ℝ) ^ 2) ^ 2 ∂gibbsMeasure N n β :=
                  integral_mono (hi_diag i (Finset.mem_univ i)) (integrable_const _) fun σ ↦ by
                    rw [← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hY_bound i σ) 2
              _ = C_Y ^ 2 * (n : ℝ) ^ 4 := by
                  rw [integral_const, probReal_univ, one_smul]; ring
        _ = C_Y ^ 2 * (n : ℝ) ^ 5 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hoff_sum_le :
        (∫ σ : SpinConfig N n, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Y i σ * Y j σ
          ∂gibbsMeasure N n β) ≤
        ((6 * C_Y + 9) + 4 * β * Real.exp (2 * β) * C_Y ^ 2 +
          C_V ^ 2 * (C_A1 + 4 * (β + 1) * C_m + 4 * (β + 1) ^ 2)) * (n : ℝ) ^ 5 := by
      rw [finset_sum_integral _ hi_off]
      set B_off := (6 * C_Y + 9) + 4 * β * Real.exp (2 * β) * C_Y ^ 2 +
        C_V ^ 2 * (C_A1 + 4 * (β + 1) * C_m + 4 * (β + 1) ^ 2)
      calc ∑ i : Fin n, ∫ σ : SpinConfig N n, ∑ j ∈ Finset.univ.erase i, Y i σ * Y j σ
            ∂gibbsMeasure N n β
          ≤ ∑ _i : Fin n, (n : ℝ) * (B_off * (n : ℝ) ^ 3) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [finset_sum_integral (f := fun j σ ↦ Y i σ * Y j σ) _ fun j _ ↦
              ((hY_cont i).mul (hY_cont j)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)]
            calc ∑ j ∈ Finset.univ.erase i,
                  ∫ σ : SpinConfig N n, Y i σ * Y j σ ∂gibbsMeasure N n β
                ≤ ∑ j ∈ Finset.univ.erase i,
                    |∫ σ : SpinConfig N n, Y i σ * Y j σ ∂gibbsMeasure N n β| :=
                  Finset.sum_le_sum fun j _ ↦ le_abs_self _
              _ ≤ ∑ _j ∈ Finset.univ.erase i, B_off * (n : ℝ) ^ 3 :=
                  Finset.sum_le_sum fun j hj ↦ hoff_bound i j (Finset.mem_erase.mp hj).1.symm
              _ ≤ ∑ _j : Fin n, B_off * (n : ℝ) ^ 3 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
                    dsimp only [B_off]; positivity
              _ = (n : ℝ) * (B_off * (n : ℝ) ^ 3) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = B_off * (n : ℝ) ^ 5 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hcongr : (fun σ : SpinConfig N n ↦ (remTermR4 β b σ) ^ 2) =
        fun σ ↦ (∑ i : Fin n, (Y i σ) ^ 2) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Y i σ * Y j σ := funext hsq_expand
    rw [hcongr, integral_add (finset_sum_integrable _ hi_diag) (finset_sum_integrable _ hi_off)]
    dsimp only [C_R4]
    linarith

/-- $L^1(P_{n,\beta})$ bound $\mathbb{E}|R_4| \le C n^{5/2}$ deduced by Cauchy–Schwarz from
`expectation_sq_remTermR4_le`. -/
theorem expectation_abs_remTermR4_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, |remTermR4 β b σ| ∂gibbsMeasure N n β ≤ C * (n : ℝ) ^ (5 / 2 : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  set b := spontaneousMag hN hβ
  obtain ⟨C_R4, hCR4_pos, hsq⟩ := expectation_sq_remTermR4_le hN hβ
  refine ⟨Real.sqrt C_R4, Real.sqrt_pos.mpr hCR4_pos, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcont : Continuous (@remTermR4 N n β b) := by
    unfold remTermR4
    have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
    have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i := fun i ↦ by
      simp_rw [cavitySpin_def]
      exact hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))
    have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
        ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
          (1 - ((N : ℝ) - 1) / β) * ((n : ℝ) ^ 2 * b ^ 2 / β ^ 2) := fun i ↦
      (((hc_cont i).inner (continuous_subtype_val.comp (continuous_apply i))).pow 2).sub
        continuous_const
    fun_prop
  let m : ℝ := ∫ σ : SpinConfig N n, |remTermR4 β b σ| ∂gibbsMeasure N n β
  have hi1 : Integrable (fun σ : SpinConfig N n ↦ |remTermR4 β b σ|) (gibbsMeasure N n β) :=
    hcont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun σ : SpinConfig N n ↦ (remTermR4 β b σ) ^ 2) (gibbsMeasure N n β) :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvar_nn : 0 ≤ ∫ σ : SpinConfig N n, (|remTermR4 β b σ| - m) ^ 2 ∂gibbsMeasure N n β :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ σ : SpinConfig N n,
      (|remTermR4 β b σ| - m) ^ 2 = (remTermR4 β b σ) ^ 2 - 2 * m * |remTermR4 β b σ| + m ^ 2 :=
    fun σ ↦ by
      calc (|remTermR4 β b σ| - m) ^ 2
          = |remTermR4 β b σ| ^ 2 - 2 * m * |remTermR4 β b σ| + m ^ 2 := by ring
        _ = (remTermR4 β b σ) ^ 2 - 2 * m * |remTermR4 β b σ| + m ^ 2 := by rw [sq_abs]
  simp_rw [hexp] at hvar_nn
  have hsub_int : Integrable (fun σ : SpinConfig N n ↦
      (remTermR4 β b σ) ^ 2 - 2 * m * |remTermR4 β b σ|) (gibbsMeasure N n β) :=
    hi2.sub (hi1.const_mul (2 * m))
  rw [integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hi2 (hi1.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hvar_nn
  have hsq_le : m ^ 2 ≤ ∫ σ : SpinConfig N n, (remTermR4 β b σ) ^ 2 ∂gibbsMeasure N n β := by
    dsimp only [m] at hvar_nn ⊢
    linarith
  have hbound : m ^ 2 ≤ (Real.sqrt C_R4 * (n : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCR4_pos.le, ← Real.rpow_natCast ((n : ℝ) ^ (5 / 2 : ℝ)),
      ← Real.rpow_mul hn_pos.le]
    norm_num
    exact hsq_le.trans (hsq n)
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
  have hrhs_pos : 0 < Real.sqrt C_R4 * (n : ℝ) ^ (5 / 2 : ℝ) := by positivity
  nlinarith

end TwoSiteQuadratic

end Papers.arxiv_1903_02216

end
