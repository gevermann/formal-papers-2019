module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidyn Kassymov, Michael Ruzhansky,
   Durvudkhan Suragan, "Reverse integral Hardy inequality on metric measure spaces",
   arXiv:1911.11187 (v1), https://arxiv.org/abs/1911.11187. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1911_11187.Defs
import Papers.arxiv_1911_11187.ReverseInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Formal Refutations of the Main Reverse Integral Hardy Inequalities

Disproofs and joint non-vacuity witnesses for the main metric measure space characterizations
(Theorems 2.4 and 2.5) of Aidyn Kassymov, Michael Ruzhansky, and Durvudkhan Suragan,
*Reverse integral Hardy inequality on metric measure spaces*, `arXiv:1911.11187v1`.

## Main declarations

* `Papers.arxiv_1911_11187.not_reverseHardyInequality_of_polarDecomposition`: on every non-null
  Borel metric measure space admitting a polar decomposition at $a$, the reverse integral Hardy
  inequality fails for all $p \in (0, 1)$, $q < 0$, and locally integrable $u, v > 0$.
* `Papers.arxiv_1911_11187.not_conjugateReverseHardyInequality_of_polarDecomposition`: on every
  non-null Borel metric measure space admitting a polar decomposition at $a$, the conjugate reverse
  integral Hardy inequality fails for all $p \in (0, 1)$, $q < 0$, and locally integrable
  $u, v > 0$.
* `Papers.arxiv_1911_11187.euclidean_d1_d2_nonvacuous`: joint non-vacuity witness on
  $\mathbb{R}^2$ exhibiting smooth strictly positive locally integrable weights $u, v > 0$ at
  $a = 0$ with $0 < D_1 < +\infty$ and $0 < D_2 < +\infty$ for $p = 1/2 \in (0, 1)$ and $q = -1$.
* `Papers.arxiv_1911_11187.not_reverse_hardy_iff_d1_pos`,
  `Papers.arxiv_1911_11187.not_reverse_hardy_constant_bounds`: formal refutations of Theorem 2.4
  (Eqs. `(2.9)`, `(2.10)`, `(2.11)`).
* `Papers.arxiv_1911_11187.not_conjugate_reverse_hardy_iff_d2_pos`,
  `Papers.arxiv_1911_11187.not_conjugate_reverse_hardy_constant_bounds`: formal refutations of
  Theorem 2.5 (Eqs. `(2.25)`, `(2.26)`).
* `Papers.arxiv_1911_11187.not_reverse_hardy_even_for_strictly_positive_functions`: shows that on
  $\mathbb{R}^2$ with $0 < D_1 < +\infty$, the reverse Hardy inequality fails even when restricted
  to strictly positive continuous integrable functions $f > 0$.

## Source correspondence

* Theorem 2.4, Eqs. `(2.9)`–`(2.11)` (`main.tex:354-367`, Step 1 proof error at
  `main.tex:420-421`): refuted by `not_reverse_hardy_iff_d1_pos` and
  `not_reverse_hardy_constant_bounds`, with standing-hypothesis non-vacuity proved in
  `euclidean_d1_d2_nonvacuous`.
* Theorem 2.5, Eqs. `(2.25)`–`(2.26)` (`main.tex:504-518`, Step 1 proof error at
  `main.tex:566-567`): refuted by `not_conjugate_reverse_hardy_iff_d2_pos` and
  `not_conjugate_reverse_hardy_constant_bounds`, with standing-hypothesis non-vacuity proved in
  `euclidean_d1_d2_nonvacuous`.

## Mathematical notes

In Step 1 of Theorem 2.4 (`main.tex:420-421`) and Step 1 of Theorem 2.5 (`main.tex:566-567`), the
reverse integral Minkowski inequality (Eq. `(2.2)`) with negative exponent $q / p < 0$ is
applied to an integrand multiplied by a radial cutoff $\chi_{\{s < r\}}$ or $\chi_{\{r < s\}}$.
Under Remark 2.3 ($0^{q/p} = +\infty$), the vanished region contributes $+\infty$ to the inner
integral and collapses the lower bound to $(+\infty)^{p/q} = 0$. Both theorems are false on every
non-null metric measure space admitting a polar decomposition.
-/

public section

namespace Papers.arxiv_1911_11187

open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology

universe u

private lemma ennreal_rpow_anti_neg_one {a b : ℝ≥0∞} (hab : a ≤ b) :
    b ^ (-1 : ℝ) ≤ a ^ (-1 : ℝ) := by
  rw [ENNReal.rpow_neg_one, ENNReal.rpow_neg_one]
  exact ENNReal.inv_le_inv.mpr hab

/-- Whenever a Borel metric measure space $(X, \mu)$ splits at radius $r_0 > 0$ into a ball
$B(a, r_0)$ and exterior $X \setminus B(a, r_0)$ both of strictly positive measure, no positive
constant $C > 0$ can satisfy `ReverseHardyInequalityWith μ a p q u v C` for $p \in (0, 1)$, $q < 0$,
and strictly positive weights $u, v > 0$ with $v$ a.e.-measurable. -/
theorem not_reverseHardyInequalityWith_of_ball_compl_pos {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {a : X} {r₀ : ℝ}
    (hball : 0 < μ (Metric.ball a r₀)) (hcompl : 0 < μ (Metric.ball a r₀)ᶜ)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0)
    {u v : X → ℝ} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (hv_meas : AEMeasurable v μ)
    {C : ℝ} (hC : 0 < C) :
    ¬ ReverseHardyInequalityWith μ a p q u v C := by
  intro hHardy
  let S : Set X := (Metric.ball a r₀)ᶜ
  have hS_meas : MeasurableSet S := measurableSet_ball.compl
  let f : X → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_meas : Measurable f := measurable_const.indicator hS_meas
  have hineq := (reverseHardyInequalityWith_iff μ a p q u v C).mp hHardy f hf_nonneg hf_meas
  have hLHS_zero : reverseHardyLHS μ a q u f = 0 := by
    rw [reverseHardyLHS_def]
    have houter_top :
        (∫⁻ x, (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) ^ q *
          ENNReal.ofReal (u x) ∂μ) = ⊤ := by
      have hge :
          ∫⁻ _ in Metric.ball a r₀, (⊤ : ℝ≥0∞) ∂μ ≤
            ∫⁻ x, (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) ^ q *
              ENNReal.ofReal (u x) ∂μ := by
        calc
          ∫⁻ _ in Metric.ball a r₀, (⊤ : ℝ≥0∞) ∂μ =
              ∫⁻ x in Metric.ball a r₀,
                (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) ^ q *
                  ENNReal.ofReal (u x) ∂μ := by
            refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
            have hrx : distFrom a x < r₀ := by
              rw [distFrom_def, dist_comm]
              exact Metric.mem_ball.mp hx
            have hinner0 :
                (∫⁻ y in Metric.ball a (distFrom a x), ENNReal.ofReal (f y) ∂μ) = 0 := by
              have hzero : ∀ y ∈ Metric.ball a (distFrom a x), ENNReal.ofReal (f y) = 0 := by
                intro y hy
                have hy_ball : y ∈ Metric.ball a r₀ :=
                  Metric.ball_subset_ball hrx.le hy
                have hy_notS : y ∉ S := not_notMem.mpr hy_ball
                simp [f, hy_notS]
              rw [setLIntegral_congr_fun measurableSet_ball hzero, lintegral_zero]
            rw [hinner0, ENNReal.zero_rpow_of_neg hq,
              ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hu x)).ne']
          _ ≤ _ := setLIntegral_le_lintegral _ _
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hball.ne'] at hge
      exact top_le_iff.mp hge
    rw [houter_top, ENNReal.top_rpow_of_neg (one_div_neg.mpr hq)]
  have hRHS_pos : 0 < ENNReal.ofReal C * reverseHardyRHS μ p v f := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' ?_
    rw [reverseHardyRHS_def]
    intro hrpow0
    rcases ENNReal.rpow_eq_zero_iff.mp hrpow0 with ⟨hint0, _⟩ | ⟨_, h1p_neg⟩
    · have hS_int0 : ∫⁻ x in S, ENNReal.ofReal (v x) ∂μ = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          ∫⁻ x in S, ENNReal.ofReal (v x) ∂μ =
              ∫⁻ x in S, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ := by
            refine setLIntegral_congr_fun hS_meas fun x hx ↦ ?_
            simp [f, hx]
          _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ :=
            setLIntegral_le_lintegral S _
          _ = 0 := hint0
      have hv_aemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (v x)) (μ.restrict S) :=
        hv_meas.ennreal_ofReal.restrict
      rw [lintegral_eq_zero_iff' hv_aemeas] at hS_int0
      have hfalse : ∀ᵐ _ ∂(μ.restrict S), False := by
        filter_upwards [hS_int0] with x hx
        exact (ENNReal.ofReal_pos.mpr (hv x)).ne' hx
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hcompl.ne' hfalse
    · linarith [one_div_pos.mpr hp.1]
  rw [hLHS_zero] at hineq
  exact hRHS_pos.not_ge hineq

/-- Whenever a Borel metric measure space $(X, \mu)$ splits at radius $r_0 > 0$ into a ball
$B(a, r_0)$ and exterior $X \setminus B(a, r_0)$ both of strictly positive measure, no positive
constant $C > 0$ can satisfy `ConjugateReverseHardyInequalityWith μ a p q u v C` for $p \in (0, 1)$,
$q < 0$, and strictly positive weights $u, v > 0$ with $v$ a.e.-measurable. -/
theorem not_conjugateReverseHardyInequalityWith_of_ball_compl_pos {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {a : X} {r₀ : ℝ}
    (hball : 0 < μ (Metric.ball a r₀)) (hcompl : 0 < μ (Metric.ball a r₀)ᶜ)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0)
    {u v : X → ℝ} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (hv_meas : AEMeasurable v μ)
    {C : ℝ} (hC : 0 < C) :
    ¬ ConjugateReverseHardyInequalityWith μ a p q u v C := by
  intro hHardy
  let B : Set X := Metric.ball a r₀
  let f : X → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_ball
  have hineq :=
    (conjugateReverseHardyInequalityWith_iff μ a p q u v C).mp hHardy f hf_nonneg hf_meas
  have hLHS_zero : conjugateReverseHardyLHS μ a q u f = 0 := by
    rw [conjugateReverseHardyLHS_def]
    have houter_top :
        (∫⁻ x, (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) ^ q *
          ENNReal.ofReal (u x) ∂μ) = ⊤ := by
      have hge :
          ∫⁻ _ in Bᶜ, (⊤ : ℝ≥0∞) ∂μ ≤
            ∫⁻ x, (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) ^ q *
              ENNReal.ofReal (u x) ∂μ := by
        calc
          ∫⁻ _ in Bᶜ, (⊤ : ℝ≥0∞) ∂μ =
              ∫⁻ x in Bᶜ,
                (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) ^ q *
                  ENNReal.ofReal (u x) ∂μ := by
            refine setLIntegral_congr_fun measurableSet_ball.compl fun x hx ↦ ?_
            have hrx : r₀ ≤ distFrom a x := by
              rw [distFrom_def, dist_comm]
              exact le_of_not_gt (by simpa [B] using hx)
            have hinner0 :
                (∫⁻ y in (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) ∂μ) = 0 := by
              have hzero :
                  ∀ y ∈ (Metric.ball a (distFrom a x))ᶜ, ENNReal.ofReal (f y) = 0 := by
                intro y hy
                have hy_notB : y ∉ B := fun hyB ↦
                  hy (Metric.ball_subset_ball hrx hyB)
                simp [f, hy_notB]
              rw [setLIntegral_congr_fun measurableSet_ball.compl hzero, lintegral_zero]
            rw [hinner0, ENNReal.zero_rpow_of_neg hq,
              ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hu x)).ne']
          _ ≤ _ := setLIntegral_le_lintegral _ _
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hcompl.ne'] at hge
      exact top_le_iff.mp hge
    rw [houter_top, ENNReal.top_rpow_of_neg (one_div_neg.mpr hq)]
  have hRHS_pos : 0 < ENNReal.ofReal C * reverseHardyRHS μ p v f := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' ?_
    rw [reverseHardyRHS_def]
    intro hrpow0
    rcases ENNReal.rpow_eq_zero_iff.mp hrpow0 with ⟨hint0, _⟩ | ⟨_, h1p_neg⟩
    · have hB_int0 : ∫⁻ x in B, ENNReal.ofReal (v x) ∂μ = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          ∫⁻ x in B, ENNReal.ofReal (v x) ∂μ =
              ∫⁻ x in B, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ := by
            refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
            simp [f, hx]
          _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (v x) ∂μ :=
            setLIntegral_le_lintegral B _
          _ = 0 := hint0
      have hv_aemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (v x)) (μ.restrict B) :=
        hv_meas.ennreal_ofReal.restrict
      rw [lintegral_eq_zero_iff' hv_aemeas] at hB_int0
      have hfalse : ∀ᵐ _ ∂(μ.restrict B), False := by
        filter_upwards [hB_int0] with x hx
        exact (ENNReal.ofReal_pos.mpr (hv x)).ne' hx
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hball.ne' hfalse
    · linarith [one_div_pos.mpr hp.1]
  rw [hLHS_zero] at hineq
  exact hRHS_pos.not_ge hineq

/-- On every non-null Borel metric measure space admitting a polar decomposition at $a \in X$, the
reverse integral Hardy inequality fails for all $p \in (0, 1)$, $q < 0$, and strictly positive
weights $u, v > 0$ with $v$ a.e.-measurable. -/
theorem not_reverseHardyInequality_of_polarDecomposition {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {a : X} (P : PolarDecomposition μ a) (hμ : μ ≠ 0)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0)
    {u v : X → ℝ} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (hv_meas : AEMeasurable v μ) :
    ¬ ReverseHardyInequality μ a p q u v := by
  obtain ⟨r₀, _, hball, hcompl⟩ := P.exists_radius_ball_pos_compl_pos hμ
  rw [reverseHardyInequality_iff]
  rintro ⟨C, hC, hHardy⟩
  exact not_reverseHardyInequalityWith_of_ball_compl_pos hball hcompl hp hq hu hv hv_meas hC hHardy

/-- On every non-null Borel metric measure space admitting a polar decomposition at $a \in X$, the
conjugate reverse integral Hardy inequality fails for all $p \in (0, 1)$, $q < 0$, and strictly
positive weights $u, v > 0$ with $v$ a.e.-measurable. -/
theorem not_conjugateReverseHardyInequality_of_polarDecomposition {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {a : X} (P : PolarDecomposition μ a) (hμ : μ ≠ 0)
    {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0)
    {u v : X → ℝ} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (hv_meas : AEMeasurable v μ) :
    ¬ ConjugateReverseHardyInequality μ a p q u v := by
  obtain ⟨r₀, _, hball, hcompl⟩ := P.exists_radius_ball_pos_compl_pos hμ
  rw [conjugateReverseHardyInequality_iff]
  rintro ⟨C, hC, hHardy⟩
  exact not_conjugateReverseHardyInequalityWith_of_ball_compl_pos hball hcompl hp hq hu hv hv_meas
    hC hHardy

/-- Smooth strictly positive radial weight $w(x) = (1 + \|x\|^2)^{-2}$ on $\mathbb{R}^2$, serving as
a simultaneous witness weight $u = v = w$ with $0 < D_1 < +\infty$ and $0 < D_2 < +\infty$. -/
noncomputable def witnessWeight (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 + ‖x‖ ^ 2) ^ 2)⁻¹

theorem witnessWeight_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessWeight x = ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  rfl

/-- Strict positivity $0 < (1 + \|x\|^2)^{-2}$ on $\mathbb{R}^2$. -/
theorem witnessWeight_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < witnessWeight x := by
  rw [witnessWeight_def]
  positivity

/-- Upper bound $(1 + \|x\|^2)^{-2} \le 1$ on $\mathbb{R}^2$. -/
theorem witnessWeight_le_one (x : EuclideanSpace ℝ (Fin 2)) : witnessWeight x ≤ 1 := by
  rw [witnessWeight_def]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])

/-- Continuity of `witnessWeight` on $\mathbb{R}^2$. -/
theorem continuous_witnessWeight : Continuous witnessWeight :=
  (((continuous_const.add (continuous_norm.pow 2)).pow 2).inv₀ fun _ ↦ by dsimp; positivity)

/-- Global $L^1(\mathbb{R}^2)$ integrability of `witnessWeight`. -/
theorem integrable_witnessWeight : Integrable witnessWeight volume := by
  exact integrable_inv_one_add_norm_sq_sq

/-- Joint non-vacuity of all standing and local hypotheses of the main metric measure space reverse
Hardy characterizations on Euclidean plane $\mathbb{R}^2$ with Lebesgue volume at $a = 0$: for
$p = 1/2 \in (0, 1)$, $q = -1 < 0$, and $u = v = \mathrm{witnessWeight} > 0$, the space admits a
polar decomposition, $u, v$ are locally integrable, and both $D_1$ and $D_2$ lie strictly in
$(0, +\infty)$. -/
theorem euclidean_d1_d2_nonvacuous :
    Nonempty (PolarDecomposition (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0) ∧
      (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      (-1 : ℝ) < 0 ∧
      (∀ x, 0 < witnessWeight x) ∧
      LocallyIntegrable witnessWeight volume ∧
      0 < hardyConstantD1 volume 0 (1 / 2) (-1) witnessWeight witnessWeight ∧
      hardyConstantD1 volume 0 (1 / 2) (-1) witnessWeight witnessWeight < ⊤ ∧
      0 < hardyConstantD2 volume 0 (1 / 2) (-1) witnessWeight witnessWeight ∧
      hardyConstantD2 volume 0 (1 / 2) (-1) witnessWeight witnessWeight < ⊤ := by
  have hp' : conjugateExponent (1 / 2 : ℝ) = -1 := by
    rw [conjugateExponent_def]
    norm_num
  obtain ⟨Cu, hCu_eq⟩ :
      ∃ c : ℝ≥0∞, c = ∫⁻ y, ENNReal.ofReal (witnessWeight y) ∂volume := ⟨_, rfl⟩
  have hCu_lt_top : Cu < ⊤ := by
    rw [hCu_eq, ← ofReal_integral_eq_lintegral_ofReal integrable_witnessWeight
      (Filter.Eventually.of_forall fun y ↦ (witnessWeight_pos y).le)]
    exact ENNReal.ofReal_lt_top
  have hCu_inv_pos : 0 < Cu ^ (-1 : ℝ) := by
    rw [ENNReal.rpow_neg_one]
    exact ENNReal.inv_pos.mpr hCu_lt_top.ne
  have hw_sq_le : ∀ y,
      ENNReal.ofReal (witnessWeight y) ^ (1 - conjugateExponent (1 / 2)) ≤
        ENNReal.ofReal (witnessWeight y) := by
    intro y
    rw [hp', show (1 - (-1 : ℝ)) = (2 : ℝ) by norm_num,
      ENNReal.ofReal_rpow_of_pos (witnessWeight_pos y), Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle1 : witnessWeight y ≤ 1 := witnessWeight_le_one y
    have hpos : 0 ≤ witnessWeight y := (witnessWeight_pos y).le
    nlinarith
  -- Uniform lower bound Cu^(-1) * Cu^(-1) ≤ D₁ and ≤ D₂ for every x ≠ 0.
  have hD1_pos : 0 < hardyConstantD1 volume 0 (1 / 2) (-1) witnessWeight witnessWeight := by
    have hle_D1 :
        Cu ^ (-1 : ℝ) * Cu ^ (-1 : ℝ) ≤
          hardyConstantD1 volume 0 (1 / 2) (-1) witnessWeight witnessWeight := by
      rw [hardyConstantD1_def, hp']
      refine le_iInf₂ fun x _ ↦ ?_
      rw [show (1 / (-1 : ℝ)) = -1 by norm_num]
      have h1 :
          (∫⁻ y in (Metric.ball 0 (distFrom 0 x))ᶜ,
            ENNReal.ofReal (witnessWeight y) ∂volume) ≤ Cu := by
        rw [hCu_eq]
        exact setLIntegral_le_lintegral _ _
      have h2 :
          (∫⁻ y in Metric.ball 0 (distFrom 0 x),
            ENNReal.ofReal (witnessWeight y) ^ (1 - (-1 : ℝ)) ∂volume) ≤ Cu := by
        calc
          (∫⁻ y in Metric.ball 0 (distFrom 0 x),
            ENNReal.ofReal (witnessWeight y) ^ (1 - (-1 : ℝ)) ∂volume) ≤
              ∫⁻ y in Metric.ball 0 (distFrom 0 x),
                ENNReal.ofReal (witnessWeight y) ∂volume := by
            refine lintegral_mono fun y ↦ ?_
            rw [← hp']
            exact hw_sq_le y
          _ ≤ Cu := by
            rw [hCu_eq]
            exact setLIntegral_le_lintegral _ _
      exact mul_le_mul (ennreal_rpow_anti_neg_one h1) (ennreal_rpow_anti_neg_one h2) bot_le bot_le
    exact lt_of_lt_of_le (ENNReal.mul_pos hCu_inv_pos.ne' hCu_inv_pos.ne') hle_D1
  have hD2_pos : 0 < hardyConstantD2 volume 0 (1 / 2) (-1) witnessWeight witnessWeight := by
    have hle_D2 :
        Cu ^ (-1 : ℝ) * Cu ^ (-1 : ℝ) ≤
          hardyConstantD2 volume 0 (1 / 2) (-1) witnessWeight witnessWeight := by
      rw [hardyConstantD2_def, hp']
      refine le_iInf₂ fun x _ ↦ ?_
      rw [show (1 / (-1 : ℝ)) = -1 by norm_num]
      have h1 :
          (∫⁻ y in Metric.ball 0 (distFrom 0 x),
            ENNReal.ofReal (witnessWeight y) ∂volume) ≤ Cu := by
        rw [hCu_eq]
        exact setLIntegral_le_lintegral _ _
      have h2 :
          (∫⁻ y in (Metric.ball 0 (distFrom 0 x))ᶜ,
            ENNReal.ofReal (witnessWeight y) ^ (1 - (-1 : ℝ)) ∂volume) ≤ Cu := by
        calc
          (∫⁻ y in (Metric.ball 0 (distFrom 0 x))ᶜ,
            ENNReal.ofReal (witnessWeight y) ^ (1 - (-1 : ℝ)) ∂volume) ≤
              ∫⁻ y in (Metric.ball 0 (distFrom 0 x))ᶜ,
                ENNReal.ofReal (witnessWeight y) ∂volume := by
            refine lintegral_mono fun y ↦ ?_
            rw [← hp']
            exact hw_sq_le y
          _ ≤ Cu := by
            rw [hCu_eq]
            exact setLIntegral_le_lintegral _ _
      exact mul_le_mul (ennreal_rpow_anti_neg_one h1) (ennreal_rpow_anti_neg_one h2) bot_le bot_le
    exact lt_of_lt_of_le (ENNReal.mul_pos hCu_inv_pos.ne' hCu_inv_pos.ne') hle_D2
  -- Upper bound D₁ < ⊤ and D₂ < ⊤ by evaluating at x₀ = single 0 1 (‖x₀‖ = 1).
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have : ‖x₀‖ = 0 := by simp [h0]
    linarith
  have hx₀_dist : distFrom 0 x₀ = 1 := by
    rw [distFrom_def, dist_zero_left, hx₀_norm]
  -- Both B(0, 1) and B(0, 1)ᶜ have positive measure and witnessWeight > 0 everywhere.
  have hB1_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hB1c_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
    have hz₀_norm : ‖z₀‖ = 3 := by simp [z₀]
    have hsub : Metric.ball z₀ 1 ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      intro y hy
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]
      have hdist : dist y z₀ < 1 := Metric.mem_ball.mp hy
      have htri : ‖z₀‖ ≤ ‖y‖ + dist y z₀ := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_insert' z₀ y
      linarith
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume z₀ zero_lt_one) (measure_mono hsub)
  have hint_pos_on : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))}, 0 < volume S →
      ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}, Measurable g → (∀ y, 0 < g y) →
        0 < ∫⁻ y in S, g y ∂volume := by
    intro S hS g hg hgp
    by_contra h0
    have h0' : ∫⁻ y in S, g y ∂volume = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    rw [lintegral_eq_zero_iff hg] at h0'
    have hfalse : ∀ᵐ _ ∂(volume.restrict S), False := by
      filter_upwards [h0'] with y hy
      exact (hgp y).ne' hy
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hS.ne' hfalse
  have hmeas_u : Measurable fun y ↦ ENNReal.ofReal (witnessWeight y) :=
    ENNReal.measurable_ofReal.comp continuous_witnessWeight.measurable
  have hmeas_v2 : Measurable fun y ↦ ENNReal.ofReal (witnessWeight y) ^ (1 - (-1 : ℝ)) :=
    hmeas_u.pow_const _
  have hpos_u : ∀ y, 0 < ENNReal.ofReal (witnessWeight y) :=
    fun y ↦ ENNReal.ofReal_pos.mpr (witnessWeight_pos y)
  have hpos_v2 : ∀ y, 0 < ENNReal.ofReal (witnessWeight y) ^ (1 - (-1 : ℝ)) := by
    intro y
    rw [show (1 - (-1 : ℝ)) = 2 by norm_num]
    exact ENNReal.rpow_pos (hpos_u y) ENNReal.ofReal_ne_top
  have hD1_lt_top : hardyConstantD1 volume 0 (1 / 2) (-1) witnessWeight witnessWeight < ⊤ := by
    rw [hardyConstantD1_def, hp']
    refine lt_of_le_of_lt (iInf_le _ x₀) (lt_of_le_of_lt (iInf_le _ hx₀_ne) ?_)
    rw [hx₀_dist, show (1 / (-1 : ℝ)) = -1 by norm_num, ENNReal.rpow_neg_one, ENNReal.rpow_neg_one]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (hint_pos_on hB1c_pos hmeas_u hpos_u))
      (ENNReal.inv_lt_top.mpr (hint_pos_on hB1_pos hmeas_v2 hpos_v2))
  have hD2_lt_top : hardyConstantD2 volume 0 (1 / 2) (-1) witnessWeight witnessWeight < ⊤ := by
    rw [hardyConstantD2_def, hp']
    refine lt_of_le_of_lt (iInf_le _ x₀) (lt_of_le_of_lt (iInf_le _ hx₀_ne) ?_)
    rw [hx₀_dist, show (1 / (-1 : ℝ)) = -1 by norm_num, ENNReal.rpow_neg_one, ENNReal.rpow_neg_one]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (hint_pos_on hB1_pos hmeas_u hpos_u))
      (ENNReal.inv_lt_top.mpr (hint_pos_on hB1c_pos hmeas_v2 hpos_v2))
  exact ⟨⟨euclideanPolarDecomposition 2 0⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    witnessWeight_pos, continuous_witnessWeight.locallyIntegrable,
    hD1_pos, hD1_lt_top, hD2_pos, hD2_lt_top⟩

private lemma volume_R2_ne_zero : (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
  intro h0
  have hpos := Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 zero_lt_one
  simp [h0] at hpos

private lemma lintegral_Ioo_inv_eq_top :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹)) = ⊤ := by
  let I : ℕ → Set ℝ := fun k ↦ Ioo ((2⁻¹ : ℝ) ^ (k + 1)) ((2⁻¹ : ℝ) ^ k)
  have hbound : ∀ M : ℕ,
      ENNReal.ofReal ((M : ℝ) * (1 / 2)) ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹) := by
    intro M
    have hdisj : PairwiseDisjoint (↑(Finset.range M) : Set ℕ) I := by
      intro i _ j _ hij
      refine disjoint_left.mpr fun r hri hrj ↦ ?_
      rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
      · have hle : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ (i + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt_ij)
        linarith [hri.1, hrj.2]
      · exact hij rfl
      · have hle : (2⁻¹ : ℝ) ^ i ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt_ij)
        linarith [hrj.1, hri.2]
    have hsub_u : (⋃ k ∈ Finset.range M, I k) ⊆ Ioo (0 : ℝ) 1 := by
      intro r hr
      rw [mem_iUnion₂] at hr
      obtain ⟨k, _, hk⟩ := hr
      exact ⟨lt_trans (by positivity) hk.1,
        lt_of_lt_of_le hk.2 (pow_le_one₀ (by norm_num) (by norm_num))⟩
    calc
      ENNReal.ofReal ((M : ℝ) * (1 / 2)) =
          ∑ _ ∈ Finset.range M, ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      _ ≤ ∑ k ∈ Finset.range M, ∫⁻ r in I k, ENNReal.ofReal (r⁻¹) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc
          ENNReal.ofReal (1 / 2 : ℝ) =
              ENNReal.ofReal ((2 : ℝ) ^ k * ((2⁻¹ : ℝ) ^ k - (2⁻¹ : ℝ) ^ (k + 1))) := by
            congr 1
            rw [pow_succ, mul_sub, ← mul_assoc, ← mul_pow]
            norm_num
          _ = ENNReal.ofReal ((2 : ℝ) ^ k) * volume (I k) := by
            rw [Real.volume_Ioo, ENNReal.ofReal_mul (by positivity)]
          _ = ∫⁻ _ in I k, ENNReal.ofReal ((2 : ℝ) ^ k) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ r in I k, ENNReal.ofReal (r⁻¹) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            refine ENNReal.ofReal_le_ofReal ?_
            have hrpos : 0 < r := lt_trans (by positivity) hr.1
            rw [le_inv_comm₀ (by positivity) hrpos, ← inv_pow]
            exact hr.2.le
      _ = ∫⁻ r in ⋃ k ∈ Finset.range M, I k, ENNReal.ofReal (r⁻¹) := by
        symm
        exact lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) _
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹) :=
        lintegral_mono_set hsub_u
  by_contra hne
  let B : ℝ := (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹)).toReal
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * B + 1)
  have hle_B : (M : ℝ) * (1 / 2) ≤ B :=
    (ENNReal.ofReal_le_iff_le_toReal hne).mp (hbound M)
  linarith

/-- Formal refutation of the reverse Hardy $D_1$-positivity equivalence: it is false that for every
metric measure space $(X, \mu)$ admitting a polar decomposition at $a \in X$, $p \in (0, 1)$,
$q < 0$, and locally integrable $u, v > 0$, the reverse integral Hardy inequality holds if and only
if $0 < D_1$. -/
theorem not_reverse_hardy_iff_d1_pos :
    ¬ (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) (a : X),
        Nonempty (PolarDecomposition μ a) →
        ∀ {p q : ℝ}, p ∈ Ioo (0 : ℝ) 1 → q < 0 →
        ∀ {u v : X → ℝ}, (∀ x, 0 < u x) → (∀ x, 0 < v x) →
        LocallyIntegrable u μ → LocallyIntegrable v μ →
        (ReverseHardyInequality μ a p q u v ↔ 0 < hardyConstantD1 μ a p q u v)) := by
  intro hall
  obtain ⟨hP, hp, hq, hw_pos, hw_loc, hD1_pos, _, _, _⟩ := euclidean_d1_d2_nonvacuous
  have hiff := hall (EuclideanSpace ℝ (Fin 2)) volume 0 hP hp hq hw_pos hw_pos hw_loc hw_loc
  exact not_reverseHardyInequality_of_polarDecomposition (euclideanPolarDecomposition 2 0)
    volume_R2_ne_zero hp hq hw_pos hw_pos continuous_witnessWeight.aemeasurable (hiff.mpr hD1_pos)

/-- Formal refutation of the reverse Hardy $D_1$ sharp-constant bounds: even when
$0 < D_1 < +\infty$ and all standing hypotheses hold on $\mathbb{R}^2$, no constant $C$ satisfying
the claimed lower bound
$\left(\frac{p'}{p'+q}\right)^{-1/q}\left(\frac{q}{p'+q}\right)^{-1/p'} D_1 \le C \le D_1$ can make
the reverse integral Hardy inequality hold. -/
theorem not_reverse_hardy_constant_bounds :
    ¬ (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) (a : X),
        μ ≠ 0 → Nonempty (PolarDecomposition μ a) →
        ∀ {p q : ℝ}, p ∈ Ioo (0 : ℝ) 1 → q < 0 →
        ∀ {u v : X → ℝ}, (∀ x, 0 < u x) → (∀ x, 0 < v x) →
        LocallyIntegrable u μ → LocallyIntegrable v μ →
        0 < hardyConstantD1 μ a p q u v →
        hardyConstantD1 μ a p q u v < ⊤ →
        ∃ C : ℝ, ReverseHardyInequalityWith μ a p q u v C ∧
          ENNReal.ofReal (hardyLowerFactor p q) * hardyConstantD1 μ a p q u v ≤
            ENNReal.ofReal C ∧
          ENNReal.ofReal C ≤ hardyConstantD1 μ a p q u v) := by
  intro hall
  obtain ⟨hP, hp, hq, hw_pos, hw_loc, hD1_pos, hD1_lt, _, _⟩ := euclidean_d1_d2_nonvacuous
  obtain ⟨C, hHardy, hC_lb, _⟩ :=
    hall (EuclideanSpace ℝ (Fin 2)) volume 0 volume_R2_ne_zero hP hp hq hw_pos hw_pos hw_loc
      hw_loc hD1_pos hD1_lt
  have hfac_pos : 0 < ENNReal.ofReal (hardyLowerFactor (1 / 2) (-1)) :=
    ENNReal.ofReal_pos.mpr (hardyLowerFactor_pos hp.1 hp.2 hq)
  have hC_pos_enn : 0 < ENNReal.ofReal C :=
    lt_of_lt_of_le (ENNReal.mul_pos hfac_pos.ne' hD1_pos.ne') hC_lb
  have hC_pos : 0 < C := ENNReal.ofReal_pos.mp hC_pos_enn
  exact not_reverseHardyInequality_of_polarDecomposition (euclideanPolarDecomposition 2 0)
    volume_R2_ne_zero hp hq hw_pos hw_pos continuous_witnessWeight.aemeasurable
    ((reverseHardyInequality_iff _ _ _ _ _ _).mpr ⟨C, hC_pos, hHardy⟩)

/-- Formal refutation of the conjugate reverse Hardy $D_2$-positivity equivalence: it is false that
for every metric measure space $(X, \mu)$ admitting a polar decomposition at $a \in X$,
$p \in (0, 1)$, $q < 0$, and locally integrable $u, v > 0$, the conjugate reverse integral Hardy
inequality holds if and only if $0 < D_2$. -/
theorem not_conjugate_reverse_hardy_iff_d2_pos :
    ¬ (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) (a : X),
        Nonempty (PolarDecomposition μ a) →
        ∀ {p q : ℝ}, p ∈ Ioo (0 : ℝ) 1 → q < 0 →
        ∀ {u v : X → ℝ}, (∀ x, 0 < u x) → (∀ x, 0 < v x) →
        LocallyIntegrable u μ → LocallyIntegrable v μ →
        (ConjugateReverseHardyInequality μ a p q u v ↔ 0 < hardyConstantD2 μ a p q u v)) := by
  intro hall
  obtain ⟨hP, hp, hq, hw_pos, hw_loc, _, _, hD2_pos, _⟩ := euclidean_d1_d2_nonvacuous
  have hiff := hall (EuclideanSpace ℝ (Fin 2)) volume 0 hP hp hq hw_pos hw_pos hw_loc hw_loc
  exact not_conjugateReverseHardyInequality_of_polarDecomposition (euclideanPolarDecomposition 2 0)
    volume_R2_ne_zero hp hq hw_pos hw_pos continuous_witnessWeight.aemeasurable (hiff.mpr hD2_pos)

/-- Formal refutation of the conjugate reverse Hardy $D_2$ sharp-constant bounds: even when
$0 < D_2 < +\infty$ and all standing hypotheses hold on $\mathbb{R}^2$, no constant $C$ satisfying
the claimed lower bound $\left(\frac{p'}{p'+q}\right)^{-1/q}\left(\frac{q}{p'+q}\right)^{-1/p'} D_2
\le C \le D_2$ can make the conjugate reverse integral Hardy inequality hold. -/
theorem not_conjugate_reverse_hardy_constant_bounds :
    ¬ (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) (a : X),
        μ ≠ 0 → Nonempty (PolarDecomposition μ a) →
        ∀ {p q : ℝ}, p ∈ Ioo (0 : ℝ) 1 → q < 0 →
        ∀ {u v : X → ℝ}, (∀ x, 0 < u x) → (∀ x, 0 < v x) →
        LocallyIntegrable u μ → LocallyIntegrable v μ →
        0 < hardyConstantD2 μ a p q u v →
        hardyConstantD2 μ a p q u v < ⊤ →
        ∃ C : ℝ, ConjugateReverseHardyInequalityWith μ a p q u v C ∧
          ENNReal.ofReal (hardyLowerFactor p q) * hardyConstantD2 μ a p q u v ≤
            ENNReal.ofReal C ∧
          ENNReal.ofReal C ≤ hardyConstantD2 μ a p q u v) := by
  intro hall
  obtain ⟨hP, hp, hq, hw_pos, hw_loc, _, _, hD2_pos, hD2_lt⟩ := euclidean_d1_d2_nonvacuous
  obtain ⟨C, hHardy, hC_lb, _⟩ :=
    hall (EuclideanSpace ℝ (Fin 2)) volume 0 volume_R2_ne_zero hP hp hq hw_pos hw_pos hw_loc
      hw_loc hD2_pos hD2_lt
  have hfac_pos : 0 < ENNReal.ofReal (hardyLowerFactor (1 / 2) (-1)) :=
    ENNReal.ofReal_pos.mpr (hardyLowerFactor_pos hp.1 hp.2 hq)
  have hC_pos_enn : 0 < ENNReal.ofReal C :=
    lt_of_lt_of_le (ENNReal.mul_pos hfac_pos.ne' hD2_pos.ne') hC_lb
  have hC_pos : 0 < C := ENNReal.ofReal_pos.mp hC_pos_enn
  exact not_conjugateReverseHardyInequality_of_polarDecomposition (euclideanPolarDecomposition 2 0)
    volume_R2_ne_zero hp hq hw_pos hw_pos continuous_witnessWeight.aemeasurable
    ((conjugateReverseHardyInequality_iff _ _ _ _ _ _).mpr ⟨C, hC_pos, hHardy⟩)

/-- Even if the test function $f$ in the reverse Hardy inequality on $\mathbb{R}^2$ (with $p = 1/2$,
$q = -1$, and `witnessWeight`, for which $0 < D_1 < +\infty$) is restricted to strictly positive
continuous integrable functions $f > 0$ (so that $\int_{B(0, |x|)} f(y)\,dy > 0$ for every
$x \neq 0$ and the convention $0^q = +\infty$ is never invoked away from $x = 0$), no constant
$C > 0$ satisfies the inequality: for $f = \mathrm{witnessWeight} > 0$, $\int_{B(0, |x|)} f(y)\,dy
\le |B(0, 1)|\,\|x\|^2$ forces $\mathrm{reverseHardyLHS} = 0 < C \cdot \mathrm{reverseHardyRHS}$. -/
theorem not_reverse_hardy_even_for_strictly_positive_functions :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ x, 0 < f x) → Continuous f → Integrable f volume →
          ENNReal.ofReal C * reverseHardyRHS volume (1 / 2) witnessWeight f ≤
            reverseHardyLHS volume 0 (-1) witnessWeight f := by
  rintro ⟨C, hC, hHardy⟩
  have hspec := hHardy witnessWeight witnessWeight_pos continuous_witnessWeight
    integrable_witnessWeight
  -- Show reverseHardyLHS = 0 because near x = 0, (∫_{B(0, ‖x‖)} f)^(-1) * u(x) ≥ c * ‖x‖^(-2),
  -- whose integral on B(0, 1) diverges to ⊤!
  obtain ⟨V1, hV1_eq⟩ :
      ∃ v : ℝ≥0∞, v = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨_, rfl⟩
  have hV1_pos : 0 < V1 := by
    rw [hV1_eq]
    exact Metric.measure_ball_pos volume 0 zero_lt_one
  have hV1_lt : V1 < ⊤ := by
    rw [hV1_eq]
    exact measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)
  have hLHS_zero : reverseHardyLHS volume 0 (-1) witnessWeight witnessWeight = 0 := by
    rw [reverseHardyLHS_def, show (1 / (-1 : ℝ)) = -1 by norm_num]
    have houter_top :
        (∫⁻ x, (∫⁻ y in Metric.ball 0 (distFrom 0 x),
          ENNReal.ofReal (witnessWeight y) ∂volume) ^ (-1 : ℝ) *
          ENNReal.ofReal (witnessWeight x) ∂volume) = ⊤ := by
      -- Lower-bound by radial function g(x) = indicator (B(0, 1) \ {0}) (c * ‖x‖^(-2)).
      let S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1 \ {0}
      have hS1_meas : MeasurableSet S1 := measurableSet_ball.diff (measurableSet_singleton 0)
      let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
        S1.indicator fun x ↦ V1⁻¹ * (ENNReal.ofReal (‖x‖ ^ 2))⁻¹ * ENNReal.ofReal (1 / 4 : ℝ)
      have hg_meas : Measurable g := by
        refine Measurable.indicator ?_ hS1_meas
        exact ((measurable_const.mul
          (ENNReal.measurable_ofReal.comp (continuous_norm.pow 2).measurable).inv).mul
          measurable_const)
      have hle_g : g ≤ fun x ↦
          (∫⁻ y in Metric.ball 0 (distFrom 0 x),
            ENNReal.ofReal (witnessWeight y) ∂volume) ^ (-1 : ℝ) *
            ENNReal.ofReal (witnessWeight x) := by
        intro x
        by_cases hx : x ∈ S1
        · simp only [g, indicator_of_mem hx]
          have hx_lt1 : ‖x‖ < 1 := by simpa [S1] using hx.1
          have hx_sq_lt1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
          have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
          have hdist : distFrom 0 x = ‖x‖ := by rw [distFrom_def, dist_zero_left]
          have hinner_le :
              (∫⁻ y in Metric.ball 0 (distFrom 0 x),
                ENNReal.ofReal (witnessWeight y) ∂volume) ≤
                V1 * ENNReal.ofReal (‖x‖ ^ 2) := by
            calc
              (∫⁻ y in Metric.ball 0 (distFrom 0 x),
                ENNReal.ofReal (witnessWeight y) ∂volume) ≤
                  ∫⁻ (_ : EuclideanSpace ℝ (Fin 2)) in Metric.ball 0 ‖x‖,
                    (1 : ℝ≥0∞) ∂volume := by
                rw [hdist]
                refine setLIntegral_mono measurable_const fun y _ ↦ ?_
                exact (ENNReal.ofReal_le_ofReal (witnessWeight_le_one y)).trans (by simp)
              _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ‖x‖) := by simp
              _ = V1 * ENNReal.ofReal (‖x‖ ^ 2) := by
                rw [hV1_eq, (volume : Measure (EuclideanSpace ℝ (Fin 2))).addHaar_ball 0 hx_pos.le,
                  finrank_euclideanSpace_fin, ENNReal.ofReal_pow hx_pos.le, mul_comm]
          have hinv_ge :
              V1⁻¹ * (ENNReal.ofReal (‖x‖ ^ 2))⁻¹ ≤
                (∫⁻ y in Metric.ball 0 (distFrom 0 x),
                  ENNReal.ofReal (witnessWeight y) ∂volume) ^ (-1 : ℝ) := by
            rw [← ENNReal.mul_inv (Or.inl hV1_pos.ne') (Or.inl hV1_lt.ne),
              ← ENNReal.rpow_neg_one]
            exact ennreal_rpow_anti_neg_one hinner_le
          have hu_ge : ENNReal.ofReal (1 / 4 : ℝ) ≤ ENNReal.ofReal (witnessWeight x) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [witnessWeight_def, one_div]
            exact inv_anti₀ (by positivity) (by nlinarith)
          exact mul_le_mul hinv_ge hu_ge bot_le bot_le
        · simp [g, hx]
      have hg_top : ∫⁻ x, g x ∂volume = ⊤ := by
        rw [(euclideanPolarDecomposition 2 0).lintegral_eq hg_meas]
        obtain ⟨A0, hA0_eq⟩ :
            ∃ a0 : ℝ≥0∞, a0 = (euclideanPolarDecomposition 2 0).angularMeasure univ := ⟨_, rfl⟩
        have hc_ne0 : V1⁻¹ * ENNReal.ofReal (1 / 4 : ℝ) * A0 ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr hV1_lt.ne) (by norm_num)) ?_
          rw [hA0_eq]
          exact euclideanPolarDecomposition_angularMeasure_univ_ne_zero 2 0
        have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := Ioo_subset_Ioi_self
        have hge_Ioo :
            (V1⁻¹ * ENNReal.ofReal (1 / 4 : ℝ) * A0) *
                ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹) ≤
              ∫⁻ r in Ioi (0 : ℝ),
                ∫⁻ ω, g ((euclideanPolarDecomposition 2 0).polarMap (r, ω)) *
                  ENNReal.ofReal ((euclideanPolarDecomposition 2 0).density (r, ω))
                  ∂(euclideanPolarDecomposition 2 0).angularMeasure := by
          calc
            (V1⁻¹ * ENNReal.ofReal (1 / 4 : ℝ) * A0) *
                ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹) =
              ∫⁻ r in Ioo (0 : ℝ) 1,
                (V1⁻¹ * ENNReal.ofReal (1 / 4 : ℝ) * A0) * ENNReal.ofReal (r⁻¹) := by
              symm
              exact lintegral_const_mul _ (f := fun r : ℝ ↦ ENNReal.ofReal (r⁻¹))
                (ENNReal.measurable_ofReal.comp measurable_inv)
            _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1,
                  ∫⁻ ω, g ((euclideanPolarDecomposition 2 0).polarMap (r, ω)) *
                    ENNReal.ofReal ((euclideanPolarDecomposition 2 0).density (r, ω))
                    ∂(euclideanPolarDecomposition 2 0).angularMeasure := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
              have hr0 : 0 < r := hr.1
              have hr1 : r < 1 := hr.2
              have hconst : ∀ ω,
                  g ((euclideanPolarDecomposition 2 0).polarMap (r, ω)) *
                    ENNReal.ofReal ((euclideanPolarDecomposition 2 0).density (r, ω)) =
                    (V1⁻¹ * ENNReal.ofReal (1 / 4 : ℝ)) * ENNReal.ofReal (r⁻¹) := by
                intro ω
                have hnorm_p : ‖(euclideanPolarDecomposition 2 0).polarMap (r, ω)‖ = r := by
                  simpa using (euclideanPolarDecomposition 2 0).dist_polarMap hr0 ω
                have hmem : (euclideanPolarDecomposition 2 0).polarMap (r, ω) ∈ S1 := by
                  refine ⟨by simp [Metric.mem_ball, hnorm_p, hr1], ?_⟩
                  intro h0
                  rw [mem_singleton_iff, ← norm_eq_zero, hnorm_p] at h0
                  exact hr0.ne' h0
                have hdens : (euclideanPolarDecomposition 2 0).density (r, ω) = r := by
                  simp
                simp only [g, indicator_of_mem hmem, hnorm_p, hdens]
                have hrinv : (ENNReal.ofReal (r ^ 2))⁻¹ * ENNReal.ofReal r =
                    ENNReal.ofReal (r⁻¹) := by
                  rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hr0),
                    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg r))]
                  congr 1
                  field_simp
                calc
                  V1⁻¹ * (ENNReal.ofReal (r ^ 2))⁻¹ * ENNReal.ofReal (1 / 4) * ENNReal.ofReal r =
                      (V1⁻¹ * ENNReal.ofReal (1 / 4)) *
                        ((ENNReal.ofReal (r ^ 2))⁻¹ * ENNReal.ofReal r) := by ring
                  _ = (V1⁻¹ * ENNReal.ofReal (1 / 4)) * ENNReal.ofReal (r⁻¹) := by rw [hrinv]
              simp_rw [hconst]
              rw [lintegral_const, ← hA0_eq]
              exact le_of_eq (by ring)
            _ ≤ _ := lintegral_mono_set hsub
        rw [lintegral_Ioo_inv_eq_top, ENNReal.mul_top hc_ne0] at hge_Ioo
        exact top_le_iff.mp hge_Ioo
      exact top_le_iff.mp (hg_top ▸ lintegral_mono hle_g)
    rw [houter_top, ENNReal.top_rpow_of_neg (by norm_num)]
  -- Meanwhile C * reverseHardyRHS > 0 on B(0, 1).
  have hRHS_pos :
      0 < ENNReal.ofReal C * reverseHardyRHS volume (1 / 2) witnessWeight witnessWeight := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' ?_
    rw [reverseHardyRHS_def]
    intro hrpow0
    rcases ENNReal.rpow_eq_zero_iff.mp hrpow0 with ⟨hint0, _⟩ | ⟨_, hneg⟩
    · have hmeas_rhs : Measurable fun x ↦
          ENNReal.ofReal (witnessWeight x) ^ (1 / 2 : ℝ) * ENNReal.ofReal (witnessWeight x) :=
        ((ENNReal.measurable_ofReal.comp continuous_witnessWeight.measurable).pow_const _).mul
          (ENNReal.measurable_ofReal.comp continuous_witnessWeight.measurable)
      rw [lintegral_eq_zero_iff hmeas_rhs] at hint0
      have hfalse : ∀ᵐ _ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), False := by
        filter_upwards [hint0] with x hx
        have hp_pos : 0 < ENNReal.ofReal (witnessWeight x) :=
          ENNReal.ofReal_pos.mpr (witnessWeight_pos x)
        have hmul_pos : 0 < ENNReal.ofReal (witnessWeight x) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (witnessWeight x) :=
          ENNReal.mul_pos (ENNReal.rpow_pos hp_pos ENNReal.ofReal_ne_top).ne' hp_pos.ne'
        exact hmul_pos.ne' hx
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, ofPred_true] at hfalse
      exact volume_R2_ne_zero (Measure.measure_univ_eq_zero.mp hfalse)
    · norm_num at hneg
  rw [hLHS_zero] at hspec
  exact hRHS_pos.not_ge hspec

end Papers.arxiv_1911_11187
