module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_1907_09299.Spaces

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Polar Integration and Quantitative Weight Bounds on $\mathbb{R}^n$

Polar-coordinate integration identities on closed balls, radial power and fourth-order Gaussian
integrability, and the quantitative low- and high-frequency weight and exponential tail bounds of
Section 7 (Appendix) of `main.tex` (`arXiv:1907.09299`).

## Main declarations

* **Polar and radial integration**:
  `toSphere_real_univ_pos`, `integrableOn_closedBall_radial_iff`,
  `setIntegral_closedBall_radial`, `integrableOn_closedBall_rpow`,
  `integrable_exp_neg_fourth`, `integrable_rpow_mul_exp_neg_fourth`.
* **Low- and high-frequency weight bounds and exponential tails**:
  `rpow_mul_exp_neg_le_factorial`, `integral_rpow_mul_exp_neg_fourth_scale`,
  `l2_closedBall_rpow_mul_exp_neg_le`, `l2_closedBall_rpow_mul_exp_neg_le_of_nonneg`,
  `rpow_neg_mul_exp_neg_div_sq_le`, `integral_compl_ball_exp_neg_fourth_le`,
  `integrableOn_closedBall_rpow_neg_mul_exp_neg_div_sq`,
  `integral_closedBall_rpow_neg_mul_exp_neg_div_sq_le`,
  `l2_closedBall_rpow_neg_mul_exp_neg_div_sq_le`.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`):
  * Section 7 (Lemma 7.1, Eq. (7.1)): `l2_closedBall_rpow_mul_exp_neg_le`,
    `l2_closedBall_rpow_mul_exp_neg_le_of_nonneg`.
  * Section 7 (Lemma 7.1, Eq. (7.2)): `rpow_neg_mul_exp_neg_div_sq_le`.
  * Section 7 (exterior fourth-order tail and high-frequency singular exponential bounds):
    `integral_compl_ball_exp_neg_fourth_le`,
    `integrableOn_closedBall_rpow_neg_mul_exp_neg_div_sq`,
    `integral_closedBall_rpow_neg_mul_exp_neg_div_sq_le`,
    `l2_closedBall_rpow_neg_mul_exp_neg_div_sq_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform Pointwise Real

namespace Papers.arxiv_1907_09299

/-! ### 1. Polar and Radial Integration Helpers -/

section PolarRadial

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
    (by simp only [finrank_euclideanSpace, Fintype.card_fin]; exact hn)

private lemma closedBall_ae_eq_ball {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R =ᵐ[volume] Metric.ball 0 R := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  refine (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have hdiff : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 R ⊆
      Metric.sphere 0 R := by
    rintro x ⟨hx1, hx2⟩
    exact le_antisymm (mem_closedBall.1 hx1) (not_lt.1 hx2)
  have hnull := measure_mono_null hdiff
    (Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin n)) R)
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆
      Metric.ball 0 R ∪ (Metric.closedBall 0 R \ Metric.ball 0 R) := by
    intro x hx
    by_cases h : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))

/-- Strict positivity of the unit sphere surface measure in $\mathbb{R}^n$ for $n \ge 1$. -/
theorem toSphere_real_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  exact mul_pos (Nat.cast_pos.2 hn) (ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne' measure_ball_lt_top.ne)

/-- A radial function $\xi \mapsto f(\|\xi\|)$ is integrable on $\overline{B}(0, R)$ in
$\mathbb{R}^n$ ($n \ge 1$) iff $r \mapsto r^{n - 1} f(r)$ is integrable on $(0, R)$. -/
theorem integrableOn_closedBall_radial_iff {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (f : ℝ → ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ f ‖ξ‖) (Metric.closedBall 0 R) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * f r) (Set.Ioo 0 R) volume := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  rw [integrableOn_congr_set_ae (closedBall_ae_eq_ball hn R),
    integrableOn_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]

/-- Polar-coordinate formula for radial functions on $\overline{B}(0, R)$ in
$\mathbb{R}^n$ ($n \ge 1$):
$\int_{\overline{B}(0, R)} f(\|\xi\|)\,d\xi = \sigma(S^{n-1}) \int_0^R r^{n-1} f(r)\,dr$. -/
theorem setIntegral_closedBall_radial {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (f : ℝ → ℝ) :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, f ‖ξ‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        ∫ r in Set.Ioo 0 R, r ^ (n - 1) * f r := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  by_cases hf : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ f ‖ξ‖)
      (Metric.closedBall 0 R) volume
  · have hae := closedBall_ae_eq_ball hn R
    rw [Measure.restrict_congr_set hae,
      TauCeti.setIntegral_ball_zero_eq_integral_Ioo ((integrableOn_congr_set_ae hae).1 hf),
      finrank_euclideanSpace_fin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hnorm, integral_const, smul_eq_mul, Measure.real]; ring
  · have hnot : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * f r) (Set.Ioo 0 R) volume := by
      rwa [← integrableOn_closedBall_radial_iff hn R f]
    rw [integral_undef hf, integral_undef hnot, mul_zero]

/-- For $n \ge 1$ and $s > -n$, $\xi \mapsto \|\xi\|^s$ is integrable on every closed ball
$\overline{B}(0, R)$ in $\mathbb{R}^n$. -/
theorem integrableOn_closedBall_rpow {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : -(n : ℝ) < s) (R : ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ s) (Metric.closedBall 0 R) volume := by
  rw [integrableOn_closedBall_radial_iff hn R (fun r ↦ r ^ s)]
  rcases le_or_gt R 0 with hR | hR
  · rw [Set.Ioo_eq_empty_of_le hR]; exact integrableOn_empty
  · exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := (n : ℝ) - 1 + s)
      (by linarith)).1.mono_set Ioo_subset_Ioc_self).congr_fun (fun r hr ↦ by
        dsimp only; rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one,
          ← Real.rpow_add hr.1]) measurableSet_Ioo

/-- For every dimension $n \in \mathbb{N}$ and $c > 0$, $\xi \mapsto e^{-c\|\xi\|^4}$ is
integrable on $\mathbb{R}^n$. -/
theorem integrable_exp_neg_fourth (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-c * ‖ξ‖ ^ 4)) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : CompactSpace (EuclideanSpace ℝ (Fin 0)) := Finite.compactSpace
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  · have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
    rw [integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume
      (f := fun r ↦ Real.exp (-c * r ^ 4))]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    exact (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ) - 1) (p := 4) (b := c)
      (by linarith [(Nat.cast_pos (α := ℝ)).2 hn]) (by norm_num) hc).congr_fun
      (fun r _ ↦ by dsimp only; rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one,
        Real.rpow_ofNat]) measurableSet_Ioi

/-- For $n \ge 1$, $\alpha > -n$, and $c > 0$, $\xi \mapsto \|\xi\|^\alpha e^{-c\|\xi\|^4}$ is
integrable on $\mathbb{R}^n$. -/
theorem integrable_rpow_mul_exp_neg_fourth {n : ℕ} (hn : 1 ≤ n) {α c : ℝ}
    (hα : -(n : ℝ) < α) (hc : 0 < c) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ 4)) volume := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  rw [integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume
    (f := fun r ↦ r ^ α * Real.exp (-c * r ^ 4))]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  exact (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ) - 1 + α) (p := 4) (b := c)
    (by linarith) (by norm_num) hc).congr_fun (fun r hr ↦ by
      dsimp only; rw [← mul_assoc, ← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one,
        ← Real.rpow_add hr, Real.rpow_ofNat]) measurableSet_Ioi

end PolarRadial

/-! ### 2. Low- and High-Frequency Weight Bounds and Exponential Tail Bounds -/

section Lemma71AndTails

private lemma rpow_sq_mul_exp_neg_sq {α c t : ℝ} (x : ℝ) (hx : 0 ≤ x) :
    (x ^ α * Real.exp (-c * t * x ^ 4)) ^ 2 = x ^ (2 * α) * Real.exp (-2 * c * t * x ^ 4) := by
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -c * t * x ^ 4 + -c * t * x ^ 4 = -2 * c * t * x ^ 4 by ring]
  congr 1
  rcases hx.eq_or_lt with rfl | hx_pos
  · by_cases hα : α = 0 <;> simp [hα, Real.zero_rpow]
  · rw [← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat, mul_comm α 2]

/-- Elementary exponential-absorption inequality $s^m e^{-s} \le \lceil m \rceil!$ for $m \ge 0$
and $s \ge 0$. -/
theorem rpow_mul_exp_neg_le_factorial {m : ℝ} (hm : 0 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    s ^ m * Real.exp (-s) ≤ ((Nat.ceil m).factorial : ℝ) := by
  rcases le_or_gt s 1 with hs1 | hs1
  · have hfac : (1 : ℝ) ≤ ((Nat.ceil m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (Nat.ceil m)
    exact ((mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one hs hs1 hm)).trans
      (Real.exp_le_one_iff.2 (by linarith))).trans hfac
  · set N : ℕ := Nat.ceil m
    have hr : s ^ m ≤ s ^ N := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hs1.le (Nat.le_ceil m)
    have hterm := (Finset.single_le_sum (f := fun i ↦ s ^ i / (i.factorial : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hs i) (Nat.cast_nonneg _))
      (Finset.mem_range.2 (Nat.lt_succ_self N))).trans (Real.sum_le_exp_of_nonneg hs (N + 1))
    have hexp : s ^ N * Real.exp (-s) ≤ (N.factorial : ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos s)]
      exact (div_le_iff₀' (Nat.cast_pos.2 (Nat.factorial_pos N))).1 hterm
    exact (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans hexp

private lemma rpow_neg_le_two_rpow_mul_one_add {t p : ℝ} (ht : 1 ≤ t) (hp : 0 ≤ p) :
    t ^ (-p) ≤ (2 : ℝ) ^ p * (1 + t) ^ (-p) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hmul : (2 * t) ^ (-p) ≤ (1 + t) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hp)
  rw [Real.mul_rpow zero_le_two ht_pos.le] at hmul
  calc
    t ^ (-p) = (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p) * t ^ (-p)) := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ p * (1 + t) ^ (-p) := by gcongr

private lemma mul_rpow_neg_quarter_four {t : ℝ} (ht : 0 < t) :
    t * (t ^ (-(1 / 4 : ℝ))) ^ 4 = 1 := by
  have : (t ^ (-(1 / 4 : ℝ))) ^ 4 = t ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul ht.le]; norm_num
  rw [this, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']

/-- Time-scaling identity on $\mathbb{R}^n$ ($n \ge 1$) for
$\int_{\mathbb{R}^n} \|\xi\|^\beta e^{-a t \|\xi\|^4}\,d\xi$. -/
theorem integral_rpow_mul_exp_neg_fourth_scale {n : ℕ} (hn : 1 ≤ n) {β a t : ℝ}
    (hβ : -(n : ℝ) < β) (ha : 0 < a) (ht : 0 < t) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ β * Real.exp (-a * t * ‖ξ‖ ^ 4))
      volume ∧
    ∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ β * Real.exp (-a * t * ‖ξ‖ ^ 4) =
      t ^ (-(n : ℝ) / 4 - β / 4) *
        ∫ η : EuclideanSpace ℝ (Fin n), ‖η‖ ^ β * Real.exp (-a * ‖η‖ ^ 4) := by
  let E := EuclideanSpace ℝ (Fin n)
  let R : ℝ := t ^ (-(1 / 4 : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ht _
  have hscale : ∀ η : E, ‖R • η‖ ^ β * Real.exp (-a * t * ‖R • η‖ ^ 4) =
      R ^ β * (‖η‖ ^ β * Real.exp (-a * ‖η‖ ^ 4)) := fun η ↦ by
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, Real.mul_rpow hR_pos.le (norm_nonneg η),
      mul_pow, show -a * t * (R ^ 4 * ‖η‖ ^ 4) = -a * (t * R ^ 4) * ‖η‖ ^ 4 by ring,
      mul_rpow_neg_quarter_four ht, mul_one]; ring
  have hfull_t : Integrable (fun ξ : E ↦ ‖ξ‖ ^ β * Real.exp (-a * t * ‖ξ‖ ^ 4)) volume := by
    rw [← integrable_comp_smul_iff volume _ hR_pos.ne']
    exact ((integrable_rpow_mul_exp_neg_fourth hn hβ ha).const_mul (R ^ β)).congr
      (.of_forall fun η ↦ (hscale η).symm)
  have hcomp := Measure.integral_comp_smul volume
    (fun ξ : E ↦ ‖ξ‖ ^ β * Real.exp (-a * t * ‖ξ‖ ^ 4)) R
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hR_pos.le n)),
    smul_eq_mul] at hcomp
  have hinv := congrArg (R ^ n * ·) hcomp
  have hLHS : ∫ η : E, ‖R • η‖ ^ β * Real.exp (-a * t * ‖R • η‖ ^ 4) =
      R ^ β * ∫ η : E, ‖η‖ ^ β * Real.exp (-a * ‖η‖ ^ 4) := by simp_rw [hscale, integral_const_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hR_pos.ne'), one_mul, hLHS] at hinv
  have hR_pow : R ^ n * R ^ β = t ^ (-(n : ℝ) / 4 - β / 4) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht]; congr 1; ring
  exact ⟨hfull_t, by rw [← hinv, ← mul_assoc, hR_pow]⟩

/-- Generalized $L^2(\overline{B}(0, 1))$ decay estimate: for $n \ge 1$, $n + 2\alpha > 0$,
and $c > 0$, there exists $C > 0$ such that for all $t \ge 0$,
$\|\,|\xi|^\alpha e^{-ct|\xi|^4}\,\|_{L^2(|\xi| \le 1)} \le C (1 + t)^{-n/8 - \alpha/4}$. -/
theorem l2_closedBall_rpow_mul_exp_neg_le {n : ℕ} (hn : 1 ≤ n) {α c : ℝ}
    (hα : 0 < (n : ℝ) + 2 * α) (hc : 0 < c) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ),
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (‖ξ‖ ^ α * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2) (Metric.closedBall 0 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        (‖ξ‖ ^ α * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2) ≤
        C * (1 + t) ^ (-(n : ℝ) / 8 - α / 4) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hbase : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (2 * α)) (Metric.closedBall 0 1) volume :=
    integrableOn_closedBall_rpow hn (by linarith) 1
  set I₀ : ℝ := ∫ ξ in Metric.closedBall (0 : E) 1, ‖ξ‖ ^ (2 * α)
  set J : ℝ := ∫ η : E, ‖η‖ ^ (2 * α) * Real.exp (-2 * c * ‖η‖ ^ 4)
  have hJ_nn : 0 ≤ J := integral_nonneg fun η ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg η) _) (Real.exp_pos _).le
  set M : ℝ := max 1 (max I₀ J) * (2 : ℝ) ^ ((n : ℝ) / 4 + α / 2)
  refine ⟨Real.sqrt M, Real.sqrt_pos.2 (by positivity), fun t ht ↦ ?_⟩
  have hmeas : Measurable (fun ξ : E ↦ (‖ξ‖ ^ α * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2) :=
    ((continuous_norm.measurable.pow_const α).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_norm.measurable.pow_const 4)))).pow_const 2
  have hle_base : ∀ ξ : E, (‖ξ‖ ^ α * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2 ≤ ‖ξ‖ ^ (2 * α) :=
    fun ξ ↦ by
      rw [rpow_sq_mul_exp_neg_sq ‖ξ‖ (norm_nonneg ξ)]
      have harg : -2 * c * t * ‖ξ‖ ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
        (by rw [show ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 by ring]; exact sq_nonneg _)
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.exp_le_one_iff.2 harg)
  have hint : IntegrableOn (fun ξ : E ↦ (‖ξ‖ ^ α * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2)
      (Metric.closedBall 0 1) volume := hbase.mono' hmeas.aestronglyMeasurable
    (.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle_base ξ)
  refine ⟨hint, ?_⟩
  have hsq : ∫ ξ in Metric.closedBall (0 : E) 1,
      (‖ξ‖ ^ α * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2 ≤ M * (1 + t) ^ (-(n : ℝ) / 4 - α / 2) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1t : (2 : ℝ) ^ (-(n : ℝ) / 4 - α / 2) ≤ (1 + t) ^ (-(n : ℝ) / 4 - α / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      calc
        ∫ ξ in Metric.closedBall (0 : E) 1, (‖ξ‖ ^ α * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2
            ≤ max 1 (max I₀ J) := (setIntegral_mono_on hint hbase measurableSet_closedBall
              fun ξ _ ↦ hle_base ξ).trans ((le_max_left I₀ J).trans (le_max_right 1 _))
        _ = M * (2 : ℝ) ^ (-(n : ℝ) / 4 - α / 2) := by
            dsimp only [M]; rw [mul_assoc, ← Real.rpow_add zero_lt_two,
              show (n : ℝ) / 4 + α / 2 + (-(n : ℝ) / 4 - α / 2) = 0 by ring,
              Real.rpow_zero, mul_one]
        _ ≤ M * (1 + t) ^ (-(n : ℝ) / 4 - α / 2) := by gcongr
    · obtain ⟨hfull_t, hfull_eq⟩ := integral_rpow_mul_exp_neg_fourth_scale hn
        (by linarith : -(n : ℝ) < 2 * α) (by positivity : 0 < 2 * c) (zero_lt_one.trans ht1)
      have h1t := rpow_neg_le_two_rpow_mul_one_add ht1.le (by linarith : 0 ≤ (n : ℝ) / 4 + α / 2)
      simp_rw [rpow_sq_mul_exp_neg_sq ‖_‖ (norm_nonneg _)]
      calc
        ∫ ξ in Metric.closedBall (0 : E) 1, ‖ξ‖ ^ (2 * α) * Real.exp (-2 * c * t * ‖ξ‖ ^ 4)
            ≤ ∫ ξ : E, ‖ξ‖ ^ (2 * α) * Real.exp (-2 * c * t * ‖ξ‖ ^ 4) :=
              setIntegral_le_integral (by simpa [neg_mul] using hfull_t) (.of_forall fun ξ ↦
                mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.exp_pos _).le)
        _ = t ^ (-((n : ℝ) / 4 + α / 2)) * J := by
              rw [show -(n : ℝ) / 4 - 2 * α / 4 = -((n : ℝ) / 4 + α / 2) by ring] at hfull_eq
              simpa [neg_mul, J] using hfull_eq
        _ ≤ ((2 : ℝ) ^ ((n : ℝ) / 4 + α / 2) * (1 + t) ^ (-((n : ℝ) / 4 + α / 2))) *
              max 1 (max I₀ J) :=
            mul_le_mul h1t ((le_max_right I₀ J).trans (le_max_right 1 _)) hJ_nn (by positivity)
        _ = M * (1 + t) ^ (-(n : ℝ) / 4 - α / 2) := by
            dsimp only [M]; rw [show -((n : ℝ) / 4 + α / 2) = -(n : ℝ) / 4 - α / 2 by ring]; ring
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by linarith : 0 ≤ 1 + t)]; congr 2; ring

/-- Low-frequency $L^2(\overline{B}(0, 1))$ decay estimate: for $n \ge 1$, $m \ge 0$, and
$c > 0$, there exists $C > 0$ such that for all $t \ge 0$,
$\|\,|\xi|^m e^{-ct|\xi|^4}\,\|_{L^2(|\xi| \le 1)} \le C (1 + t)^{-n/8 - m/4}$. -/
theorem l2_closedBall_rpow_mul_exp_neg_le_of_nonneg {n : ℕ} (hn : 1 ≤ n) {m c : ℝ}
    (hm : 0 ≤ m) (hc : 0 < c) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ),
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (‖ξ‖ ^ m * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2) (Metric.closedBall 0 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        (‖ξ‖ ^ m * Real.exp (-c * t * ‖ξ‖ ^ 4)) ^ 2) ≤
        C * (1 + t) ^ (-(n : ℝ) / 8 - m / 4) :=
  l2_closedBall_rpow_mul_exp_neg_le hn (by linarith [(Nat.cast_pos (α := ℝ)).2 hn]) hc

private lemma rpow_neg_mul_exp_neg_div_sq_bound {n : ℕ} {m a : ℝ} (hm : 0 ≤ m) (ha : 0 < a)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-a / ‖ξ‖ ^ 2)) ≤
      ((Nat.ceil (m / 2)).factorial : ℝ) * a ^ (-m / 2) := by
  split_ifs with hξ
  · positivity
  · have hsm := rpow_mul_exp_neg_le_factorial (m := m / 2) (by linarith)
      (div_nonneg ha.le (sq_nonneg ‖ξ‖))
    have hs_eq : (a / ‖ξ‖ ^ 2) ^ (m / 2) = a ^ (m / 2) * ‖ξ‖ ^ (-m) := by
      rw [Real.div_rpow ha.le (sq_nonneg _), div_eq_mul_inv, ← Real.rpow_natCast ‖ξ‖ 2,
        ← Real.rpow_mul (norm_pos_iff.2 hξ).le, ← Real.rpow_neg (norm_pos_iff.2 hξ).le]
      congr 2; ring
    rw [hs_eq, mul_assoc] at hsm; rw [neg_div]
    exact ((le_div_iff₀' (Real.rpow_pos_of_pos ha _)).2 hsm).trans_eq
      (by rw [div_eq_mul_inv, ← Real.rpow_neg ha.le, neg_div])

/-- High-frequency supremum estimate on $\|\xi\| \ge 1$: for $m \ge 0$ and $c > 0$, there exists
$C > 0$ such that for all $t \ge 0$ and all $\xi \in \mathbb{R}^n$ with $1 \le \|\xi\|$,
$\|\xi\|^{-m} e^{-c t / \|\xi\|^2} \le C (1 + t)^{-m/2}$. -/
theorem rpow_neg_mul_exp_neg_div_sq_le (n : ℕ) {m c : ℝ} (hm : 0 ≤ m) (hc : 0 < c) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ), ∀ (ξ : EuclideanSpace ℝ (Fin n)), 1 ≤ ‖ξ‖ →
      ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2) ≤ C * (1 + t) ^ (-m / 2) := by
  set K : ℝ := ((Nat.ceil (m / 2)).factorial : ℝ)
  set C : ℝ := max 1 (K * c ^ (-m / 2)) * (2 : ℝ) ^ (m / 2)
  refine ⟨C, by positivity, fun t ht ξ hξ ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1t : (2 : ℝ) ^ (-m / 2) ≤ (1 + t) ^ (-m / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    calc
      ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)
          ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hξ (neg_nonpos.2 hm))
              (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) ht) (sq_nonneg _)))
              (Real.exp_pos _).le zero_le_one
      _ = 1 * ((2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ (-m / 2)) := by
          rw [← Real.rpow_add zero_lt_two, show m / 2 + -m / 2 = 0 by ring,
            Real.rpow_zero, one_mul]
      _ ≤ max 1 (K * c ^ (-m / 2)) * ((2 : ℝ) ^ (m / 2) * (1 + t) ^ (-m / 2)) :=
          mul_le_mul (le_max_left _ _)
            (mul_le_mul_of_nonneg_left h1t (Real.rpow_nonneg zero_le_two (m / 2)))
            (by positivity) (by positivity)
      _ = C * (1 + t) ^ (-m / 2) := by dsimp only [C]; rw [mul_assoc]
  · have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hbd := rpow_neg_mul_exp_neg_div_sq_bound (n := n) hm (mul_pos hc ht_pos) ξ
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hξ)
    simp only [hξ0, ↓reduceIte] at hbd
    have hpow : (c * t) ^ (-m / 2) = c ^ (-m / 2) * t ^ (-m / 2) := Real.mul_rpow hc.le ht_pos.le
    have h1t := rpow_neg_le_two_rpow_mul_one_add ht1.le (by linarith : 0 ≤ m / 2)
    calc
      ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)
          = ‖ξ‖ ^ (-m) * Real.exp (-(c * t) / ‖ξ‖ ^ 2) := by rw [neg_mul]
      _ ≤ (K * c ^ (-m / 2)) * t ^ (-m / 2) := by rw [hpow, ← mul_assoc] at hbd; exact hbd
      _ ≤ max 1 (K * c ^ (-m / 2)) * ((2 : ℝ) ^ (m / 2) * (1 + t) ^ (-m / 2)) := by
          rw [show -m / 2 = -(m / 2) by ring]
          exact mul_le_mul (le_max_right _ _) h1t (Real.rpow_nonneg ht_pos.le _) (by positivity)
      _ = C * (1 + t) ^ (-m / 2) := by dsimp only [C]; rw [mul_assoc]

/-- Exterior exponential tail bound on $\{\|\xi\| \ge 1\}$: for $c > 0$, there exists $C > 0$
such that for all $t \ge 1$,
$\int_{\|\xi\| \ge 1} e^{-c t \|\xi\|^4} d\xi \le C e^{-(c/2) t}$. -/
theorem integral_compl_ball_exp_neg_fourth_le (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ t ≥ (1 : ℝ),
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖ξ‖}, Real.exp (-c * t * ‖ξ‖ ^ 4) ≤
        C * Real.exp (-(c / 2) * t) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | 1 ≤ ‖ξ‖}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hint0 : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(c / 2) * ‖ξ‖ ^ 4)) S volume :=
    (integrable_exp_neg_fourth n (by positivity)).integrableOn
  set I₀ : ℝ := ∫ ξ in S, Real.exp (-(c / 2) * ‖ξ‖ ^ 4)
  refine ⟨max 1 I₀, by positivity, fun t ht ↦ ?_⟩
  have hint_t : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-c * t * ‖ξ‖ ^ 4)) S volume :=
    (integrable_exp_neg_fourth n (mul_pos hc (zero_lt_one.trans_le ht))).integrableOn.congr_fun
      (fun ξ _ ↦ by dsimp only; congr 1; ring) hS
  have hpt : ∀ ξ ∈ S, Real.exp (-c * t * ‖ξ‖ ^ 4) ≤
      Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * ‖ξ‖ ^ 4) := fun ξ (hξ : 1 ≤ ‖ξ‖) ↦ by
    have hξ4 : 1 ≤ ‖ξ‖ ^ 4 := one_le_pow₀ hξ
    have hsub : 0 ≤ (t - 1 / 2) * (‖ξ‖ ^ 4 - 1) := mul_nonneg (by linarith) (by linarith)
    have hadd : t / 2 + ‖ξ‖ ^ 4 / 2 ≤ t * ‖ξ‖ ^ 4 := by
      linarith [show t * ‖ξ‖ ^ 4 - (t / 2 + ‖ξ‖ ^ 4 / 2) =
        (t - 1 / 2) * (‖ξ‖ ^ 4 - 1) + (t - 1) / 2 by ring]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hadd hc.le])
  calc
    ∫ ξ in S, Real.exp (-c * t * ‖ξ‖ ^ 4)
        ≤ ∫ ξ in S, Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * ‖ξ‖ ^ 4) :=
          setIntegral_mono_on hint_t (hint0.const_mul _) hS hpt
    _ = Real.exp (-(c / 2) * t) * I₀ := integral_const_mul _ _
    _ ≤ max 1 I₀ * Real.exp (-(c / 2) * t) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right 1 I₀) (Real.exp_pos _).le

/-- Integrability on $\overline{B}(0, \sqrt{2})$ of the high-frequency singular exponential
weight $\xi \mapsto \|\xi\|^{-m} e^{-c t / \|\xi\|^2}$ (extended by $0$ at $\xi = 0$) for
$c > 0$, $m \ge 0$, and $t > 0$. -/
theorem integrableOn_closedBall_rpow_neg_mul_exp_neg_div_sq (n : ℕ) {c m t : ℝ} (hc : 0 < c)
    (hm : 0 ≤ m) (ht : 0 < t) :
    IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2))
      (Metric.closedBall 0 (Real.sqrt 2)) volume := by
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      ((continuous_norm.measurable.pow_const (-m)).mul (Real.continuous_exp.measurable.comp
        (measurable_const.div (continuous_norm.measurable.pow_const 2))))
  set C : ℝ := ((Nat.ceil (m / 2)).factorial : ℝ) * (c * t) ^ (-m / 2)
  refine (integrableOn_const (C := C) measure_closedBall_lt_top.ne).mono'
    hmeas.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have hf_nn : 0 ≤ if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2) := by
    split_ifs <;> positivity
  rw [Real.norm_of_nonneg hf_nn]
  simpa only [neg_mul] using rpow_neg_mul_exp_neg_div_sq_bound hm (mul_pos hc ht) ξ

/-- Exponential decay on $\overline{B}(0, \sqrt{2})$ for
$\xi \mapsto \|\xi\|^{-m} e^{-c t / \|\xi\|^2}$: for $c > 0$ and $m \ge 0$, there exists $C > 0$
such that for all $t \ge 1$, the integral over $\overline{B}(0, \sqrt{2})$ is at most
$C e^{-(c/4) t}$. -/
theorem integral_closedBall_rpow_neg_mul_exp_neg_div_sq_le (n : ℕ) {c m : ℝ} (hc : 0 < c)
    (hm : 0 ≤ m) :
    ∃ C > 0, ∀ t ≥ (1 : ℝ),
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt 2),
        (if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)) ≤
        C * Real.exp (-(c / 4) * t) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (Real.sqrt 2)
  set K : ℝ := ((Nat.ceil (m / 2)).factorial : ℝ) * (c / 2) ^ (-m / 2)
  set V : ℝ := volume.real B
  refine ⟨max 1 (K * V), by positivity, fun t ht ↦ ?_⟩
  have hint := integrableOn_closedBall_rpow_neg_mul_exp_neg_div_sq n hc hm (zero_lt_one.trans_le ht)
  have hpt : ∀ ξ ∈ B,
      (if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)) ≤
        K * Real.exp (-(c / 4) * t) := fun ξ hξ ↦ by
    split_ifs with h0
    · positivity
    · have hξ2 : ‖ξ‖ ^ 2 ≤ 2 :=
        (pow_le_pow_left₀ (norm_nonneg ξ) (mem_closedBall_zero_iff.1 hξ) 2).trans_eq
          (Real.sq_sqrt zero_le_two)
      have hξ_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 h0)
      have hexp1 : Real.exp (-(c / 2) * t / ‖ξ‖ ^ 2) ≤ Real.exp (-(c / 4) * t) := by
        refine Real.exp_le_exp.2 ?_
        rw [show -(c / 2) * t / ‖ξ‖ ^ 2 = -(c / 2 * t / ‖ξ‖ ^ 2) by ring,
          show -(c / 4) * t = -(c / 4 * t) by ring, neg_le_neg_iff, le_div_iff₀ hξ_pos]
        exact (mul_le_mul_of_nonneg_left hξ2 (by positivity)).trans_eq (by ring)
      have hexp2 : Real.exp (-(c / 2) * t / ‖ξ‖ ^ 2) ≤ Real.exp (-(c / 2) / ‖ξ‖ ^ 2) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right
          (by rw [neg_mul, neg_le_neg_iff]; exact le_mul_of_one_le_right (by positivity) ht)
          hξ_pos.le)
      have hbd := rpow_neg_mul_exp_neg_div_sq_bound (n := n) hm (by positivity : 0 < c / 2) ξ
      simp only [h0, ↓reduceIte] at hbd
      calc
        ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)
            = Real.exp (-(c / 2) * t / ‖ξ‖ ^ 2) *
                (‖ξ‖ ^ (-m) * Real.exp (-(c / 2) * t / ‖ξ‖ ^ 2)) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (-(c / 4) * t) * (‖ξ‖ ^ (-m) * Real.exp (-(c / 2) / ‖ξ‖ ^ 2)) :=
            mul_le_mul hexp1 (mul_le_mul_of_nonneg_left hexp2 (Real.rpow_nonneg (norm_nonneg ξ) _))
              (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ ≤ K * Real.exp (-(c / 4) * t) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
  exact ((setIntegral_mono_on hint (integrableOn_const (C := K * Real.exp (-(c / 4) * t))
    measure_closedBall_lt_top.ne) measurableSet_closedBall hpt).trans_eq (by
      rw [setIntegral_const, smul_eq_mul]; simp only [V]; ring)).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 (K * V)) (Real.exp_pos _).le)

/-- $L^2(\overline{B}(0, \sqrt{2}))$ exponential decay estimate for the high-frequency singular
exponential weight $\xi \mapsto \|\xi\|^{-m} e^{-c t / \|\xi\|^2}$: for $c > 0$ and $m \ge 0$,
there exists $C > 0$ such that for all $t \ge 1$, the $L^2$ norm on $\overline{B}(0, \sqrt{2})$
is at most $C e^{-(c/4) t}$. -/
theorem l2_closedBall_rpow_neg_mul_exp_neg_div_sq_le (n : ℕ) {c m : ℝ} (hc : 0 < c)
    (hm : 0 ≤ m) :
    ∃ C > 0, ∀ t ≥ (1 : ℝ),
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)) ^ 2)
        (Metric.closedBall 0 (Real.sqrt 2)) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt 2),
        (if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)) ^ 2) ≤
        C * Real.exp (-(c / 4) * t) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    integral_closedBall_rpow_neg_mul_exp_neg_div_sq_le n (by positivity : 0 < 2 * c)
      (by positivity : 0 ≤ 2 * m)
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.2 hC₀_pos, fun t ht ↦ ?_⟩
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (if ξ = 0 then (0 : ℝ) else ‖ξ‖ ^ (-m) * Real.exp (-c * t / ‖ξ‖ ^ 2)) ^ 2) =
      fun ξ ↦ if ξ = 0 then (0 : ℝ)
        else ‖ξ‖ ^ (-(2 * m)) * Real.exp (-(2 * c) * t / ‖ξ‖ ^ 2) := by
    ext ξ; split_ifs with h0
    · norm_num
    · rw [mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ (-m)) 2,
        ← Real.rpow_mul (norm_pos_iff.2 h0).le, sq (Real.exp _), ← Real.exp_add]; congr 2 <;> ring
  rw [heq]
  refine ⟨integrableOn_closedBall_rpow_neg_mul_exp_neg_div_sq n (by positivity)
    (by positivity) (zero_lt_one.trans_le ht), (Real.sqrt_le_sqrt (hC₀ t ht)).trans_eq ?_⟩
  rw [Real.sqrt_mul hC₀_pos.le, show -(2 * c / 4) * t = -(c / 4) * t + -(c / 4) * t by ring,
    Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

end Lemma71AndTails

end Papers.arxiv_1907_09299
