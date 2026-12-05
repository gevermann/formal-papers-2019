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

public import Papers.arxiv_1907_09299.OptimalLowFreq

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_1907_09299.AppendixOscillatory
import Papers.arxiv_1907_09299.LowFreqAsymptotics
import Papers.arxiv_1907_09299.MildSolutionUniqueness
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Optimal Second-Order Low-Frequency Estimates and Moment Quadratic Form

Explicit constants `lowFreqConstC₁`, `lowFreqConstC₂`, `lowFreqConstC₃` (with definitional
identities `lowFreqConstC₁_def`, `lowFreqConstC₂_def`, `lowFreqConstC₃_def`), coordinate
invariance, positivity, and $1$-D evaluations (`lowFreqConstC₁_one_eq`, `lowFreqConstC₃_one_eq`);
the quadratic functional `secondOrderMomentQuad`, closed-ball representation
`integral_closedBall_secondOrderPoly_sq_eq`, nonnegativity, and vanishing criterion
`secondOrderMomentQuad_eq_zero_iff`; profile identity, uniform upper bound, sharp second-order
bounds (`eventually_strong_lower_l2_closedBall_mildSol_sub_secondOrder`), and $1$-D lower bounds
from Sections 4–5 of `arXiv:1907.09299` (`arXiv:1907.09299`, Theorem 4.5, Remark 4.1,
Remark 5.1) under standard Lean axioms.
-/

public section
noncomputable section
open Filter FourierTransform MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Nat Pointwise Real
namespace Papers.arxiv_1907_09299

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev CBall (n : ℕ) : Set (Euc n) := Metric.closedBall 0 1
private abbrev L2Euc (n : ℕ) := Lp ℝ 2 (volume : Measure (Euc n))
private abbrev μB (n : ℕ) : Measure (Euc n) := volume.restrict (CBall n)
private abbrev UP (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
private abbrev wt {n : ℕ} (η : Euc n) : ℝ := Real.exp (-‖η‖ ^ 4) * (1 / ‖η‖ ^ 2)
private abbrev bF {n : ℕ} (u : Euc n → ℝ) (ξ : Euc n) : ℂ :=
  bochnerFourier (fun x ↦ (u x : ℂ)) ξ
private abbrev l2n {n : ℕ} (f : Euc n → ℂ) : ℝ := Real.sqrt (∫ ξ in CBall n, ‖f ξ‖ ^ 2)
private abbrev cPi (n : ℕ) : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)

/-- Explicit low-frequency second-order diagonal constant for $n \ge 1$ ($0$ when $n = 0$). -/
def lowFreqConstC₁ (n : ℕ) : ℝ := if h : 1 ≤ n then (1 / 32) * ∫ η in
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    (η ⟨0, h⟩ ^ 4 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4) else 0
/-- Explicit low-frequency second-order mixed constant for $n \ge 2$ ($0$ when $n < 2$). -/
def lowFreqConstC₂ (n : ℕ) : ℝ := if _ : 2 ≤ n then (1 / 16) * ∫ η in
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    (η ⟨0, by omega⟩ ^ 2 * η ⟨1, by omega⟩ ^ 2 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4) else 0
/-- Explicit low-frequency second-order radial constant. -/
def lowFreqConstC₃ (n : ℕ) : ℝ := (1 / (8 * (n : ℝ))) * ∫ η in
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4)
/-- Unfolding identity for `lowFreqConstC₁`. -/
theorem lowFreqConstC₁_def (n : ℕ) : lowFreqConstC₁ n = if h : 1 ≤ n then (1 / 32) * ∫ η in
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    (η ⟨0, h⟩ ^ 4 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4) else 0 := by rfl
/-- Unfolding identity for `lowFreqConstC₂`. -/
theorem lowFreqConstC₂_def (n : ℕ) : lowFreqConstC₂ n = if _ : 2 ≤ n then (1 / 16) * ∫ η in
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    (η ⟨0, by omega⟩ ^ 2 * η ⟨1, by omega⟩ ^ 2 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4) else 0 := by rfl
/-- Unfolding identity for `lowFreqConstC₃`. -/
theorem lowFreqConstC₃_def (n : ℕ) : lowFreqConstC₃ n = (1 / (8 * (n : ℝ))) * ∫ η in
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4) := by rfl

private lemma int_cb_le {n : ℕ} (f : Euc n → ℝ) (M : ℝ) (hm : Measurable f)
    (hb : ∀ η ∈ CBall n, |f η| ≤ M) : IntegrableOn f (CBall n) volume :=
  (integrableOn_const (C := M) measure_closedBall_lt_top.ne).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_closedBall).mono fun η hη ↦ Real.norm_eq_abs _ ▸ hb η hη)
private lemma cc {n : ℕ} (i : Fin n) : Continuous fun η : Euc n ↦ η i :=
  PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
private lemma abs_c2 {n : ℕ} (η : Euc n) (i j : Fin n) : |η i * η j| ≤ ‖η‖ ^ 2 := by
  rw [abs_mul, sq]; exact mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le η i)
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le η j) (abs_nonneg _) (norm_nonneg _)
private lemma int_4m {n : ℕ} (a b c d : Fin n) : IntegrableOn (fun η : Euc n ↦
    (η a * η b * η c * η d / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4)) (CBall n) volume := by
  refine int_cb_le _ 1 ((((cc a).mul (cc b)).mul (cc c)).mul (cc d) |>.measurable.div
    (by fun_prop) |>.mul (by fun_prop)) fun η hη ↦ ?_
  by_cases h0 : ‖η‖ = 0; · simp [h0]
  have hp : 0 < ‖η‖ := (norm_nonneg η).lt_of_ne' h0
  have h4 : |η a * η b * η c * η d| ≤ ‖η‖ ^ 4 := by
    rw [mul_assoc (η a * η b), abs_mul]
    exact (mul_le_mul (abs_c2 η a b) (abs_c2 η c d) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖η‖), abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2
    (by positivity)))).trans ((div_le_one (sq_pos_of_pos hp)).2 (h4.trans (pow_le_pow_of_le_one
      hp.le (mem_closedBall_zero_iff.1 hη) (by decide))))
private lemma pt3 {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    let η := (1 / 3 : ℝ) • (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k 1)
    0 < ‖η‖ ∧ ‖η‖ < 1 ∧ η j = 1 / 3 ∧ η k = 1 / 3 := by
  intro η; refine ⟨lt_of_lt_of_le (by norm_num) <| (show 1 / 3 ≤ |η j| by simp [η, hjk]).trans
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le η j), ?_, by simp [η, hjk], by simp [η, hjk.symm]⟩
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have := norm_add_le (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
  simp only [PiLp.norm_single, norm_one] at this; linarith
private lemma int_cb_pos {n : ℕ} {F : Euc n → ℝ} (hFi : IntegrableOn F (CBall n) volume)
    (hF_nn : ∀ η, 0 ≤ F η) {η₀ : Euc n} (hη₀ : ‖η₀‖ < 1) (hc : ContinuousAt F η₀)
    (hp : 0 < F η₀) : 0 < ∫ η in CBall n, F η := by
  obtain ⟨δ, hδ, hcd⟩ := Metric.continuousAt_iff.1 hc (F η₀ / 2) (half_pos hp)
  let r := min ((1 - ‖η₀‖) / 2) (δ / 2); have hr : 0 < r := lt_min (by linarith) (half_pos hδ)
  have hsub : closedBall η₀ r ⊆ CBall n := fun η hη ↦ mem_closedBall_zero_iff.2 <| by
    have h1 := norm_add_le (η - η₀) η₀; simp only [sub_add_cancel] at h1
    have h2 : ‖η - η₀‖ ≤ r := mem_closedBall.1 hη; linarith [min_le_left ((1 - ‖η₀‖) / 2) (δ / 2)]
  have hB' : 0 < volume.real (closedBall η₀ r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume η₀ hr).ne' measure_closedBall_lt_top.ne
  exact (by positivity : (0 : ℝ) < F η₀ / 2 * volume.real (closedBall η₀ r)).trans_le <|
    (by rw [setIntegral_const, smul_eq_mul, mul_comm] : _ = ∫ _ in closedBall η₀ r,
      F η₀ / 2).trans_le ((setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
        (hFi.mono_set hsub) measurableSet_closedBall fun η hη ↦ by linarith [(abs_lt.1
          (Real.dist_eq (F η) (F η₀) ▸ hcd ((mem_closedBall.1 hη).trans_lt
            ((min_le_right _ _).trans_lt (half_lt_self hδ))))).1]).trans
        (setIntegral_mono_set hFi (.of_forall hF_nn) hsub.eventuallySubset))
private lemma contAt_div2 {n : ℕ} {P : Euc n → ℝ} (hP : Continuous P) {η₀ : Euc n}
    (h0 : 0 < ‖η₀‖) : ContinuousAt (fun η ↦ (P η / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4)) η₀ :=
  (hP.continuousAt.div (by fun_prop : Continuous fun η : Euc n ↦ ‖η‖ ^ 2).continuousAt
    (pow_ne_zero 2 h0.ne')).mul (by fun_prop)
private lemma int_cb_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : Euc n → ℝ) :
    ∫ η in CBall n, F (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ η) = ∫ η in CBall n, F η := by
  let S := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  have hpre : S ⁻¹' CBall n = CBall n := by ext η; simp [CBall]
  simpa only [hpre] using S.measurePreserving.setIntegral_preimage_emb
    S.toMeasurableEquiv.measurableEmbedding F (CBall n)
/-- Coordinate invariance of the fourth-power closed-ball Gaussian integral for $n \ge 1$. -/
theorem integral_closedBall_coord_pow_four_div_norm_sq_mul_exp {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      (η j ^ 4 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4) = 32 * lowFreqConstC₁ n := by
  let i₀ : Fin n := ⟨0, hn⟩; let σ := Equiv.swap i₀ j
  rw [lowFreqConstC₁_def, dite_eq_left_of_eq_true (eq_true hn), ← mul_assoc,
    show (32 : ℝ) * (1 / 32) = 1 by norm_num, one_mul, ← int_cb_perm σ
      (fun η : Euc n ↦ (η i₀ ^ 4 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4))]
  refine setIntegral_congr_fun measurableSet_closedBall fun η _ ↦ ?_
  rw [(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).norm_map η, show
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ η i₀ = η j by change η (σ.symm i₀) = η j; simp [σ]]
/-- Coordinate-pair invariance of the mixed biquadratic closed-ball Gaussian integral for
$n \ge 2$ and $j \ne k$. -/
theorem integral_closedBall_sq_coord_mul_sq_coord_div_norm_sq_mul_exp {n : ℕ} (hn : 2 ≤ n)
    {j k : Fin n} (hjk : j ≠ k) :
    ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      (η j ^ 2 * η k ^ 2 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4) = 16 * lowFreqConstC₂ n := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by injection h with h'; omega
  let α := Equiv.swap i₀ j; let σ := ((Equiv.swap i₁ (α.symm k)).trans α).symm
  have hne : i₀ ≠ α.symm k := fun h ↦ hjk <|
    (Equiv.swap_apply_left i₀ j).symm.trans ((congrArg α h).trans (α.apply_symm_apply k))
  rw [lowFreqConstC₂_def, dite_eq_left_of_eq_true (eq_true hn), ← mul_assoc,
    show (16 : ℝ) * (1 / 16) = 1 by norm_num, one_mul, ← int_cb_perm σ
      (fun η : Euc n ↦ (η i₀ ^ 2 * η i₁ ^ 2 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4))]
  refine setIntegral_congr_fun measurableSet_closedBall fun η _ ↦ ?_
  rw [(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).norm_map η,
    show LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ η i₀ = η j by
      change η (σ.symm i₀) = η j; simp only [σ, Equiv.symm_symm, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hi₀₁ hne]; simp [α],
    show LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ η i₁ = η k by
      change η (σ.symm i₁) = η k; simp [σ, α]]
/-- Strict positivity of `lowFreqConstC₁ n` for $n \ge 1$. -/
theorem lowFreqConstC₁_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lowFreqConstC₁ n := by
  let i₀ : Fin n := ⟨0, hn⟩; let η₀ : Euc n := (1 / 2 : ℝ) • EuclideanSpace.single i₀ 1
  have hn₀ : ‖η₀‖ = 1 / 2 := by simp [η₀, norm_smul]
  rw [lowFreqConstC₁_def, dite_eq_left_of_eq_true (eq_true hn)]
  refine mul_pos (by norm_num) (int_cb_pos ((int_4m i₀ i₀ i₀ i₀).congr_fun (fun _ _ ↦ by ring)
    measurableSet_closedBall) (fun _ ↦ by positivity) (by linarith)
    (contAt_div2 ((cc i₀).pow 4) (by linarith)) ?_)
  rw [show η₀ i₀ = 1 / 2 by simp [η₀], hn₀]; positivity
/-- Strict positivity of `lowFreqConstC₂ n` for $n \ge 2$. -/
theorem lowFreqConstC₂_pos {n : ℕ} (hn : 2 ≤ n) : 0 < lowFreqConstC₂ n := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  obtain ⟨h1, h2, hv0, hv1⟩ := pt3 (fun h : i₀ = i₁ ↦ by injection h; omega)
  rw [lowFreqConstC₂_def, dite_eq_left_of_eq_true (eq_true hn)]
  exact mul_pos (by norm_num) (int_cb_pos ((int_4m i₀ i₀ i₁ i₁).congr_fun (fun _ _ ↦ by ring)
    measurableSet_closedBall) (fun _ ↦ by positivity) h2
    (contAt_div2 (((cc i₀).pow 2).mul ((cc i₁).pow 2)) h1) (by rw [hv0, hv1]; positivity))
/-- Strict positivity of `lowFreqConstC₃ n` for $n \ge 1$. -/
theorem lowFreqConstC₃_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lowFreqConstC₃ n := by
  let η₀ : Euc n := (1 / 2 : ℝ) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hn₀ : ‖η₀‖ = 1 / 2 := by simp [η₀, norm_smul]
  have : 0 < (n : ℝ) := Nat.cast_pos.2 hn; rw [lowFreqConstC₃_def]
  exact mul_pos (by positivity) (int_cb_pos (η₀ := η₀) (int_cb_le _ 1 (by fun_prop) fun η hη ↦ by
    rw [abs_of_nonneg (by positivity)]; exact (mul_le_of_le_one_left (Real.exp_pos _).le
      (pow_le_one₀ (norm_nonneg η) (mem_closedBall_zero_iff.1 hη))).trans
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) (fun _ ↦ by positivity)
    (by linarith) (by fun_prop) (by rw [hn₀]; positivity))

/-- Second-order moment quadratic functional attached to the initial data $(u_0, u_1)$. -/
def secondOrderMomentQuad (n : ℕ) (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  lowFreqConstC₁ n * ∑ j : Fin n, (∫ x, x j ^ 2 * u₁ x) ^ 2 +
    lowFreqConstC₂ n * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      (∫ x, x p.1 ^ 2 * u₁ x) * (∫ x, x p.2 ^ 2 * u₁ x) +
    2 * lowFreqConstC₂ n * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      (∫ x, x p.1 * x p.2 * u₁ x) ^ 2 + lowFreqConstC₃ n * ∑ j : Fin n, (∫ x, x j * u₀ x) ^ 2
/-- Unfolding identity for `secondOrderMomentQuad`. -/
theorem secondOrderMomentQuad_def (n : ℕ) (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    secondOrderMomentQuad n u₀ u₁ =
      lowFreqConstC₁ n * ∑ j : Fin n, (∫ x, x j ^ 2 * u₁ x) ^ 2 +
        lowFreqConstC₂ n * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (∫ x, x p.1 ^ 2 * u₁ x) * (∫ x, x p.2 ^ 2 * u₁ x) +
        2 * lowFreqConstC₂ n * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (∫ x, x p.1 * x p.2 * u₁ x) ^ 2 +
        lowFreqConstC₃ n * ∑ j : Fin n, (∫ x, x j * u₀ x) ^ 2 := by rfl

private def poly2 {n : ℕ} (u₁ : Euc n → ℝ) (η : Euc n) : ℝ :=
  -(1 / 2) * ∑ j : Fin n, (∫ x, x j ^ 2 * u₁ x) * η j ^ 2 -
    ∑ p ∈ UP n, (∫ x, x p.1 * x p.2 * u₁ x) * η p.1 * η p.2
private lemma poly2_smul {n : ℕ} (u₁ : Euc n → ℝ) (s : ℝ) (η : Euc n) :
    poly2 u₁ (s • η) = s ^ 2 * poly2 u₁ η := by
  dsimp only [poly2]; simp only [PiLp.smul_apply, smul_eq_mul, mul_sub, mul_assoc, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma int_m0 {n : ℕ} (a b c d : Fin n) (h : ∃ k : Fin n, Odd ((Pi.single a 1 +
    Pi.single b 1 + Pi.single c 1 + Pi.single d 1 : Fin n → ℕ) k)) :
    ∫ η in CBall n, wt η * (η a * η b * η c * η d) = 0 := by
  obtain ⟨k, hk⟩ := h
  have hp (i : Fin n) (η : Euc n) : ∏ m : Fin n, η m ^ (Pi.single i (1 : ℕ) m) = η i :=
    (Finset.prod_eq_single i (by simp +contextual) (by simp)).trans (by simp)
  simp_rw [show ∀ η : Euc n, wt η * (η a * η b * η c * η d) = (∏ m, η m ^ ((Pi.single a 1 +
    Pi.single b 1 + Pi.single c 1 + Pi.single d 1 : Fin n → ℕ) m)) * wt η from fun η ↦ by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hp]; ring]
  exact integral_closedBall_prod_pow_radial_eq_zero hk 1 (fun r ↦ Real.exp (-r ^ 4) * (1 / r ^ 2))
private lemma up_disj {n : ℕ} {p q : Fin n × Fin n} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hne : p ≠ q) : (p.1 ≠ q.1 ∧ p.1 ≠ q.2) ∨ (p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  by_cases h : p.1 ≠ q.1 ∧ p.1 ≠ q.2; · exact Or.inl h
  have h1 : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := not_and_or.1 fun e ↦ hne (Prod.ext e.1 e.2)
  refine Or.inr ?_; simp only [not_and_or, not_ne_iff, Fin.lt_def, Fin.ext_iff, ne_eq] at *; omega
private lemma int_w_prod {n : ℕ} {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℝ)
    (b : κ → ℝ) (u₁ u₂ : ι → Fin n) (v₁ v₂ : κ → Fin n) : IntegrableOn (fun η : Euc n ↦ wt η *
      ((∑ i ∈ s, a i * η (u₁ i) * η (u₂ i)) * ∑ j ∈ t, b j * η (v₁ j) * η (v₂ j)))
      (CBall n) volume ∧ ∫ η in CBall n, wt η * ((∑ i ∈ s, a i * η (u₁ i) * η (u₂ i)) *
        ∑ j ∈ t, b j * η (v₁ j) * η (v₂ j)) = ∑ i ∈ s, ∑ j ∈ t, (a i * b j) *
      ∫ η in CBall n, wt η * (η (u₁ i) * η (u₂ i) * η (v₁ j) * η (v₂ j)) := by
  have hw (i : ι) (j : κ) : IntegrableOn (fun η : Euc n ↦ (a i * b j) *
      (wt η * (η (u₁ i) * η (u₂ i) * η (v₁ j) * η (v₂ j)))) (CBall n) volume :=
    ((int_4m (u₁ i) (u₂ i) (v₁ j) (v₂ j)).congr_fun (fun _ _ ↦ by ring)
      measurableSet_closedBall).const_mul _
  have heq : (fun η : Euc n ↦ wt η * ((∑ i ∈ s, a i * η (u₁ i) * η (u₂ i)) * ∑ j ∈ t, b j *
      η (v₁ j) * η (v₂ j))) = fun η ↦ ∑ i ∈ s, ∑ j ∈ t, (a i * b j) * (wt η * (η (u₁ i) *
        η (u₂ i) * η (v₁ j) * η (v₂ j))) := funext fun η ↦ by
    simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨heq ▸ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hw i j, ?_⟩
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hw i j]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hw i j).trans
    (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _)
/-- Closed-ball Gaussian quadratic integral identity for the degree-$2$ moment polynomial of $u_1$
in dimensions $n \ge 1$. -/
theorem integral_closedBall_secondOrderPoly_sq_eq {n : ℕ} (hn : 1 ≤ n)
    (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ η in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.exp (-‖η‖ ^ 4) * (1 / ‖η‖ ^ 2) *
        (-(1 / 2) * ∑ j : Fin n, (∫ x, x j ^ 2 * u₁ x) * η j ^ 2 -
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            (∫ x, x p.1 * x p.2 * u₁ x) * η p.1 * η p.2) ^ 2 =
      8 * (lowFreqConstC₁ n * ∑ j : Fin n, (∫ x, x j ^ 2 * u₁ x) ^ 2 +
        lowFreqConstC₂ n * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (∫ x, x p.1 ^ 2 * u₁ x) * (∫ x, x p.2 ^ 2 * u₁ x) +
        2 * lowFreqConstC₂ n * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (∫ x, x p.1 * x p.2 * u₁ x) ^ 2) := by
  let d : Fin n → ℝ := fun j ↦ ∫ x, x j ^ 2 * u₁ x
  let c : Fin n × Fin n → ℝ := fun p ↦ ∫ x, x p.1 * x p.2 * u₁ x
  have hDD := int_w_prod Finset.univ Finset.univ d d id id id id
  have hDM := int_w_prod Finset.univ (UP n) d c id id Prod.fst Prod.snd
  have hMM := int_w_prod (UP n) (UP n) c c Prod.fst Prod.snd Prod.fst Prod.snd
  dsimp only [id] at hDD hDM
  let F₁ : Euc n → ℝ := fun η ↦ wt η * ((∑ j, d j * η j * η j) * ∑ k, d k * η k * η k)
  let F₂ : Euc n → ℝ := fun η ↦ wt η * ((∑ j, d j * η j * η j) * ∑ p ∈ UP n, c p * η p.1 * η p.2)
  let F₃ : Euc n → ℝ :=
    fun η ↦ wt η * ((∑ p ∈ UP n, c p * η p.1 * η p.2) * ∑ q ∈ UP n, c q * η q.1 * η q.2)
  have hsplit : (fun η : Euc n ↦ wt η * (-(1 / 2) * ∑ j : Fin n, d j * η j ^ 2 -
      ∑ p ∈ UP n, c p * η p.1 * η p.2) ^ 2) = fun η ↦ (1 / 4 : ℝ) * F₁ η + F₂ η + F₃ η :=
    funext fun η ↦ by dsimp only [F₁, F₂, F₃]; simp_rw [mul_assoc, ← sq (η _)]; ring
  change ∫ η in CBall n, _ = _; rw [hsplit]
  have hint_add : ∫ η in CBall n, (1 / 4 : ℝ) * F₁ η + F₂ η + F₃ η =
      ((1 / 4 : ℝ) * ∫ η in CBall n, F₁ η) + (∫ η in CBall n, F₂ η) + ∫ η in CBall n, F₃ η :=
    (integral_add ((hDD.1.const_mul _).add hDM.1) hMM.1).trans <| by
      congr 1; exact (integral_add (hDD.1.const_mul _) hDM.1).trans (by rw [integral_const_mul])
  rw [hint_add]; dsimp only [F₁, F₂, F₃]; rw [hDD.2, hDM.2, hMM.2]
  have hw2 {j k : Fin n} (hjk : j ≠ k) : ∫ η in CBall n, wt η * (η j * η j * η k * η k) =
      16 * lowFreqConstC₂ n :=
    (integral_closedBall_sq_coord_mul_sq_coord_div_norm_sq_mul_exp (by omega) hjk).symm ▸
      setIntegral_congr_fun measurableSet_closedBall fun _ _ ↦ by ring
  have hDM0 : ∑ j : Fin n, ∑ p ∈ UP n, d j * c p * ∫ η in CBall n, wt η *
      (η j * η j * η p.1 * η p.2) = 0 := Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero
    fun p hp ↦ mul_eq_zero_of_right _ <| by
      have hne := (Finset.mem_filter.1 hp).2.ne
      by_cases hjp : j = p.1 <;> [exact int_m0 _ _ _ _ ⟨p.2, by simp [hjp, hne]⟩;
        exact int_m0 _ _ _ _ ⟨p.1, by simp [hjp, hne.symm]⟩]
  have hMv : ∑ p ∈ UP n, ∑ q ∈ UP n, c p * c q * ∫ η in CBall n, wt η *
      (η p.1 * η p.2 * η q.1 * η q.2) = 16 * lowFreqConstC₂ n * ∑ p ∈ UP n, c p ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ (Finset.sum_eq_single p
      (fun q hq hqp ↦ mul_eq_zero_of_right _ <| by
        rcases up_disj (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hqp.symm with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact int_m0 _ _ _ _ ⟨p.1, by simp [(Finset.mem_filter.1 hp).2.ne, h1, h2]⟩
        · exact int_m0 _ _ _ _ ⟨p.2, by simp [(Finset.mem_filter.1 hp).2.ne.symm, h1, h2]⟩)
      (fun h ↦ absurd hp h)).trans ?_
    rw [show (fun η : Euc n ↦ wt η * (η p.1 * η p.2 * η p.1 * η p.2)) = fun η ↦ wt η *
      (η p.1 * η p.1 * η p.2 * η p.2) from funext fun _ ↦ by ring,
      hw2 (Finset.mem_filter.1 hp).2.ne]; ring
  have hdiag (j : Fin n) : ∫ η in CBall n, wt η * (η j * η j * η j * η j) =
      32 * lowFreqConstC₁ n :=
    (integral_closedBall_coord_pow_four_div_norm_sq_mul_exp hn j).symm ▸
      setIntegral_congr_fun measurableSet_closedBall fun _ _ ↦ by ring
  have hs (j k : Fin n) : d j * d k * ∫ η in CBall n, wt η * (η j * η j * η k * η k) =
      (if k = j then d j ^ 2 * 32 * lowFreqConstC₁ n else 0) +
      (if j < k then d j * d k * (16 * lowFreqConstC₂ n) else 0) +
      (if k < j then d k * d j * (16 * lowFreqConstC₂ n) else 0) := by
    rcases lt_trichotomy j k with h | rfl | h
    · rw [hw2 h.ne]; simp [h, h.ne', h.asymm]
    · simp only [lt_self_iff_false, ite_true, ite_false, add_zero, hdiag]; ring
    · rw [hw2 h.ne.symm]; simp [h, h.ne, h.asymm, mul_comm (d j) (d k)]
  have hsum2 : ∑ j, ∑ k, d j * d k * ∫ η in CBall n, wt η * (η j * η j * η k * η k) =
      (∑ j, d j ^ 2 * 32 * lowFreqConstC₁ n) +
      2 * ∑ p ∈ UP n, d p.1 * d p.2 * (16 * lowFreqConstC₂ n) := by
    simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun j k ↦ if k < j then d k * d j * (16 * lowFreqConstC₂ n)
      else 0), Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]; ring
  rw [hDM0, hMv, add_zero, hsum2, mul_add, ← mul_assoc (1 / 4 : ℝ),
    show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, Finset.mul_sum]
  have hS1 : ∑ j : Fin n, (1 / 4 : ℝ) * (d j ^ 2 * 32 * lowFreqConstC₁ n) =
      8 * lowFreqConstC₁ n * ∑ j : Fin n, d j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS2 : (1 / 2 : ℝ) * ∑ p ∈ UP n, d p.1 * d p.2 * (16 * lowFreqConstC₂ n) =
      8 * lowFreqConstC₂ n * ∑ p ∈ UP n, d p.1 * d p.2 := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS1, hS2]; ring
private lemma quad_eq_int_add {n : ℕ} (hn : 1 ≤ n) (u₀ u₁ : Euc n → ℝ) :
    secondOrderMomentQuad n u₀ u₁ = (1 / 8) * (∫ η in CBall n, wt η * poly2 u₁ η ^ 2) +
      lowFreqConstC₃ n * ∑ j : Fin n, (∫ x, x j * u₀ x) ^ 2 := by
  dsimp only [poly2]; rw [integral_closedBall_secondOrderPoly_sq_eq hn u₁,
    secondOrderMomentQuad_def]; ring
private lemma cont_poly2 {n : ℕ} (u₁ : Euc n → ℝ) : Continuous (poly2 u₁) :=
  (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((cc j).pow 2))).sub (continuous_finsetSum _ fun p _ ↦
      (continuous_const.mul (cc p.1)).mul (cc p.2))
private lemma int_exp_poly2_sq {n : ℕ} (u₁ : Euc n → ℝ) {a : ℝ} (ha : 0 ≤ a) (ψ : ℝ → ℝ)
    (hψ_m : Measurable ψ) (hψ_bd : ∀ r, |ψ r| ≤ 1) : IntegrableOn (fun η : Euc n ↦
    Real.exp (-a * ‖η‖ ^ 4) * (ψ ‖η‖ / ‖η‖ ^ 2) * poly2 u₁ η ^ 2) (CBall n) volume := by
  set M : ℝ := (1 / 2) * (∑ j : Fin n, |∫ x, x j ^ 2 * u₁ x|) +
    ∑ p ∈ UP n, |∫ x, x p.1 * x p.2 * u₁ x|
  refine int_cb_le _ (M ^ 2) (((by fun_prop : Continuous fun η : Euc n ↦
      Real.exp (-a * ‖η‖ ^ 4)).measurable.mul ((hψ_m.comp continuous_norm.measurable).div
        (by fun_prop))).mul ((cont_poly2 u₁).measurable.pow_const 2)) fun η hη ↦ ?_
  by_cases h0 : ‖η‖ = 0; · simp [h0, sq_nonneg]
  have hp : 0 < ‖η‖ := (norm_nonneg η).lt_of_ne' h0
  have h1 : |-(1 / 2) * ∑ j : Fin n, (∫ x, x j ^ 2 * u₁ x) * η j ^ 2| ≤
      (1 / 2 * ∑ j : Fin n, |∫ x, x j ^ 2 * u₁ x|) * ‖η‖ ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) (by norm_num)
    rw [abs_mul, sq (η j)]; exact mul_le_mul_of_nonneg_left (abs_c2 η j j) (abs_nonneg _)
  have h2 : |∑ p ∈ UP n, (∫ x, x p.1 * x p.2 * u₁ x) * η p.1 * η p.2| ≤
      (∑ p ∈ UP n, |∫ x, x p.1 * x p.2 * u₁ x|) * ‖η‖ ^ 2 := by
    rw [Finset.sum_mul]; refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [mul_assoc, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_c2 η p.1 p.2) (abs_nonneg _)
  have hbd := pow_le_pow_left₀ (abs_nonneg (poly2 u₁ η)) ((abs_sub _ _).trans ((add_le_add h1
    h2).trans_eq (show _ = M * ‖η‖ ^ 2 by dsimp only [M]; ring))) 2
  rw [sq_abs] at hbd
  have hQ2 : poly2 u₁ η ^ 2 / ‖η‖ ^ 2 ≤ M ^ 2 := (div_le_iff₀ (sq_pos_of_pos hp)).2 <|
    hbd.trans ((by ring : (M * ‖η‖ ^ 2) ^ 2 = M ^ 2 * ‖η‖ ^ 2 * ‖η‖ ^ 2).trans_le
      ((mul_le_mul_of_nonneg_left ((sq_le_one_iff₀ hp.le).2 (mem_closedBall_zero_iff.1 hη))
        (by positivity)).trans_eq (mul_one _)))
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ‖η‖),
    abs_of_nonneg (sq_nonneg (poly2 u₁ η)), show Real.exp (-a * ‖η‖ ^ 4) * (|ψ ‖η‖| / ‖η‖ ^ 2) *
      poly2 u₁ η ^ 2 = (Real.exp (-a * ‖η‖ ^ 4) * |ψ ‖η‖|) * (poly2 u₁ η ^ 2 / ‖η‖ ^ 2) by ring]
  exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (sq_nonneg _)) ((mul_le_of_le_one_left
    (abs_nonneg _) (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha)
      (by positivity)))).trans (hψ_bd _))).trans hQ2
/-- Nonnegativity of `secondOrderMomentQuad` for all $n \ge 1$ and functions $u_0, u_1$. -/
theorem secondOrderMomentQuad_nonneg {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ secondOrderMomentQuad n u₀ u₁ := by
  rw [quad_eq_int_add hn]; exact add_nonneg (mul_nonneg (by norm_num) (setIntegral_nonneg
    measurableSet_closedBall fun _ _ ↦ by positivity)) (mul_nonneg (lowFreqConstC₃_pos hn).le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
/-- Vanishing characterization of `secondOrderMomentQuad`: for $n \ge 1$, the quadratic form
vanishes if and only if all second moments of $u_1$ and all first moments of $u_0$ vanish. -/
theorem secondOrderMomentQuad_eq_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    secondOrderMomentQuad n u₀ u₁ = 0 ↔
      (∀ j k : Fin n, j ≤ k → ∫ x, x j * x k * u₁ x = 0) ∧
        (∀ j : Fin n, ∫ x, x j * u₀ x = 0) := by
  let F : Euc n → ℝ := fun η ↦ wt η * poly2 u₁ η ^ 2
  have hF_nn (η : Euc n) : 0 ≤ F η := by dsimp only [F]; positivity
  rw [quad_eq_int_add hn]; constructor
  · intro h0
    have hI_nn : 0 ≤ ∫ η in CBall n, F η :=
      setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ hF_nn _
    have hC₃ := lowFreqConstC₃_pos hn
    have hsum_nn : 0 ≤ ∑ j : Fin n, (∫ x, x j * u₀ x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change (1 / 8) * (∫ η in CBall n, F η) +
      lowFreqConstC₃ n * ∑ j : Fin n, (∫ x, x j * u₀ x) ^ 2 = 0 at h0
    have hu₀_z (j : Fin n) : ∫ x, x j * u₀ x = 0 := sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1
        (by nlinarith : ∑ i : Fin n, (∫ x, x i * u₀ x) ^ 2 = 0) j (Finset.mem_univ j))
    have hQ0 (η₀ : Euc n) (hp : 0 < ‖η₀‖) (hlt : ‖η₀‖ < 1) : poly2 u₁ η₀ = 0 := by
      by_contra hne
      have hFi : IntegrableOn F (CBall n) volume := by
        simpa only [neg_one_mul, one_div] using ((int_exp_poly2_sq u₁ zero_le_one (fun _ ↦ 1)
          measurable_const (fun _ ↦ by norm_num)).congr_fun (fun η _ ↦ by simp [F])
          measurableSet_closedBall)
      have hcF : ContinuousAt F η₀ := (show F = fun η ↦ (poly2 u₁ η ^ 2 / ‖η‖ ^ 2) *
        Real.exp (-‖η‖ ^ 4) from funext fun _ ↦ by dsimp only [F]; ring) ▸
          contAt_div2 ((cont_poly2 u₁).pow 2) hp
      have hpos := int_cb_pos hFi hF_nn hlt hcF (mul_pos (mul_pos (Real.exp_pos _)
        (div_pos zero_lt_one (sq_pos_of_pos hp))) (sq_pos_of_ne_zero hne))
      linarith [mul_nonneg hC₃.le hsum_nn]
    have hdiag (j : Fin n) : ∫ x, x j ^ 2 * u₁ x = 0 := by
      let η₀ : Euc n := (1 / 2 : ℝ) • EuclideanSpace.single j 1
      have hval := hQ0 η₀ (by simp [η₀, norm_smul]) (by simp [η₀, norm_smul]; norm_num)
      dsimp only [poly2] at hval
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [η₀, hm]) (fun hj ↦ absurd
        (Finset.mem_univ j) hj), Finset.sum_eq_zero fun p hp ↦ by
          by_cases h1 : p.1 = j
          · simp [η₀, h1 ▸ (Finset.mem_filter.1 hp).2.ne.symm]
          · simp [η₀, h1]] at hval
      simp [η₀] at hval; linarith
    refine ⟨fun j k hjk ↦ ?_, hu₀_z⟩
    rcases eq_or_lt_of_le hjk with rfl | hlt; · simpa only [sq] using hdiag j
    let η₀ : Euc n := (1 / 3 : ℝ) • (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)
    obtain ⟨h1, h2, hvj, hvk⟩ := pt3 hlt.ne
    have hval := hQ0 η₀ h1 h2; dsimp only [poly2] at hval
    simp only [hdiag, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub, neg_eq_zero] at hval
    have hmem : (j, k) ∈ UP n := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    rw [Finset.sum_eq_single (j, k) (fun p hp hp_ne ↦ by
        rcases up_disj (Finset.mem_filter.1 hp).2 hlt hp_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [η₀, h1, h2]) (fun hm ↦ absurd hmem hm), hvj, hvk] at hval
    linarith
  · rintro ⟨hu₁_z, hu₀_z⟩
    have hQ0 (η : Euc n) : poly2 u₁ η = 0 := by
      dsimp only [poly2]; rw [Finset.sum_eq_zero fun j _ ↦ by
        rw [show ∫ x, x j ^ 2 * u₁ x = 0 by simpa only [sq] using hu₁_z j j le_rfl, zero_mul],
        Finset.sum_eq_zero fun p hp ↦ by
          rw [hu₁_z p.1 p.2 (Finset.mem_filter.1 hp).2.le, zero_mul, zero_mul]]; ring
    simp only [hQ0, hu₀_z, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      integral_zero, Finset.sum_const_zero, add_zero]

/-- Explicit Fourier-normalized expansion of $A_1^1(t, \xi) + A_0^0(t, \xi)$ when
$u_1 \in L^{1,1}(\mathbb{R}^n)$. -/
theorem lowFreqProfileA₁_one_add_lowFreqProfileA₀_zero_eq {n : ℕ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : MemL1Weighted n 1 u₁) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileA₁ 1 u₁ t ξ + lowFreqProfileA₀ 0 u₀ t ξ =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) -
        Complex.I * ∑ j : Fin n, (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, x j * u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) +
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₀ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) := by
  rw [lowFreqProfileA₁_succ, lowFreqProfileA₁_zero_eq, lowFreqProfileA₀_zero_deg,
    lowFreqProfileB₀_zero_eq, lowFreqProfileB₁_def, show (1 : ℕ) / 3 = 0 by decide,
    Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero, lowFreqTerm₁_zero, momentPoly_one_deg hu₁ ξ,
    Complex.real_smul]
  simp only [Finset.mul_sum, Complex.ofReal_mul]; congr 1
  · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

private lemma gamma_two_cond {n : ℕ} (hn : 1 ≤ n) :
    (n = 1 ∧ 1 / 2 < (2 : ℝ)) ∨ (n = 2 ∧ 0 < (2 : ℝ)) ∨ (3 ≤ n ∧ 0 ≤ (2 : ℝ)) := by
  rcases Nat.lt_trichotomy n 2 with h | rfl | h <;> [exact .inl ⟨by omega, by norm_num⟩;
    exact .inr (.inl ⟨rfl, by norm_num⟩); exact .inr (.inr ⟨h, by norm_num⟩)]
private lemma meas_mp {n : ℕ} (k : ℕ) {u : Euc n → ℝ} (hu : MemL1Weighted n (k : ℝ) u) :
    Measurable (momentPoly n k u) := by
  rw [show momentPoly n k u = fun ξ ↦ (cPi n : ℂ) * momentPolyRaw n k u ξ from funext fun ξ ↦ by
      rw [momentPoly_eq_smul_momentPolyRaw hu ξ, Complex.real_smul],
    funext (momentPolyRaw_def n k u)]
  exact (continuous_const.mul (continuous_finsetSum _ fun α _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun j _ ↦ (continuous_const.mul (Complex.continuous_ofReal.comp
      (cc j))).pow (α j)))).measurable
private lemma meas_B0 {n : ℕ} (k : ℕ) (hk : k ≤ 2) {u : Euc n → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ) : Measurable (lowFreqProfileB₀ k u t) := by
  rw [show lowFreqProfileB₀ k u t = fun ξ ↦ ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      Real.cos (t * ‖ξ‖) : ℝ) : ℂ) * momentPoly n k u ξ from funext fun ξ ↦ by
    rw [lowFreqProfileB₀_def, show k / 3 = 0 by omega, Finset.sum_range_one, Nat.mul_zero,
      Nat.sub_zero, lowFreqTerm₀_zero]]
  exact (by fun_prop : Continuous fun ξ : Euc n ↦ ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
    Real.cos (t * ‖ξ‖) : ℝ) : ℂ)).measurable.mul (meas_mp k hu)
private lemma meas_B1 {n : ℕ} (k : ℕ) (hk : k ≤ 2) {u : Euc n → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ) : Measurable (lowFreqProfileB₁ k u t) := by
  rw [show lowFreqProfileB₁ k u t = fun ξ ↦ ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) * momentPoly n k u ξ from funext fun ξ ↦ by
    rw [lowFreqProfileB₁_def, show k / 3 = 0 by omega, Finset.sum_range_one, Nat.mul_zero,
      Nat.sub_zero, lowFreqTerm₁_zero]]
  exact (Complex.continuous_ofReal.measurable.comp ((by fun_prop : Continuous fun ξ : Euc n ↦
    Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4)).measurable.mul ((by fun_prop : Continuous fun ξ : Euc n ↦
      Real.sin (t * ‖ξ‖)).measurable.div (by fun_prop)))).mul (meas_mp k hu)
private lemma meas_bF {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {w : Euc n → ℝ} (hw : MemL1Weighted n γ w) :
    Measurable (bF w) := by
  rw [show bF w = fun ξ ↦ (cPi n : ℂ) * (𝓕 (fun x ↦ (w x : ℂ)) ((2 * Real.pi)⁻¹ • ξ)) from
    funext fun ξ ↦ by rw [bF, bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin,
      Complex.real_smul]]
  exact (continuous_const.mul ((Complex.ofRealCLM.integrable_comp (hw.integrable hγ)
    ).continuous_fourier.comp ((continuous_const (y := (2 * Real.pi)⁻¹)).smul
      continuous_id))).measurable
private lemma mlp {n : ℕ} {f : Euc n → ℂ} (hm : Measurable f)
    (hi : IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) (CBall n) volume) : MemLp f 2 (μB n) :=
  (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hi
private lemma sq_toLp {n : ℕ} {g : Euc n → ℂ} (hg : MemLp g 2 (μB n)) : l2n g = ‖hg.toLp g‖ := by
  rw [l2n, ← MemLp.norm_toLp_sq hg, Real.sqrt_sq (norm_nonneg _)]
private lemma memLp_cb_add {n : ℕ} {f₁ f₂ : Euc n → ℂ} (h1 : MemLp f₁ 2 (μB n))
    (h2 : MemLp f₂ 2 (μB n)) :
    MemLp (fun ξ ↦ f₁ ξ + f₂ ξ) 2 (μB n) ∧ l2n (fun ξ ↦ f₁ ξ + f₂ ξ) ≤ l2n f₁ + l2n f₂ := by
  have hm : MemLp (fun ξ ↦ f₁ ξ + f₂ ξ) 2 (μB n) := h1.add h2
  have htoLp : hm.toLp (fun ξ ↦ f₁ ξ + f₂ ξ) = h1.toLp f₁ + h2.toLp f₂ := by
    ext1; filter_upwards [hm.coeFn_toLp, Lp.coeFn_add (h1.toLp f₁) (h2.toLp f₂),
      h1.coeFn_toLp, h2.coeFn_toLp] with ξ ha hb hc hd; rw [ha, hb, Pi.add_apply, hc, hd]
  refine ⟨hm, ?_⟩; rw [sq_toLp hm, htoLp]; exact (norm_add_le _ _).trans_eq (by rw [sq_toLp h1,
    sq_toLp h2])
private lemma l2_sw {n : ℕ} (f m r : Euc n → ℂ) (hm : MemLp m 2 (μB n)) (hr : MemLp r 2 (μB n))
    (hae : f =ᵐ[μB n] fun ξ ↦ m ξ + r ξ) : IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) (CBall n) volume ∧
      l2n m - l2n r ≤ l2n f ∧ l2n f ≤ l2n m + l2n r := by
  have hf : MemLp f 2 (μB n) := (hm.add hr).ae_eq hae.symm
  have htoLp : hf.toLp f = hm.toLp m + hr.toLp r := by
    ext1; filter_upwards [hf.coeFn_toLp, hae, Lp.coeFn_add (hm.toLp m) (hr.toLp r),
      hm.coeFn_toLp, hr.coeFn_toLp] with ξ h1 h2 h3 h4 h5; rw [h1, h2, h3, Pi.add_apply, h4, h5]
  rw [sq_toLp hm, sq_toLp hr, sq_toLp hf]
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf, ?_,
    htoLp ▸ norm_add_le _ _⟩
  have htri := norm_add_le (hf.toLp f) (-hr.toLp r)
  rw [show hf.toLp f + -hr.toLp r = hm.toLp m by rw [htoLp, add_neg_cancel_right],
    norm_neg] at htri; linarith
private def rem2 {n : ℕ} (u₀ u₁ : Euc n → ℝ) (t : ℝ) (ξ : Euc n) : ℂ :=
  (((waveKernel₁ t ξ : ℂ) * bF u₁ ξ - lowFreqProfileA₁ 2 u₁ t ξ) +
    ((waveKernel₀ t ξ : ℂ) * bF u₀ ξ - lowFreqProfileA₀ 1 u₀ t ξ)) +
    ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) * bF u₀ ξ
private lemma sec_decomp {n : ℕ} (hn : 1 ≤ n) {u₀ u₁ : L2Euc n} {u : ℝ → L2Euc n}
    (hu₀_sob : MemSobolevPaper n 1 u₀) (hu₀ : MemL1Weighted n 1 (⇑u₀))
    (hu₁ : MemL1Weighted n 2 (⇑u₁)) (hu : IsDampedWaveSolution n u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (lowFreqProfileB₁ 2 (⇑u₁) t) 2 (μB n) ∧ MemLp (lowFreqProfileB₀ 1 (⇑u₀) t) 2 (μB n) ∧
    MemLp (rem2 (⇑u₀) (⇑u₁) t) 2 (μB n) ∧
    l2n (rem2 (⇑u₀) (⇑u₁) t) ≤
      l2n (fun ξ ↦ (waveKernel₁ t ξ : ℂ) * bF (⇑u₁) ξ - lowFreqProfileA₁ 2 (⇑u₁) t ξ) +
      l2n (fun ξ ↦ (waveKernel₀ t ξ : ℂ) * bF (⇑u₀) ξ - lowFreqProfileA₀ 1 (⇑u₀) t ξ) +
      l2n (fun ξ ↦ ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) * bF (⇑u₀) ξ) ∧
    ((fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ -
        lowFreqProfileA₀ 0 (⇑u₀) t ξ) =ᵐ[μB n] fun ξ ↦
      (lowFreqProfileB₁ 2 (⇑u₁) t ξ + lowFreqProfileB₀ 1 (⇑u₀) t ξ) + rem2 (⇑u₀) (⇑u₁) t ξ) := by
  obtain ⟨_, _, hB1⟩ := l2_closedBall_lowFreqProfileB₁_le hn (k := 2) (by decide)
  obtain ⟨_, _, hB0⟩ := l2_closedBall_lowFreqProfileB₀_le hn 1
  obtain ⟨_, _, hE₀⟩ :=
    l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le hn (γ := 1) zero_le_one
  obtain ⟨_, _, hE₁⟩ :=
    l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le hn (gamma_two_cond hn)
  obtain ⟨_, _, hQ_bd⟩ := l2_closedBall_quartic_waveKernel₁_bochnerFourier_le hn
  obtain ⟨hiE₀, _⟩ := hE₀ (⇑u₀) hu₀ t ht; simp only [Nat.floor_one] at hiE₀
  obtain ⟨hiE₁, _⟩ := hE₁ (⇑u₁) hu₁ t ht; rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num] at hiE₁
  obtain ⟨hq_i, _⟩ := hQ_bd (⇑u₀) (hu₀.mono zero_le_one) t ht
  have hc0 : Measurable (fun ξ : Euc n ↦ (waveKernel₀ t ξ : ℂ)) := (Complex.continuous_ofReal.comp
    ((continuous_waveKernel₀ (n := n)).comp (continuous_const.prodMk continuous_id))).measurable
  have hc1 : Measurable (fun ξ : Euc n ↦ (waveKernel₁ t ξ : ℂ)) := (Complex.continuous_ofReal.comp
    ((continuous_waveKernel₁ (n := n)).comp (continuous_const.prodMk continuous_id))).measurable
  have hmE₀ : Measurable (fun ξ ↦ (waveKernel₀ t ξ : ℂ) * bF (⇑u₀) ξ -
      lowFreqProfileA₀ 1 (⇑u₀) t ξ) := by
    simp only [lowFreqProfileA₀_succ, lowFreqProfileA₀_zero_deg]
    exact (hc0.mul (meas_bF zero_le_one hu₀)).sub ((meas_B0 0 (by decide) (hu₀.mono (by norm_num))
      t).add (meas_B0 1 (by decide) (hu₀.mono (by norm_num)) t))
  have hmE₁ : Measurable (fun ξ ↦ (waveKernel₁ t ξ : ℂ) * bF (⇑u₁) ξ -
      lowFreqProfileA₁ 2 (⇑u₁) t ξ) := by
    simp only [lowFreqProfileA₁_succ, lowFreqProfileA₁_zero_deg]
    exact (hc1.mul (meas_bF (by norm_num) hu₁)).sub (((meas_B1 0 (by decide) (hu₁.mono
      (by norm_num)) t).add (meas_B1 1 (by decide) (hu₁.mono (by norm_num)) t)).add
      (meas_B1 2 (by decide) (hu₁.mono (by norm_num)) t))
  have hq_m : Measurable (fun ξ : Euc n ↦ ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) *
      bF (⇑u₀) ξ) := (((by fun_prop : Continuous fun ξ : Euc n ↦
    ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ)).measurable).mul hc1).mul (meas_bF zero_le_one hu₀)
  have hr12 := memLp_cb_add (mlp hmE₁ hiE₁) (mlp hmE₀ hiE₀)
  have hr123 := memLp_cb_add hr12.1 (mlp hq_m hq_i)
  refine ⟨mlp (meas_B1 2 (by decide) (hu₁.mono (by norm_num)) t) (hB1 (⇑u₁) (hu₁.mono
      (by norm_num)) t ht).1, mlp (meas_B0 1 (by decide) (hu₀.mono (by norm_num)) t) (hB0 (⇑u₀)
      (hu₀.mono (by norm_num)) t ht).1, hr123.1, hr123.2.trans (add_le_add hr12.2 le_rfl),
    ae_restrict_of_ae ?_⟩
  filter_upwards [bochnerPlancherelReal_ae_of_isDampedWaveSolution hu₀_sob hu ht,
    coeFn_bochnerPlancherelReal_of_memL1Weighted zero_le_one hu₀,
    coeFn_bochnerPlancherelReal_of_memL1Weighted (by norm_num : (0 : ℝ) ≤ 2) hu₁] with ξ hs h0 h1
  dsimp only [rem2]; rw [hs, waveFourierSol_def, h0, h1, lowFreqProfileA₀_succ,
    lowFreqProfileA₁_succ 1]; ring
/-- Uniform second-order low-frequency $L^2(\overline{B}(0, 1))$ upper bound for $n \ge 1$. -/
theorem l2_closedBall_mildSol_sub_secondOrder_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n 1 u₀ → MemL1Weighted n 1 (⇑u₀) → MemL1Weighted n 2 (⇑u₁) →
      IsDampedWaveSolution n u₀ u₁ u → ∀ t ≥ (0 : ℝ), IntegrableOn (fun ξ ↦
        ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ -
          lowFreqProfileA₀ 0 (⇑u₀) t ξ‖ ^ 2) (Metric.closedBall 0 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ -
          lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ‖ ^ 2) ≤
        C * (l1WeightedNorm n 1 (⇑u₀) + l1WeightedNorm n 2 (⇑u₁)) *
          (1 + t) ^ (-(n : ℝ) / 8 - 1 / 4) := by
  obtain ⟨C₁, _, hE₀⟩ :=
    l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le hn (γ := 1) zero_le_one
  obtain ⟨C₂, _, hB₀⟩ := l2_closedBall_lowFreqProfileB₀_le hn 1
  obtain ⟨C₃, hC₃, hQ⟩ := l2_closedBall_quartic_waveKernel₁_bochnerFourier_le hn
  obtain ⟨C₄, _, hE₁⟩ :=
    l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le hn (gamma_two_cond hn)
  obtain ⟨C₅, _, hB₁⟩ := l2_closedBall_lowFreqProfileB₁_le hn (k := 2) (by decide)
  refine ⟨max (C₁ + C₂ + C₃) (C₄ + C₅), lt_of_lt_of_le (by positivity : 0 < C₁ + C₂ + C₃)
    (le_max_left _ _), fun u₀ u₁ u hu₀_sob hu₀ hu₁ hu t ht ↦ ?_⟩
  obtain ⟨hmB₁, hmB₀, hm_rem, hrem_tri, hae⟩ := sec_decomp hn hu₀_sob hu₀ hu₁ hu ht
  have hp1 := (hE₀ (⇑u₀) hu₀ t ht).2; simp only [Nat.floor_one] at hp1
  have hp2 := (hB₀ (⇑u₀) (hu₀.mono (by norm_num)) t ht).2; simp only [Nat.cast_one] at hp2
  have hp3 := (hQ (⇑u₀) (hu₀.mono zero_le_one) t ht).2
  have hp4 := (hE₁ (⇑u₁) hu₁ t ht).2; rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num,
    show -(n : ℝ) / 8 + 1 / 4 - 2 / 4 = -(n : ℝ) / 8 - 1 / 4 by ring] at hp4
  have hp5 := (hB₁ (⇑u₁) (hu₁.mono (by norm_num)) t ht).2
  rw [Nat.cast_ofNat, show -(n : ℝ) / 8 + 1 / 4 - 2 / 4 = -(n : ℝ) / 8 - 1 / 4 by ring] at hp5
  have h12 := memLp_cb_add hmB₁ hmB₀; obtain ⟨hint, _, hup⟩ := l2_sw _ _ _ h12.1 hm_rem hae
  refine ⟨hint, (hup.trans (add_le_add (h12.2.trans (add_le_add hp5 hp2))
    (hrem_tri.trans (add_le_add (add_le_add hp4 hp1) hp3)))).trans ?_⟩
  have h1_nn := l1WeightedNorm_nonneg n 1 (⇑u₀); have h2_nn := l1WeightedNorm_nonneg n 2 (⇑u₁)
  have ht_pos : 0 ≤ (1 + t) ^ (-(n : ℝ) / 8 - 1 / 4) := Real.rpow_nonneg (by linarith) _
  have hq_le := mul_le_mul (mul_le_mul_of_nonneg_left (l1WeightedNorm_mono zero_le_one hu₀)
    hC₃.le) (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + t)
      (by linarith : -(n : ℝ) / 8 - 3 / 4 ≤ -(n : ℝ) / 8 - 1 / 4))
    (Real.rpow_nonneg (by linarith) _) (mul_nonneg hC₃.le h1_nn)
  nlinarith [le_max_left (C₁ + C₂ + C₃) (C₄ + C₅), le_max_right (C₁ + C₂ + C₃) (C₄ + C₅),
    mul_nonneg h1_nn ht_pos, mul_nonneg h2_nn ht_pos]
private lemma polar_poly2_sq {n : ℕ} (hn : 1 ≤ n) (u₁ : Euc n → ℝ) (ψ : ℝ → ℝ)
    (hψ_m : Measurable ψ) (hψ_bd : ∀ r, |ψ r| ≤ 1) :
    (volume : Measure (Euc n)).toSphere.real Set.univ *
        (∫ η in CBall n, Real.exp (-‖η‖ ^ 4) * (ψ ‖η‖ / ‖η‖ ^ 2) * poly2 u₁ η ^ 2) =
      (∫ θ : Metric.sphere (0 : Euc n) 1, poly2 u₁ θ ^ 2 ∂(volume : Measure (Euc n)).toSphere) *
        ∫ η in CBall n, ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4) * ψ ‖η‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hae : CBall n =ᵐ[volume] Metric.ball (0 : Euc n) 1 := (ae_eq_of_subset_of_measure_ge
    ball_subset_closedBall (Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : Euc n) 1).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have hFi : IntegrableOn (fun η : Euc n ↦ Real.exp (-‖η‖ ^ 4) * (ψ ‖η‖ / ‖η‖ ^ 2) *
      poly2 u₁ η ^ 2) (CBall n) volume := by
    simpa only [neg_one_mul] using int_exp_poly2_sq u₁ zero_le_one ψ hψ_m hψ_bd
  have hslice (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) : s ^ (n - 1) • (∫ θ : Metric.sphere
      (0 : Euc n) 1, (Real.exp (-‖s • (θ : Euc n)‖ ^ 4) * (ψ ‖s • (θ : Euc n)‖ /
        ‖s • (θ : Euc n)‖ ^ 2) * poly2 u₁ (s • (θ : Euc n)) ^ 2)
      ∂(volume : Measure (Euc n)).toSphere) = (∫ θ : Metric.sphere (0 : Euc n) 1,
        poly2 u₁ θ ^ 2 ∂(volume : Measure (Euc n)).toSphere) *
        (s ^ (n - 1) * (s ^ 2 * Real.exp (-s ^ 4) * ψ s)) := by
    have hpt (θ : Metric.sphere (0 : Euc n) 1) : Real.exp (-‖s • (θ : Euc n)‖ ^ 4) *
        (ψ ‖s • (θ : Euc n)‖ / ‖s • (θ : Euc n)‖ ^ 2) * poly2 u₁ (s • (θ : Euc n)) ^ 2 =
        (s ^ 2 * Real.exp (-s ^ 4) * ψ s) * poly2 u₁ θ ^ 2 := by
      rw [show ‖s • (θ : Euc n)‖ = s by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le],
        poly2_smul u₁ s θ]; field_simp [hs.1.ne']
    simp_rw [hpt, integral_const_mul, smul_eq_mul]; ring
  conv_lhs => rw [Measure.restrict_congr_set hae, TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    ((integrableOn_congr_set_ae hae).1 hFi), finrank_euclideanSpace_fin,
    setIntegral_congr_fun measurableSet_Ioo hslice, integral_const_mul]
  rw [setIntegral_closedBall_radial hn 1 (fun s ↦ s ^ 2 * Real.exp (-s ^ 4) * ψ s)]; ring
private lemma rescale2_cb {n : ℕ} {t : ℝ} (ht1 : 1 ≤ t) {G H : Euc n → ℝ}
    (hGi : IntegrableOn G (CBall n) volume) (hG_nn : ∀ ξ, 0 ≤ G ξ)
    (hsc : ∀ η, G (t ^ (-(1 / 4 : ℝ)) • η) = (t ^ (-(1 / 4 : ℝ))) ^ 2 * H η) :
    (∫ η in CBall n, H η) * t ^ (-(n : ℝ) / 4 - 1 / 2) ≤ ∫ ξ in CBall n, G ξ := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  let R := t ^ (-(1 / 4 : ℝ)); have hR_pos : 0 < R := Real.rpow_pos_of_pos ht_pos _
  have h1 := congrArg (R ^ n * ·)
    (Measure.setIntegral_comp_smul_of_pos volume G (CBall n) hR_pos)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n hR_pos.ne'), one_mul] at h1
  have hRn : R ^ n * R ^ 2 = t ^ (-(n : ℝ) / 4 - 1 / 2) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_natCast R 2, ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]; congr 1; push_cast; ring
  have hsub : (∫ η in CBall n, H η) * (R ^ n * R ^ 2) = R ^ n * ∫ η in CBall n, G (R • η) := by
    simp_rw [show ∀ η, G (R • η) = R ^ 2 * H η from hsc, integral_const_mul]; ring
  have hR_sub : R • CBall n ⊆ CBall n := by
    rintro _ ⟨η, hη, rfl⟩; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR_pos.le]
    exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num))
      (mem_closedBall_zero_iff.1 hη) (norm_nonneg η) zero_le_one).trans_eq (one_mul 1)
  rw [← hRn, hsub, h1]; exact setIntegral_mono_set hGi (.of_forall hG_nn) hR_sub.eventuallySubset
private lemma ev_B12_B01_sq_ge {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ t : ℝ in atTop, ∀ (u₀ u₁ : Euc n → ℝ), MemL1Weighted n 1 u₀ → MemL1Weighted n 2 u₁ →
      2 * cPi n ^ 2 * secondOrderMomentQuad n u₀ u₁ * t ^ (-(n : ℝ) / 4 - 1 / 2) ≤
        ∫ ξ in CBall n, ‖lowFreqProfileB₁ 2 u₁ t ξ + lowFreqProfileB₀ 1 u₀ t ξ‖ ^ 2 := by
  have hI₂_pos : 0 < ∫ η in CBall n, ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4) :=
    pos_of_mul_pos_right (lowFreqConstC₃_def n ▸ lowFreqConstC₃_pos hn) (by positivity)
  have hω_pos := toSphere_real_univ_pos hn; have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually
      (eventually_integral_closedBall_radial_mul_sin_sq_ge hn (fun r ↦ r ^ 2 * Real.exp (-r ^ 4))
        hI₂_pos), (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually
      (eventually_integral_closedBall_radial_mul_cos_sq_ge hn (fun r ↦ r ^ 2 * Real.exp (-r ^ 4))
        hI₂_pos)] with t ht1 hsin_lb hcos_lb u₀ u₁ hu₀ hu₁
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  let R := t ^ (-(1 / 4 : ℝ)); have hR_pos : 0 < R := Real.rpow_pos_of_pos ht_pos _
  have hR4 : t * R ^ 4 = 1 := by
    rw [show R ^ 4 = t ^ (-1 : ℝ) by
      rw [← Real.rpow_natCast R 4, ← Real.rpow_mul ht_pos.le]; norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ ht_pos.ne']
  have htR : t * R = t ^ (3 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one t]; rw [← Real.rpow_add ht_pos]; norm_num
  have hpt (ξ : Euc n) : ‖lowFreqProfileB₁ 2 u₁ t ξ + lowFreqProfileB₀ 1 u₀ t ξ‖ ^ 2 =
      cPi n ^ 2 * (Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) *
          poly2 u₁ ξ ^ 2 + Real.exp (-t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) ^ 2 *
          (∑ j : Fin n, (∫ x, x j * u₀ x) * ξ j) ^ 2) := by
    have hB1 : lowFreqProfileB₁ 2 u₁ t ξ = ((cPi n * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
        (Real.sin (t * ‖ξ‖) / ‖ξ‖) * poly2 u₁ ξ : ℝ) : ℂ) := by
      rw [lowFreqProfileB₁_def, show (2 : ℕ) / 3 = 0 by decide, Finset.sum_range_one,
        Nat.mul_zero, Nat.sub_zero, lowFreqTerm₁_zero, momentPoly_two_deg hu₁ ξ]
      have hsum : ∑ p ∈ UP n, ((∫ x, x p.1 * x p.2 * u₁ x : ℝ) : ℂ) * ((ξ p.1 : ℂ) * ξ p.2) =
          ∑ j : Fin n, ∑ k ∈ Finset.Ioi j, ((∫ x, x j * x k * u₁ x : ℝ) : ℂ) *
            ((ξ j : ℂ) * ξ k) := by
        rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter]; congr 1; ext k; simp
      rw [← hsum, Complex.real_smul]; dsimp only [poly2, cPi]; push_cast; simp only [mul_assoc]
      ring
    have hB0 : lowFreqProfileB₀ 1 u₀ t ξ = -Complex.I * ((cPi n * Real.exp (-(1 / 2) * t *
        ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) * ∑ j : Fin n, (∫ x, x j * u₀ x) * ξ j : ℝ) : ℂ) := by
      rw [lowFreqProfileB₀_def, show (1 : ℕ) / 3 = 0 by decide, Finset.sum_range_one,
        Nat.mul_zero, Nat.sub_zero, lowFreqTerm₀_zero, momentPoly_one_deg hu₀ ξ,
        Complex.real_smul]; dsimp only [cPi]; push_cast; ring
    have hexp : Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) ^ 2 = Real.exp (-t * ‖ξ‖ ^ 4) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hB1, hB0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [← hexp, ← div_pow]; ring
  let G₁ : Euc n → ℝ := fun ξ ↦ Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2) *
    poly2 u₁ ξ ^ 2
  let g₀ : ℝ → ℝ := fun r ↦ Real.exp (-t * r ^ 4) * Real.cos (t * r) ^ 2
  let a : Fin n → ℝ := fun j ↦ ∫ x, x j * u₀ x
  let G₀ : Euc n → ℝ := fun ξ ↦ g₀ ‖ξ‖ * (∑ j : Fin n, a j * ξ j) ^ 2
  have hG₁i : IntegrableOn G₁ (CBall n) volume := int_exp_poly2_sq u₁ ht_pos.le
    (fun r ↦ Real.sin (t * r) ^ 2) (by fun_prop)
    (fun r ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _)
  have hg₀i : IntegrableOn (fun ξ : Euc n ↦ ‖ξ‖ ^ 2 * |g₀ ‖ξ‖|) (CBall n) volume :=
    int_cb_le _ 1 (by fun_prop) fun ξ hξ ↦ by
      dsimp only [g₀]; rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_abs,
        abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg ξ)
        (mem_closedBall_zero_iff.1 hξ))).trans ((mul_le_of_le_one_left (sq_nonneg _)
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (by positivity)))).trans (Real.cos_sq_le_one _))
  have hG₀_pair : IntegrableOn G₀ (CBall n) volume ∧ ∫ ξ in CBall n, G₀ ξ =
      (n : ℝ)⁻¹ * (∑ j : Fin n, a j ^ 2) * ∫ ξ in CBall n, ‖ξ‖ ^ 2 * g₀ ‖ξ‖ := by
    have hp (j k : Fin n) : IntegrableOn (fun ξ : Euc n ↦ a j * a k * (ξ j * ξ k * g₀ ‖ξ‖))
        (CBall n) volume := (hg₀i.const_mul |a j * a k|).mono' ((measurable_const.mul
      (((cc j).mul (cc k)).measurable.mul ((by fun_prop : Continuous g₀).measurable.comp
        continuous_norm.measurable))).aestronglyMeasurable) (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul (ξ j * ξ k)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_c2 ξ j k)
        (abs_nonneg _)) (abs_nonneg _))
    have heq : G₀ = fun ξ ↦ ∑ j : Fin n, ∑ k : Fin n, a j * a k * (ξ j * ξ k * g₀ ‖ξ‖) := by
      ext ξ; dsimp only [G₀]; simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        by ring
    refine ⟨heq ▸ integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hp j k, ?_⟩
    rw [heq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hp j k]
    have hrow (j : Fin n) : (∫ ξ in CBall n, ∑ k : Fin n, a j * a k * (ξ j * ξ k * g₀ ‖ξ‖)) =
        a j ^ 2 * ((n : ℝ)⁻¹ * ∫ ξ in CBall n, ‖ξ‖ ^ 2 * g₀ ‖ξ‖) := by
      rw [integral_finsetSum _ fun k _ ↦ hp j k, Finset.sum_eq_single j]
      · rw [integral_const_mul, show (fun ξ : Euc n ↦ ξ j * ξ j * g₀ ‖ξ‖) = fun ξ ↦ ξ j ^ 2 *
          g₀ ‖ξ‖ from funext fun _ ↦ by ring, integral_closedBall_sq_coord_radial_eq hn j g₀ hg₀i]
        ring
      · intro k _ hkj; rw [integral_const_mul,
          integral_closedBall_coord_mul_coord_radial_eq_zero (Ne.symm hkj) g₀, mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    simp_rw [hrow, ← Finset.sum_mul]; ring
  have hG₁_lb : (1 / 4) * (∫ η in CBall n, wt η * poly2 u₁ η ^ 2) *
      t ^ (-(n : ℝ) / 4 - 1 / 2) ≤ ∫ ξ in CBall n, G₁ ξ := by
    have hpol1 := polar_poly2_sq hn u₁ (fun _ ↦ 1) measurable_const (fun _ ↦ by norm_num)
    have hpolR := polar_poly2_sq hn u₁ (fun r ↦ Real.sin (t ^ (3 / 4 : ℝ) * r) ^ 2)
      (by fun_prop) (fun r ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _)
    simp only [mul_one] at hpol1
    have hosc : (1 / 4) * (∫ η in CBall n, wt η * poly2 u₁ η ^ 2) ≤ ∫ η in CBall n,
        Real.exp (-‖η‖ ^ 4) * (Real.sin (t ^ (3 / 4 : ℝ) * ‖η‖) ^ 2 / ‖η‖ ^ 2) *
          poly2 u₁ η ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hω_pos
      rw [← mul_assoc, mul_comm _ (1 / 4 : ℝ), mul_assoc, hpol1, hpolR, ← mul_assoc]
      exact (by ring : (1 / 4 : ℝ) * _ * _ = _ * ((1 / 4) * _)).trans_le
        (mul_le_mul_of_nonneg_left hsin_lb (integral_nonneg fun _ ↦ sq_nonneg _))
    refine (mul_le_mul_of_nonneg_right hosc (Real.rpow_nonneg ht_pos.le _)).trans
      (rescale2_cb ht1 hG₁i (fun _ ↦ by positivity) fun η ↦ ?_)
    dsimp only [G₁]; rw [norm_smul, Real.norm_of_nonneg hR_pos.le, poly2_smul, mul_pow,
      show -t * (R ^ 4 * ‖η‖ ^ 4) = -(t * R ^ 4) * ‖η‖ ^ 4 by ring, hR4, neg_one_mul,
      ← mul_assoc t R ‖η‖, htR]
    by_cases h0 : ‖η‖ = 0; · simp [h0]
    · field_simp [hR_pos.ne', h0]; dsimp only [R]
  have hG₀_lb : 2 * lowFreqConstC₃ n * (∑ j : Fin n, a j ^ 2) * t ^ (-(n : ℝ) / 4 - 1 / 2) ≤
      ∫ ξ in CBall n, G₀ ξ := by
    have hH₀_lb : (1 / 4) * (∫ η in CBall n, ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4)) *
        t ^ (-(n : ℝ) / 4 - 1 / 2) ≤ ∫ ξ in CBall n, ‖ξ‖ ^ 2 * g₀ ‖ξ‖ := by
      refine (mul_le_mul_of_nonneg_right hcos_lb (Real.rpow_nonneg ht_pos.le _)).trans
        (rescale2_cb ht1 (hg₀i.congr_fun (fun _ _ ↦ by dsimp only [g₀]; rw [abs_of_nonneg
          (by positivity)]) measurableSet_closedBall) (fun _ ↦ by dsimp only [g₀]; positivity)
          fun η ↦ ?_)
      dsimp only [g₀]; rw [norm_smul, Real.norm_of_nonneg hR_pos.le, mul_pow, mul_pow,
        show -t * (R ^ 4 * ‖η‖ ^ 4) = -(t * R ^ 4) * ‖η‖ ^ 4 by ring, hR4, neg_one_mul,
        ← mul_assoc t R ‖η‖, htR]; ring
    rw [hG₀_pair.2, lowFreqConstC₃_def]
    exact (by field_simp [hn_pos.ne']; ring : 2 * ((1 / (8 * (n : ℝ))) *
        ∫ η in CBall n, ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4)) *
        (∑ j : Fin n, a j ^ 2) * t ^ (-(n : ℝ) / 4 - 1 / 2) =
      (n : ℝ)⁻¹ * (∑ j : Fin n, a j ^ 2) * ((1 / 4) * (∫ η in CBall n, ‖η‖ ^ 2 *
        Real.exp (-‖η‖ ^ 4)) * t ^ (-(n : ℝ) / 4 - 1 / 2))).trans_le
      (mul_le_mul_of_nonneg_left hH₀_lb (mul_nonneg (inv_nonneg.2 hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  simp_rw [hpt]; change _ ≤ ∫ ξ in CBall n, cPi n ^ 2 * (G₁ ξ + G₀ ξ)
  rw [integral_const_mul, integral_add hG₁i hG₀_pair.1, quad_eq_int_add hn]
  exact (by ring : 2 * cPi n ^ 2 * ((1 / 8) * _ + _) * t ^ (-(n : ℝ) / 4 - 1 / 2) =
    cPi n ^ 2 * ((1 / 4) * _ * t ^ (-(n : ℝ) / 4 - 1 / 2) +
      2 * lowFreqConstC₃ n * _ * t ^ (-(n : ℝ) / 4 - 1 / 2))).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add hG₁_lb hG₀_lb) (sq_nonneg (cPi n)))

/-- Strict-headroom second-order low-frequency asymptotic lower bound with prefactor
$(1 + \sqrt{2})/2 \cdot (2\pi)^{-n/2} \sqrt{Q(u_0, u_1)}$ on $\overline{B}(0, 1)$, used for both
Theorem 4.5 and the third theorem of Section 6 after subtracting high-frequency profiles. -/
theorem eventually_strong_lower_l2_closedBall_mildSol_sub_secondOrder {n : ℕ} (hn : 1 ≤ n)
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu₀_sob : MemSobolevPaper n 1 u₀) (hu₀ : MemL1Weighted n 1 (⇑u₀))
    (hu₁ : MemL1Weighted n 2 (⇑u₁)) (hu : IsDampedWaveSolution n u₀ u₁ u) :
    ∀ᶠ t : ℝ in atTop,
      ((1 + Real.sqrt 2) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁)) * t ^ (-(n : ℝ) / 8 - 1 / 4) ≤
        Real.sqrt (∫ ξ in Metric.closedBall 0 1,
          ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ -
            lowFreqProfileA₀ 0 (⇑u₀) t ξ‖ ^ 2) := by
  obtain ⟨C_q, hCq_pos, hQ⟩ := l2_closedBall_quartic_waveKernel₁_bochnerFourier_le hn
  have hlim_E₁ := tendsto_l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁ hn
    (gamma_two_cond hn) hu₁
  rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num,
    show (n : ℝ) / 8 - 1 / 4 + 2 / 4 = (n : ℝ) / 8 + 1 / 4 by ring] at hlim_E₁
  have hlim_E₀ := tendsto_l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀ hn
    zero_le_one hu₀; simp only [Nat.floor_one] at hlim_E₀
  have hlim_Q : Tendsto (fun t : ℝ ↦ t ^ ((n : ℝ) / 8 + 1 / 4) * l2n (fun ξ ↦
      ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) * bF (⇑u₀) ξ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ).const_mul (C_q * l1WeightedNorm n 0 (⇑u₀))) ((eventually_ge_atTop (0 : ℝ)).mono fun t
          ht ↦ mul_nonneg (Real.rpow_nonneg ht _) (Real.sqrt_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have h1t := Real.rpow_le_rpow_of_nonpos ht_pos (by linarith : t ≤ 1 + t)
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : -(n : ℝ) / 8 - 3 / 4 ≤ 0)
    exact (mul_le_mul_of_nonneg_left ((hQ (⇑u₀) (hu₀.mono zero_le_one) t ht_pos.le).2.trans
      (mul_le_mul_of_nonneg_left h1t (mul_nonneg hCq_pos.le (l1WeightedNorm_nonneg n 0 _))))
      (Real.rpow_nonneg ht_pos.le _)).trans_eq (by
        rw [mul_left_comm (t ^ ((n : ℝ) / 8 + 1 / 4)), ← Real.rpow_add ht_pos]; congr 2; ring)
  have hlim_sum := (hlim_E₁.add hlim_E₀).add hlim_Q; rw [add_zero, add_zero] at hlim_sum
  have hc_pi : 0 < cPi n := by positivity
  set M : ℝ := Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁))
  by_cases hM0 : M = 0
  · exact Filter.Eventually.of_forall fun t ↦ by
      rw [hM0, mul_zero, zero_mul]; exact Real.sqrt_nonneg _
  · have hM_pos : 0 < M := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hM0)
    have hrt2 : 0 < (Real.sqrt 2 - 1) / 2 :=
      half_pos (sub_pos.2 (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)))
    filter_upwards [eventually_ge_atTop (1 : ℝ), ev_B12_B01_sq_ge hn,
      hlim_sum.eventually (Iio_mem_nhds (mul_pos hrt2 (mul_pos hc_pi hM_pos)))]
      with t ht1 hB_sq hrem_lt
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    obtain ⟨hmB₁, hmB₀, hm_rem, hrem_tri, hae⟩ := sec_decomp hn hu₀_sob hu₀ hu₁ hu ht_pos.le
    obtain ⟨_, hrev, _⟩ := l2_sw _
      (fun ξ ↦ lowFreqProfileB₁ 2 (⇑u₁) t ξ + lowFreqProfileB₀ 1 (⇑u₀) t ξ) _
      (hmB₁.add hmB₀) hm_rem hae
    have hmul := mul_le_mul_of_nonneg_left hrem_tri
      (Real.rpow_nonneg ht_pos.le ((n : ℝ) / 8 + 1 / 4))
    rw [mul_add, mul_add] at hmul
    have hprod : t ^ (-(n : ℝ) / 8 - 1 / 4) * t ^ ((n : ℝ) / 8 + 1 / 4) = 1 := by
      rw [← Real.rpow_add ht_pos, show -(n : ℝ) / 8 - 1 / 4 + ((n : ℝ) / 8 + 1 / 4) = 0 by ring,
        Real.rpow_zero]
    have hrem_le : l2n (rem2 (⇑u₀) (⇑u₁) t) ≤ ((Real.sqrt 2 - 1) / 2) * (cPi n * M) *
        t ^ (-(n : ℝ) / 8 - 1 / 4) := (by rw [← mul_assoc, hprod, one_mul] : l2n _ =
      t ^ (-(n : ℝ) / 8 - 1 / 4) * (t ^ ((n : ℝ) / 8 + 1 / 4) * l2n _)).trans_le
        ((mul_le_mul_of_nonneg_left (hmul.trans hrem_lt.le)
          (Real.rpow_nonneg ht_pos.le _)).trans_eq (by ring))
    have hlead_sq : (Real.sqrt 2 * (cPi n * M) * t ^ (-(n : ℝ) / 8 - 1 / 4)) ^ 2 ≤
        ∫ ξ in CBall n, ‖lowFreqProfileB₁ 2 (⇑u₁) t ξ + lowFreqProfileB₀ 1 (⇑u₀) t ξ‖ ^ 2 := by
      have htp : (t ^ (-(n : ℝ) / 8 - 1 / 4)) ^ 2 = t ^ (-(n : ℝ) / 4 - 1 / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt (secondOrderMomentQuad_nonneg hn (⇑u₀) (⇑u₁)), htp]
      exact (by ring : 2 * (cPi n ^ 2 * secondOrderMomentQuad n (⇑u₀) (⇑u₁)) *
        t ^ (-(n : ℝ) / 4 - 1 / 2) = 2 * cPi n ^ 2 * secondOrderMomentQuad n (⇑u₀) (⇑u₁) *
          t ^ (-(n : ℝ) / 4 - 1 / 2)).trans_le (hB_sq (⇑u₀) (⇑u₁) hu₀ hu₁)
    have hlead_ge : Real.sqrt 2 * (cPi n * M) * t ^ (-(n : ℝ) / 8 - 1 / 4) ≤
        l2n (fun ξ ↦ lowFreqProfileB₁ 2 (⇑u₁) t ξ + lowFreqProfileB₀ 1 (⇑u₀) t ξ) :=
      (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hc_pi.le hM_pos.le))
        (Real.rpow_nonneg ht_pos.le _))).symm.trans_le (Real.sqrt_le_sqrt hlead_sq)
    change ((1 + Real.sqrt 2) / 2) * cPi n * M * t ^ (-(n : ℝ) / 8 - 1 / 4) ≤ l2n _; linarith

/-- Sharp second-order low-frequency asymptotic upper and explicit lower bounds after subtracting
`lowFreqProfileA₁ 1` and `lowFreqProfileA₀ 0` in all dimensions $n \ge 1$. -/
theorem exists_upper_and_explicit_lower_l2_closedBall_mildSol_sub_secondOrder {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 1 (⇑u₀) → MemL1Weighted n 2 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁)) *
              t ^ (-(n : ℝ) / 8 - 1 / 4) ≤ Real.sqrt (∫ ξ in Metric.closedBall 0 1,
              ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ -
                lowFreqProfileA₀ 0 (⇑u₀) t ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ -
              lowFreqProfileA₁ 1 (⇑u₁) t ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ‖ ^ 2) ≤
            C * (l1WeightedNorm n 1 (⇑u₀) + l1WeightedNorm n 2 (⇑u₁)) *
              t ^ (-(n : ℝ) / 8 - 1 / 4) := by
  obtain ⟨C, hC_pos, hupp⟩ := l2_closedBall_mildSol_sub_secondOrder_le hn
  have h1_le : (1 : ℝ) ≤ (1 + Real.sqrt 2) / 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
    linarith
  refine ⟨C, hC_pos, fun u₀ u₁ u hu₀_sob hu₀ hu₁ hu ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_strong_lower_l2_closedBall_mildSol_sub_secondOrder hn hu₀_sob hu₀ hu₁ hu]
    with t ht hlow
  have hup := (hupp u₀ u₁ u hu₀_sob hu₀ hu₁ hu t (zero_le_one.trans ht)).2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ht)
      (by linarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      (mul_nonneg hC_pos.le (add_nonneg (l1WeightedNorm_nonneg n 1 _)
        (l1WeightedNorm_nonneg n 2 _))))
  have hlow1 : (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁)) *
      t ^ (-(n : ℝ) / 8 - 1 / 4) ≤ ((1 + Real.sqrt 2) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁)) * t ^ (-(n : ℝ) / 8 - 1 / 4) := by
    have hnn : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁)) * t ^ (-(n : ℝ) / 8 - 1 / 4) :=
      by positivity
    exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1_le hnn)).trans_eq (by ring)
  exact ⟨hlow1.trans hlow, hup⟩
/-- Sharp second-order low-frequency asymptotic upper and explicit lower bounds with the full
three-term Fourier profile written out in all dimensions $n \ge 1$. -/
theorem exists_upper_and_explicit_lower_l2_closedBall_mildSol_secondOrder {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 1 (⇑u₀) → MemL1Weighted n 2 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (secondOrderMomentQuad n (⇑u₀) (⇑u₁)) *
              t ^ (-(n : ℝ) / 8 - 1 / 4) ≤ Real.sqrt (∫ ξ in Metric.closedBall 0 1,
              ‖(bochnerPlancherelReal n (u t)) ξ -
                (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
                Complex.I * ∑ j : Fin n,
                  (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, x j * u₁ x : ℝ) : ℂ) *
                    ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
                      (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) -
                (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₀ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ∧
          Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ -
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
              Complex.I * ∑ j : Fin n,
                (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, x j * u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
                    (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) -
              (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₀ x : ℝ) : ℂ) *
                ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
            C * (l1WeightedNorm n 1 (⇑u₀) + l1WeightedNorm n 2 (⇑u₁)) *
              t ^ (-(n : ℝ) / 8 - 1 / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_upper_and_explicit_lower_l2_closedBall_mildSol_sub_secondOrder hn
  refine ⟨C, hC, fun u₀ u₁ u hu₀_sob hu₀ hu₁ hu ↦
    (hbd u₀ u₁ u hu₀_sob hu₀ hu₁ hu).mono fun t ht ↦ ?_⟩
  have hid (ξ : Euc n) : (bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ -
      lowFreqProfileA₀ 0 (⇑u₀) t ξ = (bochnerPlancherelReal n (u t)) ξ -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) +
        Complex.I * ∑ j : Fin n, (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, x j * u₁ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) * ξ j : ℝ) : ℂ) -
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₀ x : ℝ) : ℂ) *
          ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) := by
    rw [sub_sub, lowFreqProfileA₁_one_add_lowFreqProfileA₀_zero_eq (hu₁.mono (by norm_num))]; ring
  simpa only [hid] using ht
private lemma cb_fin1_eq : ∫ η in CBall 1, ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4) =
    2 * ∫ r in Set.Icc (0 : ℝ) 1, r ^ 2 * Real.exp (-r ^ 4) := by
  have hω₁ : (volume : Measure (Euc 1)).toSphere.real Set.univ = 2 := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Nat.cast_one, one_mul,
      Measure.real, InnerProductSpace.volume_ball_of_dim_odd (E := Euc 1) (k := 0)
        (by rw [finrank_euclideanSpace_fin]), finrank_euclideanSpace_fin]
    norm_num [Nat.doubleFactorial]
  have hae : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Icc 0 1 := ae_eq_of_subset_of_measure_ge
    Set.Ioo_subset_Icc_self (by rw [Real.volume_Icc, Real.volume_Ioo])
    measurableSet_Ioo.nullMeasurableSet (by simp [Real.volume_Icc])
  rw [setIntegral_closedBall_radial le_rfl 1 (fun r ↦ r ^ 2 * Real.exp (-r ^ 4)), hω₁,
    Measure.restrict_congr_set hae]; simp only [Nat.sub_self, pow_zero, one_mul]
/-- Explicit $1$-dimensional integral formula for `lowFreqConstC₁ 1`. -/
theorem lowFreqConstC₁_one_eq :
    lowFreqConstC₁ 1 = (1 / 16) * ∫ r in Set.Icc (0 : ℝ) 1, r ^ 2 * Real.exp (-r ^ 4) := by
  have hpt (η : Euc 1) : (η ⟨0, le_refl 1⟩ ^ 4 / ‖η‖ ^ 2) * Real.exp (-‖η‖ ^ 4) =
      ‖η‖ ^ 2 * Real.exp (-‖η‖ ^ 4) := by
    have hnsq : ‖η‖ ^ 2 = η ⟨0, le_refl 1⟩ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; rfl
    rw [show η ⟨0, le_refl 1⟩ ^ 4 = (η ⟨0, le_refl 1⟩ ^ 2) ^ 2 by ring, ← hnsq]
    by_cases h0 : ‖η‖ = 0 <;> [simp [h0]; field_simp [h0]]
  rw [lowFreqConstC₁_def, dite_eq_left_of_eq_true (eq_true (le_refl 1)),
    setIntegral_congr_fun measurableSet_closedBall fun η _ ↦ hpt η, cb_fin1_eq]; ring
/-- Explicit $1$-dimensional integral formula for `lowFreqConstC₃ 1`. -/
theorem lowFreqConstC₃_one_eq :
    lowFreqConstC₃ 1 = (1 / 4) * ∫ r in Set.Icc (0 : ℝ) 1, r ^ 2 * Real.exp (-r ^ 4) := by
  rw [lowFreqConstC₃_def, Nat.cast_one, cb_fin1_eq]; ring
/-- Explicit $1$-dimensional eventual lower bound for the Fourier-normalized second-order leading
profile $B_1^2(t) + B_0^1(t)$ on $\overline{B}(0, 1)$. -/
theorem eventually_l2_closedBall_lowFreqProfileB₁_two_add_B₀_one_sq_ge_fin_one
    (u₀ u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) (hu₀ : MemL1Weighted 1 1 u₀)
    (hu₁ : MemL1Weighted 1 2 u₁) :
    ∀ᶠ t : ℝ in atTop,
      (2 * Real.pi) ^ (-1 : ℝ) *
          (2 * ((1 / 16) * ∫ r in Set.Icc (0 : ℝ) 1, r ^ 2 * Real.exp (-r ^ 4))) *
          ((∫ x, x 0 ^ 2 * u₁ x) ^ 2 + (∫ x, x 0 * u₀ x) ^ 2) * t ^ (-(3 / 4 : ℝ)) ≤
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ‖lowFreqProfileB₁ 2 u₁ t ξ + lowFreqProfileB₀ 1 u₀ t ξ‖ ^ 2 := by
  have hC_nn : 0 ≤ (1 / 16 : ℝ) * ∫ r in Set.Icc (0 : ℝ) 1, r ^ 2 * Real.exp (-r ^ 4) :=
    lowFreqConstC₁_one_eq ▸ (lowFreqConstC₁_pos le_rfl).le
  have hempty : UP 1 = ∅ := by
    ext p; simp only [UP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, Fin.lt_def]; omega
  have hQ_ge : ((1 / 16) * ∫ r in Set.Icc (0 : ℝ) 1, r ^ 2 * Real.exp (-r ^ 4)) *
      ((∫ x, x 0 ^ 2 * u₁ x) ^ 2 + (∫ x, x 0 * u₀ x) ^ 2) ≤ secondOrderMomentQuad 1 u₀ u₁ := by
    rw [secondOrderMomentQuad_def]
    change _ ≤ lowFreqConstC₁ 1 * _ + lowFreqConstC₂ 1 * ∑ p ∈ UP 1, _ +
      2 * lowFreqConstC₂ 1 * ∑ p ∈ UP 1, _ + lowFreqConstC₃ 1 * _
    simp only [hempty, Finset.sum_empty, Fin.sum_univ_one, lowFreqConstC₁_one_eq,
      lowFreqConstC₃_one_eq, mul_zero, add_zero]
    nlinarith [sq_nonneg (∫ x : Euc 1, x 0 * u₀ x), hC_nn]
  filter_upwards [eventually_ge_atTop (0 : ℝ), ev_B12_B01_sq_ge le_rfl] with t ht0 hB
  have h1 := hB u₀ u₁ hu₀ hu₁
  rw [show cPi 1 ^ 2 = (2 * Real.pi) ^ (-1 : ℝ) by
      rw [cPi, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num,
    show -(1 : ℕ) / (4 : ℝ) - 1 / 2 = -(3 / 4 : ℝ) by norm_num] at h1
  exact ((by ring : (2 * Real.pi) ^ (-1 : ℝ) * (2 * _) * _ * t ^ (-(3 / 4 : ℝ)) =
    2 * (2 * Real.pi) ^ (-1 : ℝ) * (_ * _) * t ^ (-(3 / 4 : ℝ))).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_ge (by positivity))
      (Real.rpow_nonneg ht0 _))).trans h1
/-- Explicit $1$-dimensional eventual lower bound for the unnormalized second-order leading
profile $B_{1,\mathrm{raw}}^2(t) + B_{0,\mathrm{raw}}^1(t)$ on $\overline{B}(0, 1)$. -/
theorem eventually_l2_closedBall_lowFreqProfileBRaw₁_two_add_BRaw₀_one_sq_ge_fin_one
    (u₀ u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) (hu₀ : MemL1Weighted 1 1 u₀)
    (hu₁ : MemL1Weighted 1 2 u₁) :
    ∀ᶠ t : ℝ in atTop,
      2 * ((1 / 16) * ∫ r in Set.Icc (0 : ℝ) 1, r ^ 2 * Real.exp (-r ^ 4)) *
          ((∫ x, x 0 ^ 2 * u₁ x) ^ 2 + (∫ x, x 0 * u₀ x) ^ 2) * t ^ (-(3 / 4 : ℝ)) ≤
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ‖lowFreqProfileBRaw₁ 2 u₁ t ξ + lowFreqProfileBRaw₀ 1 u₀ t ξ‖ ^ 2 := by
  have hpi_pos : 0 < (2 * Real.pi) ^ (-1 : ℝ) := by positivity
  filter_upwards [eventually_l2_closedBall_lowFreqProfileB₁_two_add_B₀_one_sq_ge_fin_one u₀ u₁ hu₀
    hu₁] with t ht
  have hpt (ξ : Euc 1) : ‖lowFreqProfileB₁ 2 u₁ t ξ + lowFreqProfileB₀ 1 u₀ t ξ‖ ^ 2 =
      (2 * Real.pi) ^ (-1 : ℝ) *
        ‖lowFreqProfileBRaw₁ 2 u₁ t ξ + lowFreqProfileBRaw₀ 1 u₀ t ξ‖ ^ 2 := by
    rw [lowFreqProfileB₁_eq_smul_raw (by simpa using hu₁),
      lowFreqProfileB₀_eq_smul_raw (by simpa using hu₀), ← smul_add, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow,
      show ((2 * Real.pi) ^ (-(1 : ℕ) / (2 : ℝ))) ^ 2 = (2 * Real.pi) ^ (-1 : ℝ) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num]
  simp_rw [hpt] at ht; rw [integral_const_mul] at ht
  exact le_of_mul_le_mul_left (ht.trans_eq' (by ring)) hpi_pos
end Papers.arxiv_1907_09299
