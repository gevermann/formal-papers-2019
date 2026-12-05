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

public import PaperLib.Analysis.Fourier.MomentRemainder
public import Papers.arxiv_1907_09299.Spaces

/-!
# Fourier Moment Polynomials and Remainder Estimates

Normalized and unnormalized homogeneous degree-$k$ Fourier moment polynomials (`momentPoly` and
`momentPolyRaw`) for real-valued weighted-$L^1$ functions on $\mathbb{R}^n$, degree-$0$, $1$,
$2$ explicit coordinate formulas, weighted-$L^1$ bounds, and the pointwise Fourier–Taylor
remainder bound of `main.tex` (`arXiv:1907.09299`).

## Main declarations

* `Papers.arxiv_1907_09299.momentPoly`, `Papers.arxiv_1907_09299.momentPolyRaw`:
  normalized and literal source-line-393 moment polynomials and their exact $(2\pi)^{-n/2}$
  scaling relation `momentPoly_eq_smul_momentPolyRaw`.
* `momentPoly_eq_sum`, `momentPoly_zero_deg`, `momentPoly_one_deg`, `momentPoly_two_deg`,
  `momentPolyRaw_zero_deg`, `momentPolyRaw_one_deg`, `momentPolyRaw_two_deg`: explicit
  low-degree moment formulas.
* `norm_momentPoly_le`, `norm_momentPolyRaw_le`, `sum_momentPoly_eq_bochnerFourierTaylorPoly`,
  `norm_bochnerFourier_sub_sum_momentPoly_le`: moment bounds and pointwise Fourier–Taylor
  remainder bound (`(7.3)`).

## Source correspondence & formalization notes

* `main.tex` (`arXiv:1907.09299v1`): Section 3 (393–402),
  Section 7 (Lemma 7.2, Eq. (7.3)).
* Formalization note: line 393 omits $(2\pi)^{-n/2}$ in $m[f]^k$ relative to the Fourier
  convention at line 194; we define both normalized `momentPoly` and unnormalized `momentPolyRaw`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_1907_09299

section MomentPolynomials

/-- Normalized degree-`k` Fourier moment polynomial
$(2\pi)^{-n/2} \int_{\mathbb{R}^n} \frac{(-i \langle x, \xi \rangle)^k}{k!} f(x)\,dx$. -/
def momentPoly (n k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  MeasureTheory.bochnerFourierTaylorTerm k (fun x ↦ (f x : ℂ)) ξ

/-- Unfolding identity for `momentPoly`. -/
theorem momentPoly_def (n k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    momentPoly n k f ξ = MeasureTheory.bochnerFourierTaylorTerm k (fun x ↦ (f x : ℂ)) ξ := by rfl

/-- Literal source line-393 unnormalized moment polynomial (omitting $(2\pi)^{-n/2}$). -/
def momentPolyRaw (n k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
    ((-1 : ℂ) ^ k / ∏ i, ((α i).factorial : ℂ)) *
      ((∫ x : EuclideanSpace ℝ (Fin n), (∏ i, x i ^ α i) * f x : ℝ) : ℂ) *
      ∏ j : Fin n, (Complex.I * (ξ j : ℂ)) ^ α j

/-- Unfolding identity for `momentPolyRaw`. -/
theorem momentPolyRaw_def (n k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : momentPolyRaw n k f ξ =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        ((-1 : ℂ) ^ k / ∏ i, ((α i).factorial : ℂ)) *
          ((∫ x : EuclideanSpace ℝ (Fin n), (∏ i, x i ^ α i) * f x : ℝ) : ℂ) *
          ∏ j : Fin n, (Complex.I * (ξ j : ℂ)) ^ α j := by rfl

/-- Multi-index expansion of `momentPoly` for $f \in L^{1,k}(\mathbb{R}^n)$. -/
theorem momentPoly_eq_sum {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemL1Weighted n k f) (ξ : EuclideanSpace ℝ (Fin n)) :
    momentPoly n k f ξ = ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      bochnerFourierMultiMoment n α (fun x ↦ (f x : ℂ)) *
        ∏ j : Fin n, (Complex.I * (ξ j : ℂ)) ^ α j :=
  bochnerFourierTaylorTerm_euclidean_eq_sum
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    hf.integrable_rpow_mul_norm_ofReal ξ

/-- Exact scaling relation `momentPoly = (2π)^(-n/2) • momentPolyRaw` for
$f \in L^{1,k}(\mathbb{R}^n)$. -/
theorem momentPoly_eq_smul_momentPolyRaw {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemL1Weighted n k f) (ξ : EuclideanSpace ℝ (Fin n)) :
    momentPoly n k f ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • momentPolyRaw n k f ξ := by
  rw [momentPoly_eq_sum hf ξ, momentPolyRaw_def, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [bochnerFourierMultiMoment_apply, (Finset.mem_piAntidiag.mp hα).1,
    show (∫ x : EuclideanSpace ℝ (Fin n), (∏ i, (x i : ℂ) ^ α i) * (f x : ℂ)) =
      ((∫ x : EuclideanSpace ℝ (Fin n), (∏ i, x i ^ α i) * f x : ℝ) : ℂ) by
      rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ i, (x i : ℂ) ^ α i) * (f x : ℂ)) =
        fun x ↦ (((∏ i, x i ^ α i) * f x : ℝ) : ℂ) by ext x; simp]; exact integral_ofReal]; ring

/-- Degree-$0$ unnormalized moment polynomial: $\int_{\mathbb{R}^n} f(x)\,dx$. -/
@[simp] theorem momentPolyRaw_zero_deg (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    momentPolyRaw n 0 f ξ = ((∫ x : EuclideanSpace ℝ (Fin n), f x : ℝ) : ℂ) := by
  simp [momentPolyRaw_def]

/-- Degree-$0$ normalized moment polynomial: $(2\pi)^{-n/2} \int_{\mathbb{R}^n} f(x)\,dx$. -/
@[simp] theorem momentPoly_zero_deg (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : momentPoly n 0 f ξ =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin n), f x : ℝ) : ℂ) := by
  rw [momentPoly_def, bochnerFourierTaylorTerm_apply, finrank_euclideanSpace_fin]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.real_smul, smul_eq_mul,
    one_mul, Complex.ofReal_mul]; congr 1; exact integral_ofReal

/-- Explicit degree-1 formula for `momentPoly` when $f \in L^{1,1}(\mathbb{R}^n)$. -/
theorem momentPoly_one_deg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemL1Weighted n 1 f) (ξ : EuclideanSpace ℝ (Fin n)) :
    momentPoly n 1 f ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • (-Complex.I *
      ∑ j : Fin n, ((∫ x : EuclideanSpace ℝ (Fin n), x j * f x : ℝ) : ℂ) * (ξ j : ℂ)) := by
  rw [momentPoly_def, bochnerFourierTaylorTerm_apply, finrank_euclideanSpace_fin]
  have hint : ∀ j : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((x j * f x : ℝ) : ℂ) * (ξ j : ℂ)) volume := fun j ↦
    (Complex.ofRealCLM.integrable_comp
      (integrable_coord_mul_of_memL1Weighted le_rfl hf j)).mul_const _
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ 1 / (Nat.factorial 1 : ℂ)) • (f x : ℂ)) =
      fun x ↦ -Complex.I * ∑ j : Fin n, ((x j * f x : ℝ) : ℂ) * (ξ j : ℂ) by
      ext x; rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, smul_eq_mul, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, neg_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring,
    integral_const_mul, integral_finsetSum _ fun j _ ↦ hint j]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_mul_const]; congr 1; exact integral_ofReal

private lemma symm_double_sum_fin {n : ℕ} (A : Fin n → Fin n → ℂ) (hA : ∀ j k, A j k = A k j) :
    ∑ j : Fin n, ∑ k : Fin n, A j k =
      ∑ j : Fin n, A j j + 2 * ∑ j : Fin n, ∑ k ∈ Finset.Ioi j, A j k := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
      have hioi0 : ∑ k ∈ Finset.Ioi (0 : Fin (n + 1)), A 0 k = ∑ k : Fin n, A 0 k.succ := by
        rw [show Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.image Fin.succ from by
          ext k; simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun hk ↦ Fin.exists_succ_eq.mpr hk.ne', fun ⟨_, hj⟩ ↦ hj ▸ Fin.succ_pos _⟩]
        exact Finset.sum_image fun _ _ _ _ h ↦ Fin.succ_injective _ h
      have hiois : ∀ j : Fin n, ∑ k ∈ Finset.Ioi j.succ, A j.succ k =
          ∑ k ∈ Finset.Ioi j, A j.succ k.succ := fun j ↦ by
        rw [show Finset.Ioi j.succ = (Finset.Ioi j).image Fin.succ from by
          ext k; simp only [Finset.mem_Ioi, Finset.mem_image]
          exact ⟨fun hk ↦ ⟨k.pred ((Fin.zero_le _).trans_lt hk).ne',
            Fin.succ_lt_succ_iff.mp (by simpa using hk), by simp⟩,
            fun ⟨a, ha, hka⟩ ↦ hka ▸ Fin.succ_lt_succ_iff.mpr ha⟩]
        exact Finset.sum_image fun _ _ _ _ h ↦ Fin.succ_injective _ h
      rw [hioi0, Finset.sum_congr rfl fun j _ ↦ hiois j,
        ih (fun j k ↦ A j.succ k.succ) fun j k ↦ hA j.succ k.succ,
        Finset.sum_congr rfl fun j _ ↦ hA j.succ 0]; ring

/-- Explicit degree-2 formula for `momentPoly` when $f \in L^{1,2}(\mathbb{R}^n)$. -/
theorem momentPoly_two_deg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemL1Weighted n 2 f) (ξ : EuclideanSpace ℝ (Fin n)) :
    momentPoly n 2 f ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • (-(1 / 2 : ℂ) *
        ∑ j : Fin n, ((∫ x : EuclideanSpace ℝ (Fin n), x j ^ 2 * f x : ℝ) : ℂ) * (ξ j : ℂ) ^ 2 -
      ∑ j : Fin n, ∑ k ∈ Finset.Ioi j,
        ((∫ x : EuclideanSpace ℝ (Fin n), x j * x k * f x : ℝ) : ℂ) * ((ξ j : ℂ) * (ξ k : ℂ))) := by
  rw [momentPoly_def, bochnerFourierTaylorTerm_apply, finrank_euclideanSpace_fin]
  have hint : ∀ j k : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((x j * x k * f x : ℝ) : ℂ) * ((ξ j : ℂ) * (ξ k : ℂ))) volume := fun j k ↦
    (Complex.ofRealCLM.integrable_comp
      (integrable_coord_coord_mul_of_memL1Weighted (by norm_num) hf j k)).mul_const _
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ 2 / (Nat.factorial 2 : ℂ)) • (f x : ℂ)) =
      fun x ↦ -(1 / 2 : ℂ) * ∑ j : Fin n, ∑ k : Fin n,
        ((x j * x k * f x : ℝ) : ℂ) * ((ξ j : ℂ) * (ξ k : ℂ)) by
      ext x; rw [show (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ 2 = -(⟪x, ξ⟫_ℝ : ℂ) ^ 2 by
        rw [mul_pow, neg_pow_two, Complex.I_sq]; ring,
        show (Nat.factorial 2 : ℂ) = 2 by norm_num, smul_eq_mul, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [show -(∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ)) ^ 2 / 2 * (f x : ℂ) = -(1 / 2 : ℂ) *
        ((f x : ℂ) * ((∑ j : Fin n, (ξ j : ℂ) * (x j : ℂ)) *
          (∑ k : Fin n, (ξ k : ℂ) * (x k : ℂ)))) by rw [sq]; ring]
      congr 1; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
        push_cast; ring,
    integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k,
    show ∑ j : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), ∑ k : Fin n,
        ((x j * x k * f x : ℝ) : ℂ) * ((ξ j : ℂ) * (ξ k : ℂ)) =
      ∑ j : Fin n, ∑ k : Fin n,
        ((∫ x : EuclideanSpace ℝ (Fin n), x j * x k * f x : ℝ) : ℂ) * ((ξ j : ℂ) * (ξ k : ℂ)) by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_finsetSum _ fun k _ ↦ hint j k]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_mul_const]; congr 1; exact integral_ofReal,
    symm_double_sum_fin _ fun j k ↦ by
      rw [mul_comm (ξ j : ℂ) (ξ k : ℂ)]; congr 2
      exact integral_congr_ae (.of_forall fun x ↦ by ring)]
  congr 1; rw [show ∑ j : Fin n, ((∫ x : EuclideanSpace ℝ (Fin n), x j * x j * f x : ℝ) : ℂ) *
      ((ξ j : ℂ) * (ξ j : ℂ)) = ∑ j : Fin n,
      ((∫ x : EuclideanSpace ℝ (Fin n), x j ^ 2 * f x : ℝ) : ℂ) * (ξ j : ℂ) ^ 2 from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← sq (ξ j : ℂ)]; congr 2; exact integral_congr_ae (.of_forall fun x ↦ by ring)]; ring

/-- Explicit degree-1 formula for `momentPolyRaw` when $f \in L^{1,1}(\mathbb{R}^n)$. -/
theorem momentPolyRaw_one_deg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemL1Weighted n 1 f) (ξ : EuclideanSpace ℝ (Fin n)) : momentPolyRaw n 1 f ξ =
      -Complex.I * ∑ j : Fin n, ((∫ x : EuclideanSpace ℝ (Fin n), x j * f x : ℝ) : ℂ) * (ξ j : ℂ) :=
  smul_right_injective ℂ (Complex.ofReal_ne_zero.mpr (by positivity))
    ((momentPoly_eq_smul_momentPolyRaw (by simpa using hf) ξ).symm.trans (momentPoly_one_deg hf ξ))

/-- Explicit degree-2 formula for `momentPolyRaw` when $f \in L^{1,2}(\mathbb{R}^n)$. -/
theorem momentPolyRaw_two_deg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemL1Weighted n 2 f) (ξ : EuclideanSpace ℝ (Fin n)) :
    momentPolyRaw n 2 f ξ = -(1 / 2 : ℂ) * ∑ j : Fin n,
        ((∫ x : EuclideanSpace ℝ (Fin n), x j ^ 2 * f x : ℝ) : ℂ) * (ξ j : ℂ) ^ 2 -
      ∑ j : Fin n, ∑ k ∈ Finset.Ioi j,
        ((∫ x : EuclideanSpace ℝ (Fin n), x j * x k * f x : ℝ) : ℂ) * ((ξ j : ℂ) * (ξ k : ℂ)) :=
  smul_right_injective ℂ (Complex.ofReal_ne_zero.mpr (by positivity))
    ((momentPoly_eq_smul_momentPolyRaw (by simpa using hf) ξ).symm.trans (momentPoly_two_deg hf ξ))

/-- Weighted-$L^1$ bound for `momentPoly`. -/
theorem norm_momentPoly_le {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemL1Weighted n (k : ℝ) f) (ξ : EuclideanSpace ℝ (Fin n)) : ‖momentPoly n k f ξ‖ ≤
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial k : ℝ)) * ‖ξ‖ ^ k *
        l1WeightedNorm n k f := by
  rw [momentPoly_def, bochnerFourierTaylorTerm_apply, finrank_euclideanSpace_fin, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hint1 := integrable_neg_inner_I_pow_div_factorial_smul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (le_refl (k : ℝ)) hf.integrable_rpow_mul_norm_ofReal ξ
  have hint_norm : ‖∫ x : EuclideanSpace ℝ (Fin n),
        ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • (f x : ℂ)‖ ≤
      (‖ξ‖ ^ k / (Nat.factorial k : ℝ)) * l1WeightedNorm n k f := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [l1WeightedNorm_def, ← integral_const_mul]
    refine integral_mono hint1.norm
      (hf.integrable_norm_weight.const_mul (‖ξ‖ ^ k / (Nat.factorial k : ℝ))) fun x ↦ ?_
    rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_natCast, Real.norm_eq_abs, Complex.norm_real]
    have h1 : |⟪x, ξ⟫_ℝ| ^ k ≤ ‖ξ‖ ^ k * (1 + ‖x‖) ^ (k : ℝ) := by
      calc |⟪x, ξ⟫_ℝ| ^ k ≤ (‖x‖ * ‖ξ‖) ^ k :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) k
        _ = ‖ξ‖ ^ k * ‖x‖ ^ k := by rw [mul_pow, mul_comm]
        _ ≤ ‖ξ‖ ^ k * (1 + ‖x‖) ^ (k : ℝ) := by
            gcongr; rw [← Real.rpow_natCast ‖x‖ k]
            exact Real.rpow_le_rpow (norm_nonneg x) (by linarith [norm_nonneg x])
              (Nat.cast_nonneg k)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity))
      (norm_nonneg (f x))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans_eq (by ring)

/-- Weighted-$L^1$ bound for the unnormalized `momentPolyRaw`. -/
theorem norm_momentPolyRaw_le {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemL1Weighted n (k : ℝ) f) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖momentPolyRaw n k f ξ‖ ≤ (Nat.factorial k : ℝ)⁻¹ * ‖ξ‖ ^ k * l1WeightedNorm n k f := by
  have hpi_pos : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
  have hsmul := norm_momentPoly_le hf ξ
  rw [momentPoly_eq_smul_momentPolyRaw hf ξ, norm_smul, Real.norm_of_nonneg hpi_pos.le] at hsmul
  have hdiv := mul_le_mul_of_nonneg_left hsmul (inv_nonneg.mpr hpi_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hpi_pos.ne', one_mul] at hdiv
  refine hdiv.trans_eq ?_; field_simp [hpi_pos.ne']

/-- Identification of the partial sum of `momentPoly` with
`MeasureTheory.bochnerFourierTaylorPoly`. -/
theorem sum_momentPoly_eq_bochnerFourierTaylorPoly (n N : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ k ∈ Finset.range (N + 1), momentPoly n k f ξ =
      MeasureTheory.bochnerFourierTaylorPoly N (fun x ↦ (f x : ℂ)) ξ := by
  symm; exact bochnerFourierTaylorPoly_apply N (fun x ↦ (f x : ℂ)) ξ

/-- Pointwise Fourier–Taylor remainder bound (source Lemma 7.2 / `(7.3)`). -/
theorem norm_bochnerFourier_sub_sum_momentPoly_le {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemL1Weighted n γ f)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖bochnerFourier (fun x ↦ (f x : ℂ)) ξ -
        ∑ k ∈ Finset.range (⌊γ⌋₊ + 1), momentPoly n k f ξ‖ ≤
      2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖ξ‖ ^ γ * l1WeightedNorm n γ f := by
  rw [sum_momentPoly_eq_bochnerFourierTaylorPoly]
  have hrem := norm_bochnerFourier_sub_bochnerFourierTaylorPoly_le
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable) hγ
    hf.integrable_rpow_mul_norm_ofReal ξ
  rw [finrank_euclideanSpace_fin] at hrem
  refine hrem.trans_eq ?_; rw [l1WeightedNorm_def]; congr 2; ext x; rw [Complex.norm_real]

end MomentPolynomials

end Papers.arxiv_1907_09299
