module

public import Papers.arxiv_1909_10118.IncompletePolys

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Upper Bounds and Extremal Polynomial Constructions for Restricted Zeros

Explicit extremal polynomial witnesses and uniform reverse-Markov upper bounds on `[-1, 1]` for
Tamás Erdélyi, *Turán-type reverse Markov inequalities for polynomials with restricted zeros*
(`arXiv:1909.10118v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_1909_10118`:

1. **Even restricted-zero witness (`turanEvenWitness`)**:
   constructed from `incompleteBernsteinWitness n k` via `Q(1 - X ^ 2)`, factoring as
   `(X ^ 2 - 1) ^ (n - k) * R` with `R ∈ degreeLE ℝ (2 * k)` so that
   `turanEvenWitness n k ∈ restrictedUpperHalfDiskReal (2 * n) (2 * k)` and establishing
   `‖P'‖_{[-1,1]} / ‖P‖_{[-1,1]} ≤ 2 * √30 * (n / k) ^ (1 / 2)` for `1 ≤ k` and `k ≤ n / 2`
   (`supNorm_derivative_turanEvenWitness_div_le`,
   `exists_mem_restrictedUpperHalfDiskReal_supNorm_derivative_le`).
2. **Sharpness witnesses at `k = 0` and full-range upper bounds (`1 ≤ n`, `0 ≤ k ≤ n`)**:
   explicit bounds for `(X ^ 2 - 1) ^ m` and `(X ^ 2 - 1) ^ m * (X + 1)` giving
   `exists_mem_restrictedUpperHalfDiskReal_zero_supNorm_derivative_le`, combined with parameter
   monotonicity across all `1 ≤ n` and `0 ≤ k ≤ n` in
   `exists_mem_restrictedUpperHalfDiskReal_root_Icc_supNorm_derivative_le` and
   `exists_mem_restrictedUpperHalfDiskComplex_root_Icc_supNorm_derivative_le`.
3. **Unit-circle power polynomials (`unitCirclePowerPoly`) and unit-disk counterexamples**:
   the family `(X ^ m - 1) ^ n` with all roots on `Metric.sphere 0 1`, its derivative bound
   `‖P'‖_{[-1,1]} ≤ m * n ^ (1 / m)`, the `O((m n) ^ ε)` upper bound for every `0 < ε` and `1 ≤ n`
   (`supNorm_derivative_unitCirclePowerPoly_le`,
   `exists_roots_sphere_supNorm_derivative_le_of_even`,
   `exists_even_and_roots_sphere_supNorm_derivative_le`), and the failure of any `c₁ * √N`
   reverse-Markov lower bound when `closedUpperHalfUnitDisk` is replaced by `closedBall 0 1`
   (`not_exists_pos_const_closedBall_lower_bound`).

## Main declarations

* `turanEvenWitness`, `eval_turanEvenWitness`, `exists_X_sq_sub_one_pow_mul_turanEvenWitness`,
  `turanEvenWitness_mem_restrictedUpperHalfDiskReal`, `supNorm_eval_turanEvenWitness`,
  `turanEvenWitness_ne_zero`, `supNorm_derivative_turanEvenWitness_le`,
  `supNorm_derivative_turanEvenWitness_div_le`,
  `exists_mem_restrictedUpperHalfDiskReal_supNorm_derivative_le`.
* `supNorm_derivative_X_sq_sub_one_pow_div_le`,
  `supNorm_derivative_X_sq_sub_one_pow_mul_X_add_one_div_le`,
  `exists_mem_restrictedUpperHalfDiskReal_zero_supNorm_derivative_le`,
  `exists_mem_restrictedUpperHalfDiskReal_root_Icc_supNorm_derivative_le`,
  `exists_mem_restrictedUpperHalfDiskComplex_root_Icc_supNorm_derivative_le`.
* `unitCirclePowerPoly`, `eval_unitCirclePowerPoly`, `natDegree_unitCirclePowerPoly`,
  `mem_sphere_of_mem_roots_unitCirclePowerPoly`, `supNorm_eval_unitCirclePowerPoly`,
  `supNorm_derivative_unitCirclePowerPoly_le_mul_rpow`,
  `supNorm_derivative_unitCirclePowerPoly_le`, `exists_roots_sphere_supNorm_derivative_le_of_even`,
  `exists_even_and_roots_sphere_supNorm_derivative_le`,
  `not_exists_pos_const_closedBall_lower_bound`.

## Source correspondence

* `arXiv:1909.10118v1`, Section 1, sharpness examples `(x^2 - 1)^m` and `(x^2 - 1)^m (x + 1)`
  after `(1.1)`: `supNorm_derivative_X_sq_sub_one_pow_div_le`,
  `supNorm_derivative_X_sq_sub_one_pow_mul_X_add_one_div_le`,
  `exists_mem_restrictedUpperHalfDiskReal_zero_supNorm_derivative_le`.
* `arXiv:1909.10118v1`, Section 2, Theorem 2.4 & Section 4, `(4.16)`–`(4.21)`:
  `turanEvenWitness`, `supNorm_derivative_turanEvenWitness_div_le`,
  `exists_mem_restrictedUpperHalfDiskReal_supNorm_derivative_le`.
* `arXiv:1909.10118v1`, Section 2, Theorem 2.1 (upper bound) & Section 4, Proof of Theorem 2.1:
  `exists_mem_restrictedUpperHalfDiskReal_root_Icc_supNorm_derivative_le`,
  `exists_mem_restrictedUpperHalfDiskComplex_root_Icc_supNorm_derivative_le`.
* `arXiv:1909.10118v1`, Section 2, unit-circle remark after Theorem 2.4:
  `unitCirclePowerPoly`, `supNorm_derivative_unitCirclePowerPoly_le_mul_rpow`,
  `supNorm_derivative_unitCirclePowerPoly_le`, `exists_roots_sphere_supNorm_derivative_le_of_even`,
  `exists_even_and_roots_sphere_supNorm_derivative_le`,
  `not_exists_pos_const_closedBall_lower_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_10118

open scoped Polynomial Topology

open Polynomial

/-! ### Even Restricted-Zero Witness `turanEvenWitness` -/

section EvenWitness

/-- Explicit even real polynomial witness in `restrictedUpperHalfDiskReal (2 * n) (2 * k)`, defined
by composing `incompleteBernsteinWitness n k` with `1 - X` and `X ^ 2`. -/
@[expose]
def turanEvenWitness (n k : ℕ) : ℝ[X] :=
  ((incompleteBernsteinWitness n k).comp (1 - X)).comp (X ^ 2)

/-- Unfolding equation for `Polynomial.turanEvenWitness`. -/
theorem turanEvenWitness_def (n k : ℕ) :
    turanEvenWitness n k = ((incompleteBernsteinWitness n k).comp (1 - X)).comp (X ^ 2) := rfl

@[simp, grind =] theorem eval_turanEvenWitness (n k : ℕ) (x : ℝ) :
    (turanEvenWitness n k).eval x = (incompleteBernsteinWitness n k).eval (1 - x ^ 2) := by
  simp [turanEvenWitness_def]

/-- Right-endpoint root `(turanEvenWitness n k).eval 1 = 0`. -/
theorem eval_one_turanEvenWitness (n k : ℕ) : (turanEvenWitness n k).eval 1 = 0 := by
  simp

/-- Left-endpoint root `(turanEvenWitness n k).eval (-1) = 0`. -/
theorem eval_neg_one_turanEvenWitness (n k : ℕ) : (turanEvenWitness n k).eval (-1) = 0 := by
  simp

/-- Evaluation at the origin `(turanEvenWitness n k).eval 0 = k / n` when `1 ≤ n` and `k ≤ n`. -/
theorem eval_zero_turanEvenWitness {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (turanEvenWitness n k).eval 0 = (k : ℝ) / (n : ℝ) := by
  simp [eval_one_incompleteBernsteinWitness hn hkn]

/-- For `1 ≤ k`, `turanEvenWitness n k` factors as `(X ^ 2 - 1) ^ (n - k) * R` for some
`R ∈ degreeLE ℝ (2 * k)`. -/
theorem exists_X_sq_sub_one_pow_mul_turanEvenWitness {n k : ℕ} (hk : 1 ≤ k) :
    ∃ R ∈ degreeLE ℝ (2 * k), turanEvenWitness n k = (X ^ 2 - 1) ^ (n - k) * R := by
  obtain ⟨U₀, hU₀, hQ⟩ :=
    (mem_incompleteRealPolys_iff_exists_mul hk).mp
      (incompleteBernsteinWitness_mem_incompleteRealPolys n k)
  let R_fac : ℝ[X] := (-1 : ℝ[X]) ^ (n - k) * (1 - X ^ 2) * ((U₀.comp (1 - X)).comp (X ^ 2))
  have h2k : (2 * (k : WithBot ℕ)) = ((2 * k : ℕ) : WithBot ℕ) := by norm_cast
  refine ⟨R_fac, ?_, ?_⟩
  · rw [h2k, mem_degreeLE_nat_iff_natDegree_le]
    have hU₀_nd : U₀.natDegree ≤ k - 1 := mem_degreeLE_nat_iff_natDegree_le.mp hU₀
    have h1X_nd : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le 1 X).trans (by simp)
    have hX2_nd : (X ^ 2 : ℝ[X]).natDegree ≤ 2 := by simp
    have h1X2_nd : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le 1 (X ^ 2)).trans (by simp)
    have hneg_nd : ((-1 : ℝ[X]) ^ (n - k)).natDegree = 0 := by
      have hc : (-1 : ℝ[X]) ^ (n - k) = C ((-1 : ℝ) ^ (n - k)) := by simp
      rw [hc, natDegree_C]
    have hcomp1 : (U₀.comp (1 - X)).natDegree ≤ k - 1 :=
      natDegree_comp_le.trans (by nlinarith)
    have hcomp2 : ((U₀.comp (1 - X)).comp (X ^ 2)).natDegree ≤ 2 * (k - 1) :=
      natDegree_comp_le.trans (by nlinarith)
    have hleft_nd : ((-1 : ℝ[X]) ^ (n - k) * (1 - X ^ 2)).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by omega)
  · rw [turanEvenWitness_def, hQ]
    simp only [mul_comp, pow_comp, sub_comp, one_comp, X_comp]
    have h1 : (1 - X ^ 2 : ℝ[X]) = (-1 : ℝ[X]) * (X ^ 2 - 1) := by ring
    rw [pow_succ, h1, mul_pow]
    dsimp [R_fac]
    ring

/-- For `1 ≤ k` and `k ≤ n`, `turanEvenWitness n k` belongs to
`restrictedUpperHalfDiskReal (2 * n) (2 * k)`. -/
theorem turanEvenWitness_mem_restrictedUpperHalfDiskReal {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    turanEvenWitness n k ∈ restrictedUpperHalfDiskReal (2 * n) (2 * k) := by
  obtain ⟨R, hR, hP⟩ := exists_X_sq_sub_one_pow_mul_turanEvenWitness (n := n) hk
  have hR' : R ∈ degreeLE ℝ ((2 * k : ℕ) : WithBot ℕ) := by
    rwa [show ((2 * k : ℕ) : WithBot ℕ) = 2 * (k : WithBot ℕ) by norm_cast]
  rw [hP]
  exact X_sq_sub_one_pow_mul_mem_restrictedUpperHalfDiskReal hR' (by omega) (by omega)

private lemma image_one_sub_sq_Icc :
    (fun x : ℝ ↦ 1 - x ^ 2) '' Set.Icc (-1 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨Real.sqrt (1 - u), ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.sqrt_nonneg (1 - u)]
    · calc
        Real.sqrt (1 - u) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    · rw [Real.sq_sqrt (by linarith)]
      ring

/-- Uniform norm `‖turanEvenWitness n k‖_{[-1,1]} = k / n` when `1 ≤ n` and `k ≤ n`. -/
theorem supNorm_eval_turanEvenWitness {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (turanEvenWitness n k).eval x) =
      (k : ℝ) / (n : ℝ) := by
  have himg := supNorm_image (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ 1 - x ^ 2)
    (fun u : ℝ ↦ (incompleteBernsteinWitness n k).eval u)
  rw [image_one_sub_sq_Icc, supNorm_eval_incompleteBernsteinWitness hn hkn] at himg
  exact (supNorm_congr fun x _ ↦ by simp).trans himg.symm

/-- Non-vanishing of `turanEvenWitness n k` when `1 ≤ k` and `k ≤ n`. -/
theorem turanEvenWitness_ne_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    turanEvenWitness n k ≠ 0 := by
  have hn : 1 ≤ n := hk.trans hkn
  rw [← supNorm_Icc_eval_pos_iff (by norm_num : (-1 : ℝ) < 1),
    supNorm_eval_turanEvenWitness hn hkn]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  positivity

private lemma image_one_sub_Icc :
    (fun u : ℝ ↦ 1 - u) '' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
  ext v
  simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨by linarith, by linarith⟩,
    fun hv ↦ ⟨1 - v, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma image_sq_Icc :
    (fun x : ℝ ↦ x ^ 2) '' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨sq_nonneg x, by nlinarith⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨Real.sqrt u, ⟨Real.sqrt_nonneg u, ?_⟩, Real.sq_sqrt hu0⟩
    calc
      Real.sqrt u ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hu1
      _ = 1 := Real.sqrt_one

private lemma supNorm_Icc_neg_one_one_eq_zero_one_of_odd {P : ℝ[X]}
    (hodd : ∀ x : ℝ, P.eval (-x) = -P.eval x) :
    supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) =
      supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.eval x) := by
  refine le_antisymm ?_
    (supNorm_mono (Set.Icc_subset_Icc (by norm_num) le_rfl) isCompact_Icc
      P.continuous.continuousOn)
  refine supNorm_le_of_forall_norm_le (supNorm_nonneg _ _) fun x hx ↦ ?_
  rcases le_or_gt 0 x with hx0 | hx0
  · simpa only [Real.norm_eq_abs] using abs_eval_le_supNorm_Icc P ⟨hx0, hx.2⟩
  · have hnx : -x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
    have hle := abs_eval_le_supNorm_Icc P hnx
    rwa [hodd x, abs_neg, ← Real.norm_eq_abs] at hle

/-- Explicit derivative upper bound for `turanEvenWitness n k`: when `1 ≤ k` and
`(k : ℝ) ≤ (n : ℝ) / 2`, its derivative uniform norm on `[-1, 1]` is at most
`2 * √30 * (n / k) ^ (1 / 2) * ‖turanEvenWitness n k‖_{[-1,1]}`. -/
theorem supNorm_derivative_turanEvenWitness_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (n : ℝ) / 2) :
    supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (turanEvenWitness n k).derivative.eval x) ≤
      2 * Real.sqrt 30 * ((n : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) *
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (turanEvenWitness n k).eval x) := by
  have h2kn : 2 * k ≤ n := by exact_mod_cast (show 2 * (k : ℝ) ≤ (n : ℝ) by linarith)
  have hkn_nat : k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  let Q : ℝ[X] := incompleteBernsteinWitness n k
  let R_aux : ℝ[X] := Q.comp (1 - X)
  let P : ℝ[X] := turanEvenWitness n k
  have hR_deriv : R_aux.derivative = -(Q.derivative.comp (1 - X)) := by
    dsimp [R_aux]
    rw [derivative_comp, derivative_sub, derivative_one, derivative_X]
    ring
  have hR_deriv_sup : supNorm (Set.Icc (0 : ℝ) 1) (fun u : ℝ ↦ R_aux.derivative.eval u) = 1 := by
    have himg := supNorm_image (Set.Icc (0 : ℝ) 1) (fun u : ℝ ↦ 1 - u)
      (fun v : ℝ ↦ Q.derivative.eval v)
    rw [image_one_sub_Icc, supNorm_derivative_incompleteBernsteinWitness hk hkn_nat] at himg
    exact (supNorm_congr fun u _ ↦ by simp [hR_deriv]).trans himg.symm
  obtain ⟨V₀, hV₀, hQd_fac⟩ := derivative_mem_X_pow_mul_of_mem_incompleteRealPolys hk
    (incompleteBernsteinWitness_mem_incompleteRealPolys n k)
  let V : ℝ[X] := -(V₀.comp (1 - X))
  have hR_fac : R_aux.derivative = (1 - X) ^ (n - k) * V := by
    rw [hR_deriv, hQd_fac]
    simp only [V, mul_comp, pow_comp, X_comp]
    ring
  have hV_deg : V ∈ degreeLE ℝ k := by
    rw [mem_degreeLE_nat_iff_natDegree_le]
    have hV₀_nd : V₀.natDegree ≤ k - 1 := mem_degreeLE_nat_iff_natDegree_le.mp hV₀
    have h1X_nd : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le 1 X).trans (by simp)
    have hcomp_nd : (V₀.comp (1 - X)).natDegree ≤ k - 1 :=
      natDegree_comp_le.trans (by nlinarith)
    rw [natDegree_neg]
    omega
  have hV_ne : V ≠ 0 := by
    intro h0
    have hRd0 : R_aux.derivative = 0 := by simp [hR_fac, h0]
    simp [hRd0] at hR_deriv_sup
  have hP_deriv : P.derivative = 2 * X * R_aux.derivative.comp (X ^ 2) := by
    dsimp [P]
    rw [turanEvenWitness_def]
    change (R_aux.comp (X ^ 2)).derivative = _
    rw [derivative_comp, derivative_X_pow]
    simp [C_ofNat]
  have hPd_eval : ∀ x : ℝ, P.derivative.eval x = 2 * x * R_aux.derivative.eval (x ^ 2) := by
    intro x
    simp [hP_deriv]
  have hPd_sup_symm : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) =
      supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) :=
    supNorm_Icc_neg_one_one_eq_zero_one_of_odd fun x ↦ by simp [hPd_eval]
  have hPd_sup_weight : supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) =
      2 * supNorm (Set.Icc (0 : ℝ) 1)
        (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * R_aux.derivative.eval u) := by
    have himg := supNorm_image (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ x ^ 2)
      (fun u : ℝ ↦ (2 : ℝ) * (u ^ (1 / 2 : ℝ) * R_aux.derivative.eval u))
    rw [image_sq_Icc, supNorm_const_mul, show ‖(2 : ℝ)‖ = 2 by norm_num] at himg
    refine (supNorm_congr fun x hx ↦ congrArg norm ?_).trans himg.symm
    have hx_rpow : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hx.1]
    rw [hPd_eval, hx_rpow, mul_assoc]
  obtain ⟨a, ha, ha_max⟩ := exists_mem_Icc_abs_eval_eq_supNorm P.derivative (zero_le_one' ℝ)
  set B : ℝ := 10 * (2 * (k : ℝ) + 1) / (n : ℝ)
  have hB_pos : 0 < B := by positivity
  have ha_le : a ≤ B ^ (1 / 2 : ℝ) := by
    rcases le_or_gt 1 B with hB1 | hB1
    · have h1B : (1 : ℝ) ≤ B ^ (1 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow zero_le_one hB1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact ha.2.trans h1B
    · by_contra! hgt
      have ha_sq_gt : B < a ^ 2 := by
        have hsq := pow_lt_pow_left₀ hgt (Real.rpow_nonneg hB_pos.le _) (by norm_num : 2 ≠ 0)
        have hB_sq : (B ^ (1 / 2 : ℝ)) ^ 2 = B := by
          rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hB_pos.le]
        rwa [hB_sq] at hsq
      have hy_mem : a ^ 2 ∈ Set.Icc B 1 := ⟨ha_sq_gt.le, by nlinarith [ha.1, ha.2]⟩
      have hlt := abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt hk hkn hV_deg hV_ne hy_mem
      simp_rw [← hR_fac] at hlt
      have ha_rpow : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ha.1]
      have h2lt : 2 * |a * R_aux.derivative.eval (a ^ 2)| <
          supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := by
        rw [hPd_sup_weight]
        rw [ha_rpow] at hlt
        linarith
      have h2eq : 2 * |a * R_aux.derivative.eval (a ^ 2)| =
          supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := by
        calc
          2 * |a * R_aux.derivative.eval (a ^ 2)|
              = |2 * a * R_aux.derivative.eval (a ^ 2)| := by
                rw [mul_assoc, abs_mul (2 : ℝ), abs_of_pos (zero_lt_two' ℝ)]
          _ = |P.derivative.eval a| := by rw [hPd_eval]
          _ = supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := ha_max
      linarith
  have ha2_mem : a ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg a, by nlinarith [ha.1, ha.2]⟩
  have hRa_le : |R_aux.derivative.eval (a ^ 2)| ≤ 1 :=
    (abs_eval_le_supNorm_Icc R_aux.derivative ha2_mem).trans_eq hR_deriv_sup
  have hPd_le_B : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) ≤
      2 * B ^ (1 / 2 : ℝ) := by
    rw [hPd_sup_symm, ← ha_max, hPd_eval, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two ha.1)]
    have hmul : a * |R_aux.derivative.eval (a ^ 2)| ≤ B ^ (1 / 2 : ℝ) * 1 :=
      mul_le_mul ha_le hRa_le (abs_nonneg _) (Real.rpow_nonneg hB_pos.le _)
    linarith
  have hB_le_30 : B ≤ 30 * ((k : ℝ) / (n : ℝ)) := by
    dsimp [B]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hBrpow_le : B ^ (1 / 2 : ℝ) ≤
      Real.sqrt 30 * ((n : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) * ((k : ℝ) / (n : ℝ)) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt B ≤ Real.sqrt (30 * ((k : ℝ) / (n : ℝ))) := Real.sqrt_le_sqrt hB_le_30
    rw [Real.sqrt_mul (by norm_num)] at h1
    have h2 : Real.sqrt ((k : ℝ) / (n : ℝ)) =
        Real.sqrt ((n : ℝ) / (k : ℝ)) * ((k : ℝ) / (n : ℝ)) := by
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hk_pos.ne', hn_pos.ne']
    rw [h2, ← mul_assoc] at h1
    exact h1
  rw [supNorm_eval_turanEvenWitness hn1 hkn_nat]
  linarith

/-- Explicit derivative-to-norm ratio bound for `turanEvenWitness n k`: when `1 ≤ k` and
`(k : ℝ) ≤ (n : ℝ) / 2`, the ratio
`‖(turanEvenWitness n k)'‖_{[-1,1]} / ‖turanEvenWitness n k‖_{[-1,1]}` is at most
`2 * √30 * (n / k) ^ (1 / 2)`. -/
theorem supNorm_derivative_turanEvenWitness_div_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (n : ℝ) / 2) :
    supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (turanEvenWitness n k).derivative.eval x) /
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (turanEvenWitness n k).eval x) ≤
      2 * Real.sqrt 30 * ((n : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) := by
  have h2kn : 2 * k ≤ n := by exact_mod_cast (show 2 * (k : ℝ) ≤ (n : ℝ) by linarith)
  have hpos : 0 < supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (turanEvenWitness n k).eval x) :=
    (supNorm_Icc_eval_pos_iff (by norm_num : (-1 : ℝ) < 1)).mpr
      (turanEvenWitness_ne_zero hk (by omega))
  exact (div_le_iff₀ hpos).mpr (supNorm_derivative_turanEvenWitness_le hk hkn)

/-- Existence of an absolute constant `c₂ > 0` such that for all `1 ≤ k` and `(k : ℝ) ≤ (n : ℝ) / 2`
there is a nonzero polynomial `P ∈ restrictedUpperHalfDiskReal (2 * n) (2 * k)` of the form
`(X ^ 2 - 1) ^ (n - k) * R` with `R ∈ degreeLE ℝ (2 * k)` satisfying
`‖P'‖_{[-1,1]} / ‖P‖_{[-1,1]} ≤ c₂ * (n / k) ^ (1 / 2)`. -/
theorem exists_mem_restrictedUpperHalfDiskReal_supNorm_derivative_le :
    ∃ c₂ > (0 : ℝ), ∀ ⦃n k : ℕ⦄, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) / 2 →
      ∃ P ∈ restrictedUpperHalfDiskReal (2 * n) (2 * k), P ≠ 0 ∧
        (∃ R ∈ degreeLE ℝ (2 * k), P = (X ^ 2 - 1) ^ (n - k) * R) ∧
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) /
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) ≤
          c₂ * ((n : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) := by
  refine ⟨2 * Real.sqrt 30, by positivity, fun n k hk hkn ↦ ?_⟩
  have h2kn : 2 * k ≤ n := by exact_mod_cast (show 2 * (k : ℝ) ≤ (n : ℝ) by linarith)
  have hkn_nat : k ≤ n := by omega
  exact ⟨turanEvenWitness n k, turanEvenWitness_mem_restrictedUpperHalfDiskReal hk hkn_nat,
    turanEvenWitness_ne_zero hk hkn_nat, exists_X_sq_sub_one_pow_mul_turanEvenWitness hk,
    supNorm_derivative_turanEvenWitness_div_le hk hkn⟩

end EvenWitness

/-! ### Sharpness Witnesses at `k = 0` and Full-Range Reverse-Markov Upper Bounds -/

section FullUpperBounds

private lemma abs_mul_one_sub_sq_pow_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x| * (1 - x ^ 2) ^ (m - 1) ≤ 1 / Real.sqrt m := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have ht0 : 0 ≤ x ^ 2 := sq_nonneg x
  have ht1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [hx_abs]
  · rcases eq_or_lt_of_le ht1 with ht_eq | ht_lt
    · have hm_sub : m - 1 ≠ 0 := by omega
      simp [ht_eq, zero_pow hm_sub]
    · set t : ℝ := x ^ 2
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
      have hm_pos : (0 : ℝ) < m := by positivity
      have hs_ge : -2 ≤ t / (1 - t) := by
        have : 0 ≤ t / (1 - t) := div_nonneg ht0 h1t_pos.le
        linarith
      have hbern := one_add_mul_le_pow hs_ge (2 * m - 2)
      have h1s : 1 + t / (1 - t) = 1 / (1 - t) := by field_simp [h1t_pos.ne']; ring
      have hexp_cast : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1s, one_div_pow, hexp_cast] at hbern
      have hlhs_eq : 1 + (2 * (m : ℝ) - 2) * (t / (1 - t)) =
          (1 + (2 * (m : ℝ) - 3) * t) / (1 - t) := by field_simp [h1t_pos.ne']; ring
      rw [hlhs_eq] at hbern
      have hden_pos : 0 < (1 - t) ^ (2 * m - 2) := pow_pos h1t_pos _
      have hnum_pos : 0 < 1 + (2 * (m : ℝ) - 3) * t := by
        have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        nlinarith
      have hcross : (1 + (2 * (m : ℝ) - 3) * t) * (1 - t) ^ (2 * m - 2) ≤ 1 - t := by
        rwa [div_le_div_iff₀ h1t_pos hden_pos, one_mul] at hbern
      have hquad : (m : ℝ) * t * (1 - t) ≤ 1 + (2 * (m : ℝ) - 3) * t := by
        have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        nlinarith [mul_nonneg (sub_nonneg.mpr hm2_r) ht0,
          mul_nonneg (sub_nonneg.mpr hm2_r) (sq_nonneg t)]
      have hprod_le : (m : ℝ) * t * (1 - t) ^ (2 * m - 2) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hcross (mul_nonneg hm_pos.le ht0)
        have hcomm : (1 + (2 * (m : ℝ) - 3) * t) * ((m : ℝ) * t * (1 - t) ^ (2 * m - 2)) =
            (m : ℝ) * t * ((1 + (2 * (m : ℝ) - 3) * t) * (1 - t) ^ (2 * m - 2)) :=
          mul_left_comm _ ((m : ℝ) * t) _
        have hchain : (1 + (2 * (m : ℝ) - 3) * t) * ((m : ℝ) * t * (1 - t) ^ (2 * m - 2)) ≤
            1 + (2 * (m : ℝ) - 3) * t :=
          (hcomm.trans_le hmul).trans hquad
        exact le_of_mul_le_mul_left (hchain.trans_eq (mul_one _).symm) hnum_pos
      have hsq_lhs : (|x| * (1 - t) ^ (m - 1)) ^ 2 = t * (1 - t) ^ (2 * m - 2) := by
        rw [mul_pow, sq_abs, ← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
      have hsq_rhs : (1 / Real.sqrt m) ^ 2 = 1 / (m : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hsq_lhs, hsq_rhs, le_div_iff₀ hm_pos]
      linarith

/-- Sharpness bound for the even polynomial `(X ^ 2 - 1) ^ m` (`1 ≤ m`) on `[-1, 1]`:
it belongs to `restrictedUpperHalfDiskReal (2 * m) 0`, vanishes at `1`, and satisfies
`‖((X ^ 2 - 1) ^ m)'‖_{[-1,1]} / ‖(X ^ 2 - 1) ^ m‖_{[-1,1]} ≤ √2 * √(2 * m)`. -/
theorem supNorm_derivative_X_sq_sub_one_pow_div_le {m : ℕ} (hm : 1 ≤ m) :
    ((X ^ 2 - 1 : ℝ[X]) ^ m) ∈ restrictedUpperHalfDiskReal (2 * m) 0 ∧
      ((X ^ 2 - 1 : ℝ[X]) ^ m) ≠ 0 ∧
      ((X ^ 2 - 1 : ℝ[X]) ^ m).eval 1 = 0 ∧
      supNorm (Set.Icc (-1 : ℝ) 1)
          (fun x : ℝ ↦ ((X ^ 2 - 1 : ℝ[X]) ^ m).derivative.eval x) /
        supNorm (Set.Icc (-1 : ℝ) 1)
          (fun x : ℝ ↦ ((X ^ 2 - 1 : ℝ[X]) ^ m).eval x) ≤
        Real.sqrt 2 * Real.sqrt (2 * m : ℕ) := by
  let P : ℝ[X] := (X ^ 2 - 1) ^ m
  have hmem : P ∈ restrictedUpperHalfDiskReal (2 * m) 0 := by
    simpa [P] using X_sq_sub_one_pow_mul_mem_restrictedUpperHalfDiskReal
      (R := 1) (d := 0) (n := 2 * m) (k := 0)
      (mem_degreeLE_nat_iff_natDegree_le.mpr (by simp)) (by omega) (by omega)
  have hroot : P.eval 1 = 0 := by simp [P, zero_pow (by omega : m ≠ 0)]
  have hsup_P : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) = 1 := by
    refine le_antisymm ?_ ?_
    · refine supNorm_le_of_forall_norm_le zero_le_one fun x hx ↦ ?_
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      rw [Real.norm_eq_abs]
      simp only [P, eval_pow, eval_sub, eval_X, eval_one, abs_pow]
      rw [show |x ^ 2 - 1| = 1 - x ^ 2 by rw [← abs_neg, neg_sub, abs_of_nonneg h1]]
      exact pow_le_one₀ h1 h2
    · have h0 := abs_eval_le_supNorm_Icc P (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
      simpa [P] using h0
  have hP0 : P ≠ 0 :=
    (supNorm_Icc_eval_pos_iff (by norm_num : (-1 : ℝ) < 1)).mp (by rw [hsup_P]; exact zero_lt_one)
  have hPd : P.derivative = C (2 * (m : ℝ)) * X * (X ^ 2 - 1) ^ (m - 1) := by
    dsimp [P]
    rw [derivative_pow, derivative_sub, derivative_X_pow, derivative_one]
    simp only [C_mul, C_ofNat, C_eq_natCast]
    ring
  have hsup_Pd : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) ≤
      2 * Real.sqrt m := by
    refine supNorm_le_of_forall_norm_le (by positivity) fun x hx ↦ ?_
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hpt := abs_mul_one_sub_sq_pow_le hm hx
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [Real.norm_eq_abs, hPd]
    simp only [eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one, abs_mul, abs_pow]
    rw [show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hm_pos,
      show |x ^ 2 - 1| = 1 - x ^ 2 by rw [← abs_neg, neg_sub, abs_of_nonneg h1], mul_assoc]
    calc
      2 * (m : ℝ) * (|x| * (1 - x ^ 2) ^ (m - 1))
          ≤ 2 * (m : ℝ) * (1 / Real.sqrt m) :=
            mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = 2 * Real.sqrt m := by
            have hsq := Real.mul_self_sqrt hm_pos.le
            field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
            linarith
  refine ⟨hmem, hP0, hroot, ?_⟩
  rw [hsup_P, div_one]
  have heq : 2 * Real.sqrt m = Real.sqrt 2 * Real.sqrt (2 * m : ℕ) := by
    push_cast
    rw [Real.sqrt_mul zero_le_two, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
  exact hsup_Pd.trans_eq heq

/-- Sharpness bound for the odd polynomial `(X ^ 2 - 1) ^ m * (X + 1)` (`1 ≤ m`) on `[-1, 1]`:
it belongs to `restrictedUpperHalfDiskReal (2 * m + 1) 0`, vanishes at `1`, and has
derivative-to-norm ratio at most `5 * √(2 * m + 1)`. -/
theorem supNorm_derivative_X_sq_sub_one_pow_mul_X_add_one_div_le {m : ℕ} (hm : 1 ≤ m) :
    ((X ^ 2 - 1 : ℝ[X]) ^ m * (X + 1)) ∈ restrictedUpperHalfDiskReal (2 * m + 1) 0 ∧
      ((X ^ 2 - 1 : ℝ[X]) ^ m * (X + 1)) ≠ 0 ∧
      ((X ^ 2 - 1 : ℝ[X]) ^ m * (X + 1)).eval 1 = 0 ∧
      supNorm (Set.Icc (-1 : ℝ) 1)
          (fun x : ℝ ↦ ((X ^ 2 - 1 : ℝ[X]) ^ m * (X + 1)).derivative.eval x) /
        supNorm (Set.Icc (-1 : ℝ) 1)
          (fun x : ℝ ↦ ((X ^ 2 - 1 : ℝ[X]) ^ m * (X + 1)).eval x) ≤
        5 * Real.sqrt (2 * m + 1 : ℕ) := by
  let P : ℝ[X] := (X ^ 2 - 1) ^ m * (X + 1)
  have hmem : P ∈ restrictedUpperHalfDiskReal (2 * m + 1) 0 := by
    rw [mem_restrictedUpperHalfDiskReal_iff]
    have hmap : P.map (algebraMap ℝ ℂ) = (X ^ 2 - 1 : ℂ[X]) ^ m * (X + 1) := by
      simp [P, Polynomial.map_sub]
    rw [hmap]
    have hfac1 : (X ^ 2 - 1 : ℂ[X]) = (X - C 1) * (X - C (-1)) := by simp; ring
    have hfac2 : (X + 1 : ℂ[X]) = X - C (-1) := by simp
    have hmon1 : ((X ^ 2 - 1 : ℂ[X]) ^ m).Monic :=
      (hfac1 ▸ (monic_X_sub_C (1 : ℂ)).mul (monic_X_sub_C (-1))).pow m
    have hmon2 : (X + 1 : ℂ[X]).Monic := hfac2 ▸ monic_X_sub_C (-1 : ℂ)
    have hdeg1 : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
      rw [hfac1, natDegree_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1)),
        natDegree_X_sub_C, natDegree_X_sub_C]
    have hdeg : ((X ^ 2 - 1 : ℂ[X]) ^ m * (X + 1)).natDegree = 2 * m + 1 := by
      rw [natDegree_mul hmon1.ne_zero hmon2.ne_zero, natDegree_pow, hdeg1, hfac2,
        natDegree_X_sub_C]
      omega
    refine mem_restrictedUpperHalfDiskComplex_zero_of_natDegree_eq hdeg fun z hz ↦ ?_
    have hev : (z ^ 2 - 1) ^ m * (z + 1) = 0 := by
      simpa using (mem_roots (hmon1.mul hmon2).ne_zero).mp hz
    rcases mul_eq_zero.mp hev with hpow | hadd
    · have hmul : (z - 1) * (z + 1) = 0 := by linear_combination eq_zero_of_pow_eq_zero hpow
      rcases mul_eq_zero.mp hmul with hz1 | hzm1
      · exact (sub_eq_zero.mp hz1) ▸ one_mem_closedUpperHalfUnitDisk
      · exact (add_eq_zero_iff_eq_neg.mp hzm1) ▸ neg_one_mem_closedUpperHalfUnitDisk
    · exact (add_eq_zero_iff_eq_neg.mp hadd) ▸ neg_one_mem_closedUpperHalfUnitDisk
  have hroot : P.eval 1 = 0 := by simp [P, zero_pow (by omega : m ≠ 0)]
  have hsup_ge : 1 ≤ supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) := by
    have h0 := abs_eval_le_supNorm_Icc P (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    simpa [P] using h0
  have hsup_pos : 0 < supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) := by linarith
  have hP0 : P ≠ 0 :=
    (supNorm_Icc_eval_pos_iff (by norm_num : (-1 : ℝ) < 1)).mp hsup_pos
  have hPd : P.derivative =
      C (2 * (m : ℝ)) * X * (X ^ 2 - 1) ^ (m - 1) * (X + 1) + (X ^ 2 - 1) ^ m := by
    dsimp [P]
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_one,
      derivative_add, derivative_X, derivative_one]
    simp only [C_mul, C_ofNat, C_eq_natCast]
    ring
  have hsup_Pd : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) ≤
      5 * Real.sqrt m := by
    refine supNorm_le_of_forall_norm_le (by positivity) fun x hx ↦ ?_
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hx1_nn : 0 ≤ x + 1 := by linarith [hx.1]
    have hx1_le : x + 1 ≤ 2 := by linarith [hx.2]
    have hpt := abs_mul_one_sub_sq_pow_le hm hx
    have hm_pos : (0 : ℝ) < m := by positivity
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt m := by
      have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
      simpa using Real.sqrt_le_sqrt hm1_r
    rw [Real.norm_eq_abs, hPd, eval_add]
    refine (abs_add_le _ _).trans ?_
    simp only [eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one, eval_add, abs_mul, abs_pow]
    rw [show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hm_pos,
      show |x ^ 2 - 1| = 1 - x ^ 2 by rw [← abs_neg, neg_sub, abs_of_nonneg h1],
      abs_of_nonneg hx1_nn]
    have ht1 : 2 * (m : ℝ) * |x| * (1 - x ^ 2) ^ (m - 1) * (x + 1) ≤ 4 * Real.sqrt m := by
      calc
        2 * (m : ℝ) * |x| * (1 - x ^ 2) ^ (m - 1) * (x + 1)
            = 2 * (m : ℝ) * ((|x| * (1 - x ^ 2) ^ (m - 1)) * (x + 1)) := by ring
        _ ≤ 2 * (m : ℝ) * ((1 / Real.sqrt m) * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpt hx1_le hx1_nn (by positivity)) (by positivity)
        _ = 4 * Real.sqrt m := by
            have hsq := Real.mul_self_sqrt hm_pos.le
            field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
            linarith
    have ht2 : (1 - x ^ 2) ^ m ≤ 1 := pow_le_one₀ h1 h2
    linarith
  refine ⟨hmem, hP0, hroot, ?_⟩
  have hdiv : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) /
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) ≤ 5 * Real.sqrt m := by
    rw [div_le_iff₀ hsup_pos]
    exact hsup_Pd.trans (le_mul_of_one_le_right (by positivity) hsup_ge)
  exact hdiv.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast (show m ≤ 2 * m + 1 by omega))) (by norm_num))

/-- Sharpness witness for `restrictedUpperHalfDiskReal n 0`: for every `1 ≤ n`, there exists a
nonzero `P ∈ restrictedUpperHalfDiskReal n 0` having a root in `[-1, 1]` and satisfying
`‖P'‖_{[-1,1]} / ‖P‖_{[-1,1]} ≤ 5 * √n`. -/
theorem exists_mem_restrictedUpperHalfDiskReal_zero_supNorm_derivative_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ P ∈ restrictedUpperHalfDiskReal n 0, P ≠ 0 ∧
      (∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval a = 0) ∧
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) /
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) ≤
        5 * Real.sqrt n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨X, ?_, X_ne_zero, ⟨0, by norm_num, by simp⟩, ?_⟩
    · simpa using X_pow_mem_restrictedUpperHalfDiskReal (n := 1) (k := 0) (m := 1) le_rfl le_rfl
    · have hX_sup : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (X : ℝ[X]).eval x) = 1 := by
        refine le_antisymm
          (supNorm_le_of_forall_norm_le zero_le_one fun x hx ↦ by
            simpa [Real.norm_eq_abs] using abs_le.mpr hx)
          (by simpa using abs_eval_le_supNorm_Icc X (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1))
      have hXd_sup :
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (X : ℝ[X]).derivative.eval x) = 1 := by
        simp [derivative_X, supNorm_const (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))]
      rw [hX_sup, hXd_sup]
      norm_num
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      obtain ⟨hmem, hne, hroot, hle⟩ := supNorm_derivative_X_sq_sub_one_pow_div_le hm
      refine ⟨(X ^ 2 - 1) ^ m, hmem, hne, ⟨1, by norm_num, hroot⟩, hle.trans ?_⟩
      have hs2 : Real.sqrt 2 ≤ 5 := by
        calc
          Real.sqrt 2 ≤ Real.sqrt (5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 5 := Real.sqrt_sq (by norm_num)
      exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
    · have hm : 1 ≤ m := by omega
      obtain ⟨hmem, hne, hroot, hle⟩ := supNorm_derivative_X_sq_sub_one_pow_mul_X_add_one_div_le hm
      exact ⟨(X ^ 2 - 1) ^ m * (X + 1), hmem, hne, ⟨1, by norm_num, hroot⟩, hle⟩

/-- Explicit reverse-Markov upper bound over `restrictedUpperHalfDiskReal n k` across all `1 ≤ n`
and `0 ≤ k ≤ n`: there exists a nonzero `P ∈ restrictedUpperHalfDiskReal n k` having a root in
`[-1, 1]` such that `‖P'‖_{[-1,1]} / ‖P‖_{[-1,1]} ≤ 6 * √30 * (n / (k + 1)) ^ (1 / 2)`. -/
theorem exists_mem_restrictedUpperHalfDiskReal_root_Icc_supNorm_derivative_le {n k : ℕ}
    (hn : 1 ≤ n) (hkn : k ≤ n) :
    ∃ P ∈ restrictedUpperHalfDiskReal n k, P ≠ 0 ∧
      (∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval a = 0) ∧
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) /
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) ≤
        6 * Real.sqrt 30 * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  by_cases hk2 : k ≤ 2
  · obtain ⟨P, hP0_mem, hP_ne, hroot, hle⟩ :=
      exists_mem_restrictedUpperHalfDiskReal_zero_supNorm_derivative_le hn
    refine ⟨P, restrictedUpperHalfDiskReal_mono_right (Nat.zero_le k) hP0_mem, hP_ne, hroot, ?_⟩
    rw [← Real.sqrt_eq_rpow]
    have hk3 : (k : ℝ) + 1 ≤ 3 := by
      have : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      linarith
    have hn_le : (n : ℝ) ≤ 3 * ((n : ℝ) / ((k : ℝ) + 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hk1_pos]
      nlinarith
    have hs1 : 5 * Real.sqrt n ≤
        (5 * Real.sqrt 3) * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1)) := by
      calc
        5 * Real.sqrt n ≤ 5 * Real.sqrt (3 * ((n : ℝ) / ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_le) (by norm_num)
        _ = (5 * Real.sqrt 3) * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1)) := by
          rw [Real.sqrt_mul (by norm_num), mul_assoc]
    have hc : 5 * Real.sqrt 3 ≤ 6 * Real.sqrt 30 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact hle.trans (hs1.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)))
  · push Not at hk2
    by_cases h2kn : 2 * k ≤ n
    · let ν : ℕ := n / 2
      let κ : ℕ := (k - 1) / 2
      have hκ1 : 1 ≤ κ := by omega
      have h2κν : 2 * κ ≤ ν := by omega
      have hκν : (κ : ℝ) ≤ (ν : ℝ) / 2 := by
        have : 2 * (κ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast h2κν
        linarith
      have hmem : turanEvenWitness ν κ ∈ restrictedUpperHalfDiskReal n k :=
        restrictedUpperHalfDiskReal_subset_of_le_of_sub_le (by omega) (by omega)
          (turanEvenWitness_mem_restrictedUpperHalfDiskReal hκ1 (by omega))
      refine ⟨turanEvenWitness ν κ, hmem, turanEvenWitness_ne_zero hκ1 (by omega),
        ⟨1, by norm_num, eval_one_turanEvenWitness ν κ⟩,
        (supNorm_derivative_turanEvenWitness_div_le hκ1 hκν).trans ?_⟩
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hκ_pos : (0 : ℝ) < κ := by positivity
      have h8κ : (k : ℝ) + 1 ≤ 8 * (κ : ℝ) := by exact_mod_cast (show k + 1 ≤ 8 * κ by omega)
      have h2ν : 2 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * ν ≤ n by omega)
      have hfrac : (ν : ℝ) / (κ : ℝ) ≤ 4 * ((n : ℝ) / ((k : ℝ) + 1)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hκ_pos hk1_pos]
        nlinarith [show (0 : ℝ) ≤ ν by positivity]
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      calc
        2 * Real.sqrt 30 * Real.sqrt ((ν : ℝ) / (κ : ℝ))
            ≤ 2 * Real.sqrt 30 * Real.sqrt (4 * ((n : ℝ) / ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrac) (by positivity)
        _ = 4 * Real.sqrt 30 * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1)) := by
              rw [Real.sqrt_mul (by norm_num), hs4]; ring
        _ ≤ 6 * Real.sqrt 30 * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg 30]) (Real.sqrt_nonneg _)
    · push Not at h2kn
      have hhalf : 1 / 2 ≤ (n : ℝ) / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ zero_lt_two hk1_pos]
        have hkn_r : (k : ℝ) ≤ n := by exact_mod_cast hkn
        have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      by_cases hnk1 : n - k ≤ 1
      · refine ⟨X, ?_, X_ne_zero, ⟨0, by norm_num, by simp⟩, ?_⟩
        · simpa using X_pow_mem_restrictedUpperHalfDiskReal (m := 1) hnk1 hn
        · have hX_sup : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (X : ℝ[X]).eval x) = 1 := by
            refine le_antisymm
              (supNorm_le_of_forall_norm_le zero_le_one fun x hx ↦ by
                simpa [Real.norm_eq_abs] using abs_le.mpr hx)
              (by simpa using
                abs_eval_le_supNorm_Icc X (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1))
          have hXd_sup :
              supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (X : ℝ[X]).derivative.eval x) = 1 := by
            simp [derivative_X,
              supNorm_const (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))]
          rw [hX_sup, hXd_sup, div_one, ← Real.sqrt_eq_rpow]
          have h1 : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1)) := by
            have hs := Real.sqrt_le_sqrt hhalf
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
              div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)] at hs
            linarith
          have hc : Real.sqrt 2 ≤ 6 * Real.sqrt 30 := by
            refine le_of_sq_le_sq ?_ (by positivity)
            rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]
            norm_num
          exact h1.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
      · push Not at hnk1
        let ν : ℕ := n - k
        let κ : ℕ := (n - k) / 2
        have hκ1 : 1 ≤ κ := by omega
        have h2κν : 2 * κ ≤ ν := by omega
        have hκν : (κ : ℝ) ≤ (ν : ℝ) / 2 := by
          have : 2 * (κ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast h2κν
          linarith
        have hmem : turanEvenWitness ν κ ∈ restrictedUpperHalfDiskReal n k :=
          restrictedUpperHalfDiskReal_subset_of_le_of_sub_le (by omega) (by omega)
            (turanEvenWitness_mem_restrictedUpperHalfDiskReal hκ1 (by omega))
        refine ⟨turanEvenWitness ν κ, hmem, turanEvenWitness_ne_zero hκ1 (by omega),
          ⟨1, by norm_num, eval_one_turanEvenWitness ν κ⟩,
          (supNorm_derivative_turanEvenWitness_div_le hκ1 hκν).trans ?_⟩
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hκ_pos : (0 : ℝ) < κ := by positivity
        have hν3κ : (ν : ℝ) ≤ 3 * (κ : ℝ) := by exact_mod_cast (show ν ≤ 3 * κ by omega)
        have hfrac : (ν : ℝ) / (κ : ℝ) ≤ 6 * ((n : ℝ) / ((k : ℝ) + 1)) := by
          have hle3 : (ν : ℝ) / (κ : ℝ) ≤ 3 := (div_le_iff₀ hκ_pos).mpr hν3κ
          linarith
        have hs6 : Real.sqrt 6 ≤ 3 := by
          calc
            Real.sqrt 6 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 3 := Real.sqrt_sq (by norm_num)
        calc
          2 * Real.sqrt 30 * Real.sqrt ((ν : ℝ) / (κ : ℝ))
              ≤ 2 * Real.sqrt 30 * Real.sqrt (6 * ((n : ℝ) / ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrac) (by positivity)
          _ = 2 * Real.sqrt 30 * (Real.sqrt 6 * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1))) := by
                rw [Real.sqrt_mul (by norm_num)]
          _ ≤ 2 * Real.sqrt 30 * (3 * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hs6 (Real.sqrt_nonneg _)) (by positivity)
          _ = 6 * Real.sqrt 30 * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1)) := by ring

/-- Complex companion to `exists_mem_restrictedUpperHalfDiskReal_root_Icc_supNorm_derivative_le`:
for all `1 ≤ n` and `0 ≤ k ≤ n`, there exists a nonzero `P ∈ restrictedUpperHalfDiskComplex n k`
having a root in `[-1, 1]` such that
`‖P'‖_{[-1,1]} / ‖P‖_{[-1,1]} ≤ 6 * √30 * (n / (k + 1)) ^ (1 / 2)`. -/
theorem exists_mem_restrictedUpperHalfDiskComplex_root_Icc_supNorm_derivative_le {n k : ℕ}
    (hn : 1 ≤ n) (hkn : k ≤ n) :
    ∃ P ∈ restrictedUpperHalfDiskComplex n k, P ≠ 0 ∧
      (∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval (a : ℂ) = 0) ∧
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
        6 * Real.sqrt 30 * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  obtain ⟨P, hP_mem, hP_ne, ⟨a, ha, ha_root⟩, hle⟩ :=
    exists_mem_restrictedUpperHalfDiskReal_root_Icc_supNorm_derivative_le hn hkn
  refine ⟨P.map (algebraMap ℝ ℂ), hP_mem,
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP_ne, ⟨a, ha, ?_⟩, ?_⟩
  · rw [eval_map, ← Complex.coe_algebraMap, P.eval₂_at_apply, ha_root, map_zero]
  · rwa [derivative_map, supNorm_eval_map_ofReal, supNorm_eval_map_ofReal]

end FullUpperBounds

/-! ### Unit-Circle Power Polynomials and Unit-Disk Reverse-Markov Counterexamples -/

section UnitCircleCounterexample

/-- Complex polynomial `(X ^ m - 1) ^ n` of degree `m * n` whose roots are the `m`-th roots of
unity on `Metric.sphere (0 : ℂ) 1`, each with multiplicity `n`. -/
@[expose]
def unitCirclePowerPoly (m n : ℕ) : ℂ[X] := (X ^ m - 1) ^ n

/-- Unfolding equation for `Polynomial.unitCirclePowerPoly`. -/
theorem unitCirclePowerPoly_def (m n : ℕ) :
    unitCirclePowerPoly m n = (X ^ m - 1) ^ n := rfl

@[simp, grind =] theorem eval_unitCirclePowerPoly (m n : ℕ) (z : ℂ) :
    (unitCirclePowerPoly m n).eval z = (z ^ m - 1) ^ n := by
  simp [unitCirclePowerPoly_def]

/-- Right-endpoint evaluation `(unitCirclePowerPoly m n).eval 1 = 0` when `1 ≤ n`. -/
theorem eval_one_unitCirclePowerPoly (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (unitCirclePowerPoly m n).eval 1 = 0 := by
  simp [zero_pow (by omega : n ≠ 0)]

private lemma monic_unitCirclePowerPoly {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (unitCirclePowerPoly m n).Monic := by
  rw [unitCirclePowerPoly_def]
  refine (Monic.sub_of_left (monic_X_pow m) ?_).pow n
  rw [degree_one, degree_X_pow]
  exact_mod_cast (show 0 < m by omega)

/-- For `1 ≤ m`, `(unitCirclePowerPoly m n).natDegree = m * n`. -/
theorem natDegree_unitCirclePowerPoly {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (unitCirclePowerPoly m n).natDegree = m * n := by
  rw [unitCirclePowerPoly_def, natDegree_pow,
    natDegree_sub_eq_left_of_natDegree_lt (by simp; omega), natDegree_X_pow, mul_comm]

/-- For `1 ≤ m`, `unitCirclePowerPoly m n ∈ degreeLE ℂ (m * n)`. -/
theorem unitCirclePowerPoly_mem_degreeLE {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    unitCirclePowerPoly m n ∈ degreeLE ℂ (m * n) :=
  mem_degreeLE_nat_iff_natDegree_le.mpr (natDegree_unitCirclePowerPoly hm n).le

/-- For `1 ≤ m`, `unitCirclePowerPoly m n ≠ 0`. -/
theorem unitCirclePowerPoly_ne_zero {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    unitCirclePowerPoly m n ≠ 0 :=
  (monic_unitCirclePowerPoly hm n).ne_zero

/-- Every root of `unitCirclePowerPoly m n` (`1 ≤ m`) lies on the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem mem_sphere_of_mem_roots_unitCirclePowerPoly {m n : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ∈ (unitCirclePowerPoly m n).roots) :
    z ∈ Metric.sphere (0 : ℂ) 1 := by
  have hev : (z ^ m - 1) ^ n = 0 := by
    simpa using (mem_roots (unitCirclePowerPoly_ne_zero hm n)).mp hz
  have hzm : z ^ m = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hev)
  have hnorm_pow : ‖z‖ ^ m = 1 ^ m := by
    rw [one_pow, ← norm_pow, hzm, norm_one]
  rw [mem_sphere_zero_iff_norm]
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (by omega : m ≠ 0)).mp hnorm_pow

/-- For `Even m` and `2 ≤ m`, `‖unitCirclePowerPoly m n‖_{[-1,1]} = 1`. -/
theorem supNorm_eval_unitCirclePowerPoly {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) (n : ℕ) :
    supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (unitCirclePowerPoly m n).eval (x : ℂ)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine supNorm_le_of_forall_norm_le zero_le_one fun x hx ↦ ?_
    have hxm_nn : 0 ≤ x ^ m := hm_even.pow_nonneg x
    have hxm_le : x ^ m ≤ 1 := by
      rw [← abs_of_nonneg hxm_nn, abs_pow]
      exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    have hev : (unitCirclePowerPoly m n).eval (x : ℂ) = (((x ^ m - 1) ^ n : ℝ) : ℂ) := by
      simp
    rw [hev, Complex.norm_real, Real.norm_eq_abs, abs_pow,
      show |x ^ m - 1| = 1 - x ^ m by
        rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]]
    exact pow_le_one₀ (by linarith) (by linarith)
  · have h0 := norm_eval_ofReal_le_supNorm_Icc (unitCirclePowerPoly m n)
      (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    simpa [zero_pow (by omega : m ≠ 0)] using h0

private lemma one_sub_pow_mul_rpow_le {m n : ℕ} (hm2 : 2 ≤ m) (hn2 : 2 ≤ n) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1 - u) ^ (n - 1) * u ^ (((m : ℝ) - 1) / (m : ℝ)) ≤
      (1 / (n : ℝ)) ^ (((m : ℝ) - 1) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  set p : ℝ := ((m : ℝ) - 1) / (m : ℝ)
  have hp_pos : 0 < p := by
    dsimp [p]
    have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    exact div_pos (by linarith) hm_pos
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (n - 1) * t ^ p
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).pow (n - 1)).continuousOn.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn
  obtain ⟨u₀, hu₀, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one' ℝ)) hg_cont
  have hg_half_pos : 0 < g (1 / 2) := by
    dsimp [g]
    exact mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) p)
  have hgu₀_pos : 0 < g u₀ :=
    hg_half_pos.trans_le (hu₀_max (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1))
  have hu₀_ne0 : u₀ ≠ 0 := fun h0 ↦ by
    simp [g, h0, Real.zero_rpow hp_pos.ne'] at hgu₀_pos
  have hu₀_ne1 : u₀ ≠ 1 := fun h1 ↦ by
    simp [g, h1, zero_pow (by omega : n - 1 ≠ 0)] at hgu₀_pos
  have hu₀_oo : u₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hu₀.1 hu₀_ne0.symm, lt_of_le_of_ne hu₀.2 hu₀_ne1⟩
  have hloc : IsLocalMax g u₀ := hu₀_max.isLocalMax (Icc_mem_nhds hu₀_oo.1 hu₀_oo.2)
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n - 1))
      (-((n - 1 : ℕ) : ℝ) * (1 - u₀) ^ (n - 2)) u₀ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u₀ := by
      simpa using (hasDerivAt_id u₀).const_sub (1 : ℝ)
    have hp_d := hsub.pow (n - 1)
    have hn_idx : (n - 1) - 1 = n - 2 := by omega
    rw [hn_idx] at hp_d
    exact hp_d.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * u₀ ^ (p - 1)) u₀ := by
    simpa using Real.hasDerivAt_rpow_const (x := u₀) (p := p) (Or.inl hu₀_oo.1.ne')
  have hcrit := hloc.hasDerivAt_eq_zero (hd1.mul hd2)
  have hrpow_id : u₀ ^ (p - 1) * u₀ = u₀ ^ p := by
    calc
      u₀ ^ (p - 1) * u₀ = u₀ ^ (p - 1) * u₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u₀ ^ ((p - 1) + 1) := (Real.rpow_add hu₀_oo.1 (p - 1) 1).symm
      _ = u₀ ^ p := by ring_nf
  have hpow_split : (1 - u₀) ^ (n - 1) = (1 - u₀) ^ (n - 2) * (1 - u₀) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hmul_u₀ : ((1 - u₀) ^ (n - 2) * u₀ ^ p) *
      (-((n - 1 : ℕ) : ℝ) * u₀ + p * (1 - u₀)) = 0 := by
    have h := congrArg (· * u₀) hcrit
    rw [zero_mul, add_mul, hpow_split] at h
    calc
      ((1 - u₀) ^ (n - 2) * u₀ ^ p) * (-((n - 1 : ℕ) : ℝ) * u₀ + p * (1 - u₀))
          = (-((n - 1 : ℕ) : ℝ) * (1 - u₀) ^ (n - 2) * u₀ ^ p) * u₀ +
              ((1 - u₀) ^ (n - 2) * (1 - u₀) * p) * (u₀ ^ (p - 1) * u₀) := by
            rw [hrpow_id]; ring
      _ = (-((n - 1 : ℕ) : ℝ) * (1 - u₀) ^ (n - 2) * u₀ ^ p) * u₀ +
            ((1 - u₀) ^ (n - 2) * (1 - u₀) * (p * u₀ ^ (p - 1))) * u₀ := by ring
      _ = 0 := h
  have hpos_fac : 0 < (1 - u₀) ^ (n - 2) * u₀ ^ p :=
    mul_pos (pow_pos (sub_pos.mpr hu₀_oo.2) _) (Real.rpow_pos_of_pos hu₀_oo.1 p)
  have hlin : -((n - 1 : ℕ) : ℝ) * u₀ + p * (1 - u₀) = 0 :=
    (mul_eq_zero.mp hmul_u₀).resolve_left hpos_fac.ne'
  have hu₀_le : u₀ ≤ 1 / (n : ℝ) := by
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hn1_cast] at hlin
    have hmn : ((m : ℝ) * (n : ℝ) - 1) * u₀ = (m : ℝ) - 1 := by
      have hm_mul := congrArg ((m : ℝ) * ·) hlin
      rw [show p = ((m : ℝ) - 1) / (m : ℝ) from rfl] at hm_mul
      field_simp [hm_pos.ne'] at hm_mul
      linarith
    have hmn_pos : 0 < (m : ℝ) * (n : ℝ) - 1 := by
      have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    have hu₀_eq : u₀ = ((m : ℝ) - 1) / ((m : ℝ) * (n : ℝ) - 1) :=
      eq_div_of_mul_eq hmn_pos.ne' (by linarith)
    rw [hu₀_eq, div_le_div_iff₀ hmn_pos hn_pos]
    have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith
  have h1u₀_le : (1 - u₀) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ (by linarith [hu₀_oo.2]) (by linarith [hu₀_oo.1])
  calc
    g u ≤ g u₀ := hu₀_max hu
    _ = (1 - u₀) ^ (n - 1) * u₀ ^ p := rfl
    _ ≤ 1 * (1 / (n : ℝ)) ^ p :=
        mul_le_mul h1u₀_le (Real.rpow_le_rpow hu₀_oo.1.le hu₀_le hp_pos.le)
          (Real.rpow_nonneg hu₀_oo.1.le p) zero_le_one
    _ = (1 / (n : ℝ)) ^ p := one_mul _

/-- For `Even m`, `2 ≤ m`, and `1 ≤ n`,
`‖(unitCirclePowerPoly m n)'‖_{[-1,1]} ≤ m * n ^ (1 / m)`. -/
theorem supNorm_derivative_unitCirclePowerPoly_le_mul_rpow {m n : ℕ} (hm_even : Even m)
    (hm2 : 2 ≤ m) (hn : 1 ≤ n) :
    supNorm (Set.Icc (-1 : ℝ) 1)
        (fun x : ℝ ↦ (unitCirclePowerPoly m n).derivative.eval (x : ℂ)) ≤
      (m : ℝ) * (n : ℝ) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  refine supNorm_le_of_forall_norm_le (by positivity) fun x hx ↦ ?_
  have hPd : (unitCirclePowerPoly m n).derivative =
      C ((m * n : ℕ) : ℂ) * (X ^ m - 1) ^ (n - 1) * X ^ (m - 1) := by
    rw [unitCirclePowerPoly_def, derivative_pow, derivative_sub, derivative_X_pow, derivative_one]
    push_cast
    simp only [C_mul, C_eq_natCast]
    ring
  have hxm_nn : 0 ≤ x ^ m := hm_even.pow_nonneg x
  have hxm_eq_abs : x ^ m = |x| ^ m := by rw [← abs_pow, abs_of_nonneg hxm_nn]
  have hu_mem : |x| ^ m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (abs_nonneg x) m, pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)⟩
  have hnorm_ev : ‖(unitCirclePowerPoly m n).derivative.eval (x : ℂ)‖ =
      (m : ℝ) * (n : ℝ) * ((1 - |x| ^ m) ^ (n - 1) * |x| ^ (m - 1)) := by
    rw [hPd]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    have hsub_eq : ‖(x : ℂ) ^ m - 1‖ = 1 - |x| ^ m := by
      have hc : (x : ℂ) ^ m - 1 = ((x ^ m - 1 : ℝ) : ℂ) := by simp
      rw [hc, Complex.norm_real, Real.norm_eq_abs, ← abs_neg, neg_sub, hxm_eq_abs,
        abs_of_nonneg (by linarith [hu_mem.2])]
    rw [hsub_eq]
    push_cast
    ring
  rw [hnorm_ev]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, mul_one, Real.one_rpow]
    have hpow_le : |x| ^ (m - 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    exact (mul_le_mul_of_nonneg_left hpow_le hm_pos.le).trans_eq (mul_one _)
  · set p : ℝ := ((m : ℝ) - 1) / (m : ℝ)
    have hrpow_abs : (|x| ^ m) ^ p = |x| ^ (m - 1) := by
      rw [← Real.rpow_natCast |x| m, ← Real.rpow_mul (abs_nonneg x)]
      have hexp : (m : ℝ) * p = ((m - 1 : ℕ) : ℝ) := by
        dsimp [p]
        rw [Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ hm_pos.ne']
      rw [hexp, Real.rpow_natCast]
    have hg_le := one_sub_pow_mul_rpow_le hm2 hn2 hu_mem
    rw [hrpow_abs] at hg_le
    have hn_rpow : (n : ℝ) * (1 / (n : ℝ)) ^ p = (n : ℝ) ^ (1 / (m : ℝ)) := by
      rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
      calc
        (n : ℝ) * (n : ℝ) ^ (-p) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-p) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + -p) := (Real.rpow_add hn_pos 1 (-p)).symm
        _ = (n : ℝ) ^ (1 / (m : ℝ)) := by
              congr 1
              dsimp [p]
              field_simp [hm_pos.ne']
              ring
    calc
      (m : ℝ) * (n : ℝ) * ((1 - |x| ^ m) ^ (n - 1) * |x| ^ (m - 1))
          ≤ (m : ℝ) * (n : ℝ) * (1 / (n : ℝ)) ^ p :=
            mul_le_mul_of_nonneg_left hg_le (by positivity)
      _ = (m : ℝ) * ((n : ℝ) * (1 / (n : ℝ)) ^ p) := by ring
      _ = (m : ℝ) * (n : ℝ) ^ (1 / (m : ℝ)) := by rw [hn_rpow]

/-- For `0 < ε ≤ 1`, `Even m` satisfying `1 / ε < m ≤ 1 / ε + 2`, and `1 ≤ n`,
`unitCirclePowerPoly m n` satisfies
`‖P'‖_{[-1,1]} ≤ (1 / ε + 2) ^ (1 - ε) * (m * n) ^ ε * ‖P‖_{[-1,1]}`. -/
theorem supNorm_derivative_unitCirclePowerPoly_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {m : ℕ} (hm_even : Even m) (hm_gt : 1 / ε < (m : ℝ)) (hm_le : (m : ℝ) ≤ 1 / ε + 2)
    {n : ℕ} (hn : 1 ≤ n) :
    supNorm (Set.Icc (-1 : ℝ) 1)
        (fun x : ℝ ↦ (unitCirclePowerPoly m n).derivative.eval (x : ℂ)) ≤
      (1 / ε + 2) ^ (1 - ε) * ((m * n : ℕ) : ℝ) ^ ε *
        supNorm (Set.Icc (-1 : ℝ) 1)
          (fun x : ℝ ↦ (unitCirclePowerPoly m n).eval (x : ℂ)) := by
  have h1ε : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
  have hm_gt1 : 1 < (m : ℝ) := lt_of_le_of_lt h1ε hm_gt
  have hm_nat_gt1 : 1 < m := by exact_mod_cast hm_gt1
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1m_le_ε : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    exact ((div_lt_iff₀ hε).mp hm_gt).le.trans_eq (mul_comm _ _)
  rw [supNorm_eval_unitCirclePowerPoly hm_even hm2 n, mul_one]
  refine (supNorm_derivative_unitCirclePowerPoly_le_mul_rpow hm_even hm2 hn).trans ?_
  calc
    (m : ℝ) * (n : ℝ) ^ (1 / (m : ℝ))
        ≤ (m : ℝ) * (n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 h1m_le_ε) hm_pos.le
    _ = ((m : ℝ) ^ (1 - ε) * (m : ℝ) ^ ε) * (n : ℝ) ^ ε := by
          rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
    _ = (m : ℝ) ^ (1 - ε) * ((m * n : ℕ) : ℝ) ^ ε := by
          push_cast
          rw [mul_assoc, ← Real.mul_rpow hm_pos.le (by positivity)]
    _ ≤ (1 / ε + 2) ^ (1 - ε) * ((m * n : ℕ) : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hm_pos.le hm_le (sub_nonneg.mpr hε1)) (by positivity)

/-- For every `0 < ε`, every even `m` satisfying `1 / ε < m ≤ 1 / ε + 2`, and every `1 ≤ n`,
there exists `P ∈ degreeLE ℂ (m * n)` of degree `m * n` with all roots on `Metric.sphere 0 1`
such that `‖P'‖_{[-1,1]} ≤ (1 / ε + 2) ^ (1 - ε) * (m * n) ^ ε * ‖P‖_{[-1,1]}`. -/
theorem exists_roots_sphere_supNorm_derivative_le_of_even {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm_even : Even m) (hm_gt : 1 / ε < (m : ℝ)) (hm_le : (m : ℝ) ≤ 1 / ε + 2)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ P ∈ degreeLE ℂ (m * n), P.natDegree = m * n ∧
      (∀ z ∈ P.roots, z ∈ Metric.sphere (0 : ℂ) 1) ∧
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ≤
        (1 / ε + 2) ^ (1 - ε) * ((m * n : ℕ) : ℝ) ^ ε *
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) := by
  rcases le_or_gt ε 1 with hε1 | hε_gt1
  · have hm_pos_r : 0 < (m : ℝ) := lt_trans (by positivity) hm_gt
    have hm1 : 1 ≤ m := by
      have : 0 < m := by exact_mod_cast hm_pos_r
      omega
    exact ⟨unitCirclePowerPoly m n, unitCirclePowerPoly_mem_degreeLE hm1 n,
      natDegree_unitCirclePowerPoly hm1 n,
      fun _ hz ↦ mem_sphere_of_mem_roots_unitCirclePowerPoly hm1 hz,
      supNorm_derivative_unitCirclePowerPoly_le hε hε1 hm_even hm_gt hm_le hn⟩
  · have hm_pos_r : 0 < (m : ℝ) := lt_trans (by positivity) hm_gt
    have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
    have hm_lt3 : (m : ℝ) < 3 := by
      have h1ε : 1 / ε < 1 := (div_lt_one hε).mpr hε_gt1
      linarith
    have hm_nat_lt3 : m < 3 := by exact_mod_cast hm_lt3
    have hm_eq2 : m = 2 := by
      rcases hm_even with ⟨k, rfl⟩
      omega
    subst hm_eq2
    let Q : ℂ[X] := (X ^ 2 + 1) ^ n
    have hfac : (X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X - C (-Complex.I)) := by
      have hmul : (X - C Complex.I) * (X - C (-Complex.I)) = X ^ 2 - C (Complex.I ^ 2) := by
        rw [map_neg, map_pow]
        ring
      rw [hmul, Complex.I_sq, map_neg, map_one, sub_neg_eq_add]
    have hmon_base : (X ^ 2 + 1 : ℂ[X]).Monic :=
      hfac ▸ (monic_X_sub_C Complex.I).mul (monic_X_sub_C (-Complex.I))
    have hdeg_base : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
      rw [hfac, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
        natDegree_X_sub_C, natDegree_X_sub_C]
    have hQ_monic : Q.Monic := hmon_base.pow n
    have hQ_deg : Q.natDegree = 2 * n := by
      dsimp [Q]; rw [natDegree_pow, hdeg_base, mul_comm]
    have hQ_roots : ∀ z ∈ Q.roots, z ∈ Metric.sphere (0 : ℂ) 1 := fun z hz ↦ by
      have hev : (z ^ 2 + 1) ^ n = 0 := by simpa [Q] using (mem_roots hQ_monic.ne_zero).mp hz
      have hz2 : z ^ 2 = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hev)
      have hnorm2 : ‖z‖ ^ 2 = 1 ^ 2 := by rw [one_pow, ← norm_pow, hz2, norm_neg, norm_one]
      rw [mem_sphere_zero_iff_norm]
      exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (by norm_num : 2 ≠ 0)).mp hnorm2
    have hQ_sup : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ Q.eval (x : ℂ)) = (2 : ℝ) ^ n := by
      refine le_antisymm ?_ ?_
      · refine supNorm_le_of_forall_norm_le (by positivity) fun x hx ↦ ?_
        have hev : Q.eval (x : ℂ) = (((x ^ 2 + 1) ^ n : ℝ) : ℂ) := by simp [Q]
        have hx2 : x ^ 2 + 1 ≤ 2 := by nlinarith [hx.1, hx.2]
        rw [hev, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (by positivity) n)]
        exact pow_le_pow_left₀ (by positivity) hx2 n
      · have h1 := norm_eval_ofReal_le_supNorm_Icc Q (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
        have hev1 : ‖Q.eval ((1 : ℝ) : ℂ)‖ = (2 : ℝ) ^ n := by
          simp [Q, show (1 : ℂ) + 1 = 2 by norm_num]
        rwa [hev1] at h1
    have hQd_sup : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ≤
        (n : ℝ) * (2 : ℝ) ^ n := by
      refine supNorm_le_of_forall_norm_le (by positivity) fun x hx ↦ ?_
      have hQd : Q.derivative = C (2 * (n : ℂ)) * X * (X ^ 2 + 1) ^ (n - 1) := by
        dsimp [Q]
        rw [derivative_pow, derivative_add, derivative_X_pow, derivative_one]
        simp only [C_mul, C_ofNat, C_eq_natCast]
        ring
      rw [hQd]
      simp only [eval_mul, eval_C, eval_X, eval_pow, eval_add, eval_one, norm_mul, norm_pow,
        Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hx_abs : |x| ≤ 1 := abs_le.mpr hx
      have hx2_norm : ‖(x : ℂ) ^ 2 + 1‖ ≤ 2 := by
        have hc : (x : ℂ) ^ 2 + 1 = ((x ^ 2 + 1 : ℝ) : ℂ) := by simp
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hx.1, hx.2]
      have hpow_2 : 2 * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
      calc
        2 * (n : ℝ) * |x| * ‖(x : ℂ) ^ 2 + 1‖ ^ (n - 1)
            ≤ 2 * (n : ℝ) * 1 * (2 : ℝ) ^ (n - 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx_abs (by positivity))
                (pow_le_pow_left₀ (norm_nonneg _) hx2_norm (n - 1))
                (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = (n : ℝ) * (2 * (2 : ℝ) ^ (n - 1)) := by ring
        _ = (n : ℝ) * (2 : ℝ) ^ n := by rw [hpow_2]
    set a : ℝ := 1 / ε + 2
    have ha_pos : 0 < a := by positivity
    have hexp_half_lt2 : Real.exp (1 / 2) < 2 := by
      have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
        rw [sq, ← Real.exp_add, add_halves]
        linarith [Real.exp_one_lt_d9]
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_two hsq
    have ha_div_rpow : (a / 2) ^ ε < a := by
      have h1 : a / 2 ≤ Real.exp (1 / (2 * ε)) := by
        have heq : a / 2 = 1 / (2 * ε) + 1 := by dsimp [a]; field_simp [hε.ne']
        rw [heq]
        exact Real.add_one_le_exp _
      have h2 : (a / 2) ^ ε ≤ Real.exp (1 / 2) := by
        calc
          (a / 2) ^ ε ≤ (Real.exp (1 / (2 * ε))) ^ ε :=
            Real.rpow_le_rpow (by positivity) h1 hε.le
          _ = Real.exp (1 / (2 * ε) * ε) := (Real.exp_mul _ _).symm
          _ = Real.exp (1 / 2) := by congr 1; field_simp [hε.ne']
      have h2_lt_a : 2 < a := by dsimp [a]; linarith [show 0 < 1 / ε by positivity]
      exact h2.trans_lt (hexp_half_lt2.trans h2_lt_a)
    have hconst_gt1 : 1 ≤ a ^ (1 - ε) * (2 : ℝ) ^ ε := by
      have hsplit : a = a ^ ε * a ^ (1 - ε) := by
        calc
          a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
          _ = a ^ (ε + (1 - ε)) := by ring_nf
          _ = a ^ ε * a ^ (1 - ε) := Real.rpow_add ha_pos ε (1 - ε)
      have h1 : a ^ ε / (2 : ℝ) ^ ε ≤ a ^ ε * a ^ (1 - ε) := by
        rw [← Real.div_rpow ha_pos.le zero_le_two, ← hsplit]
        exact ha_div_rpow.le
      have h2 := (div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two ε)).mp h1
      have haε_pos : 0 < a ^ ε := Real.rpow_pos_of_pos ha_pos ε
      exact le_of_mul_le_mul_left (by linarith) haε_pos
    have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ ε := by
      have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa using Real.rpow_le_rpow_of_exponent_le hn1_r hε_gt1.le
    refine ⟨Q, mem_degreeLE_nat_iff_natDegree_le.mpr hQ_deg.le, hQ_deg, hQ_roots, ?_⟩
    rw [hQ_sup]
    refine hQd_sup.trans ?_
    have hprod : (n : ℝ) ≤ a ^ (1 - ε) * ((2 * n : ℕ) : ℝ) ^ ε := by
      push_cast
      rw [Real.mul_rpow zero_le_two (by positivity), ← mul_assoc]
      calc
        (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ (a ^ (1 - ε) * (2 : ℝ) ^ ε) * (n : ℝ) ^ ε :=
          mul_le_mul hconst_gt1 hn_le_rpow (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hprod (by positivity)

/-- For every `0 < ε`, there exists an even integer `m` with `1 / ε < m ≤ 1 / ε + 2` such that for
every `1 ≤ n` there is a polynomial `P ∈ degreeLE ℂ (m * n)` of degree `m * n` having all its
roots on `Metric.sphere 0 1` and satisfying
`‖P'‖_{[-1,1]} ≤ (1 / ε + 2) ^ (1 - ε) * (m * n) ^ ε * ‖P‖_{[-1,1]}`. -/
theorem exists_even_and_roots_sphere_supNorm_derivative_le {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, Even m ∧ 1 / ε < (m : ℝ) ∧ (m : ℝ) ≤ 1 / ε + 2 ∧
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        ∃ P ∈ degreeLE ℂ (m * n), P.natDegree = m * n ∧
          (∀ z ∈ P.roots, z ∈ Metric.sphere (0 : ℂ) 1) ∧
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ≤
            (1 / ε + 2) ^ (1 - ε) * ((m * n : ℕ) : ℝ) ^ ε *
              supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) := by
  let m : ℕ := 2 * (⌊1 / (2 * ε)⌋₊ + 1)
  have hm_even : Even m := ⟨⌊1 / (2 * ε)⌋₊ + 1, by dsimp [m]; ring⟩
  have hm_gt : 1 / ε < (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (2 * ε))
    have h2 : 1 / ε < 2 * ((⌊1 / (2 * ε)⌋₊ : ℝ) + 1) := by
      have heq : 1 / ε = 2 * (1 / (2 * ε)) := by field_simp [hε.ne']
      linarith
    simpa [m, mul_add] using h2
  have hm_le : (m : ℝ) ≤ 1 / ε + 2 := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * ε))
    have h2 : 2 * ((⌊1 / (2 * ε)⌋₊ : ℝ) + 1) ≤ 1 / ε + 2 := by
      have heq : 2 * (1 / (2 * ε)) = 1 / ε := by field_simp [hε.ne']
      linarith
    simpa [m, mul_add] using h2
  exact ⟨m, hm_even, hm_gt, hm_le, fun n hn ↦
    exists_roots_sphere_supNorm_derivative_le_of_even hε hm_even hm_gt hm_le hn⟩

/-- No positive constant `c₁ > 0` can satisfy a reverse-Markov lower bound
`c₁ * √N * ‖P‖_{[-1,1]} ≤ ‖P'‖_{[-1,1]}` across all `1 ≤ N` and all nonzero `P ∈ degreeLE ℂ N`
having `N` roots in `Metric.closedBall 0 1` and at least one root in `[-1, 1]`. -/
theorem not_exists_pos_const_closedBall_lower_bound :
    ¬ ∃ c₁ > (0 : ℝ), ∀ ⦃N : ℕ⦄, 1 ≤ N → ∀ ⦃P : ℂ[X]⦄,
      P ∈ degreeLE ℂ N → P ≠ 0 →
      (∃ s : Multiset ℂ, s ≤ P.roots ∧ s.card = N ∧
        ∀ z ∈ s, z ∈ Metric.closedBall (0 : ℂ) 1) →
      (∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval (a : ℂ) = 0) →
      c₁ * Real.sqrt N * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
  rintro ⟨c₁, hc₁_pos, hbound⟩
  let k : ℕ := ⌊2 / c₁⌋₊ + 1
  have hk_pos : 1 ≤ k := by omega
  have hk_gt : 2 / c₁ < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (2 / c₁)
  let n : ℕ := k ^ 4
  have hn1 : 1 ≤ n := one_le_pow₀ hk_pos
  let N : ℕ := 4 * n
  let P : ℂ[X] := unitCirclePowerPoly 4 n
  have h4_1 : (1 : ℕ) ≤ 4 := by norm_num
  have h4_2 : (2 : ℕ) ≤ 4 := by norm_num
  have h4_even : Even (4 : ℕ) := ⟨2, rfl⟩
  have hroots_card : P.roots.card = N :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans (natDegree_unitCirclePowerPoly h4_1 n)
  have hroots_ball : ∀ z ∈ P.roots, z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦
    Metric.sphere_subset_closedBall (mem_sphere_of_mem_roots_unitCirclePowerPoly h4_1 hz)
  have hroot_Icc : ∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval (a : ℂ) = 0 :=
    ⟨1, by norm_num, by simp [P, zero_pow (by omega : n ≠ 0)]⟩
  have hlow := hbound (by omega : 1 ≤ N) (unitCirclePowerPoly_mem_degreeLE h4_1 n)
    (unitCirclePowerPoly_ne_zero h4_1 n) ⟨P.roots, le_rfl, hroots_card, hroots_ball⟩ hroot_Icc
  have hhigh := supNorm_derivative_unitCirclePowerPoly_le_mul_rpow h4_even h4_2 hn1
  rw [supNorm_eval_unitCirclePowerPoly h4_even h4_2 n, mul_one] at hlow
  have hle : c₁ * Real.sqrt N ≤ 4 * (n : ℝ) ^ (1 / (4 : ℝ)) := by
    simpa [P] using hlow.trans hhigh
  have hk_r_pos : (0 : ℝ) < k := by positivity
  have hsqrt_N : Real.sqrt N = 2 * (k : ℝ) ^ 2 := by
    have hN_cast : (N : ℝ) = (2 * (k : ℝ) ^ 2) ^ 2 := by
      dsimp [N, n]; push_cast; ring
    rw [hN_cast, Real.sqrt_sq (by positivity)]
  have hrpow_n : (n : ℝ) ^ (1 / (4 : ℝ)) = (k : ℝ) := by
    have hn_cast : (n : ℝ) = (k : ℝ) ^ (4 : ℝ) := by
      dsimp [n]; push_cast; norm_num
    rw [hn_cast, ← Real.rpow_mul hk_r_pos.le]
    norm_num
  rw [hsqrt_N, hrpow_n] at hle
  have hc₁_mul : 4 < 2 * c₁ * (k : ℝ) := by
    have h := (div_lt_iff₀ hc₁_pos).mp hk_gt
    linarith
  nlinarith

end UnitCircleCounterexample

end Papers.arxiv_1909_10118

end
