module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_1909_10118.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exterior Decay and Derivative-Variation Bounds for Incomplete Polynomials

Quantitative exterior decay estimates, square-root-weighted tail bounds, explicit Bernstein-tail
extremal witnesses, and two-sided derivative-to-variation infimum bounds for incomplete real
polynomials on `[0, 1]` from Tamás Erdélyi, *Turán-type reverse Markov inequalities for
polynomials with restricted zeros* (`arXiv:1909.10118v1`), formalized under standard Lean axioms
inside `namespace Papers.arxiv_1909_10118`:

1. **Exterior decay of incomplete polynomials (`abs_eval_X_pow_mul_le_rpow_mul_supNorm`)**:
   for `1 ≤ k ≤ n - 1`, `R ∈ degreeLE ℝ k`, and `S = X ^ (n - k) * R`,
   `|S(x)| ≤ x ^ ((n - k) / 2) * ‖S‖_{[0,1]}` for every `x ∈ [0, 1 - 10 k / (n - k)]`.
2. **Square-root-weighted tail decay on `[10 (2 k + 1) / n, 1]`**:
   quantitative decay `abs_rpow_half_mul_eval_one_sub_X_pow_mul_le_rpow_mul`, strict inequality
   `abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt` for `V ≠ 0`, unconditional non-strict bound
   `abs_rpow_half_mul_eval_one_sub_X_pow_mul_le`, and the `V = 0` sharpness witness
   `not_abs_rpow_half_mul_eval_lt_zero`.
3. **Derivative-to-variation bounds and explicit Bernstein witness on `incompleteRealPolys`**:
   the lower bound `mul_intervalDerivVariation_le_supNorm_derivative` with constant `c₃ = 1 / 12`,
   the explicit Bernstein-tail antiderivative `incompleteBernsteinWitness` achieving ratio `n / k`
   (`c₄ = 1`), the `ℝ≥0∞` infimum chains `incompleteRealPolys_deriv_variation_bounds_explicit` and
   `incompleteRealPolys_deriv_variation_bounds`, the real `sInf` companion
   `incompleteRealPolys_deriv_sInf_bounds`, and the upper-bound witness theorem
   `exists_mem_incompleteRealPolys_supNorm_derivative_le`.

## Main declarations

* `abs_eval_X_pow_mul_le_rpow_mul_supNorm`
* `abs_rpow_half_mul_eval_one_sub_X_pow_mul_le_rpow_mul`,
  `abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt`,
  `abs_rpow_half_mul_eval_one_sub_X_pow_mul_le`,
  `not_abs_rpow_half_mul_eval_lt_zero`
* `mul_intervalDerivVariation_le_supNorm_derivative`, `incompleteBernsteinWitness`,
  `incompleteBernsteinWitness_mem_incompleteRealPolys`, `derivative_incompleteBernsteinWitness`,
  `eval_one_incompleteBernsteinWitness`, `supNorm_eval_incompleteBernsteinWitness`,
  `supNorm_derivative_incompleteBernsteinWitness`,
  `exists_mem_incompleteRealPolys_supNorm_derivative_le`,
  `incompleteRealPolys_deriv_variation_bounds_explicit`,
  `incompleteRealPolys_deriv_variation_bounds`, `nonempty_incompleteRealPolys_eval_one_ne_zero`,
  `incompleteRealPolys_deriv_sInf_bounds`

## Source correspondence

* `arXiv:1909.10118v1`, Section 3, Lemma 3.5: `abs_eval_X_pow_mul_le_rpow_mul_supNorm`.
* `arXiv:1909.10118v1`, Section 3, Lemma 3.6 & `(3.1)`–`(3.2)`:
  `abs_rpow_half_mul_eval_one_sub_X_pow_mul_le_rpow_mul`,
  `abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt`,
  `abs_rpow_half_mul_eval_one_sub_X_pow_mul_le`,
  `not_abs_rpow_half_mul_eval_lt_zero`.
* `arXiv:1909.10118v1`, Section 3, Lemma 3.4 & Section 4, `(4.16)`:
  `mul_intervalDerivVariation_le_supNorm_derivative`, `incompleteBernsteinWitness`,
  `exists_mem_incompleteRealPolys_supNorm_derivative_le`,
  `incompleteRealPolys_deriv_variation_bounds_explicit`,
  `incompleteRealPolys_deriv_variation_bounds`, `incompleteRealPolys_deriv_sInf_bounds`.

## Implementation notes

* The strict inequality in Lemma 3.6 holds under `V ≠ 0`
  (`abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt`), while the non-strict inequality holds
  unconditionally (`abs_rpow_half_mul_eval_one_sub_X_pow_mul_le`); see `README.md` for the `V = 0`
  boundary note (`not_abs_rpow_half_mul_eval_lt_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_1909_10118

open scoped ENNReal NNReal Polynomial
open MeasureTheory

open Polynomial

/-! ### Exterior Decay of Incomplete Polynomials on `[0, 1 - 10 k / (n - k)]` -/

section ExteriorDecay

private lemma eval_T_nineteen_le (j : ℕ) :
    (Chebyshev.T ℝ j).eval (19 : ℝ) ≤ (38 : ℝ) ^ j := by
  rcases j with _ | j
  · simp
  · induction j with
    | zero => norm_num
    | succ i ih =>
      have h0 : (0 : ℝ) ≤ (Chebyshev.T ℝ i).eval 19 :=
        zero_le_one.trans (Chebyshev.one_le_eval_T_real i (by norm_num))
      have hrec : Chebyshev.T ℝ ((i + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((i + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (i : ℤ) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
          Chebyshev.T_add_two ℝ (i : ℤ)
      have hev : (Chebyshev.T ℝ (i + 2 : ℕ)).eval (19 : ℝ) =
          38 * (Chebyshev.T ℝ (i + 1 : ℕ)).eval (19 : ℝ) -
            (Chebyshev.T ℝ i).eval (19 : ℝ) := by
        have h := congrArg (eval (19 : ℝ)) hrec
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
        linarith
      rw [hev, pow_succ' (38 : ℝ) (i + 1)]
      linarith

private lemma eval_T_nineteen_le_exp (k : ℕ) :
    (Chebyshev.T ℝ k).eval (19 : ℝ) ≤ Real.exp (4 * (k : ℝ)) := by
  have h38 : (38 : ℝ) ≤ Real.exp 4 := by
    have hexp1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp4 : (2.71 : ℝ) ^ 4 < Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    linarith [show (38 : ℝ) < (2.71 : ℝ) ^ 4 by norm_num]
  calc
    (Chebyshev.T ℝ k).eval (19 : ℝ)
        ≤ (38 : ℝ) ^ k := eval_T_nineteen_le k
    _ ≤ (Real.exp 4) ^ k := pow_le_pow_left₀ (by norm_num) h38 k
    _ = Real.exp (4 * (k : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]

private lemma abs_eval_le_eval_T_nineteen_mul {R : ℝ[X]} {k : ℕ} (hR : R ∈ degreeLE ℝ k)
    {a x B : ℝ} (ha : a < 1) (hx : x = 10 * a - 9)
    (hB : ∀ t ∈ Set.Icc a 1, |R.eval t| ≤ B) :
    |R.eval x| ≤ (Chebyshev.T ℝ k).eval (19 : ℝ) * B := by
  let L : ℝ[X] := C ((a + 1) / 2) - C ((1 - a) / 2) * X
  let q : ℝ[X] := R.comp L
  have hL_deg : L.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hq_deg : q.degree ≤ k := by
    refine degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
    calc q.natDegree ≤ R.natDegree * L.natDegree := natDegree_comp_le
      _ ≤ k * 1 := Nat.mul_le_mul (mem_degreeLE_nat_iff_natDegree_le.mp hR) hL_deg
      _ = k := mul_one k
  have hq_bnd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |q.eval s| ≤ B := fun s hs ↦ by
    have hLs : L.eval s ∈ Set.Icc a 1 := by
      simp only [L, eval_sub, eval_C, eval_mul, eval_X, Set.mem_Icc]
      constructor <;> nlinarith [hs.1, hs.2, ha]
    simpa [q, eval_comp] using hB (L.eval s) hLs
  have hq19 : q.eval 19 = R.eval x := by
    simp only [q, L, eval_comp, eval_sub, eval_C, eval_mul, eval_X]
    congr 1; linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, ha.le⟩)
  rcases hB0.eq_or_lt with hB_eq | hB_pos
  · have hq0 : q = 0 := by
      by_contra hne
      have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
      obtain ⟨s, hs, hns⟩ := (hinf.sdiff q.roots.toFinset.finite_toSet).nonempty
      have hs0 : q.eval s = 0 := abs_le.mp (hq_bnd s hs) |> fun h ↦ by linarith
      exact hns (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hs0))
    rw [← hq19, hq0, eval_zero, abs_zero, ← hB_eq, mul_zero]
  · have hstep : ∀ σ : ℝ, |σ| = 1 → σ * (B⁻¹ * q.eval 19) ≤ (Chebyshev.T ℝ k).eval 19 := by
      intro σ hσ
      let p : ℝ[X] := C (σ * B⁻¹) * q
      have hp_deg : p.degree ≤ k :=
        (degree_mul_le _ _).trans (by grw [degree_C_le, zero_add, hq_deg])
      have hp_bnd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |p.eval s| ≤ 1 := fun s hs ↦ by
        rw [show p.eval s = σ * (B⁻¹ * q.eval s) by simp [p, mul_assoc], abs_mul, hσ, one_mul,
          abs_mul, abs_of_pos (inv_pos.mpr hB_pos), inv_mul_le_iff₀ hB_pos, mul_one]
        exact hq_bnd s hs
      have hle := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := k) (k := 0)
        (x := 19) (by norm_num) hp_deg hp_bnd
      simpa [p, mul_assoc] using hle
    have habs : |B⁻¹ * q.eval 19| ≤ (Chebyshev.T ℝ k).eval 19 := abs_le.mpr
      ⟨neg_le.mp (by simpa using hstep (-1) (by norm_num)), by simpa using hstep 1 (by norm_num)⟩
    rw [abs_mul, abs_of_pos (inv_pos.mpr hB_pos), inv_mul_le_iff₀ hB_pos, mul_comm, hq19] at habs
    exact habs

private lemma four_fifths_mul_le_two_log_sub_log {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    4 / 5 * h ≤ 2 * Real.log (1 - h / 10) - Real.log (1 - h) := by
  let φ : ℝ → ℝ := fun u ↦ 2 * Real.log (1 - u / 10) - Real.log (1 - u)
  have hderiv : ∀ u ∈ Set.Icc 0 h,
      HasDerivAt φ (2 * (-(1 / 10) / (1 - u / 10)) - (-1 / (1 - u))) u := fun u hu ↦ by
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hu10 : 1 - u / 10 ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t / 10) (-(1 / 10)) u := by
      simpa using ((hasDerivAt_id u).div_const (10 : ℝ)).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    exact ((hd1.log hu10).const_mul 2).sub (hd2.log hu1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun u ↦ 2 * (-(1 / 10) / (1 - u / 10)) - (-1 / (1 - u))) hh0
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hderiv u ⟨hu.1.le, hu.2.le⟩)
  have hc1 : 0 < 1 - c := by linarith [hc.2, hh1]
  have hc10 : 0 < 1 - c / 10 := by linarith [hc.2, hh1]
  have hc10' : 0 < 10 - c := by linarith [hc.2, hh1]
  have hge : 4 / 5 ≤ 2 * (-(1 / 10) / (1 - c / 10)) - (-1 / (1 - c)) := by
    rw [show 2 * (-(1 / 10) / (1 - c / 10)) - (-1 / (1 - c)) =
        (8 + c) / (10 * (1 - c) * (1 - c / 10)) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hc.1 (show 0 < 49 - 4 * c by linarith [hc.2, hh1])]
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, sub_zero, eq_div_iff hh0.ne'] at hslope
  dsimp only [φ] at hslope
  nlinarith

/-- **Pointwise exterior decay for incomplete polynomials on `[0, 1 - 10 k / (n - k)]`**: if
`1 ≤ k ≤ n - 1` and `R ∈ degreeLE ℝ k`, then `S = X ^ (n - k) * R` satisfies
`|S.eval x| ≤ x ^ ((n - k) / 2) * ‖S‖_{[0,1]}` for all `x ∈ [0, 1 - 10 k / (n - k)]`. -/
theorem abs_eval_X_pow_mul_le_rpow_mul_supNorm {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1)
    {R : ℝ[X]} (hR : R ∈ degreeLE ℝ k) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 - 10 * (k : ℝ) / ((n : ℝ) - (k : ℝ)))) :
    |(X ^ (n - k) * R).eval x| ≤
      x ^ (((n : ℝ) - (k : ℝ)) / 2) *
        supNorm (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ (X ^ (n - k) * R).eval t) := by
  set m : ℕ := n - k
  have hm1 : 1 ≤ m := by omega
  have hkn_le : k ≤ n := by omega
  have hm_cast : ((m : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn_le
  have hm_pos : (0 : ℝ) < m := by positivity
  let S : ℝ[X] := X ^ m * R
  let M : ℝ := supNorm (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ S.eval t)
  have hM_nn : 0 ≤ M := supNorm_nonneg _ _
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp [zero_pow (by omega : m ≠ 0), Real.zero_rpow (by linarith [hm_cast, hm_pos] :
      (((n : ℝ) - (k : ℝ)) / 2) ≠ 0)]
  · have hk_pos : (0 : ℝ) < k := by positivity
    have hdiv_pos : 0 < 10 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) := by
      rw [← hm_cast]; positivity
    have hx_lt1 : x < 1 := by linarith [hx.2]
    set h : ℝ := 1 - x
    have hh0 : 0 < h := sub_pos.mpr hx_lt1
    have hh1 : h < 1 := by linarith
    have hmh : 10 * (k : ℝ) ≤ (m : ℝ) * h := by
      have hle : 10 * (k : ℝ) / (m : ℝ) ≤ h := by
        rw [hm_cast]; linarith [hx.2]
      rw [div_le_iff₀ hm_pos] at hle
      linarith
    set a : ℝ := 1 - h / 10
    have hxa : x < a := by dsimp [a, h]; linarith
    have ha_pos : 0 < a := hx_pos.trans hxa
    have ha_lt1 : a < 1 := by dsimp [a]; linarith
    have hR_bnd : ∀ t ∈ Set.Icc a 1, |R.eval t| ≤ a⁻¹ ^ m * M := fun t ht ↦ by
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht.2⟩
      have hSt : t ^ m * |R.eval t| ≤ M := by
        have hb : |S.eval t| ≤ M := abs_eval_le_supNorm_Icc S ht_Icc
        simpa only [S, eval_mul, eval_pow, eval_X, abs_mul,
          abs_of_pos (pow_pos ht_pos m)] using hb
      have ham_le : a ^ m * |R.eval t| ≤ M :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_pos.le ht.1 m) (abs_nonneg _)).trans hSt
      have ham_pos : 0 < a ^ m := pow_pos ha_pos m
      rw [inv_pow]
      exact (le_inv_mul_iff₀ ham_pos).mpr ham_le
    have hremez := abs_eval_le_eval_T_nineteen_mul hR ha_lt1 (x := x) (by dsimp [a, h]; ring) hR_bnd
    have hRx : |R.eval x| ≤ Real.exp (4 * (k : ℝ)) * (a⁻¹ ^ m * M) :=
      hremez.trans (mul_le_mul_of_nonneg_right (eval_T_nineteen_le_exp k)
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr ha_pos.le) m) hM_nn))
    have hlog := four_fifths_mul_le_two_log_sub_log hh0 hh1
    have h4k_le : 4 * (k : ℝ) ≤
        Real.log a * (m : ℝ) - Real.log x * ((m : ℝ) / 2) := by
      have h1 : 4 * (k : ℝ) ≤ (m : ℝ) / 2 * (4 / 5 * h) := by nlinarith
      have h2 : (m : ℝ) / 2 * (4 / 5 * h) ≤
          (m : ℝ) / 2 * (2 * Real.log a - Real.log x) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [a, h, show 1 - (1 - x) = x by ring] using hlog
      linarith
    have hexp_le : Real.exp (4 * (k : ℝ)) ≤ a ^ m / x ^ ((m : ℝ) / 2) := by
      have he := Real.exp_le_exp.mpr h4k_le
      rw [Real.exp_sub, ← Real.rpow_def_of_pos ha_pos (m : ℝ), Real.rpow_natCast a m,
        ← Real.rpow_def_of_pos hx_pos ((m : ℝ) / 2)] at he
      exact he
    have hx_split : x ^ m = x ^ ((m : ℝ) / 2) * x ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_natCast x m, ← Real.rpow_add hx_pos, add_halves]
    have hfac_le : x ^ m * (Real.exp (4 * (k : ℝ)) * a⁻¹ ^ m) ≤ x ^ ((m : ℝ) / 2) := by
      calc
        x ^ m * (Real.exp (4 * (k : ℝ)) * a⁻¹ ^ m)
            ≤ x ^ m * ((a ^ m / x ^ ((m : ℝ) / 2)) * a⁻¹ ^ m) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp_le (pow_nonneg (inv_nonneg.mpr ha_pos.le) m))
                (pow_nonneg hx_pos.le m)
        _ = (x ^ m / x ^ ((m : ℝ) / 2)) * ((a * a⁻¹) ^ m) := by rw [mul_pow]; ring
        _ = x ^ ((m : ℝ) / 2) := by
              rw [mul_inv_cancel₀ ha_pos.ne', one_pow, mul_one, hx_split,
                mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx_pos _).ne']
    rw [← hm_cast]
    calc
      |(X ^ m * R).eval x|
          = x ^ m * |R.eval x| := by
            rw [eval_mul, eval_pow, eval_X, abs_mul, abs_of_pos (pow_pos hx_pos m)]
      _ ≤ x ^ m * (Real.exp (4 * (k : ℝ)) * (a⁻¹ ^ m * M)) :=
            mul_le_mul_of_nonneg_left hRx (pow_nonneg hx_pos.le m)
      _ = (x ^ m * (Real.exp (4 * (k : ℝ)) * a⁻¹ ^ m)) * M := by ring
      _ ≤ x ^ ((m : ℝ) / 2) * M := mul_le_mul_of_nonneg_right hfac_le hM_nn

end ExteriorDecay

/-! ### Square-Root-Weighted Tail Decay on `[10 (2 k + 1) / n, 1]` -/

section WeightedTailDecay

private lemma continuous_rpow_half_mul_eval (W : ℝ[X]) :
    Continuous (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * W.eval u) :=
  (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).mul W.continuous

private lemma sq_abs_rpow_half_mul_eval (W : ℝ[X]) {u : ℝ} (hu : 0 ≤ u) :
    |u ^ (1 / 2 : ℝ) * W.eval u| ^ 2 = u * (W.eval u) ^ 2 := by
  rw [sq_abs, mul_pow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hu]
  norm_num

/-- **Quantitative square-root-weighted tail decay on `[10 (2 k + 1) / n, 1]`**: for `1 ≤ k`,
`k ≤ n / 2`, `V ∈ degreeLE ℝ k`, `W = (1 - X) ^ (n - k) * V`, and
`y ∈ [10 (2 k + 1) / n, 1]`,
`|y ^ (1 / 2) * W(y)| ≤ (1 - y) ^ ((n - k) / 2) * ‖u ^ (1 / 2) * W(u)‖_{[0,1]}`. -/
theorem abs_rpow_half_mul_eval_one_sub_X_pow_mul_le_rpow_mul {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (n : ℝ) / 2) {V : ℝ[X]} (hV : V ∈ degreeLE ℝ k)
    {y : ℝ} (hy : y ∈ Set.Icc (10 * (2 * (k : ℝ) + 1) / (n : ℝ)) 1) :
    |y ^ (1 / 2 : ℝ) * ((1 - X) ^ (n - k) * V).eval y| ≤
      (1 - y) ^ (((n : ℝ) - (k : ℝ)) / 2) *
        supNorm (Set.Icc (0 : ℝ) 1)
          (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * ((1 - X) ^ (n - k) * V).eval u) := by
  have h2kn : 2 * k ≤ n := by exact_mod_cast (show (2 * (k : ℝ)) ≤ (n : ℝ) by linarith)
  have hn_pos : (0 : ℝ) < n := by
    have : 2 ≤ n := by omega
    positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  let W : ℝ[X] := (1 - X) ^ (n - k) * V
  let f : ℝ → ℝ := fun u ↦ u ^ (1 / 2 : ℝ) * W.eval u
  let MW : ℝ := supNorm (Set.Icc (0 : ℝ) 1) f
  have hMW_nn : 0 ≤ MW := supNorm_nonneg _ _
  let n' : ℕ := 2 * n + 1
  let k' : ℕ := 2 * k + 1
  have hk' : 1 ≤ k' := by omega
  have hkn' : k' ≤ n' - 1 := by omega
  let R : ℝ[X] := (1 - X) * (V.comp (1 - X)) ^ 2
  have hR_deg : R ∈ degreeLE ℝ k' := by
    rw [mem_degreeLE_nat_iff_natDegree_le]
    have hV_nd : V.natDegree ≤ k := mem_degreeLE_nat_iff_natDegree_le.mp hV
    have h1X_nd : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le 1 X).trans (by simp)
    have hcomp_nd : (V.comp (1 - X)).natDegree ≤ k :=
      natDegree_comp_le.trans (by nlinarith)
    have hsq_nd : ((V.comp (1 - X)) ^ 2).natDegree ≤ 2 * k :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hcomp_nd)
    exact natDegree_mul_le.trans (by omega)
  let S : ℝ[X] := X ^ (n' - k') * R
  have hsub_nk' : n' - k' = 2 * (n - k) := by omega
  have hS_eval : ∀ t : ℝ, S.eval t = (1 - t) * (W.eval (1 - t)) ^ 2 := fun t ↦ by
    simp only [S, R, W, hsub_nk', eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_comp]
    rw [mul_pow, ← pow_mul, mul_comm (n - k) 2]
    ring
  have hS_sup_le : supNorm (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ S.eval t) ≤ MW ^ 2 := by
    refine supNorm_le_of_forall_norm_le (sq_nonneg MW) fun t ht ↦ ?_
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hf_le : |f (1 - t)| ≤ MW := by
      simpa only [Real.norm_eq_abs] using
        norm_le_supNorm_of_continuousOn (continuous_rpow_half_mul_eval W).continuousOn
          isCompact_Icc h1t
    rw [Real.norm_eq_abs, hS_eval, abs_of_nonneg (mul_nonneg h1t.1 (sq_nonneg _)),
      ← sq_abs_rpow_half_mul_eval W h1t.1]
    exact pow_le_pow_left₀ (abs_nonneg _) hf_le 2
  have hx_mem : 1 - y ∈ Set.Icc (0 : ℝ) (1 - 10 * (k' : ℝ) / ((n' : ℝ) - (k' : ℝ))) := by
    refine ⟨by linarith [hy.2], ?_⟩
    have hnk_ge : (n : ℝ) ≤ (n' : ℝ) - (k' : ℝ) := by
      dsimp [n', k']; push_cast; linarith
    have hdiv_le : 10 * (k' : ℝ) / ((n' : ℝ) - (k' : ℝ)) ≤ 10 * (2 * (k : ℝ) + 1) / (n : ℝ) := by
      have hk'_cast : (k' : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [k']; push_cast; ring
      nth_rw 1 [hk'_cast]
      exact div_le_div_of_nonneg_left (by positivity) hn_pos hnk_ge
    linarith [hy.1]
  have hlem35 := abs_eval_X_pow_mul_le_rpow_mul_supNorm hk' hkn' hR_deg hx_mem
  have hexp_eq : ((n' : ℝ) - (k' : ℝ)) / 2 = (n : ℝ) - (k : ℝ) := by
    dsimp [n', k']; push_cast; ring
  have h1y_nn : 0 ≤ 1 - y := by linarith [hy.2]
  have hsq_rpow : ((1 - y) ^ (((n : ℝ) - (k : ℝ)) / 2)) ^ 2 = (1 - y) ^ ((n : ℝ) - (k : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1y_nn]
    congr 1
    ring
  have hfy_sq : |f y| ^ 2 ≤ ((1 - y) ^ (((n : ℝ) - (k : ℝ)) / 2) * MW) ^ 2 := by
    calc
      |f y| ^ 2 = y * (W.eval y) ^ 2 := sq_abs_rpow_half_mul_eval W hy_pos.le
      _ = |S.eval (1 - y)| := by
            rw [hS_eval, show 1 - (1 - y) = y by ring,
              abs_of_nonneg (mul_nonneg hy_pos.le (sq_nonneg _))]
      _ ≤ (1 - y) ^ (((n' : ℝ) - (k' : ℝ)) / 2) *
            supNorm (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ S.eval t) := hlem35
      _ ≤ (1 - y) ^ ((n : ℝ) - (k : ℝ)) * MW ^ 2 := by
            rw [hexp_eq]
            exact mul_le_mul_of_nonneg_left hS_sup_le (Real.rpow_nonneg h1y_nn _)
      _ = ((1 - y) ^ (((n : ℝ) - (k : ℝ)) / 2) * MW) ^ 2 := by rw [mul_pow, hsq_rpow]
  exact le_of_sq_le_sq hfy_sq (mul_nonneg (Real.rpow_nonneg h1y_nn _) hMW_nn)

/-- **Strict square-root-weighted tail inequality on `[10 (2 k + 1) / n, 1]` (`V ≠ 0`)**: if
`1 ≤ k`, `k ≤ n / 2`, and `V ∈ degreeLE ℝ k` is nonzero, then `W = (1 - X) ^ (n - k) * V`
satisfies `|y ^ (1 / 2) * W(y)| < ‖u ^ (1 / 2) * W(u)‖_{[0,1]}` for every
`y ∈ [10 (2 k + 1) / n, 1]`. -/
theorem abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (n : ℝ) / 2) {V : ℝ[X]} (hV : V ∈ degreeLE ℝ k) (hV0 : V ≠ 0)
    {y : ℝ} (hy : y ∈ Set.Icc (10 * (2 * (k : ℝ) + 1) / (n : ℝ)) 1) :
    |y ^ (1 / 2 : ℝ) * ((1 - X) ^ (n - k) * V).eval y| <
      supNorm (Set.Icc (0 : ℝ) 1)
        (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * ((1 - X) ^ (n - k) * V).eval u) := by
  have h2kn : 2 * k ≤ n := by exact_mod_cast (show (2 * (k : ℝ)) ≤ (n : ℝ) by linarith)
  have hn_pos : (0 : ℝ) < n := by
    have : 2 ≤ n := by omega
    positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  let W : ℝ[X] := (1 - X) ^ (n - k) * V
  have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (eval (0 : ℝ)) h0
    norm_num at this
  have hW_ne : W ≠ 0 := mul_ne_zero (pow_ne_zero _ h1X_ne) hV0
  have hXW2_ne : X * W ^ 2 ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero 2 hW_ne)
  have hpos_sq := (supNorm_Icc_eval_pos_iff (zero_lt_one' ℝ)).mpr hXW2_ne
  let f : ℝ → ℝ := fun u ↦ u ^ (1 / 2 : ℝ) * W.eval u
  let MW : ℝ := supNorm (Set.Icc (0 : ℝ) 1) f
  have hMW_nn : 0 ≤ MW := supNorm_nonneg _ _
  have hMW_pos : 0 < MW := by
    have hle : supNorm (Set.Icc (0 : ℝ) 1) (fun u : ℝ ↦ (X * W ^ 2).eval u) ≤ MW ^ 2 := by
      refine supNorm_le_of_forall_norm_le (sq_nonneg MW) fun u hu ↦ ?_
      have hf_le : |f u| ≤ MW := by
        simpa only [Real.norm_eq_abs] using
          norm_le_supNorm_of_continuousOn (continuous_rpow_half_mul_eval W).continuousOn
            isCompact_Icc hu
      rw [Real.norm_eq_abs, eval_mul, eval_pow, eval_X,
        abs_of_nonneg (mul_nonneg hu.1 (sq_nonneg _)), ← sq_abs_rpow_half_mul_eval W hu.1]
      exact pow_le_pow_left₀ (abs_nonneg _) hf_le 2
    nlinarith
  have hquant := abs_rpow_half_mul_eval_one_sub_X_pow_mul_le_rpow_mul hk hkn hV hy
  have hexp_pos : 0 < ((n : ℝ) - (k : ℝ)) / 2 := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  have hrpow_lt1 : (1 - y) ^ (((n : ℝ) - (k : ℝ)) / 2) < 1 :=
    Real.rpow_lt_one (by linarith [hy.2]) (by linarith) hexp_pos
  exact hquant.trans_lt ((mul_lt_mul_of_pos_right hrpow_lt1 hMW_pos).trans_eq (one_mul MW))

/-- **Unconditional non-strict square-root-weighted tail bound on `[10 (2 k + 1) / n, 1]`**:
holds for every `V ∈ degreeLE ℝ k`, including `V = 0`. -/
theorem abs_rpow_half_mul_eval_one_sub_X_pow_mul_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (n : ℝ) / 2) {V : ℝ[X]} (hV : V ∈ degreeLE ℝ k)
    {y : ℝ} (hy : y ∈ Set.Icc (10 * (2 * (k : ℝ) + 1) / (n : ℝ)) 1) :
    |y ^ (1 / 2 : ℝ) * ((1 - X) ^ (n - k) * V).eval y| ≤
      supNorm (Set.Icc (0 : ℝ) 1)
        (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * ((1 - X) ^ (n - k) * V).eval u) := by
  rcases eq_or_ne V 0 with rfl | hV0
  · simp
  · exact (abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt hk hkn hV hV0 hy).le

/-- **Sharpness of `V ≠ 0` in the strict weighted tail inequality**: at `n = 30`, `k = 1`,
`V = 0`, and `y = 1`, all standing degree and interval hypotheses hold while the strict inequality
fails because both sides vanish. -/
theorem not_abs_rpow_half_mul_eval_lt_zero :
    (1 : ℕ) ≤ 1 ∧ ((1 : ℕ) : ℝ) ≤ (30 : ℝ) / 2 ∧ (0 : ℝ[X]) ∈ degreeLE ℝ 1 ∧
      (1 : ℝ) ∈ Set.Icc (10 * (2 * (1 : ℝ) + 1) / 30) 1 ∧
      ¬ (|(1 : ℝ) ^ (1 / 2 : ℝ) * ((1 - X) ^ (30 - 1) * (0 : ℝ[X])).eval 1| <
        supNorm (Set.Icc (0 : ℝ) 1)
          (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * ((1 - X) ^ (30 - 1) * (0 : ℝ[X])).eval u)) := by
  refine ⟨le_rfl, by norm_num, Submodule.zero_mem _, by norm_num, ?_⟩
  simp

end WeightedTailDecay

/-! ### Derivative-Variation Bounds and Explicit Bernstein Witness for `incompleteRealPolys` -/

section IncompleteDerivVariation

private lemma integral_rpow_zero_one {p : ℝ} (hp : 0 < p) :
    ∫ x in (0 : ℝ)..1, x ^ p = 1 / (p + 1) := by
  let F : ℝ → ℝ := fun x ↦ x ^ (p + 1) / (p + 1)
  have hp1 : p + 1 ≠ 0 := by positivity
  have hcont : ContinuousOn F (Set.Icc 0 1) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).div_const (p + 1)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ p) x := fun x hx ↦ by
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := p + 1) (Or.inl hx.1.ne')).div_const
      (p + 1)
    simpa [F, add_sub_cancel_right, mul_div_cancel_left₀ _ hp1] using hd
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume 0 1 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp [F, Real.zero_rpow hp1]

/-- **Lower bound on `‖P'‖_{[0,1]}` in terms of `intervalDerivVariation` (`c₃ = 1 / 12`)**:
for `1 ≤ k ≤ n - 1` and `P ∈ incompleteRealPolys (n - k) k`,
`1 / 12 * ((n - k) / k) * intervalDerivVariation 0 1 P ≤ ‖P'‖_{[0,1]}`. -/
theorem mul_intervalDerivVariation_le_supNorm_derivative {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n - 1) {P : ℝ[X]} (hP : P ∈ incompleteRealPolys (n - k) k) :
    1 / 12 * (((n : ℝ) - (k : ℝ)) / (k : ℝ)) *
        intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x) ≤
      supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := by
  obtain ⟨R, hR_k1, hPd⟩ := derivative_mem_X_pow_mul_of_mem_incompleteRealPolys hk hP
  have hR : R ∈ degreeLE ℝ k := mem_degreeLE_nat_iff_natDegree_le.mpr
    ((mem_degreeLE_nat_iff_natDegree_le.mp hR_k1).trans (Nat.sub_le k 1))
  let M : ℝ := supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)
  have hM_nn : 0 ≤ M := supNorm_nonneg _ _
  have hk_pos : (0 : ℝ) < k := by positivity
  have hm_pos : 0 < (n : ℝ) - (k : ℝ) := by
    have : k < n := by omega
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  have hm_ge1 : 1 ≤ (n : ℝ) - (k : ℝ) := by
    have hle : k ≤ n := by omega
    rw [← Nat.cast_sub hle]
    exact_mod_cast (show 1 ≤ n - k by omega)
  rw [intervalDerivVariation_eval_real P zero_le_one]
  suffices hV : ∫ x in (0 : ℝ)..1, |P.derivative.eval x| ≤
      12 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) * M by
    calc
      1 / 12 * (((n : ℝ) - (k : ℝ)) / (k : ℝ)) * ∫ x in (0 : ℝ)..1, |P.derivative.eval x|
          ≤ 1 / 12 * (((n : ℝ) - (k : ℝ)) / (k : ℝ)) *
              (12 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) * M) :=
            mul_le_mul_of_nonneg_left hV (by positivity)
      _ = M := by field_simp [hk_pos.ne', hm_pos.ne']
  rcases le_or_gt ((n : ℝ) - (k : ℝ)) (12 * (k : ℝ)) with hsmall | hlarge
  · have h1 : ∫ x in (0 : ℝ)..1, |P.derivative.eval x| ≤ M := by
      have hmono := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
        (P.derivative.continuous.abs.intervalIntegrable (μ := volume) 0 1)
        ((continuous_const : Continuous fun _ : ℝ ↦ M).intervalIntegrable (μ := volume) 0 1)
        fun x hx ↦ abs_eval_le_supNorm_Icc P.derivative hx
      simpa using hmono
    have hcoef : 1 ≤ 12 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) := (one_le_div hm_pos).mpr hsmall
    exact h1.trans ((one_mul M).symm.trans_le (mul_le_mul_of_nonneg_right hcoef hM_nn))
  · set a : ℝ := 1 - 10 * (k : ℝ) / ((n : ℝ) - (k : ℝ))
    have ha0 : 0 ≤ a := by
      dsimp [a]
      have : 10 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
      linarith
    have ha1 : a ≤ 1 := by
      dsimp [a]
      have : 0 ≤ 10 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) := by positivity
      linarith
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (P.derivative.continuous.abs.intervalIntegrable (μ := volume) 0 a)
      (P.derivative.continuous.abs.intervalIntegrable (μ := volume) a 1)).symm
    set p : ℝ := ((n : ℝ) - (k : ℝ)) / 2
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hint_rpow : ∀ u v : ℝ, IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume u v := fun u v ↦
      (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).intervalIntegrable u v
    have hleft : ∫ x in (0 : ℝ)..a, |P.derivative.eval x| ≤
        2 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) * M := by
      have hpt : ∀ x ∈ Set.Icc 0 a, |P.derivative.eval x| ≤ x ^ p * M := fun x hx ↦ by
        dsimp only [M, p]
        simp_rw [hPd]
        exact abs_eval_X_pow_mul_le_rpow_mul_supNorm hk hkn hR hx
      have hint1 := intervalIntegral.integral_mono_on ha0
        (P.derivative.continuous.abs.intervalIntegrable (μ := volume) 0 a)
        ((hint_rpow 0 a).mul_const M) hpt
      rw [intervalIntegral.integral_mul_const] at hint1
      have ha_le1 : ∫ x in (0 : ℝ)..a, x ^ p ≤ ∫ x in (0 : ℝ)..1, x ^ p := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_rpow 0 a) (hint_rpow a 1)]
        have hnn : 0 ≤ ∫ x in a..1, x ^ p :=
          intervalIntegral.integral_nonneg ha1 fun x hx ↦ Real.rpow_nonneg (ha0.trans hx.1) p
        linarith
      have hint_val : ∫ x in (0 : ℝ)..1, x ^ p = 2 / ((n : ℝ) - (k : ℝ) + 2) := by
        rw [integral_rpow_zero_one hp_pos]
        dsimp [p]
        field_simp [show ((n : ℝ) - (k : ℝ)) / 2 + 1 ≠ 0 by positivity,
          show (n : ℝ) - (k : ℝ) + 2 ≠ 0 by positivity]
      have hfrac_le : 2 / ((n : ℝ) - (k : ℝ) + 2) ≤ 2 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        calc
          2 / ((n : ℝ) - (k : ℝ) + 2)
              ≤ 2 / ((n : ℝ) - (k : ℝ)) :=
                div_le_div_of_nonneg_left zero_le_two hm_pos (by linarith)
          _ ≤ 2 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) :=
                div_le_div_of_nonneg_right (by linarith) hm_pos.le
      exact hint1.trans (mul_le_mul_of_nonneg_right
        (ha_le1.trans (hint_val.trans_le hfrac_le)) hM_nn)
    have hright : ∫ x in a..1, |P.derivative.eval x| ≤
        10 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) * M := by
      have hmono := intervalIntegral.integral_mono_on ha1
        (P.derivative.continuous.abs.intervalIntegrable (μ := volume) a 1)
        ((continuous_const : Continuous fun _ : ℝ ↦ M).intervalIntegrable (μ := volume) a 1)
        fun x hx ↦ abs_eval_le_supNorm_Icc P.derivative ⟨ha0.trans hx.1, hx.2⟩
      have hconst : ∫ _ in a..1, M = 10 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) * M := by
        simp [a, smul_eq_mul]
      exact hmono.trans_eq hconst
    rw [hsplit]
    exact (add_le_add hleft hright).trans_eq (by ring)

private lemma natDegree_bernsteinPolynomial_le (m i : ℕ) :
    (bernsteinPolynomial ℝ m i).natDegree ≤ m := by
  by_cases hi : i ≤ m
  · rw [bernsteinPolynomial]
    have h1 : (((m.choose i : ℕ) : ℝ[X]) * X ^ i).natDegree ≤ i :=
      natDegree_mul_le.trans (by simp [natDegree_natCast])
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le 1 X).trans (by simp)
    have h2 : ((1 - X : ℝ[X]) ^ (m - i)).natDegree ≤ m - i :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m - i) h1X)
    exact natDegree_mul_le.trans (by omega)
  · simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hi)]

private lemma X_pow_dvd_bernsteinPolynomial {m i r : ℕ} (hr : r ≤ i) :
    (X : ℝ[X]) ^ r ∣ bernsteinPolynomial ℝ m i := by
  rw [bernsteinPolynomial, mul_assoc, mul_comm _ ((1 - X) ^ (m - i)), ← mul_assoc]
  exact dvd_mul_of_dvd_right (pow_dvd_pow X hr) _

/-- Explicit incomplete polynomial witness in `incompleteRealPolys (n - k) k` whose derivative
equals the upper Bernstein tail $\sum_{i = n - k}^{n - 1} b_{n - 1, i}(X)$ and whose constant term
vanishes. -/
@[expose]
def incompleteBernsteinWitness (n k : ℕ) : ℝ[X] :=
  let D : ℝ[X] := ∑ i ∈ Finset.Ico (n - k) n, bernsteinPolynomial ℝ (n - 1) i
  ∑ j ∈ Finset.range n, C (D.coeff j / ((j : ℝ) + 1)) * X ^ (j + 1)

/-- Unfolding equation for `Polynomial.incompleteBernsteinWitness`. -/
theorem incompleteBernsteinWitness_def (n k : ℕ) :
    incompleteBernsteinWitness n k =
      let D : ℝ[X] := ∑ i ∈ Finset.Ico (n - k) n, bernsteinPolynomial ℝ (n - 1) i
      ∑ j ∈ Finset.range n, C (D.coeff j / ((j : ℝ) + 1)) * X ^ (j + 1) := rfl

@[simp, grind =] theorem eval_zero_incompleteBernsteinWitness (n k : ℕ) :
    (incompleteBernsteinWitness n k).eval 0 = 0 := by
  simp [incompleteBernsteinWitness_def, eval_finsetSum, zero_pow (Nat.succ_ne_zero _)]

@[simp, grind =] theorem derivative_incompleteBernsteinWitness (n k : ℕ) :
    (incompleteBernsteinWitness n k).derivative =
      ∑ i ∈ Finset.Ico (n - k) n, bernsteinPolynomial ℝ (n - 1) i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [incompleteBernsteinWitness_def]
  · set D : ℝ[X] := ∑ i ∈ Finset.Ico (n - k) n, bernsteinPolynomial ℝ (n - 1) i
    have hD_deg : D.natDegree < n := by
      refine lt_of_le_of_lt ((natDegree_sum_le _ _).trans ?_) (Nat.sub_lt hn zero_lt_one)
      exact Finset.sup_le fun i _ ↦ natDegree_bernsteinPolynomial_le (n - 1) i
    rw [incompleteBernsteinWitness_def]
    change (∑ j ∈ Finset.range n, C (D.coeff j / ((j : ℝ) + 1)) * X ^ (j + 1)).derivative = D
    rw [derivative_sum]
    have hterm : ∀ j ∈ Finset.range n,
        (C (D.coeff j / ((j : ℝ) + 1)) * X ^ (j + 1)).derivative = C (D.coeff j) * X ^ j := by
      intro j _
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, C_eq_natCast,
        ← map_natCast C, ← C_mul]
      push_cast
      rw [div_mul_cancel₀ _ hj1]
    rw [Finset.sum_congr rfl hterm]
    conv_rhs => rw [D.as_sum_range' n hD_deg]
    simp_rw [C_mul_X_pow_eq_monomial]

/-- For all `n k : ℕ`, `incompleteBernsteinWitness n k` belongs to
`incompleteRealPolys (n - k) k`. -/
theorem incompleteBernsteinWitness_mem_incompleteRealPolys (n k : ℕ) :
    incompleteBernsteinWitness n k ∈ incompleteRealPolys (n - k) k := by
  set D : ℝ[X] := ∑ i ∈ Finset.Ico (n - k) n, bernsteinPolynomial ℝ (n - 1) i
  refine ⟨?_, ?_⟩
  · rw [mem_degreeLE_nat_iff_natDegree_le, incompleteBernsteinWitness_def]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    have hjn : j < n := Finset.mem_range.mp hj
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow (j + 1)).le.trans (by omega))
  · have hD_dvd : (X : ℝ[X]) ^ (n - k) ∣ D :=
      Finset.dvd_sum fun i hi ↦ X_pow_dvd_bernsteinPolynomial (Finset.mem_Ico.mp hi).1
    have hD_coeff : ∀ j < n - k, D.coeff j = 0 := X_pow_dvd_iff.mp hD_dvd
    change (X : ℝ[X]) ^ (n - k + 1) ∣
      ∑ j ∈ Finset.range n, C (D.coeff j / ((j : ℝ) + 1)) * X ^ (j + 1)
    refine Finset.dvd_sum fun j _ ↦ ?_
    rcases lt_or_ge j (n - k) with hlt | hge
    · simp [hD_coeff j hlt]
    · exact dvd_mul_of_dvd_right (pow_dvd_pow X (Nat.succ_le_succ hge)) _

private lemma bernsteinPolynomial_eval_nonneg {n k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval x := by
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  have hx1' : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

private lemma integral_eval_bernsteinPolynomial (n k : ℕ) (hkn : k ≤ n) :
    ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval x = 1 / ((n : ℝ) + 1) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hstep : ∀ j < n, ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n j).eval x =
      ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n (j + 1)).eval x := fun j hj ↦ by
    let p := bernsteinPolynomial ℝ (n + 1) (j + 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ p.hasDerivAt x)
      (p.derivative.continuous.intervalIntegrable 0 1)
    have hderiv : ∀ x, p.derivative.eval x = ((n : ℝ) + 1) *
        ((bernsteinPolynomial ℝ n j).eval x - (bernsteinPolynomial ℝ n (j + 1)).eval x) :=
      fun x ↦ by simp [p, bernsteinPolynomial.derivative_succ]
    simp_rw [hderiv, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((bernsteinPolynomial ℝ n j).continuous.intervalIntegrable 0 1)
        ((bernsteinPolynomial ℝ n (j + 1)).continuous.intervalIntegrable 0 1)] at hftc
    dsimp only [p] at hftc
    rw [bernsteinPolynomial.eval_at_1, bernsteinPolynomial.eval_at_0,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_zero] at hftc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hftc).resolve_left hn1)
  have htop :
      ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n n).eval x = 1 / ((n : ℝ) + 1) := by
    let p := bernsteinPolynomial ℝ (n + 1) (n + 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ p.hasDerivAt x)
      (p.derivative.continuous.intervalIntegrable 0 1)
    have hderiv : ∀ x, p.derivative.eval x =
        ((n : ℝ) + 1) * (bernsteinPolynomial ℝ n n).eval x := fun x ↦ by
      simp [p, bernsteinPolynomial.derivative_succ,
        bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)]
    simp_rw [hderiv, intervalIntegral.integral_const_mul] at hftc
    dsimp only [p] at hftc
    rw [bernsteinPolynomial.eval_at_1, bernsteinPolynomial.eval_at_0,
      ite_eq_left rfl, ite_eq_right (by omega), sub_zero] at hftc
    exact (eq_div_iff hn1).mpr (by rw [mul_comm]; exact hftc)
  have hall : ∀ d ≤ n,
      ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ n (n - d)).eval x = 1 / ((n : ℝ) + 1) := by
    intro d hd
    induction d with
    | zero => simpa using htop
    | succ d ih =>
      rw [hstep (n - (d + 1)) (by omega), (by omega : n - (d + 1) + 1 = n - d)]; exact ih (by omega)
  simpa [Nat.sub_sub_self hkn] using hall (n - k) (Nat.sub_le n k)

private lemma derivative_incompleteBernsteinWitness_eval_nonneg (n k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (incompleteBernsteinWitness n k).derivative.eval x := by
  rw [derivative_incompleteBernsteinWitness, eval_finsetSum]
  exact Finset.sum_nonneg fun i _ ↦ bernsteinPolynomial_eval_nonneg hx.1 hx.2

private lemma monotoneOn_incompleteBernsteinWitness (n k : ℕ) :
    MonotoneOn (fun x : ℝ ↦ (incompleteBernsteinWitness n k).eval x) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (incompleteBernsteinWitness n k).continuous.continuousOn
    (incompleteBernsteinWitness n k).differentiableOn fun x hx ↦ ?_
  rw [(incompleteBernsteinWitness n k).deriv]
  exact derivative_incompleteBernsteinWitness_eval_nonneg n k (interior_subset hx)

/-- Right-endpoint evaluation `(incompleteBernsteinWitness n k).eval 1 = k / n` for `1 ≤ n` and
`k ≤ n`. -/
theorem eval_one_incompleteBernsteinWitness {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (incompleteBernsteinWitness n k).eval 1 = (k : ℝ) / (n : ℝ) := by
  let Q := incompleteBernsteinWitness n k
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Q.hasDerivAt x)
    (Q.derivative.continuous.intervalIntegrable 0 1)
  dsimp only [Q] at hftc
  rw [eval_zero_incompleteBernsteinWitness, sub_zero] at hftc
  rw [← hftc]
  simp_rw [derivative_incompleteBernsteinWitness, eval_finsetSum]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦
    (bernsteinPolynomial ℝ (n - 1) i).continuous.intervalIntegrable 0 1)]
  have hterm : ∀ i ∈ Finset.Ico (n - k) n,
      ∫ x in (0 : ℝ)..1, (bernsteinPolynomial ℝ (n - 1) i).eval x = 1 / (n : ℝ) := by
    intro i hi
    have hi_le : i ≤ n - 1 := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    rw [integral_eval_bernsteinPolynomial (n - 1) i hi_le]
    congr 1
    exact_mod_cast Nat.sub_add_cancel hn
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, Nat.sub_sub_self hkn,
    nsmul_eq_mul, mul_one_div]

/-- Uniform norm `‖incompleteBernsteinWitness n k‖_{[0,1]} = k / n` for `1 ≤ n` and `k ≤ n`. -/
theorem supNorm_eval_incompleteBernsteinWitness {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ (incompleteBernsteinWitness n k).eval x) =
      (k : ℝ) / (n : ℝ) := by
  let Q := incompleteBernsteinWitness n k
  have hmono := monotoneOn_incompleteBernsteinWitness n k
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine le_antisymm ?_ ?_
  · refine supNorm_le_of_forall_norm_le (by positivity) fun x hx ↦ ?_
    have hx0 : 0 ≤ Q.eval x := by
      have h0 := hmono h0_mem hx hx.1
      dsimp only at h0
      rwa [eval_zero_incompleteBernsteinWitness] at h0
    have hx1 : Q.eval x ≤ (k : ℝ) / (n : ℝ) :=
      (hmono hx h1_mem hx.2).trans_eq (eval_one_incompleteBernsteinWitness hn hkn)
    rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  · have hle := abs_eval_le_supNorm_Icc Q h1_mem
    rwa [eval_one_incompleteBernsteinWitness hn hkn, abs_of_nonneg (by positivity)] at hle

/-- Derivative variation `intervalDerivVariation 0 1 (incompleteBernsteinWitness n k) = k / n`
for `1 ≤ n` and `k ≤ n`. -/
theorem intervalDerivVariation_incompleteBernsteinWitness {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    intervalDerivVariation 0 1 (fun x : ℝ ↦ (incompleteBernsteinWitness n k).eval x) =
      (k : ℝ) / (n : ℝ) := by
  let Q := incompleteBernsteinWitness n k
  refine le_antisymm ?_ ?_
  · rw [intervalDerivVariation_eval_real Q zero_le_one]
    have hcongr : ∫ x in (0 : ℝ)..1, |Q.derivative.eval x| =
        ∫ x in (0 : ℝ)..1, Q.derivative.eval x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact abs_of_nonneg (derivative_incompleteBernsteinWitness_eval_nonneg n k hx)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Q.hasDerivAt x)
      (Q.derivative.continuous.intervalIntegrable 0 1)]
    simp [Q, eval_one_incompleteBernsteinWitness hn hkn]
  · have hle := abs_eval_one_le_intervalDerivVariation_of_mem_incompleteRealPolys
      (incompleteBernsteinWitness_mem_incompleteRealPolys n k)
    rwa [eval_one_incompleteBernsteinWitness hn hkn, abs_of_nonneg (by positivity)] at hle

/-- Uniform norm of the derivative `‖(incompleteBernsteinWitness n k)'‖_{[0,1]} = 1` when
`1 ≤ k` and `k ≤ n`. -/
theorem supNorm_derivative_incompleteBernsteinWitness {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    supNorm (Set.Icc (0 : ℝ) 1)
        (fun x : ℝ ↦ (incompleteBernsteinWitness n k).derivative.eval x) = 1 := by
  have hn : 1 ≤ n := hk.trans hkn
  refine le_antisymm ?_ ?_
  · refine supNorm_le_of_forall_norm_le zero_le_one fun x hx ↦ ?_
    have hnn := derivative_incompleteBernsteinWitness_eval_nonneg n k hx
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [derivative_incompleteBernsteinWitness, eval_finsetSum]
    have hsub : Finset.Ico (n - k) n ⊆ Finset.range ((n - 1) + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2; omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i ↦ (bernsteinPolynomial ℝ (n - 1) i).eval x) hsub fun i _ _ ↦
        bernsteinPolynomial_eval_nonneg hx.1 hx.2
    have hsum1 :
        ∑ i ∈ Finset.range ((n - 1) + 1), (bernsteinPolynomial ℝ (n - 1) i).eval x = 1 := by
      rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one]
    exact hle.trans_eq hsum1
  · have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hle := abs_eval_le_supNorm_Icc (incompleteBernsteinWitness n k).derivative h1_mem
    have hev1 : (incompleteBernsteinWitness n k).derivative.eval 1 = 1 := by
      rw [derivative_incompleteBernsteinWitness, eval_finsetSum]
      simp_rw [bernsteinPolynomial.eval_at_1]
      have hmem : n - 1 ∈ Finset.Ico (n - k) n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      simp [hmem]
    rwa [hev1, abs_one] at hle

/-- Non-vanishing at `1` for `incompleteBernsteinWitness n k` when `1 ≤ k ≤ n`. -/
theorem eval_one_incompleteBernsteinWitness_ne_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (incompleteBernsteinWitness n k).eval 1 ≠ 0 := by
  rw [eval_one_incompleteBernsteinWitness (hk.trans hkn) hkn]
  have hk0 : (0 : ℝ) < k := by positivity
  have hn0 : (0 : ℝ) < n := by have := hk.trans hkn; positivity
  positivity

/-- Non-vanishing of `incompleteBernsteinWitness n k` when `1 ≤ k ≤ n`. -/
theorem incompleteBernsteinWitness_ne_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    incompleteBernsteinWitness n k ≠ 0 :=
  fun h0 ↦ eval_one_incompleteBernsteinWitness_ne_zero hk hkn (by simp [h0])

/-- **Existence of an incomplete polynomial with derivative-to-norm ratio at most `n / k`**:
for `1 ≤ k ≤ n`, there exists `Q ∈ incompleteRealPolys (n - k) k` with `Q ≠ 0` and
`‖Q'‖_{[0,1]} / ‖Q‖_{[0,1]} ≤ n / k`. -/
theorem exists_mem_incompleteRealPolys_supNorm_derivative_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∃ Q ∈ incompleteRealPolys (n - k) k, Q ≠ 0 ∧
      supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ Q.derivative.eval x) /
          supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ Q.eval x) ≤
        (n : ℝ) / (k : ℝ) := by
  have hn : 1 ≤ n := hk.trans hkn
  refine ⟨incompleteBernsteinWitness n k, incompleteBernsteinWitness_mem_incompleteRealPolys n k,
    incompleteBernsteinWitness_ne_zero hk hkn, ?_⟩
  rw [supNorm_derivative_incompleteBernsteinWitness hk hkn,
    supNorm_eval_incompleteBernsteinWitness hn hkn, one_div_div]

/-- **Explicit `ℝ≥0∞` derivative-to-variation and endpoint infimum chain**
(`c₃ = 1 / 12`, `c₄ = 1`): for `1 ≤ k ≤ n - 1`, over all nonzero
`P ∈ incompleteRealPolys (n - k) k`,
`1 / 12 * ((n - k) / k) ≤ ⨅ (‖P'‖_{[0,1]} / V_0^1(P)) ≤ ⨅ (‖P'‖_{[0,1]} / |P(1)|) ≤ n / k`. -/
theorem incompleteRealPolys_deriv_variation_bounds_explicit {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    ENNReal.ofReal (1 / 12 * (((n : ℝ) - (k : ℝ)) / (k : ℝ))) ≤
        (⨅ P ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0},
          ENNReal.ofReal (supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)) /
            ENNReal.ofReal (intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x))) ∧
      (⨅ P ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0},
          ENNReal.ofReal (supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)) /
            ENNReal.ofReal (intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x))) ≤
        (⨅ P ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0},
          ENNReal.ofReal (supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)) /
            ENNReal.ofReal |P.eval 1|) ∧
      (⨅ P ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0},
          ENNReal.ofReal (supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)) /
            ENNReal.ofReal |P.eval 1|) ≤
        ENNReal.ofReal ((n : ℝ) / (k : ℝ)) := by
  have hkn_le : k ≤ n := by omega
  have hn : 1 ≤ n := hk.trans hkn_le
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : 0 < (n : ℝ) - (k : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (show k < n by omega))
  refine ⟨?_, ?_, ?_⟩
  · refine le_iInf₂ fun P hP ↦ ?_
    have hV_pos := intervalDerivVariation_pos_of_mem_incompleteRealPolys hP.1 hP.2 zero_lt_one
    have hden0 : ENNReal.ofReal (intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hV_pos).ne'
    have hden_top : ENNReal.ofReal (intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x)) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl hden0) (Or.inl hden_top),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_intervalDerivVariation_le_supNorm_derivative hk hkn hP.1)
  · refine le_iInf₂ fun P hP ↦ ?_
    refine iInf₂_le_of_le P hP ?_
    exact ENNReal.div_le_div_left
      (ENNReal.ofReal_le_ofReal
        (abs_eval_one_le_intervalDerivVariation_of_mem_incompleteRealPolys hP.1)) _
  · let Q := incompleteBernsteinWitness n k
    have hQ_mem : Q ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0} :=
      ⟨incompleteBernsteinWitness_mem_incompleteRealPolys n k,
        incompleteBernsteinWitness_ne_zero hk hkn_le⟩
    refine iInf₂_le_of_le Q hQ_mem ?_
    have hQ1 : |Q.eval 1| = (k : ℝ) / (n : ℝ) := by
      rw [eval_one_incompleteBernsteinWitness hn hkn_le, abs_of_nonneg (by positivity)]
    rw [supNorm_derivative_incompleteBernsteinWitness hk hkn_le, hQ1,
      ← ENNReal.ofReal_div_of_pos (div_pos hk_pos hn_pos), one_div_div]

/-- **Two-sided `ℝ≥0∞` derivative-to-variation and endpoint infimum bounds**: there exist
absolute constants `c₃ > 0` and `c₄ > 0` (explicitly `c₃ = 1 / 12` and `c₄ = 1`) bounding the
derivative-to-variation and derivative-to-endpoint infima over nonzero polynomials in
`incompleteRealPolys (n - k) k` for all `1 ≤ k ≤ n - 1`. -/
theorem incompleteRealPolys_deriv_variation_bounds :
    ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ), ∀ ⦃n k : ℕ⦄, 1 ≤ k → k ≤ n - 1 →
      ENNReal.ofReal (c₃ * (((n : ℝ) - (k : ℝ)) / (k : ℝ))) ≤
          (⨅ P ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0},
            ENNReal.ofReal (supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)) /
              ENNReal.ofReal (intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x))) ∧
        (⨅ P ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0},
            ENNReal.ofReal (supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)) /
              ENNReal.ofReal (intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x))) ≤
          (⨅ P ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0},
            ENNReal.ofReal (supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)) /
              ENNReal.ofReal |P.eval 1|) ∧
        (⨅ P ∈ {P ∈ incompleteRealPolys (n - k) k | P ≠ 0},
            ENNReal.ofReal (supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x)) /
              ENNReal.ofReal |P.eval 1|) ≤
          ENNReal.ofReal (c₄ * ((n : ℝ) / (k : ℝ))) := by
  refine ⟨1 / 12, by norm_num, 1, zero_lt_one, fun n k hk hkn ↦ ?_⟩
  simpa [one_mul] using incompleteRealPolys_deriv_variation_bounds_explicit hk hkn

/-- Nonemptiness of `{P ∈ incompleteRealPolys (n - k) k | P.eval 1 ≠ 0}` for `1 ≤ k ≤ n`. -/
theorem nonempty_incompleteRealPolys_eval_one_ne_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    {P ∈ incompleteRealPolys (n - k) k | P.eval 1 ≠ 0}.Nonempty :=
  ⟨incompleteBernsteinWitness n k, incompleteBernsteinWitness_mem_incompleteRealPolys n k,
    eval_one_incompleteBernsteinWitness_ne_zero hk hkn⟩

/-- **Real `sInf` derivative-to-variation and endpoint bounds** over
`{P ∈ incompleteRealPolys (n - k) k | P.eval 1 ≠ 0}` for `1 ≤ k ≤ n - 1`, with explicit constants
`c₃ = 1 / 12` and `c₄ = 1`. -/
theorem incompleteRealPolys_deriv_sInf_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    1 / 12 * (((n : ℝ) - (k : ℝ)) / (k : ℝ)) ≤
        sInf ((fun P : ℝ[X] ↦
          supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) /
            intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x)) ''
          {P ∈ incompleteRealPolys (n - k) k | P.eval 1 ≠ 0}) ∧
      sInf ((fun P : ℝ[X] ↦
          supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) /
            intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x)) ''
          {P ∈ incompleteRealPolys (n - k) k | P.eval 1 ≠ 0}) ≤
        sInf ((fun P : ℝ[X] ↦
          supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) / |P.eval 1|) ''
          {P ∈ incompleteRealPolys (n - k) k | P.eval 1 ≠ 0}) ∧
      sInf ((fun P : ℝ[X] ↦
          supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) / |P.eval 1|) ''
          {P ∈ incompleteRealPolys (n - k) k | P.eval 1 ≠ 0}) ≤
        (n : ℝ) / (k : ℝ) := by
  have hkn_le : k ≤ n := by omega
  have hn : 1 ≤ n := hk.trans hkn_le
  let S := {P ∈ incompleteRealPolys (n - k) k | P.eval 1 ≠ 0}
  have hS_ne : S.Nonempty := nonempty_incompleteRealPolys_eval_one_ne_zero hk hkn_le
  have hbdd1 : BddBelow ((fun P : ℝ[X] ↦
      supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) /
        intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x)) '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, _, rfl⟩
    exact div_nonneg (supNorm_nonneg _ _) (intervalDerivVariation_nonneg _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hP0 : P ≠ 0 := fun h0 ↦ hP.2 (by simp [h0])
    have hV_pos := intervalDerivVariation_pos_of_mem_incompleteRealPolys hP.1 hP0 zero_lt_one
    exact (le_div_iff₀ hV_pos).mpr (mul_intervalDerivVariation_le_supNorm_derivative hk hkn hP.1)
  · refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hP1_pos : 0 < |P.eval 1| := abs_pos.mpr hP.2
    have hle_den := abs_eval_one_le_intervalDerivVariation_of_mem_incompleteRealPolys hP.1
    have hdiv_le : supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) /
          intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x) ≤
        supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) / |P.eval 1| :=
      div_le_div_of_nonneg_left (supNorm_nonneg _ _) hP1_pos hle_den
    exact (csInf_le hbdd1 ⟨P, hP, rfl⟩).trans hdiv_le
  · have hbdd2 : BddBelow ((fun P : ℝ[X] ↦
        supNorm (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) / |P.eval 1|) '' S) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨P, _, rfl⟩
      exact div_nonneg (supNorm_nonneg _ _) (abs_nonneg _)
    let Q := incompleteBernsteinWitness n k
    have hQ : Q ∈ S := ⟨incompleteBernsteinWitness_mem_incompleteRealPolys n k,
      eval_one_incompleteBernsteinWitness_ne_zero hk hkn_le⟩
    refine (csInf_le hbdd2 ⟨Q, hQ, rfl⟩).trans_eq ?_
    dsimp only [Q]
    rw [supNorm_derivative_incompleteBernsteinWitness hk hkn_le,
      eval_one_incompleteBernsteinWitness hn hkn_le, abs_of_nonneg (by positivity), one_div_div]

end IncompleteDerivVariation

end Papers.arxiv_1909_10118

end
