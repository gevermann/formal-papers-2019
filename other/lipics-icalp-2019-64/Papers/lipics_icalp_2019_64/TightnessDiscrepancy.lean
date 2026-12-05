module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky, Troy Lee, Miklos Santha, and
   Swagato Sanyal, "A Composition Theorem for Randomized Query Complexity via Max-Conflict
   Complexity", lipics-icalp-2019-64, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.64. Original
   paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2019_64.TightnessBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Lower Bound on `R_ε(f₀ ∘ g₀^n)` (Disproof of Literal Claim 13(iii))

The conference version of Gavinsky–Lee–Santha–Sanyal (ICALP 2019, Claim 13(iii)) states
`R_ε(f₀ ∘ g₀^n) ∈ O(n · √(log(1 / ε)))`. While Theorem 2 only invokes this claim at the constant
error `ε = 1 / 3` (where `R_{1/3}(f₀ ∘ g₀^n) ∈ O(n)` holds; see `Tightness.lean`), the literal
`√(log(1 / ε))` dependence as `ε → 0` is false: the true complexity is `Θ(n · log(1 / ε))` for
`ε ∈ [exp(-c √n), 1/8]`.

This module proves the matching lower bound unconditionally:
- `tightComp_dist_err_ge`: for `n ≥ 64` and any deterministic decision tree `T` of depth
  `q ≤ n √n / 32`, on the fixed-weight hard distribution `μ_X` supported on `(g₀⁻¹(0) ∪ g₀⁻¹(1))^n`,
  `relDistError T μ_X (f₀ ∘ g₀^n) ≥ (1 / 8) · exp(-2880 · q / n)`.
- `claim13_iii_disproof`: for every constant `C > 0`, there exist `ε ∈ (0, 1/3]` and `N` such that
  for all `n ≥ N`, `C · n · √(log(1 / ε)) < R_ε(f₀ ∘ g₀^n)`.
-/

public section

open scoped BigOperators NNReal ENNReal
open Cslib Convexity Probability

namespace Papers.lipics_icalp_2019_64

/-! ### Part 1: Elementary analytic & information-theoretic lemmas -/

/-- For all `t : ℝ`, `(exp t + exp (-t)) / 2 ≤ exp (t ^ 2 / 2)`. -/
private theorem cosh_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
    intro u hu
    -- Step 1: `sinh u ≤ u * cosh u` for `u ≥ 0`
    have hsinh : ∀ x : ℝ, 0 ≤ x →
        (Real.exp x - Real.exp (-x)) / 2 ≤ x * ((Real.exp x + Real.exp (-x)) / 2) := by
      let k : ℝ → ℝ := fun x => x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
      have hk_deriv (x : ℝ) : HasDerivAt k (x * (Real.exp x - Real.exp (-x))) x := by
        have h1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp x) x := Real.hasDerivAt_exp x
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
          have h := (hasDerivAt_neg x).exp
          convert h using 1; ring
        have hmul := (hasDerivAt_id' x).fun_mul (h1.fun_add h2)
        have hsub := hmul.fun_sub (h1.fun_sub h2)
        convert hsub using 1; ring
      have hk_mono : MonotoneOn k (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x _ => (hk_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hk_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hx0 : 0 < x := hx
          rw [(hk_deriv x).deriv]
          have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
          exact mul_nonneg hx0.le (sub_nonneg.mpr hle)
      intro x hx
      have h0 : k 0 ≤ k x := hk_mono (by simp) hx hx
      have hk0 : k 0 = 0 := by simp [k]
      dsimp only [k] at h0
      linarith
    -- Step 2: `h(x) = exp(-x^2/2) * ((exp x + exp(-x)) / 2)` is antitone on `[0, ∞)`
    let h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
    have hh_deriv (x : ℝ) : HasDerivAt h
        (Real.exp (-(x ^ 2 / 2)) *
          ((Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2))) x := by
      have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
        have h := ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).fun_neg
        convert h using 1; ring
      have he : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-x)) x := hsq.exp
      have h1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp x) x := Real.hasDerivAt_exp x
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        have h := (hasDerivAt_neg x).exp
        convert h using 1; ring
      have hc : HasDerivAt (fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2)
          ((Real.exp x - Real.exp (-x)) / 2) x := by
        have h := (h1.fun_add h2).div_const (2 : ℝ)
        convert h using 1
      convert he.fun_mul hc using 1; ring
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact fun x _ => (hh_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hh_deriv x).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
          (sub_nonpos.mpr (hsinh x hx.le))
    have hle1 : h u ≤ h 0 := hh_anti (by simp) hu hu
    have hh0 : h 0 = 1 := by simp [h]
    rw [hh0] at hle1
    dsimp only [h] at hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg (u ^ 2 / 2))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have := hnonneg (-t) (by linarith)
    simpa [add_comm] using this

/-- KL data-processing lower bound for any event `A` of uniform probability `≥ 1 / 2`:
`(1 / 4) · exp(-2 · D_KL(Unif ‖ P)) ≤ P(A)`. -/
theorem kl_event_lower_bound {α : Type*} [Fintype α] [Nonempty α]
    (P : α → ℝ) (hPpos : ∀ a, 0 < P a) (hPsum : ∑ a : α, P a = 1)
    (A : Finset α) (hA : (1 / 2 : ℝ) ≤ (A.card : ℝ) / (Fintype.card α : ℝ)) :
    (1 / 4 : ℝ) * Real.exp (-2 * ∑ a : α,
        ((Fintype.card α : ℝ)⁻¹ * Real.log ((Fintype.card α : ℝ)⁻¹ / P a))) ≤
      ∑ a ∈ A, P a := by
  classical
  set N : ℝ := (Fintype.card α : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := α))
  set U : ℝ := N⁻¹
  have hUpos : 0 < U := inv_pos.mpr hNpos
  set uA : ℝ := (A.card : ℝ) * U
  set pA : ℝ := ∑ a ∈ A, P a
  set D : ℝ := ∑ a : α, U * Real.log (U / P a)
  have huA_ge : 1 / 2 ≤ uA := by simpa [uA, U, div_eq_mul_inv] using hA
  have huA_pos : 0 < uA := by linarith
  have huA_le : uA ≤ 1 := by
    dsimp only [uA, U]
    rw [← div_eq_mul_inv, div_le_one hNpos]
    exact Nat.cast_le.mpr (Finset.card_le_univ A)
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp, uA] at huA_pos
  have hpA_pos : 0 < pA := Finset.sum_pos (fun a _ => hPpos a) hA_ne
  have hpA_le : pA ≤ 1 := by
    rw [← hPsum]
    exact Finset.sum_le_univ_sum_of_nonneg fun a => (hPpos a).le
  -- Nonnegativity of `D` (used in `pA = 1` case)
  have hD_nonneg : 0 ≤ D := by
    have hle : ∑ a : α, U * Real.log (P a / U) ≤ 0 := by
      calc ∑ a : α, U * Real.log (P a / U)
          ≤ ∑ a : α, U * (P a / U - 1) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hPpos a) hUpos))
                hUpos.le
        _ = ∑ a : α, (P a - U) := by
            refine Finset.sum_congr rfl fun a _ => by field_simp [hUpos.ne']
        _ = (∑ a : α, P a) - (∑ _a : α, U) := by rw [Finset.sum_sub_distrib]
        _ = 1 - 1 := by
            rw [hPsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact congrArg (1 - ·) (mul_inv_cancel₀ hNpos.ne')
        _ = 0 := sub_self 1
    have hneg : D = -(∑ a : α, U * Real.log (P a / U)) := by
      dsimp only [D]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_neg, ← Real.log_inv, inv_div]
    linarith
  rcases eq_or_lt_of_le hpA_le with hpA1 | hpA_lt
  · rw [hpA1]
    have hexp : Real.exp (-2 * D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · -- Partition sum `D` into `A` and `Aᶜ`
    have hD_split : D = (∑ a ∈ A, U * Real.log (U / P a)) +
        (∑ a ∈ Aᶜ, U * Real.log (U / P a)) := by
      dsimp only [D]
      exact (Finset.sum_add_sum_compl A _).symm
    -- Sub-inequality on `A`: `uA * log (uA / pA) ≤ ∑ a ∈ A, U * log (U / P a)`
    have hsumA : uA * Real.log (uA / pA) ≤ ∑ a ∈ A, U * Real.log (U / P a) := by
      have h1 : ∑ a ∈ A, U * Real.log (P a * uA / (U * pA)) ≤ 0 := by
        calc ∑ a ∈ A, U * Real.log (P a * uA / (U * pA))
            ≤ ∑ a ∈ A, U * (P a * uA / (U * pA) - 1) := by
              refine Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left
                  (Real.log_le_sub_one_of_pos (div_pos (mul_pos (hPpos a) huA_pos)
                    (mul_pos hUpos hpA_pos))) hUpos.le
          _ = ∑ a ∈ A, (P a * (uA / pA) - U) := by
              refine Finset.sum_congr rfl fun a _ => by field_simp [hUpos.ne', hpA_pos.ne']
          _ = (∑ a ∈ A, P a * (uA / pA)) - (∑ _a ∈ A, U) := by rw [Finset.sum_sub_distrib]
          _ = pA * (uA / pA) - uA := by
              rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
          _ = 0 := by field_simp [hpA_pos.ne']; ring
      have h2 : ∑ a ∈ A, U * Real.log (P a * uA / (U * pA)) =
          uA * Real.log (uA / pA) - ∑ a ∈ A, U * Real.log (U / P a) := by
        have hpt (a : α) :
            U * Real.log (P a * uA / (U * pA)) =
              U * Real.log (uA / pA) - U * Real.log (U / P a) := by
          have hdiv : P a * uA / (U * pA) = (uA / pA) / (U / P a) := by
            field_simp [hUpos.ne', hpA_pos.ne', (hPpos a).ne']
          rw [hdiv, Real.log_div (div_pos huA_pos hpA_pos).ne' (div_pos hUpos (hPpos a)).ne']
          ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      linarith
    -- Sub-inequality on `Aᶜ`: `(1 - uA) * log (1 - uA) ≤ ∑ a ∈ Aᶜ, U * log (U / P a)`
    set uAc : ℝ := 1 - uA
    have huAc_eq : (Aᶜ.card : ℝ) * U = uAc := by
      have hc : (A.card : ℝ) + (Aᶜ.card : ℝ) = N := by
        dsimp only [N]
        exact_mod_cast Finset.card_add_card_compl A
      dsimp only [uAc, uA, U]
      have : N * N⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
      nlinarith
    have hsumAc : uAc * Real.log uAc ≤ ∑ a ∈ Aᶜ, U * Real.log (U / P a) := by
      rcases eq_or_lt_of_le (show 0 ≤ uAc by linarith) with huAc0 | huAc_pos
      · have hcard0 : Aᶜ.card = 0 := by
          have : (Aᶜ.card : ℝ) * U = 0 := huAc_eq.trans huAc0.symm
          have : (Aᶜ.card : ℝ) = 0 := (mul_eq_zero.mp this).resolve_right hUpos.ne'
          exact_mod_cast this
        rw [← huAc0, zero_mul, Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
      · set pAc : ℝ := ∑ a ∈ Aᶜ, P a
        have hpAc_eq : pAc = 1 - pA := by
          have := Finset.sum_add_sum_compl A P
          linarith
        have hpAc_pos : 0 < pAc := by linarith
        have hpAc_le : pAc ≤ 1 := by linarith
        have h1 : ∑ a ∈ Aᶜ, U * Real.log (P a * uAc / (U * pAc)) ≤ 0 := by
          calc ∑ a ∈ Aᶜ, U * Real.log (P a * uAc / (U * pAc))
              ≤ ∑ a ∈ Aᶜ, U * (P a * uAc / (U * pAc) - 1) := by
                refine Finset.sum_le_sum fun a _ =>
                  mul_le_mul_of_nonneg_left
                    (Real.log_le_sub_one_of_pos (div_pos (mul_pos (hPpos a) huAc_pos)
                      (mul_pos hUpos hpAc_pos))) hUpos.le
            _ = ∑ a ∈ Aᶜ, (P a * (uAc / pAc) - U) := by
                refine Finset.sum_congr rfl fun a _ => by field_simp [hUpos.ne', hpAc_pos.ne']
            _ = (∑ a ∈ Aᶜ, P a * (uAc / pAc)) - (∑ _a ∈ Aᶜ, U) := by rw [Finset.sum_sub_distrib]
            _ = pAc * (uAc / pAc) - uAc := by
                rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, huAc_eq]
            _ = 0 := by field_simp [hpAc_pos.ne']; ring
        have h2 : ∑ a ∈ Aᶜ, U * Real.log (P a * uAc / (U * pAc)) =
            uAc * Real.log (uAc / pAc) - ∑ a ∈ Aᶜ, U * Real.log (U / P a) := by
          have hpt (a : α) :
              U * Real.log (P a * uAc / (U * pAc)) =
                U * Real.log (uAc / pAc) - U * Real.log (U / P a) := by
            have hdiv : P a * uAc / (U * pAc) = (uAc / pAc) / (U / P a) := by
              field_simp [hUpos.ne', hpAc_pos.ne', (hPpos a).ne']
            rw [hdiv, Real.log_div (div_pos huAc_pos hpAc_pos).ne' (div_pos hUpos (hPpos a)).ne']
            ring
          simp_rw [hpt]
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, huAc_eq]
        have hlog_ge : Real.log uAc ≤ Real.log (uAc / pAc) := by
          apply Real.log_le_log huAc_pos
          exact le_div_iff₀ hpAc_pos |>.mpr (by nlinarith)
        have hmul := mul_le_mul_of_nonneg_left hlog_ge huAc_pos.le
        linarith
    -- Binary entropy bound: `-log 2 ≤ uA * log uA + uAc * log uAc`
    have hent : -Real.log 2 ≤ uA * Real.log uA + uAc * Real.log uAc := by
      rcases eq_or_lt_of_le (show 0 ≤ uAc by linarith) with huAc0 | huAc_pos
      · have huA1 : uA = 1 := by linarith
        rw [← huAc0, huA1]
        simp only [Real.log_one, mul_zero, zero_mul, add_zero, Left.neg_nonpos_iff]
        exact Real.log_nonneg (by norm_num)
      · have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) huA_pos)
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) huAc_pos)
        have hm1 : uA * Real.log ((1 / 2 : ℝ) / uA) ≤ 1 / 2 - uA := by
          have := mul_le_mul_of_nonneg_left h1 huA_pos.le
          have heq : uA * ((1 / 2 : ℝ) / uA - 1) = 1 / 2 - uA := by
            field_simp [huA_pos.ne']
          linarith
        have hm2 : uAc * Real.log ((1 / 2 : ℝ) / uAc) ≤ 1 / 2 - uAc := by
          have := mul_le_mul_of_nonneg_left h2 huAc_pos.le
          have heq : uAc * ((1 / 2 : ℝ) / uAc - 1) = 1 / 2 - uAc := by
            field_simp [huAc_pos.ne']
          linarith
        rw [Real.log_div (by norm_num) huA_pos.ne', one_div, Real.log_inv] at hm1
        rw [Real.log_div (by norm_num) huAc_pos.ne', one_div, Real.log_inv] at hm2
        have : uA + uAc = 1 := by dsimp only [uAc]; ring
        nlinarith
    -- Combine: `uA * log (1 / pA) ≤ D + log 2`
    have hlog_uA : uA * Real.log (uA / pA) = uA * Real.log uA + uA * Real.log (1 / pA) := by
      rw [Real.log_div huA_pos.ne' hpA_pos.ne', one_div, Real.log_inv]
      ring
    have hcomb : uA * Real.log (1 / pA) ≤ D + Real.log 2 := by linarith
    have hlog_nn : 0 ≤ Real.log (1 / pA) :=
      Real.log_nonneg ((one_le_div hpA_pos).mpr hpA_le)
    have hhalf : (1 / 2 : ℝ) * Real.log (1 / pA) ≤ D + Real.log 2 :=
      (mul_le_mul_of_nonneg_right huA_ge hlog_nn).trans hcomb
    have hlog_le : Real.log (1 / pA) ≤ Real.log (4 * Real.exp (2 * D)) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hlog4]
      linarith
    have hinv_le : 1 / pA ≤ 4 * Real.exp (2 * D) :=
      (Real.log_le_log_iff (div_pos one_pos hpA_pos) (by positivity)).mp hlog_le
    rw [div_le_iff₀ hpA_pos] at hinv_le
    have hmul := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ (1 / 4 : ℝ) * Real.exp (-2 * D) by
      positivity)
    have hcancel : (1 / 4 : ℝ) * Real.exp (-2 * D) * (4 * Real.exp (2 * D) * pA) = pA := by
      have hexp1 : Real.exp (-2 * D) * Real.exp (2 * D) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc (1 / 4 : ℝ) * Real.exp (-2 * D) * (4 * Real.exp (2 * D) * pA)
          = (Real.exp (-2 * D) * Real.exp (2 * D)) * pA := by ring
        _ = pA := by rw [hexp1, one_mul]
    linarith

/-- Product-Bernoulli KL upper bound: if `P(z) = ∏ i ∈ G, (if z i then p i else 1 - p i)`
with `p i = r i / (1 + r i)` and `r i > 0`, then
`D_KL(Unif(G → Bool) ‖ P) ≤ (1 / 8) ∑ i ∈ G, (log (r i))²`. -/
theorem kl_unif_prodBern_le {n : ℕ} (G : Finset (Fin n)) (r : Fin n → ℝ)
    (hr : ∀ i ∈ G, 0 < r i) :
    let p : Fin n → ℝ := fun i => r i / (1 + r i)
    let P : (G → Bool) → ℝ := fun z => ∏ i : G, if z i then p i.1 else 1 - p i.1
    (∑ z : G → Bool, ((Fintype.card (G → Bool) : ℝ)⁻¹ *
        Real.log ((Fintype.card (G → Bool) : ℝ)⁻¹ / P z))) ≤
      (1 / 8 : ℝ) * ∑ i ∈ G, (Real.log (r i)) ^ 2 := by
  intro p P
  have hp_pos (i : G) : 0 < p i.1 := div_pos (hr i.1 i.2) (by linarith [hr i.1 i.2])
  have h1p_eq (i : G) : 1 - p i.1 = 1 / (1 + r i.1) := by
    dsimp only [p]; field_simp [(show 0 < 1 + r i.1 by linarith [hr i.1 i.2]).ne']; ring
  have h1p_pos (i : G) : 0 < 1 - p i.1 := by
    rw [h1p_eq]; exact div_pos one_pos (by linarith [hr i.1 i.2])
  have hcard : (Fintype.card (G → Bool) : ℝ) = (2 : ℝ) ^ G.card := by
    simp [Fintype.card_bool]
  rw [hcard]
  -- Expand `log ((2^#G)⁻¹ / ∏ i, ...)` as `∑ i : G, log ((1/2) / ...)`
  have hlog_expand (z : G → Bool) :
      Real.log (((2 : ℝ) ^ G.card)⁻¹ / P z) =
        ∑ i : G, Real.log ((1 / 2 : ℝ) / (if z i then p i.1 else 1 - p i.1)) := by
    have hprod_eq : ((2 : ℝ) ^ G.card)⁻¹ / P z =
        ∏ i : G, ((1 / 2 : ℝ) / (if z i then p i.1 else 1 - p i.1)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        one_div_pow, inv_eq_one_div]
    rw [hprod_eq, Real.log_prod]
    intro i _
    have hden : 0 < if z i then p i.1 else 1 - p i.1 := by
      cases z i <;> [exact h1p_pos i; exact hp_pos i]
    exact (div_pos (by norm_num) hden).ne'
  simp_rw [hlog_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- For each coordinate `i : G`, the average over `z : G → Bool` equals
  -- `(1/2) * (log(1/(2 p_i)) + log(1/(2(1-p_i))))`
  have hcoord (i : G) :
      (∑ z : G → Bool, ((2 : ℝ) ^ G.card)⁻¹ *
          Real.log ((1 / 2 : ℝ) / (if z i then p i.1 else 1 - p i.1))) ≤
        (1 / 8 : ℝ) * (Real.log (r i.1)) ^ 2 := by
    have hhalf_cnt (b : Bool) :
        ((Finset.univ.filter fun z : G → Bool => z i = b).card : ℝ) * ((2 : ℝ) ^ G.card)⁻¹ =
          1 / 2 := by
      let e : {z : G → Bool // z i = b} ≃ ({j : G // j ≠ i} → Bool) :=
        { toFun := fun ⟨z, _⟩ j => z j.1
          invFun := fun f => ⟨fun j => if hj : j = i then b else f ⟨j, hj⟩, by simp⟩
          left_inv := fun ⟨z, hz⟩ => by
            ext j; by_cases hj : j = i
            · subst hj; simp [hz]
            · simp [hj]
          right_inv := fun f => by ext ⟨j, hj⟩; simp [hj] }
      have hc := Fintype.card_congr e
      have hcard_ne : Fintype.card {j : G // j ≠ i} = G.card - 1 := by
        have h1 : Fintype.card {j : G // j ≠ i} = (Finset.univ.erase i : Finset G).card := by
          rw [Fintype.card_subtype]
          congr 1; ext j; simp [Finset.mem_erase]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
      rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, hcard_ne] at hc
      have hGpos : 1 ≤ G.card := Finset.card_pos.mpr ⟨i.1, i.2⟩
      have hpow : (2 : ℝ) ^ G.card = 2 * (2 : ℝ) ^ (G.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hGpos, pow_succ, mul_comm]
      rw [hc, Nat.cast_pow, Nat.cast_ofNat, hpow]
      field_simp [show (2 : ℝ) ^ (G.card - 1) ≠ 0 by positivity]
    have hsplit :
        (∑ z : G → Bool, ((2 : ℝ) ^ G.card)⁻¹ *
            Real.log ((1 / 2 : ℝ) / (if z i then p i.1 else 1 - p i.1))) =
          (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / p i.1) +
            (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 - p i.1)) := by
      have hsum_part :
          (∑ z : G → Bool, ((2 : ℝ) ^ G.card)⁻¹ *
              Real.log ((1 / 2 : ℝ) / (if z i then p i.1 else 1 - p i.1))) =
            (∑ z ∈ Finset.univ.filter fun z : G → Bool => z i = true,
              ((2 : ℝ) ^ G.card)⁻¹ * Real.log ((1 / 2 : ℝ) / p i.1)) +
            (∑ z ∈ Finset.univ.filter fun z : G → Bool => z i = false,
              ((2 : ℝ) ^ G.card)⁻¹ * Real.log ((1 / 2 : ℝ) / (1 - p i.1))) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : G → Bool => z i = true)]
        congr 1
        · refine Finset.sum_congr rfl fun z hz => by
            simp [(Finset.mem_filter.mp hz).2]
        · refine Finset.sum_congr (by ext z; simp) fun z hz => by
            have hzf : z i = false := by simpa using (Finset.mem_filter.mp hz).2
            simp [hzf]
      rw [hsum_part, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        ← mul_assoc, ← mul_assoc, hhalf_cnt true, hhalf_cnt false]
    rw [hsplit]
    -- `(1/2) log(1/(2p)) + (1/2) log(1/(2(1-p))) = log((exp(t/2) + exp(-t/2))/2) ≤ t^2/8`
    set t := Real.log (r i.1)
    have hri_eq : r i.1 = Real.exp t := (Real.exp_log (hr i.1 i.2)).symm
    have hprod_eq : ((1 / 2 : ℝ) / p i.1) * ((1 / 2 : ℝ) / (1 - p i.1)) =
        ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 := by
      rw [h1p_eq]
      dsimp only [p]
      rw [hri_eq]
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(t / 2)) ^ 2 = (Real.exp t)⁻¹ := by
        rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
      have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpos1 : (1 + Real.exp t) ≠ 0 := by positivity
      field_simp [hexp_pos.ne', hpos1]
      nlinarith [h1, h2, h3, mul_inv_cancel₀ hexp_pos.ne']
    have hlog_eq : (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / p i.1) +
        (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 - p i.1)) =
        Real.log ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by
      have hsum_log : Real.log ((1 / 2 : ℝ) / p i.1) + Real.log ((1 / 2 : ℝ) / (1 - p i.1)) =
          Real.log (((1 / 2 : ℝ) / p i.1) * ((1 / 2 : ℝ) / (1 - p i.1))) :=
        (Real.log_mul (div_pos (by norm_num) (hp_pos i)).ne'
          (div_pos (by norm_num) (h1p_pos i)).ne').symm
      rw [← mul_add, hsum_log, hprod_eq, Real.log_pow]
      ring
    rw [hlog_eq]
    calc Real.log ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2)
        ≤ Real.log (Real.exp ((t / 2) ^ 2 / 2)) :=
          Real.log_le_log (by positivity) (cosh_le_exp_half_sq (t / 2))
      _ = (t / 2) ^ 2 / 2 := Real.log_exp _
      _ = (1 / 8 : ℝ) * t ^ 2 := by ring
  calc ∑ i : G, ∑ z : G → Bool, ((2 : ℝ) ^ G.card)⁻¹ *
          Real.log ((1 / 2 : ℝ) / (if z i then p i.1 else 1 - p i.1))
      ≤ ∑ i : G, (1 / 8 : ℝ) * (Real.log (r i.1)) ^ 2 :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = ∑ i ∈ G, (1 / 8 : ℝ) * (Real.log (r i)) ^ 2 :=
        Finset.sum_coe_sort G fun i => (1 / 8 : ℝ) * (Real.log (r i)) ^ 2

/-! ### Part 2: Fixed-weight subcube counts and log-likelihood ratio bound -/

/-- The set of bitstrings of length `n` with exact Hamming weight `w`. -/
private def fixedWeightSet (n w : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => hammingWeight x = w

private theorem card_fixedWeightSet (n w : ℕ) :
    (fixedWeightSet n w).card = Nat.choose n w := by
  let e : {x : Fin n → Bool // hammingWeight x = w} ≃
      {S : Finset (Fin n) // S.card = w} :=
    { toFun := fun ⟨x, hx⟩ => ⟨Finset.univ.filter fun i => x i = true, hx⟩
      invFun := fun ⟨S, hS⟩ => ⟨fun i => decide (i ∈ S), by
        rw [hammingWeight_eq]
        convert hS using 2
        ext i; simp⟩
      left_inv := fun ⟨x, _⟩ => by
        ext i; cases x i <;> simp
      right_inv := fun ⟨S, _⟩ => by
        ext i; simp }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_subtype] at hc
  rw [fixedWeightSet, hc]
  have : (Finset.univ.filter fun S : Finset (Fin n) => S.card = w) =
      Finset.powersetCard w (Finset.univ : Finset (Fin n)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Number of `x : Fin n → Bool` of Hamming weight `w` matching `ρ` on `Q`. -/
theorem card_fixedWeight_subcube (n w : ℕ) (Q : Finset (Fin n)) (ρ : Fin n → Bool) :
    let k₁ := (Q.filter fun j => ρ j = true).card
    let k₀ := (Q.filter fun j => ρ j = false).card
    (Finset.univ.filter fun x : Fin n → Bool =>
        hammingWeight x = w ∧ ∀ j ∈ Q, x j = ρ j).card =
      if k₁ ≤ w ∧ k₀ ≤ n - w then Nat.choose (n - Q.card) (w - k₁) else 0 := by
  intro k₁ k₀
  have hk_sum : k₀ + k₁ = Q.card := by
    dsimp only [k₀, k₁]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext j; by_cases hj : j ∈ Q <;> cases ρ j <;> simp [hj]
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
  set R : Finset (Fin n) := Finset.univ \ Q
  have hRcard : R.card = n - Q.card := by simp [R, Finset.card_sdiff]
  by_cases hvalid : k₁ ≤ w ∧ k₀ ≤ n - w
  · rw [ite_eq_left hvalid]
    let e : {x : Fin n → Bool // hammingWeight x = w ∧ ∀ j ∈ Q, x j = ρ j} ≃
        {S : Finset (Fin n) // S ⊆ R ∧ S.card = w - k₁} :=
      { toFun := fun ⟨x, hw, hQ⟩ =>
          ⟨R.filter fun j => x j = true, Finset.filter_subset _ _, by
            have hpart : (Finset.univ.filter fun j => x j = true) =
                (Q.filter fun j => ρ j = true) ∪ (R.filter fun j => x j = true) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, R,
                Finset.mem_sdiff]
              by_cases hj : j ∈ Q
              · simp [hj, hQ j hj]
              · simp [hj]
            have hdisj : Disjoint (Q.filter fun j => ρ j = true)
                (R.filter fun j => x j = true) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
            rw [hammingWeight_eq] at hw
            rw [hpart, Finset.card_union_of_disjoint hdisj] at hw
            dsimp only [k₁]; omega⟩
        invFun := fun ⟨S, hSR, hScard⟩ =>
          ⟨fun j => if j ∈ Q then ρ j else decide (j ∈ S), ⟨by
            rw [hammingWeight_eq]
            have hpart :
                (Finset.univ.filter fun j => (if j ∈ Q then ρ j else decide (j ∈ S)) = true) =
                (Q.filter fun j => ρ j = true) ∪ S := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases hj : j ∈ Q
              · have hjS : j ∉ S := fun h => (Finset.mem_sdiff.mp (hSR h)).2 hj
                simp [hj, hjS]
              · simp [hj]
            have hdisj : Disjoint (Q.filter fun j => ρ j = true) S := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              exact (Finset.mem_sdiff.mp (hSR h2)).2 (Finset.mem_filter.mp h1).1
            rw [hpart, Finset.card_union_of_disjoint hdisj, hScard]
            dsimp only [k₁]; omega,
            fun j hj => by simp [hj]⟩⟩
        left_inv := fun ⟨x, _, hQ⟩ => by
          ext j
          by_cases hj : j ∈ Q
          · simp [hj, hQ j hj]
          · simp [hj, R]
        right_inv := fun ⟨S, hSR, _⟩ => by
          ext j
          simp only [Finset.mem_filter]
          by_cases hjR : j ∈ R
          · have hjQ : j ∉ Q := (Finset.mem_sdiff.mp hjR).2
            simp [hjR, hjQ]
          · have hjS : j ∉ S := fun h => hjR (hSR h)
            simp [hjR, hjS] }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_subtype] at hc
    rw [hc]
    have hpow : (Finset.univ.filter fun S : Finset (Fin n) => S ⊆ R ∧ S.card = w - k₁) =
        Finset.powersetCard (w - k₁) R := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, hRcard]
  · rw [ite_eq_right hvalid]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hw, hQ⟩
    apply hvalid
    have h1 : k₁ ≤ hammingWeight x := by
      rw [hammingWeight_eq]
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hQ j hj.1).trans hj.2
    have h0 : k₀ ≤ (Finset.univ.filter fun j : Fin n => x j = false).card := by
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hQ j hj.1).trans hj.2
    have htot : (Finset.univ.filter fun j : Fin n => x j = false).card + hammingWeight x = n := by
      rw [hammingWeight_eq]
      rw [← Finset.card_union_of_disjoint]
      · trans (Finset.univ : Finset (Fin n)).card
        · congr 1; ext j; cases x j <;> simp
        · simp
      · rw [Finset.disjoint_filter]
        intro j _ ha hb; rw [ha] at hb; exact Bool.false_ne_true hb
    omega

/-- Factorial rising-product identity: `(u + d)! = u! * ∏ j ∈ range d, (u + 1 + j)`. -/
private theorem factorial_add_eq_mul_prod (u d : ℕ) :
    Nat.factorial (u + d) = Nat.factorial u * ∏ j ∈ Finset.range d, (u + 1 + j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

/-- Log-likelihood ratio bound for a light block (`k₀ + k₁ ≤ n / 8`):
`|log (C(n - q, w₁ - k₁) / C(n - q, w₀ - k₁))| ≤ (24 / √n) · |k₁ - k₀|`. -/
theorem choose_ratio_le_exp {n w₀ k₀ k₁ : ℕ} (hn : 64 ≤ n)
    (hw₀_le : (w₀ : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n)
    (hw₀_ge : (n : ℝ) / 2 - Real.sqrt n - 1 ≤ (w₀ : ℝ))
    (hq : k₀ + k₁ ≤ n / 8) :
    let w₁ := n - w₀
    let q := k₀ + k₁
    0 < (Nat.choose (n - q) (w₀ - k₁) : ℝ) ∧
    0 < (Nat.choose (n - q) (w₁ - k₁) : ℝ) ∧
    |Real.log ((Nat.choose (n - q) (w₁ - k₁) : ℝ) / (Nat.choose (n - q) (w₀ - k₁) : ℝ))| ≤
      (24 / Real.sqrt n) * |(k₁ : ℝ) - (k₀ : ℝ)| := by
  intro w₁ q
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (64 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 8 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (64 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hw₀_ge_q4 : (n : ℝ) / 4 ≤ (w₀ : ℝ) := by linarith
  have hw₀_nat_ge : n / 4 ≤ w₀ := by
    have : (n / 4 : ℕ) ≤ (n : ℝ) / 4 := by
      have : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
      have : (4 : ℝ) * (n / 4 : ℕ) ≤ n := by exact_mod_cast this
      linarith
    exact_mod_cast (this.trans hw₀_ge_q4)
  have hw₀_le_n : w₀ ≤ n := by
    have : (w₀ : ℝ) ≤ n := by linarith [Real.sqrt_nonneg n]
    exact_mod_cast this
  have hdiff_le : (w₁ : ℝ) - (w₀ : ℝ) ≤ 3 * Real.sqrt n := by
    have hw1 : (w₁ : ℝ) = (n : ℝ) - (w₀ : ℝ) := Nat.cast_sub hw₀_le_n
    linarith
  have hw₀_le_w₁ : w₀ ≤ w₁ := by
    have hw1 : (w₁ : ℝ) = (n : ℝ) - (w₀ : ℝ) := Nat.cast_sub hw₀_le_n
    have : (w₀ : ℝ) ≤ (w₁ : ℝ) := by linarith [Real.sqrt_nonneg n]
    exact_mod_cast this
  have hsymm : Nat.choose (n - q) (w₁ - k₁) = Nat.choose (n - q) (w₀ - k₀) := by
    rw [← Nat.choose_symm (by omega : w₀ - k₀ ≤ n - q)]
    congr 1; omega
  have hpos0 : 0 < (Nat.choose (n - q) (w₀ - k₁) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : w₀ - k₁ ≤ n - q)
  have hpos1 : 0 < (Nat.choose (n - q) (w₁ - k₁) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : w₁ - k₁ ≤ n - q)
  refine ⟨hpos0, hpos1, ?_⟩
  rw [hsymm]
  -- Paired product bound for `a ≤ b` with `a + b ≤ n / 8`
  have hone_side : ∀ a b : ℕ, a ≤ b → a + b ≤ n / 8 →
      let M := n - (a + b)
      1 ≤ (Nat.choose M (w₀ - a) : ℝ) / (Nat.choose M (w₀ - b) : ℝ) ∧
      (Nat.choose M (w₀ - a) : ℝ) / (Nat.choose M (w₀ - b) : ℝ) ≤
        Real.exp ((24 / Real.sqrt n) * ((b - a : ℕ) : ℝ)) := by
    intro a b hab hab_q M
    set d := b - a
    have hM_sub_a : M - (w₀ - a) = w₁ - b := by omega
    have hM_sub_b : M - (w₀ - b) = w₁ - a := by omega
    have hfa := Nat.choose_mul_factorial_mul_factorial (by omega : w₀ - a ≤ M)
    have hfb := Nat.choose_mul_factorial_mul_factorial (by omega : w₀ - b ≤ M)
    rw [hM_sub_a] at hfa
    rw [hM_sub_b] at hfb
    have hfac0 : Nat.factorial (w₀ - a) =
        Nat.factorial (w₀ - b) * ∏ j ∈ Finset.range d, (w₀ - b + 1 + j) := by
      have : w₀ - a = (w₀ - b) + d := by omega
      rw [this, factorial_add_eq_mul_prod]
    have hfac1 : Nat.factorial (w₁ - a) =
        Nat.factorial (w₁ - b) * ∏ j ∈ Finset.range d, (w₁ - b + 1 + j) := by
      have : w₁ - a = (w₁ - b) + d := by omega
      rw [this, factorial_add_eq_mul_prod]
    have hnat_eq :
        Nat.choose M (w₀ - a) * (∏ j ∈ Finset.range d, (w₀ - b + 1 + j)) =
          Nat.choose M (w₀ - b) * (∏ j ∈ Finset.range d, (w₁ - b + 1 + j)) := by
      have hmul_eq :
          Nat.choose M (w₀ - a) * (∏ j ∈ Finset.range d, (w₀ - b + 1 + j)) *
            (Nat.factorial (w₀ - b) * Nat.factorial (w₁ - b)) =
          Nat.choose M (w₀ - b) * (∏ j ∈ Finset.range d, (w₁ - b + 1 + j)) *
            (Nat.factorial (w₀ - b) * Nat.factorial (w₁ - b)) := by
        calc Nat.choose M (w₀ - a) * (∏ j ∈ Finset.range d, (w₀ - b + 1 + j)) *
              (Nat.factorial (w₀ - b) * Nat.factorial (w₁ - b))
            = Nat.choose M (w₀ - a) * Nat.factorial (w₀ - a) * Nat.factorial (w₁ - b) := by
              rw [hfac0]; ring
          _ = Nat.factorial M := hfa
          _ = Nat.choose M (w₀ - b) * Nat.factorial (w₀ - b) * Nat.factorial (w₁ - a) := hfb.symm
          _ = Nat.choose M (w₀ - b) * (∏ j ∈ Finset.range d, (w₁ - b + 1 + j)) *
              (Nat.factorial (w₀ - b) * Nat.factorial (w₁ - b)) := by
              rw [hfac1]; ring
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul_eq
    have hden_pos : (0 : ℝ) < ∏ j ∈ Finset.range d, ((w₀ - b + 1 + j : ℕ) : ℝ) :=
      Finset.prod_pos fun j _ => by positivity
    have hcb_pos : (0 : ℝ) < (Nat.choose M (w₀ - b) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : w₀ - b ≤ M)
    have hratio :
        (Nat.choose M (w₀ - a) : ℝ) / (Nat.choose M (w₀ - b) : ℝ) =
          ∏ j ∈ Finset.range d, (((w₁ - b + 1 + j : ℕ) : ℝ) / ((w₀ - b + 1 + j : ℕ) : ℝ)) := by
      rw [Finset.prod_div_distrib]
      have hcast :
          (Nat.choose M (w₀ - a) : ℝ) * (∏ j ∈ Finset.range d, ((w₀ - b + 1 + j : ℕ) : ℝ)) =
            (Nat.choose M (w₀ - b) : ℝ) * (∏ j ∈ Finset.range d, ((w₁ - b + 1 + j : ℕ) : ℝ)) := by
        exact_mod_cast hnat_eq
      rw [div_eq_div_iff hcb_pos.ne' hden_pos.ne']
      linarith
    rw [hratio]
    constructor
    · calc (1 : ℝ) = ∏ _j ∈ Finset.range d, (1 : ℝ) := by simp
        _ ≤ ∏ j ∈ Finset.range d, (((w₁ - b + 1 + j : ℕ) : ℝ) / ((w₀ - b + 1 + j : ℕ) : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => by
            rw [one_le_div (by positivity)]
            exact_mod_cast (by omega : w₀ - b + 1 + j ≤ w₁ - b + 1 + j)
    · have hfac_le (j : ℕ) :
          (((w₁ - b + 1 + j : ℕ) : ℝ) / ((w₀ - b + 1 + j : ℕ) : ℝ)) ≤
            Real.exp (24 / Real.sqrt n) := by
        have hden_ge : (n : ℝ) / 8 ≤ ((w₀ - b + 1 + j : ℕ) : ℝ) := by
          have hb_le : (b : ℝ) ≤ (n : ℝ) / 8 := by
            have : 8 * b ≤ n := by omega
            have : (8 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          have hsub : ((w₀ - b : ℕ) : ℝ) = (w₀ : ℝ) - (b : ℝ) :=
            Nat.cast_sub (by omega : b ≤ w₀)
          have hcast_den : ((w₀ - b + 1 + j : ℕ) : ℝ) = (w₀ : ℝ) - (b : ℝ) + 1 + (j : ℝ) := by
            push_cast [hsub]; ring
          linarith
        have hnum_eq : ((w₁ - b + 1 + j : ℕ) : ℝ) =
            ((w₀ - b + 1 + j : ℕ) : ℝ) + ((w₁ : ℝ) - (w₀ : ℝ)) := by
          have hsub0 : ((w₀ - b : ℕ) : ℝ) = (w₀ : ℝ) - (b : ℝ) :=
            Nat.cast_sub (by omega : b ≤ w₀)
          have hsub1 : ((w₁ - b : ℕ) : ℝ) = (w₁ : ℝ) - (b : ℝ) :=
            Nat.cast_sub (by omega : b ≤ w₁)
          push_cast [hsub0, hsub1]; ring
        have hden_p : (0 : ℝ) < ((w₀ - b + 1 + j : ℕ) : ℝ) := by positivity
        have hdiv_le : ((w₁ - b + 1 + j : ℕ) : ℝ) / ((w₀ - b + 1 + j : ℕ) : ℝ) ≤
            1 + 24 / Real.sqrt n := by
          rw [hnum_eq, add_div, div_self hden_p.ne']
          have hfrac : ((w₁ : ℝ) - (w₀ : ℝ)) / ((w₀ - b + 1 + j : ℕ) : ℝ) ≤
              24 / Real.sqrt n := by
            rw [div_le_div_iff₀ hden_p hsqrt_pos]
            have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
            nlinarith [hdiff_le, hden_ge]
          linarith
        exact hdiv_le.trans (by simpa [add_comm] using Real.add_one_le_exp (24 / Real.sqrt n))
      calc ∏ j ∈ Finset.range d, (((w₁ - b + 1 + j : ℕ) : ℝ) / ((w₀ - b + 1 + j : ℕ) : ℝ))
          ≤ ∏ _j ∈ Finset.range d, Real.exp (24 / Real.sqrt n) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hfac_le j)
        _ = (Real.exp (24 / Real.sqrt n)) ^ d := by
            rw [Finset.prod_const, Finset.card_range]
        _ = Real.exp ((24 / Real.sqrt n) * (d : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
  rcases le_total k₀ k₁ with hle | hle
  · have ⟨hge1, hleE⟩ := hone_side k₀ k₁ hle hq
    have hlog_nn : 0 ≤ Real.log ((Nat.choose (n - q) (w₀ - k₀) : ℝ) /
        (Nat.choose (n - q) (w₀ - k₁) : ℝ)) := Real.log_nonneg hge1
    have hlog_le : Real.log ((Nat.choose (n - q) (w₀ - k₀) : ℝ) /
        (Nat.choose (n - q) (w₀ - k₁) : ℝ)) ≤ (24 / Real.sqrt n) * ((k₁ - k₀ : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) hleE
      rwa [Real.log_exp] at this
    have habs_eq : |(k₁ : ℝ) - (k₀ : ℝ)| = ((k₁ - k₀ : ℕ) : ℝ) := by
      have hc : (k₀ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]
      exact (Nat.cast_sub hle).symm
    rw [abs_of_nonneg hlog_nn, habs_eq]
    exact hlog_le
  · have hq' : k₁ + k₀ ≤ n / 8 := by omega
    have ⟨hge1, hleE⟩ := hone_side k₁ k₀ hle hq'
    have hq_comm : k₁ + k₀ = q := by omega
    rw [hq_comm] at hge1 hleE
    have hinv : (Nat.choose (n - q) (w₀ - k₀) : ℝ) / (Nat.choose (n - q) (w₀ - k₁) : ℝ) =
        ((Nat.choose (n - q) (w₀ - k₁) : ℝ) / (Nat.choose (n - q) (w₀ - k₀) : ℝ))⁻¹ :=
      (inv_div _ _).symm
    rw [hinv, Real.log_inv, abs_neg]
    have hlog_nn : 0 ≤ Real.log ((Nat.choose (n - q) (w₀ - k₁) : ℝ) /
        (Nat.choose (n - q) (w₀ - k₀) : ℝ)) := Real.log_nonneg hge1
    have hlog_le : Real.log ((Nat.choose (n - q) (w₀ - k₁) : ℝ) /
        (Nat.choose (n - q) (w₀ - k₀) : ℝ)) ≤ (24 / Real.sqrt n) * ((k₀ - k₁ : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) hleE
      rwa [Real.log_exp] at this
    have habs_eq : |(k₁ : ℝ) - (k₀ : ℝ)| = ((k₀ - k₁ : ℕ) : ℝ) := by
      have hc : (k₁ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith), neg_sub]
      exact (Nat.cast_sub hle).symm
    rw [abs_of_nonneg hlog_nn, habs_eq]
    exact hlog_le

/-! ### Part 3: Stopped discrepancy potential and expected-increment bound -/

/-- Coordinates queried inside block `i` from a global query set `Q : Finset (Fin n × Fin n)`. -/
@[expose] def blockQ {n : ℕ} (Q : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => (i, j) ∈ Q

theorem mem_blockQ {n : ℕ} {Q : Finset (Fin n × Fin n)} {i j : Fin n} :
    j ∈ blockQ Q i ↔ (i, j) ∈ Q := by
  simp [blockQ]

/-- Number of `true` values seen in block `i` under partial assignment `(Q, ρ)`. -/
@[expose] def blockK1 {n : ℕ} (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool) (i : Fin n) :
    ℕ :=
  ((blockQ Q i).filter fun j => ρ (i, j) = true).card

theorem blockK1_eq {n : ℕ} (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool) (i : Fin n) :
    blockK1 Q ρ i = ((blockQ Q i).filter fun j => ρ (i, j) = true).card := rfl

/-- Number of `false` values seen in block `i` under partial assignment `(Q, ρ)`. -/
@[expose] def blockK0 {n : ℕ} (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool) (i : Fin n) :
    ℕ :=
  ((blockQ Q i).filter fun j => ρ (i, j) = false).card

theorem blockK0_eq {n : ℕ} (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool) (i : Fin n) :
    blockK0 Q ρ i = ((blockQ Q i).filter fun j => ρ (i, j) = false).card := rfl

theorem blockK0_add_blockK1 {n : ℕ} (Q : Finset (Fin n × Fin n))
    (ρ : Fin n × Fin n → Bool) (i : Fin n) :
    blockK0 Q ρ i + blockK1 Q ρ i = (blockQ Q i).card := by
  unfold blockK0 blockK1
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext j; by_cases hj : j ∈ blockQ Q i <;> cases ρ (i, j) <;> simp [hj]
  · rw [Finset.disjoint_filter]
    intro j _ h0 h1; rw [h0] at h1; exact Bool.false_ne_true h1

/-- Stopped squared discrepancy in block `i`: `(k₁ - k₀)²` while `k₀ + k₁ ≤ n / 8`, else `0`. -/
@[expose] noncomputable def blockPhi (n : ℕ) (Q : Finset (Fin n × Fin n))
    (ρ : Fin n × Fin n → Bool) (i : Fin n) : ℝ :=
  if (blockQ Q i).card ≤ n / 8 then ((blockK1 Q ρ i : ℝ) - (blockK0 Q ρ i : ℝ)) ^ 2 else 0

theorem blockPhi_of_le {n : ℕ} {Q : Finset (Fin n × Fin n)} {ρ : Fin n × Fin n → Bool} {i : Fin n}
    (h : (blockQ Q i).card ≤ n / 8) :
    blockPhi n Q ρ i = ((blockK1 Q ρ i : ℝ) - (blockK0 Q ρ i : ℝ)) ^ 2 := by
  unfold blockPhi; exact ite_eq_left h

theorem blockPhi_of_gt {n : ℕ} {Q : Finset (Fin n × Fin n)} {ρ : Fin n × Fin n → Bool} {i : Fin n}
    (h : ¬ (blockQ Q i).card ≤ n / 8) :
    blockPhi n Q ρ i = 0 := by
  unfold blockPhi; exact ite_eq_right h

private theorem blockPhi_nonneg (n : ℕ) (Q : Finset (Fin n × Fin n))
    (ρ : Fin n × Fin n → Bool) (i : Fin n) : 0 ≤ blockPhi n Q ρ i := by
  unfold blockPhi; split_ifs <;> positivity

/-- Sum of stopped squared discrepancies across all `n` blocks. -/
@[expose] noncomputable def totalPhi (n : ℕ) (Q : Finset (Fin n × Fin n))
    (ρ : Fin n × Fin n → Bool) : ℝ :=
  ∑ i : Fin n, blockPhi n Q ρ i

theorem totalPhi_eq (n : ℕ) (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool) :
    totalPhi n Q ρ = ∑ i : Fin n, blockPhi n Q ρ i := rfl

theorem totalPhi_empty (n : ℕ) (ρ : Fin n × Fin n → Bool) :
    totalPhi n ∅ ρ = 0 := by
  unfold totalPhi blockPhi blockK1 blockK0 blockQ
  simp

/-- Stopped discrepancy at the leaf reached by decision tree `T` on input `x`. -/
@[expose] noncomputable def leafPhi (n : ℕ) {S : Type*} :
    DecisionTree (Fin n × Fin n) S → Finset (Fin n × Fin n) → (Fin n × Fin n → Bool) →
      (Fin n × Fin n → Bool) → ℝ
  | .leaf _, Q, ρ, _ => totalPhi n Q ρ
  | .node q t₀ t₁, Q, ρ, x =>
    if x q then leafPhi n t₁ (insert q Q) (Function.update ρ q true) x
    else leafPhi n t₀ (insert q Q) (Function.update ρ q false) x

theorem leafPhi_leaf (n : ℕ) {S : Type*} (s : S) (Q : Finset (Fin n × Fin n))
    (ρ x : Fin n × Fin n → Bool) :
    leafPhi n (.leaf s) Q ρ x = totalPhi n Q ρ := rfl

theorem leafPhi_node (n : ℕ) {S : Type*} (q : Fin n × Fin n)
    (t₀ t₁ : DecisionTree (Fin n × Fin n) S) (Q : Finset (Fin n × Fin n))
    (ρ x : Fin n × Fin n → Bool) :
    leafPhi n (.node q t₀ t₁) Q ρ x =
      if x q then leafPhi n t₁ (insert q Q) (Function.update ρ q true) x
      else leafPhi n t₀ (insert q Q) (Function.update ρ q false) x := rfl

theorem leafPhi_nonneg (n : ℕ) {S : Type*} (T : DecisionTree (Fin n × Fin n) S)
    (Q : Finset (Fin n × Fin n)) (ρ x : Fin n × Fin n → Bool) :
    0 ≤ leafPhi n T Q ρ x := by
  induction T generalizing Q ρ with
  | leaf _ =>
    simp only [leafPhi, totalPhi]
    exact Finset.sum_nonneg fun i _ => blockPhi_nonneg n Q ρ i
  | node q t₀ t₁ ih₀ ih₁ =>
    simp only [leafPhi]
    split_ifs
    · exact ih₁ _ _
    · exact ih₀ _ _

/-- Single-block count of weight-`w` strings agreeing with `ρ` on `Q_i`. -/
@[expose] def singleCount (n w : ℕ) (Qi : Finset (Fin n)) (ρi : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun y : Fin n → Bool => hammingWeight y = w ∧ ∀ j ∈ Qi, y j = ρi j).card

theorem singleCount_eq (n w : ℕ) (Qi : Finset (Fin n)) (ρi : Fin n → Bool) :
    singleCount n w Qi ρi =
      (Finset.univ.filter fun y : Fin n → Bool =>
        hammingWeight y = w ∧ ∀ j ∈ Qi, y j = ρi j).card :=
  rfl

/-- Fiber of fixed-weight block inputs with outer bitstring `z` agreeing with `ρ` on `Q`. -/
@[expose] def prodSubcube (n w₀ : ℕ) (z : Fin n → Bool) (Q : Finset (Fin n × Fin n))
    (ρ : Fin n × Fin n → Bool) : Finset (Fin n × Fin n → Bool) :=
  Finset.univ.filter fun x =>
    (∀ i, hammingWeight (fun j => x (i, j)) = if z i then n - w₀ else w₀) ∧
    (∀ q ∈ Q, x q = ρ q)

theorem mem_prodSubcube {n w₀ : ℕ} {z : Fin n → Bool} {Q : Finset (Fin n × Fin n)}
    {ρ x : Fin n × Fin n → Bool} :
    x ∈ prodSubcube n w₀ z Q ρ ↔
      (∀ i, hammingWeight (fun j => x (i, j)) = if z i then n - w₀ else w₀) ∧
      (∀ q ∈ Q, x q = ρ q) := by
  simp [prodSubcube]

theorem card_prodSubcube (n w₀ : ℕ) (z : Fin n → Bool) (Q : Finset (Fin n × Fin n))
    (ρ : Fin n × Fin n → Bool) :
    (prodSubcube n w₀ z Q ρ).card =
      ∏ i : Fin n, singleCount n (if z i then n - w₀ else w₀) (blockQ Q i) (fun j => ρ (i, j)) := by
  let P (i : Fin n) (y : Fin n → Bool) : Prop :=
    hammingWeight y = (if z i then n - w₀ else w₀) ∧ ∀ j ∈ blockQ Q i, y j = ρ (i, j)
  let e : {x : Fin n × Fin n → Bool // x ∈ prodSubcube n w₀ z Q ρ} ≃
      (∀ i : Fin n, {y : Fin n → Bool // P i y}) :=
    { toFun := fun ⟨x, hx⟩ i =>
        ⟨fun j => x (i, j), by
          have hx' := (Finset.mem_filter.mp hx).2
          exact ⟨hx'.1 i, fun j hj => hx'.2 (i, j) (Finset.mem_filter.mp hj).2⟩⟩
      invFun := fun f =>
        ⟨fun q => (f q.1).1 q.2, by
          simp only [prodSubcube, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun i => (f i).2.1, fun q hq => ?_⟩
          exact (f q.1).2.2 q.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)⟩
      left_inv := fun ⟨x, _⟩ => by ext ⟨i, j⟩; rfl
      right_inv := fun f => by ext i j; rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_pi] at hc
  rw [hc]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_subtype]
  rfl

private theorem choose_mul_succ_eq_self' (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add]
      have hsplit : (k + 1 + 1) * Nat.choose (n + 1) (k + 1) =
          (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
      rw [hsplit, h1, h2, Nat.choose_succ_succ n k]
      ring

/-- One-step increment inequality on a single block `i₀` for a fresh coordinate `j₀ ∉ Qi`. -/
private theorem single_block_step_le {n w : ℕ} (hn : 64 ≤ n)
    (hw_diff : |(2 : ℝ) * (w : ℝ) - (n : ℝ)| ≤ 3 * Real.sqrt n)
    (Qi : Finset (Fin n)) (ρi : Fin n → Bool) (j₀ : Fin n) (hj₀ : j₀ ∉ Qi) :
    let Qi' := insert j₀ Qi
    let ρ₀ := Function.update ρi j₀ false
    let ρ₁ := Function.update ρi j₀ true
    let k0 := (Qi.filter fun j => ρi j = false).card
    let k1 := (Qi.filter fun j => ρi j = true).card
    let k0' (b : Bool) := (Qi'.filter fun j => Function.update ρi j₀ b j = false).card
    let k1' (b : Bool) := (Qi'.filter fun j => Function.update ρi j₀ b j = true).card
    let phi (c : ℕ) (a0 a1 : ℕ) : ℝ := if c ≤ n / 8 then ((a1 : ℝ) - (a0 : ℝ)) ^ 2 else 0
    (singleCount n w Qi' ρ₀ : ℝ) * phi Qi'.card (k0' false) (k1' false) +
      (singleCount n w Qi' ρ₁ : ℝ) * phi Qi'.card (k0' true) (k1' true) ≤
      (singleCount n w Qi ρi : ℝ) * (phi Qi.card k0 k1 + 10) := by
  intro Qi' ρ₀ ρ₁ k0 k1 k0' k1' phi
  have hQcard : Qi'.card = Qi.card + 1 := Finset.card_insert_of_notMem hj₀
  have hcsum : singleCount n w Qi' ρ₀ + singleCount n w Qi' ρ₁ = singleCount n w Qi ρi := by
    unfold singleCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Qi', ρ₀, ρ₁]
      constructor
      · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
        · exact ⟨hw, fun j hj => by
            have hne : j ≠ j₀ := fun heq => hj₀ (heq ▸ hj)
            simpa [hne] using h j (Finset.mem_insert_of_mem hj)⟩
        · exact ⟨hw, fun j hj => by
            have hne : j ≠ j₀ := fun heq => hj₀ (heq ▸ hj)
            simpa [hne] using h j (Finset.mem_insert_of_mem hj)⟩
      · rintro ⟨hw, h⟩
        cases hy : y j₀
        · left; refine ⟨hw, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp [hy]
          · have hne : j ≠ j₀ := fun heq => hj₀ (heq ▸ hj')
            simp [hne, h j hj']
        · right; refine ⟨hw, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp [hy]
          · have hne : j ≠ j₀ := fun heq => hj₀ (heq ▸ hj')
            simp [hne, h j hj']
    · rw [Finset.disjoint_filter]
      intro y _ ⟨_, h0⟩ ⟨_, h1⟩
      have ha := h0 j₀ (Finset.mem_insert_self _ _)
      have hb := h1 j₀ (Finset.mem_insert_self _ _)
      simp only [ρ₀, ρ₁, Function.update_self] at ha hb
      rw [ha] at hb; exact Bool.false_ne_true hb
  by_cases hlt : Qi.card < n / 8
  · -- Active regime: `Qi.card + 1 ≤ n / 8`
    have hQi_le : Qi.card ≤ n / 8 := by omega
    have hQi'_le : Qi'.card ≤ n / 8 := by omega
    have hk_sum : k0 + k1 = Qi.card := by
      dsimp only [k0, k1]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j; by_cases hj : j ∈ Qi <;> cases ρi j <;> simp [hj]
      · rw [Finset.disjoint_filter]; intro j _ h0 h1; rw [h0] at h1; exact Bool.false_ne_true h1
    -- Exact counts `k0', k1'` after inserting `j₀`
    have hk0_false : k0' false = k0 + 1 := by
      dsimp only [k0', k0, Qi']
      have hset : ((insert j₀ Qi).filter fun j => Function.update ρi j₀ false j = false) =
          insert j₀ (Qi.filter fun j => ρi j = false) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      rw [hset, Finset.card_insert_of_notMem (fun h => hj₀ (Finset.mem_filter.mp h).1)]
    have hk1_false : k1' false = k1 := by
      dsimp only [k1', k1, Qi']
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hj : j = j₀
      · subst hj; simp [hj₀]
      · simp [hj]
    have hk0_true : k0' true = k0 := by
      dsimp only [k0', k0, Qi']
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hj : j = j₀
      · subst hj; simp [hj₀]
      · simp [hj]
    have hk1_true : k1' true = k1 + 1 := by
      dsimp only [k1', k1, Qi']
      have hset : ((insert j₀ Qi).filter fun j => Function.update ρi j₀ true j = true) =
          insert j₀ (Qi.filter fun j => ρi j = true) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      rw [hset, Finset.card_insert_of_notMem (fun h => hj₀ (Finset.mem_filter.mp h).1)]
    by_cases hvalid : k1 ≤ w ∧ k0 ≤ n - w
    · have hw_le_n : w ≤ n := by
        have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 8 := by
          rw [Real.sqrt_le_left (by positivity)]
          have : (64 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        have h2w : (2 : ℝ) * (w : ℝ) - (n : ℝ) ≤ 3 * Real.sqrt n := (abs_le.mp hw_diff).2
        have : (w : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      set m := n - Qi.card
      have hm_pos : 0 < m := by omega
      have hcnt : singleCount n w Qi ρi = Nat.choose m (w - k1) := by
        have := card_fixedWeight_subcube n w Qi ρi
        dsimp only at this
        simpa [singleCount, k0, k1, hvalid, m] using this
      have hcnt1 : singleCount n w Qi' ρ₁ =
          if k1 + 1 ≤ w then Nat.choose (m - 1) (w - (k1 + 1)) else 0 := by
        have := card_fixedWeight_subcube n w Qi' ρ₁
        dsimp only at this
        change singleCount n w Qi' ρ₁ = _
        unfold singleCount
        rw [this]
        have hsub : n - Qi'.card = m - 1 := by omega
        change (if k1' true ≤ w ∧ k0' true ≤ n - w then Nat.choose (n - Qi'.card) (w - k1' true)
          else 0) = _
        rw [hk1_true, hk0_true, hsub]
        by_cases h1 : k1 + 1 ≤ w
        · simp [h1, hvalid.2]
        · simp [h1]
      -- Pascal identity: `m * singleCount n w Qi' ρ₁ = (w - k1) * singleCount n w Qi ρi`
      have hmul1 : m * singleCount n w Qi' ρ₁ = (w - k1) * singleCount n w Qi ρi := by
        rw [hcnt, hcnt1]
        by_cases h1 : k1 + 1 ≤ w
        · rw [ite_eq_left h1]
          have hm_eq : m = (m - 1) + 1 := by omega
          have hw_eq : w - k1 = (w - (k1 + 1)) + 1 := by omega
          conv_lhs => rw [hm_eq]
          conv_rhs => rw [hw_eq, hm_eq]
          exact (choose_mul_succ_eq_self' (m - 1) (w - (k1 + 1))).symm
        · rw [ite_eq_right h1]
          have : w - k1 = 0 := by omega
          simp [this]
      have hmul0 : m * singleCount n w Qi' ρ₀ = (n - w - k0) * singleCount n w Qi ρi := by
        have hm_sum : (w - k1) + (n - w - k0) = m := by omega
        have h1 : m * singleCount n w Qi' ρ₀ + m * singleCount n w Qi' ρ₁ =
            m * singleCount n w Qi ρi := by
          rw [← Nat.mul_add, hcsum]
        have h2 : (n - w - k0) * singleCount n w Qi ρi + (w - k1) * singleCount n w Qi ρi =
            m * singleCount n w Qi ρi := by
          rw [← Nat.add_mul, add_comm, hm_sum]
        omega
      -- Algebra in ℝ: multiply goal by `(m : ℝ) > 0`
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      suffices hscaled :
          (m : ℝ) * ((singleCount n w Qi' ρ₀ : ℝ) * phi Qi'.card (k0' false) (k1' false) +
            (singleCount n w Qi' ρ₁ : ℝ) * phi Qi'.card (k0' true) (k1' true)) ≤
          (m : ℝ) * ((singleCount n w Qi ρi : ℝ) * (phi Qi.card k0 k1 + 10)) from
        le_of_mul_le_mul_left hscaled hm_rpos
      have hmul0R : (m : ℝ) * (singleCount n w Qi' ρ₀ : ℝ) =
          ((n - w - k0 : ℕ) : ℝ) * (singleCount n w Qi ρi : ℝ) := by exact_mod_cast hmul0
      have hmul1R : (m : ℝ) * (singleCount n w Qi' ρ₁ : ℝ) =
          ((w - k1 : ℕ) : ℝ) * (singleCount n w Qi ρi : ℝ) := by exact_mod_cast hmul1
      simp only [phi, ite_eq_left hQi_le, ite_eq_left hQi'_le, hk0_false, hk1_false,
        hk0_true, hk1_true, Nat.cast_add, Nat.cast_one]
      have hrew :
          (m : ℝ) * ((singleCount n w Qi' ρ₀ : ℝ) * ((k1 : ℝ) - ((k0 : ℝ) + 1)) ^ 2 +
            (singleCount n w Qi' ρ₁ : ℝ) * (((k1 : ℝ) + 1) - (k0 : ℝ)) ^ 2) =
          (singleCount n w Qi ρi : ℝ) *
            (((n - w - k0 : ℕ) : ℝ) * ((k1 : ℝ) - ((k0 : ℝ) + 1)) ^ 2 +
              ((w - k1 : ℕ) : ℝ) * (((k1 : ℝ) + 1) - (k0 : ℝ)) ^ 2) := by
        calc _ = ((m : ℝ) * (singleCount n w Qi' ρ₀ : ℝ)) * ((k1 : ℝ) - ((k0 : ℝ) + 1)) ^ 2 +
                 ((m : ℝ) * (singleCount n w Qi' ρ₁ : ℝ)) * (((k1 : ℝ) + 1) - (k0 : ℝ)) ^ 2 := by
                  ring
          _ = _ := by rw [hmul0R, hmul1R]; ring
      rw [hrew, show (m : ℝ) * ((singleCount n w Qi ρi : ℝ) * (((k1 : ℝ) - (k0 : ℝ)) ^ 2 + 10)) =
        (singleCount n w Qi ρi : ℝ) * ((m : ℝ) * (((k1 : ℝ) - (k0 : ℝ)) ^ 2 + 10)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hu : ((w - k1 : ℕ) : ℝ) = (w : ℝ) - (k1 : ℝ) := Nat.cast_sub hvalid.1
      have hv : ((n - w - k0 : ℕ) : ℝ) = (n : ℝ) - (w : ℝ) - (k0 : ℝ) := by
        have h1 : ((n - w : ℕ) : ℝ) = (n : ℝ) - (w : ℝ) := Nat.cast_sub hw_le_n
        have h2 : ((n - w - k0 : ℕ) : ℝ) = ((n - w : ℕ) : ℝ) - (k0 : ℝ) := Nat.cast_sub hvalid.2
        linarith
      have hm_eqR : (m : ℝ) = (n : ℝ) - (k0 : ℝ) - (k1 : ℝ) := by
        have h1 : ((n - Qi.card : ℕ) : ℝ) = (n : ℝ) - (Qi.card : ℝ) :=
          Nat.cast_sub (by omega : Qi.card ≤ n)
        have h2 : (Qi.card : ℝ) = (k0 : ℝ) + (k1 : ℝ) := by exact_mod_cast hk_sum.symm
        dsimp only [m]; linarith
      have hm_ge : (n : ℝ) / 2 ≤ (m : ℝ) := by
        have : 2 * m ≥ n := by omega
        have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
        linarith
      have hsq_diff : ((2 : ℝ) * (w : ℝ) - (n : ℝ)) ^ 2 ≤ 9 * (n : ℝ) := by
        have habs : |(2 : ℝ) * (w : ℝ) - (n : ℝ)| ≤ |3 * Real.sqrt n| := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt n)]
          exact hw_diff
        have h1 := sq_le_sq.mpr habs
        have h2 : (3 * Real.sqrt n) ^ 2 = 9 * (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        linarith
      rw [hu, hv]
      set Δ : ℝ := (k1 : ℝ) - (k0 : ℝ)
      set B : ℝ := 2 * (w : ℝ) - (n : ℝ)
      have halg :
          ((n : ℝ) - (w : ℝ) - (k0 : ℝ)) * ((k1 : ℝ) - ((k0 : ℝ) + 1)) ^ 2 +
            ((w : ℝ) - (k1 : ℝ)) * (((k1 : ℝ) + 1) - (k0 : ℝ)) ^ 2 =
          (m : ℝ) * (Δ ^ 2 + 1) + 2 * Δ * (B - Δ) := by
        rw [hm_eqR]; dsimp only [Δ, B]; ring
      rw [halg]
      have hsq_nn : 0 ≤ (2 * Δ - B) ^ 2 := sq_nonneg _
      nlinarith
    · -- Infeasible subcube: `singleCount n w Qi ρi = 0`, so both child counts are `0`
      have h0 : singleCount n w Qi ρi = 0 := by
        have := card_fixedWeight_subcube n w Qi ρi
        dsimp only at this
        simpa [singleCount, k0, k1, hvalid] using this
      have hc0 : singleCount n w Qi' ρ₀ = 0 := by omega
      have hc1 : singleCount n w Qi' ρ₁ = 0 := by omega
      simp [h0, hc0, hc1]
  · -- Stopped regime: `Qi.card ≥ n / 8`, so `Qi'.card = Qi.card + 1 > n / 8` and `phi Qi'.card = 0`
    have hgt : ¬ Qi'.card ≤ n / 8 := by omega
    simp only [phi, ite_eq_right hgt, mul_zero, add_zero]
    have hnn : 0 ≤ phi Qi.card k0 k1 := by dsimp only [phi]; split_ifs <;> positivity
    positivity

/-- Structural induction: expected stopped discrepancy at leaves of `T` on any fiber
`prodSubcube n w₀ z Q ρ` is at most `totalPhi n Q ρ + 10 · T.depth`. -/
theorem sum_leafPhi_le {n w₀ : ℕ} {S : Type*} (hn : 64 ≤ n)
    (hw₀_le : (w₀ : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n)
    (hw₀_ge : (n : ℝ) / 2 - Real.sqrt n - 1 ≤ (w₀ : ℝ))
    (z : Fin n → Bool) (T : DecisionTree (Fin n × Fin n) S)
    (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool) :
    ∑ x ∈ prodSubcube n w₀ z Q ρ, leafPhi n T Q ρ x ≤
      ((prodSubcube n w₀ z Q ρ).card : ℝ) * (totalPhi n Q ρ + 10 * (T.depth : ℝ)) := by
  have hw₀_le_n : w₀ ≤ n := by
    have : (w₀ : ℝ) ≤ n := by linarith [Real.sqrt_nonneg n]
    exact_mod_cast this
  have hsqrt8 : (8 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (64 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hw_diff (b : Bool) :
      |(2 : ℝ) * ((if b then n - w₀ else w₀ : ℕ) : ℝ) - (n : ℝ)| ≤ 3 * Real.sqrt n := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [abs_le]
      constructor <;> linarith
    · simp only [↓reduceIte]
      have hcast : ((n - w₀ : ℕ) : ℝ) = (n : ℝ) - (w₀ : ℝ) := Nat.cast_sub hw₀_le_n
      rw [hcast, abs_le]
      constructor <;> linarith
  induction T generalizing Q ρ with
  | leaf _ =>
    simp only [leafPhi, DecisionTree.depth_leaf, Nat.cast_zero, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, le_rfl]
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i₀, j₀⟩
    set Sset := prodSubcube n w₀ z Q ρ
    set Q' := insert (i₀, j₀) Q
    set ρ₀ := Function.update ρ (i₀, j₀) false
    set ρ₁ := Function.update ρ (i₀, j₀) true
    by_cases hmem : (i₀, j₀) ∈ Q
    · -- Redundant query: every `x ∈ Sset` has `x (i₀, j₀) = ρ (i₀, j₀)`, `(Q', ρ_b) = (Q, ρ)`
      have hQ'eq : insert (i₀, j₀) Q = Q := Finset.insert_eq_of_mem hmem
      have hupd_eq : Function.update ρ (i₀, j₀) (ρ (i₀, j₀)) = ρ := Function.update_eq_self _ _
      cases hval : ρ (i₀, j₀)
      · have hsum_eq : ∑ x ∈ Sset, leafPhi n (.node (i₀, j₀) t₀ t₁) Q ρ x =
            ∑ x ∈ Sset, leafPhi n t₀ Q ρ x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxval : x (i₀, j₀) = false :=
            ((Finset.mem_filter.mp hx).2.2 (i₀, j₀) hmem).trans hval
          simp only [leafPhi, hxval, Bool.false_eq_true, ↓reduceIte]
          have hρ0 : Function.update ρ (i₀, j₀) false = ρ := by rw [← hval, hupd_eq]
          rw [hQ'eq, hρ0]
        rw [hsum_eq]
        refine (ih₀ Q ρ).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hd : (t₀.depth : ℝ) ≤ (DecisionTree.node (i₀, j₀) t₀ t₁).depth := by
          simp only [DecisionTree.depth_node]; exact_mod_cast Nat.le_succ_of_le (le_max_left _ _)
        linarith
      · have hsum_eq : ∑ x ∈ Sset, leafPhi n (.node (i₀, j₀) t₀ t₁) Q ρ x =
            ∑ x ∈ Sset, leafPhi n t₁ Q ρ x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxval : x (i₀, j₀) = true :=
            ((Finset.mem_filter.mp hx).2.2 (i₀, j₀) hmem).trans hval
          simp only [leafPhi, hxval, ↓reduceIte]
          have hρ1 : Function.update ρ (i₀, j₀) true = ρ := by rw [← hval, hupd_eq]
          rw [hQ'eq, hρ1]
        rw [hsum_eq]
        refine (ih₁ Q ρ).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hd : (t₁.depth : ℝ) ≤ (DecisionTree.node (i₀, j₀) t₀ t₁).depth := by
          simp only [DecisionTree.depth_node]; exact_mod_cast Nat.le_succ_of_le (le_max_right _ _)
        linarith
    · -- Fresh query `(i₀, j₀) ∉ Q`: partition `Sset = S₀ ∪ S₁`
      set S₀ := prodSubcube n w₀ z Q' ρ₀
      set S₁ := prodSubcube n w₀ z Q' ρ₁
      have hdisj : Disjoint S₀ S₁ := by
        dsimp only [S₀, S₁, prodSubcube]
        rw [Finset.disjoint_filter]
        intro x _ ⟨_, h0⟩ ⟨_, h1⟩
        have ha := h0 (i₀, j₀) (Finset.mem_insert_self _ _)
        have hb := h1 (i₀, j₀) (Finset.mem_insert_self _ _)
        simp only [ρ₀, ρ₁, Function.update_self] at ha hb
        rw [ha] at hb; exact Bool.false_ne_true hb
      have hunion : S₀ ∪ S₁ = Sset := by
        ext x
        simp only [S₀, S₁, Sset, prodSubcube, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Q', ρ₀, ρ₁]
        constructor
        · rintro (⟨hw, h⟩ | ⟨hw, h⟩) <;>
          · refine ⟨hw, fun q hq => ?_⟩
            have hne : q ≠ (i₀, j₀) := fun heq => hmem (heq ▸ hq)
            simpa [hne] using h q (Finset.mem_insert_of_mem hq)
        · rintro ⟨hw, h⟩
          cases hx : x (i₀, j₀)
          · left; refine ⟨hw, fun q hq => ?_⟩
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · simp [hx]
            · have hne : q ≠ (i₀, j₀) := fun heq => hmem (heq ▸ hq')
              simp [hne, h q hq']
          · right; refine ⟨hw, fun q hq => ?_⟩
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · simp [hx]
            · have hne : q ≠ (i₀, j₀) := fun heq => hmem (heq ▸ hq')
              simp [hne, h q hq']
      have hcard_sum : (S₀.card : ℝ) + (S₁.card : ℝ) = (Sset.card : ℝ) := by
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion] :
          S₀.card + S₁.card = Sset.card)
      have hsplit : ∑ x ∈ Sset, leafPhi n (.node (i₀, j₀) t₀ t₁) Q ρ x =
          (∑ x ∈ S₀, leafPhi n t₀ Q' ρ₀ x) + (∑ x ∈ S₁, leafPhi n t₁ Q' ρ₁ x) := by
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hx0 : x (i₀, j₀) = false := by
            simpa [ρ₀] using (Finset.mem_filter.mp hx).2.2 (i₀, j₀) (Finset.mem_insert_self _ _)
          simp [leafPhi, hx0, Q', ρ₀]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 : x (i₀, j₀) = true := by
            simpa [ρ₁] using (Finset.mem_filter.mp hx).2.2 (i₀, j₀) (Finset.mem_insert_self _ _)
          simp [leafPhi, hx1, Q', ρ₁]
      rw [hsplit]
      have h0 := ih₀ Q' ρ₀
      have h1 := ih₁ Q' ρ₁
      set dmax := max t₀.depth t₁.depth
      have hd0 : (t₀.depth : ℝ) ≤ (dmax : ℝ) := by exact_mod_cast le_max_left _ _
      have hd1 : (t₁.depth : ℝ) ≤ (dmax : ℝ) := by exact_mod_cast le_max_right _ _
      have hd_node : ((DecisionTree.node (i₀, j₀) t₀ t₁).depth : ℝ) = (dmax : ℝ) + 1 := by
        simp only [DecisionTree.depth_node, Nat.cast_add, Nat.cast_one]; rfl
      -- One-step inequality on `totalPhi`
      have hj₀_not : j₀ ∉ blockQ Q i₀ := by simp [blockQ, hmem]
      have hblockQ_eq : blockQ Q' i₀ = insert j₀ (blockQ Q i₀) := by
        ext j; simp [blockQ, Q', Prod.mk.injEq]
      have hblockQ_ne {i : Fin n} (hi : i ≠ i₀) : blockQ Q' i = blockQ Q i := by
        ext j; simp [blockQ, Q', hi]
      have hblockPhi_ne {i : Fin n} (hi : i ≠ i₀) (b : Bool) :
          blockPhi n Q' (Function.update ρ (i₀, j₀) b) i = blockPhi n Q ρ i := by
        unfold blockPhi blockK0 blockK1
        rw [hblockQ_ne hi]
        have hupd (j : Fin n) : Function.update ρ (i₀, j₀) b (i, j) = ρ (i, j) :=
          Function.update_of_ne (by simp [hi]) _ _
        simp_rw [hupd]
      have htot_diff (b : Bool) :
          totalPhi n Q' (Function.update ρ (i₀, j₀) b) - totalPhi n Q ρ =
            blockPhi n Q' (Function.update ρ (i₀, j₀) b) i₀ - blockPhi n Q ρ i₀ := by
        unfold totalPhi
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have heq : ∑ i ∈ Finset.univ.erase i₀, blockPhi n Q' (Function.update ρ (i₀, j₀) b) i =
            ∑ i ∈ Finset.univ.erase i₀, blockPhi n Q ρ i :=
          Finset.sum_congr rfl fun i hi => hblockPhi_ne (Finset.ne_of_mem_erase hi) b
        linarith
      -- Product factorization of `Sset.card, S₀.card, S₁.card`
      set rest : ℝ := ∏ i ∈ Finset.univ.erase i₀,
        (singleCount n (if z i then n - w₀ else w₀) (blockQ Q i) (fun j => ρ (i, j)) : ℝ)
      have hcard_fac : (Sset.card : ℝ) = rest *
          (singleCount n (if z i₀ then n - w₀ else w₀) (blockQ Q i₀) (fun j => ρ (i₀, j)) : ℝ) := by
        rw [card_prodSubcube, Nat.cast_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          mul_comm]
      have hcard_fac_b (b : Bool) :
          ((prodSubcube n w₀ z Q' (Function.update ρ (i₀, j₀) b)).card : ℝ) = rest *
          (singleCount n (if z i₀ then n - w₀ else w₀) (insert j₀ (blockQ Q i₀))
            (Function.update (fun j => ρ (i₀, j)) j₀ b) : ℝ) := by
        rw [card_prodSubcube, Nat.cast_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          mul_comm, hblockQ_eq]
        have hfn : (fun j => Function.update ρ (i₀, j₀) b (i₀, j)) =
            Function.update (fun j => ρ (i₀, j)) j₀ b := by
          ext j; by_cases hj : j = j₀ <;> simp [hj]
        rw [hfn]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        rw [hblockQ_ne hne]
        have hfn' : (fun j => Function.update ρ (i₀, j₀) b (i, j)) = fun j => ρ (i, j) :=
          funext fun j => Function.update_of_ne (by simp [hne]) _ _
        rw [hfn']
      have hstep_i0 := single_block_step_le hn (hw_diff (z i₀)) (blockQ Q i₀)
        (fun j => ρ (i₀, j)) j₀ hj₀_not
      dsimp only at hstep_i0
      have hphi_eq (b : Bool) :
          blockPhi n Q' (Function.update ρ (i₀, j₀) b) i₀ =
            if (insert j₀ (blockQ Q i₀)).card ≤ n / 8 then
              (((insert j₀ (blockQ Q i₀)).filter fun j =>
                  Function.update (fun j => ρ (i₀, j)) j₀ b j = true).card -
                ((insert j₀ (blockQ Q i₀)).filter fun j =>
                  Function.update (fun j => ρ (i₀, j)) j₀ b j = false).card : ℝ) ^ 2
            else 0 := by
        unfold blockPhi blockK1 blockK0
        rw [hblockQ_eq]
        have hfn (j : Fin n) : Function.update ρ (i₀, j₀) b (i₀, j) =
            Function.update (fun j => ρ (i₀, j)) j₀ b j := by
          by_cases hj : j = j₀ <;> simp [hj]
        simp_rw [hfn]
      have hstep_block :
          (S₀.card : ℝ) * blockPhi n Q' ρ₀ i₀ + (S₁.card : ℝ) * blockPhi n Q' ρ₁ i₀ ≤
            (Sset.card : ℝ) * (blockPhi n Q ρ i₀ + 10) := by
        rw [hcard_fac_b false, hcard_fac_b true, hcard_fac, hphi_eq false, hphi_eq true]
        have hrest_nn : 0 ≤ rest := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hstep_i0 hrest_nn
        unfold blockPhi blockK1 blockK0
        linarith
      have hstep_tot :
          (S₀.card : ℝ) * totalPhi n Q' ρ₀ + (S₁.card : ℝ) * totalPhi n Q' ρ₁ ≤
            (Sset.card : ℝ) * (totalPhi n Q ρ + 10) := by
        have ht0 : totalPhi n Q' ρ₀ - totalPhi n Q ρ =
            blockPhi n Q' ρ₀ i₀ - blockPhi n Q ρ i₀ := htot_diff false
        have ht1 : totalPhi n Q' ρ₁ - totalPhi n Q ρ =
            blockPhi n Q' ρ₁ i₀ - blockPhi n Q ρ i₀ := htot_diff true
        have hrew :
            (S₀.card : ℝ) * totalPhi n Q' ρ₀ + (S₁.card : ℝ) * totalPhi n Q' ρ₁ -
              (Sset.card : ℝ) * (totalPhi n Q ρ + 10) =
            (S₀.card : ℝ) * blockPhi n Q' ρ₀ i₀ + (S₁.card : ℝ) * blockPhi n Q' ρ₁ i₀ -
              (Sset.card : ℝ) * (blockPhi n Q ρ i₀ + 10) := by
          linear_combination (S₀.card : ℝ) * ht0 + (S₁.card : ℝ) * ht1 +
            (totalPhi n Q ρ - blockPhi n Q ρ i₀) * hcard_sum
        linarith [hstep_block]
      have hcomb :
          (S₀.card : ℝ) * (totalPhi n Q' ρ₀ + 10 * (t₀.depth : ℝ)) +
            (S₁.card : ℝ) * (totalPhi n Q' ρ₁ + 10 * (t₁.depth : ℝ)) ≤
          (Sset.card : ℝ) * (totalPhi n Q ρ + 10 * ((dmax : ℝ) + 1)) := by
        have h0' : (S₀.card : ℝ) * (10 * (t₀.depth : ℝ)) ≤ (S₀.card : ℝ) * (10 * (dmax : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        have h1' : (S₁.card : ℝ) * (10 * (t₁.depth : ℝ)) ≤ (S₁.card : ℝ) * (10 * (dmax : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        nlinarith [hstep_tot, hcard_sum]
      rw [hd_node]
      linarith

end Papers.lipics_icalp_2019_64
