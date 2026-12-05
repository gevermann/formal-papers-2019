module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Carboni Oliveira, Rahul Santhanam,
   Srikanth Srinivasan, "Parity Helps to Compute Majority", lipics-ccc-2019-23, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2019.23. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2019_23.Defs
import Papers.lipics_ccc_2019_23.DepthFourBuckets
import Papers.lipics_ccc_2019_23.CircuitCombinators
import Papers.lipics_ccc_2019_23.AmanoFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.3: Depth-4 $\mathrm{AC}^0[\oplus]$ Upper Bounds (Lemma 10 and Theorem 9)

Formalizes Section 2.3 of Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Lemma 10** (`lemma10`): For every even `n ≥ 2`, the exact majority function `E_{n, n/2}`
  is computed by a depth-4 `AC⁰[⊕]` circuit with an OR output gate and size
  `≤ exp (K * n^(1/4) * (log₂ n)^(3/4))`.
* **Theorem 9** (`theorem9`): Every symmetric Boolean function on `n ≥ 2` variables has a
  depth-4 `AC⁰[⊕]` circuit of size `≤ exp (K * n^(1/4) * (log₂ n)^(3/4))`.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction)
open Cslib.BitString (weight)

/-! ### Lemma 10 and Theorem 9 -/

private lemma log_le_eight_rpow_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 8))
  rw [Real.log_rpow hx] at h1; linarith

private lemma half_le_log_two_ub : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1; rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    norm_num at h1; exact h1
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

private lemma logb_two_le_self {n : ℕ} (hn : 2 ≤ n) : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have h1 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1

private lemma weight_eq_sum_ite {m : ℕ} (z : BitString m) :
    weight z = ∑ j : Fin m, if z j = true then 1 else 0 := by
  rw [weight, Finset.card_filter]

private lemma weight_pad_half {n d : ℕ} (x : BitString n) :
    weight (fun j : Fin (n + 2 * d) ↦
      if h1 : j.val < n then x ⟨j.val, h1⟩
      else if j.val < n + d then true else false) = weight x + d := by
  rw [weight_eq_sum_ite, Fin.sum_univ_add]
  have hL : (∑ i : Fin n, if (if h1 : (Fin.castAdd (2 * d) i).val < n then
      x ⟨(Fin.castAdd (2 * d) i).val, h1⟩ else if (Fin.castAdd (2 * d) i).val < n + d then
        true else false) = true then 1 else 0) = weight x := by
    rw [weight_eq_sum_ite]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  have h2 : (∑ k : Fin (2 * d), if (if h : (Fin.natAdd n k).val < n then
      x ⟨(Fin.natAdd n k).val, h⟩ else if (Fin.natAdd n k).val < n + d then true else false) =
      true then 1 else 0) = d := by
    have hsplit : ∀ k : Fin (2 * d),
        (if (if h : (Fin.natAdd n k).val < n then x ⟨(Fin.natAdd n k).val, h⟩
          else if (Fin.natAdd n k).val < n + d then true else false) = true then 1 else 0) =
        (if k.val < d then 1 else 0) := fun k ↦ by
      simp only [Fin.val_natAdd, not_lt.mpr (Nat.le_add_right n k.val), dite_false,
        add_lt_add_iff_left]
      by_cases hlt : k.val < d <;> simp [hlt]
    rw [Finset.sum_congr rfl (fun k _ ↦ hsplit k), show (2 * d) = d + d by ring, Fin.sum_univ_add]
    simp
  rw [hL, h2]

private lemma weight_pad_subst {n n' d : ℕ} (hn' : n' = n + 2 * d) (x_in : BitString n) :
    weight (fun j : Fin n' ↦ match (if h1 : j.val < n then (.inl ⟨j.val, h1⟩ : Fin n ⊕ Bool)
        else if j.val < n + d then .inr true else .inr false) with
      | .inl i => x_in i | .inr b => b) = weight x_in + d := by
  subst hn'
  rw [← weight_pad_half (d := d) x_in]
  congr 1; ext j
  split_ifs <;> rfl

private lemma lemma10_large_even_size {n r m : ℕ} {K₁₁ x Ln X : ℝ}
    (hK₁₁_pos : 0 < K₁₁) (hX_eq : X = x * Ln) (hX_ge : 768 ≤ X)
    (hLn_pos : 0 < Ln)
    (hLn_le_X : Ln ≤ X) (hx_pos : 0 < x) (hx4 : x ^ 4 = (n : ℝ) / Ln)
    (hr_ge_x : x ≤ (r : ℝ)) (hr_le_2x : (r : ℝ) ≤ 2 * x)
    (hm_ge_16 : 16 ≤ m) (hm_le_2n : m ≤ 2 * n) (hm_le_2nr : (m : ℝ) ≤ 2 * ((n : ℝ) / (r : ℝ)))
    (hn'_le_2n : r * m ≤ 2 * n) (h2r_le_n : 2 * r ≤ n) (hn1_r : (1 : ℝ) ≤ (n : ℝ))
    (hlogm_le : Real.logb 2 (m : ℝ) ≤ 2 * Ln) (hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * Ln)
    (hlog3n : Real.log (3 * (n : ℝ)) ≤ 3 * Ln) :
    ((r * m : ℕ) : ℝ) ^ (r + 1) *
      ((r : ℝ) * (2 * Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / ((r : ℝ) / (m : ℝ)))) +
        (m : ℝ) + ((m : ℝ) + 1) ^ (2 * r) + 2) + 1) + 1 ≤
      Real.exp ((2 * K₁₁ + 30) * X) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hx_pos hr_ge_x
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrt_le : Real.sqrt (Real.logb 2 (m : ℝ) / ((r : ℝ) / (m : ℝ))) ≤ 2 * X := by
    rw [div_div_eq_mul_div]
    have h1 : (m : ℝ) * Real.logb 2 (m : ℝ) / (r : ℝ) ≤ (2 * X) ^ 2 := by
      have hmr : (m : ℝ) / (r : ℝ) ≤ 2 * (n : ℝ) / x ^ 2 := by
        calc (m : ℝ) / (r : ℝ) ≤ (2 * ((n : ℝ) / (r : ℝ))) / (r : ℝ) :=
              div_le_div_of_nonneg_right hm_le_2nr hr_pos.le
          _ = 2 * (n : ℝ) / (r : ℝ) ^ 2 := by ring
          _ ≤ 2 * (n : ℝ) / x ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ hx_pos.le hr_ge_x 2)
      have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (le_trans (by decide : 1 ≤ 16) hm_ge_16))
      calc (m : ℝ) * Real.logb 2 (m : ℝ) / (r : ℝ) =
            ((m : ℝ) / (r : ℝ)) * Real.logb 2 (m : ℝ) := by ring
        _ ≤ (2 * (n : ℝ) / x ^ 2) * (2 * Ln) := mul_le_mul hmr hlogm_le hlog_nn (by positivity)
        _ = 4 * x ^ 4 * Ln ^ 2 / x ^ 2 := by rw [hx4]; field_simp [hLn_pos.ne']; norm_num
        _ = (2 * X) ^ 2 := by rw [hX_eq]; field_simp [hx_pos.ne']; ring
    calc Real.sqrt (Real.logb 2 (m : ℝ) * (m : ℝ) / (r : ℝ)) ≤ Real.sqrt ((2 * X) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_comm (Real.logb 2 (m : ℝ))]; exact h1)
      _ = 2 * X := Real.sqrt_sq (by positivity)
  have hpow_n' : ((r * m : ℕ) : ℝ) ^ (r + 1) ≤ Real.exp (8 * X) := by
    have hn'r : ((r * m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hn'_le_2n
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (by intro h; rw [h] at hr_pos; simp at hr_pos)
    have hr2 : ((r + 1 : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith
    calc ((r * m : ℕ) : ℝ) ^ (r + 1) ≤ (2 * (n : ℝ)) ^ (r + 1) :=
          pow_le_pow_left₀ (by positivity) hn'r _
      _ = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log (2 * (n : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; ring_nf
      _ ≤ Real.exp ((4 * x) * (2 * Ln)) :=
          Real.exp_le_exp.mpr
            (mul_le_mul hr2 hlog2n (Real.log_nonneg (by linarith)) (by positivity))
      _ = Real.exp (8 * X) := by rw [hX_eq]; ring_nf
  have hpow_m1 : ((m : ℝ) + 1) ^ (2 * r) ≤ Real.exp (12 * X) := by
    have hm1 : (m : ℝ) + 1 ≤ 3 * (n : ℝ) := by
      have : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm_le_2n
      linarith
    have h2r : ((2 * r : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith
    calc ((m : ℝ) + 1) ^ (2 * r) ≤ (3 * (n : ℝ)) ^ (2 * r) :=
          pow_le_pow_left₀ (by positivity) hm1 _
      _ = Real.exp (((2 * r : ℕ) : ℝ) * Real.log (3 * (n : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; ring_nf
      _ ≤ Real.exp ((4 * x) * (3 * Ln)) :=
          Real.exp_le_exp.mpr
            (mul_le_mul h2r hlog3n (Real.log_nonneg (by linarith)) (by positivity))
      _ = Real.exp (12 * X) := by rw [hX_eq]; ring_nf
  have hm_exp : (m : ℝ) ≤ Real.exp (2 * X) := by
    have hm2n : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm_le_2n
    calc (m : ℝ) ≤ 2 * (n : ℝ) := hm2n
      _ = Real.exp (Real.log (2 * (n : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * X) := Real.exp_le_exp.mpr (by linarith)
  have hr_exp : (r : ℝ) ≤ Real.exp (2 * X) := by
    have hr2n : (r : ℝ) ≤ 2 * (n : ℝ) := by
      have h2r_r : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r_le_n
      linarith
    calc (r : ℝ) ≤ 2 * (n : ℝ) := hr2n
      _ = Real.exp (Real.log (2 * (n : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * X) := Real.exp_le_exp.mpr (by linarith)
  let M_in : ℝ := Real.exp ((2 * K₁₁ + 12) * X)
  have h1_le_M : 1 ≤ M_in := Real.one_le_exp (by positivity)
  have hE_le_M :
      Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / ((r : ℝ) / (m : ℝ)))) ≤ M_in := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le hK₁₁_pos.le
    have _h2 : 0 ≤ 12 * X := by positivity
    linarith
  have hm_le_M : (m : ℝ) ≤ M_in := by
    refine hm_exp.trans (Real.exp_le_exp.mpr ?_)
    have h : 0 ≤ 2 * K₁₁ * X + 10 * X := by positivity
    linarith
  have h12_le_M : ((m : ℝ) + 1) ^ (2 * r) ≤ M_in := by
    refine hpow_m1.trans (Real.exp_le_exp.mpr ?_)
    have h : 0 ≤ 2 * K₁₁ * X := by positivity
    linarith
  have hinner :
      (r : ℝ) * (2 * Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / ((r : ℝ) / (m : ℝ)))) +
        (m : ℝ) + ((m : ℝ) + 1) ^ (2 * r) + 2) + 1 ≤ Real.exp ((2 * K₁₁ + 15) * X) := by
    have hsum_in :
        2 * Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / ((r : ℝ) / (m : ℝ)))) +
          (m : ℝ) + ((m : ℝ) + 1) ^ (2 * r) + 2 ≤ 6 * M_in := by linarith
    have hmul1 : (r : ℝ) *
        (2 * Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / ((r : ℝ) / (m : ℝ)))) +
          (m : ℝ) + ((m : ℝ) + 1) ^ (2 * r) + 2) ≤ (r : ℝ) * (6 * M_in) :=
      mul_le_mul_of_nonneg_left hsum_in hr_pos.le
    have hmul2 : (r : ℝ) * (6 * M_in) + 1 ≤
        6 * Real.exp (2 * X) * M_in + Real.exp (2 * X) * M_in := by
      have h1 := mul_le_mul_of_nonneg_right hr_exp (show 0 ≤ 6 * M_in by positivity)
      have h2 := one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (show 0 ≤ 2 * X by positivity)) h1_le_M
      linarith
    have h7 : 7 * (Real.exp (2 * X) * M_in) ≤ Real.exp X * (Real.exp (2 * X) * M_in) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp X]) (by positivity)
    have hprod : Real.exp X * (Real.exp (2 * X) * M_in) = Real.exp ((2 * K₁₁ + 15) * X) := by
      dsimp [M_in]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  have h1 := mul_le_mul hpow_n' hinner (by positivity) (by positivity)
  have h2 : Real.exp (8 * X) * Real.exp ((2 * K₁₁ + 15) * X) + 1 ≤
      2 * Real.exp ((2 * K₁₁ + 23) * X) := by
    rw [← Real.exp_add, show 8 * X + (2 * K₁₁ + 15) * X = (2 * K₁₁ + 23) * X by ring]
    linarith [Real.one_le_exp (show 0 ≤ (2 * K₁₁ + 23) * X by positivity)]
  have h3 : 2 * Real.exp ((2 * K₁₁ + 23) * X) ≤
      Real.exp (7 * X) * Real.exp ((2 * K₁₁ + 23) * X) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (7 * X)]) (Real.exp_pos _).le
  have h4 : Real.exp (7 * X) * Real.exp ((2 * K₁₁ + 23) * X) =
      Real.exp ((2 * K₁₁ + 30) * X) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

private lemma lemma10_large_even {M₀ : ℕ} {C₀ K₁₁ : ℝ} (hC₀_pos : 0 < C₀) (hK₁₁_pos : 0 < K₁₁)
    (hAmano : AmanoHyp M₀ C₀ K₁₁)
    {n : ℕ} (hn_ge : (M₀ + Nat.ceil C₀ + 64) ^ 8 ≤ n) (hn_even : Even n) :
    ∃ C : AC0ParityCircuit n,
      C.altDepth ≤ 4 ∧
      HasOrOutput C ∧
      (C.size : ℝ) ≤
        Real.exp ((2 * K₁₁ + 30) * (n : ℝ) ^ ((1 : ℝ) / 4) *
          (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4)) ∧
      ∀ x : BitString n, C.eval x = exactWeightFun n (n / 2) x := by
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by positivity) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 8)
  have hu_pos : 0 < u := by positivity
  have hu_ge : (M₀ : ℝ) + C₀ + 64 ≤ u := by
    have hc : C₀ ≤ (Nat.ceil C₀ : ℝ) := Nat.le_ceil C₀
    have h1 : (M₀ : ℝ) + C₀ + 64 ≤ ((M₀ + Nat.ceil C₀ + 64 : ℕ) : ℝ) := by push_cast; linarith
    have hn_ge_r : ((M₀ + Nat.ceil C₀ + 64 : ℕ) : ℝ) ^ 8 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hpow := Real.rpow_le_rpow (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 8).trans hn_ge_r)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have hu8 : u ^ 8 = (n : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      show (1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hu2 : u ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  let Ln : ℝ := Real.logb 2 (n : ℝ)
  have hn_ge2_48 : 2 ^ 48 ≤ n := by
    rw [show (2 : ℕ) ^ 48 = 64 ^ 8 by norm_num]
    exact le_trans (Nat.pow_le_pow_left (by omega : 64 ≤ M₀ + Nat.ceil C₀ + 64) 8) hn_ge
  have hLn_ge48 : (48 : ℝ) ≤ Ln := by
    have h1 : (48 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 48) := by
      rw [Real.logb_pow]; simp [Real.logb_self_eq_one]
    rw [h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn_ge2_48)
  have hLn_pos : 0 < Ln := by linarith
  have hLn_le_16u : Ln ≤ 16 * u := by
    have hlog_n : Real.log (n : ℝ) ≤ 8 * u := log_le_eight_rpow_eighth hn_pos
    have h2 := half_le_log_two_ub
    dsimp [Ln]; rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
  let x : ℝ := ((n : ℝ) / Ln) ^ ((1 : ℝ) / 4)
  have hx_pos : 0 < x := by positivity
  have hx4 : x ^ 4 = (n : ℝ) / Ln := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hx_ge16 : 16 ≤ x := by
    have h16_4 : (16 : ℝ) ^ 4 ≤ (n : ℝ) / Ln := by
      rw [le_div_iff₀ hLn_pos]
      have hu6 : (64 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      have hmul : (16 : ℝ) ^ 4 * (16 * u) ≤ u ^ 7 * u := by
        nlinarith [show 0 ≤ u by positivity, show (16 : ℝ) ^ 4 * 16 ≤ (64 : ℝ) ^ 6 by norm_num]
      calc (16 : ℝ) ^ 4 * Ln ≤ (16 : ℝ) ^ 4 * (16 * u) :=
            mul_le_mul_of_nonneg_left hLn_le_16u (by positivity)
        _ ≤ u ^ 7 * u := hmul
        _ = (n : ℝ) := by rw [← hu8]; ring
    have hpow := Real.rpow_le_rpow (by positivity) h16_4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  let r : ℕ := Nat.ceil x
  have hr_ge_x : x ≤ (r : ℝ) := Nat.le_ceil x
  have hr_lt : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr16 : 16 ≤ r := by exact_mod_cast hx_ge16.trans hr_ge_x
  have hr_le_2x : (r : ℝ) ≤ 2 * x := by linarith
  have h2r_le_n : 2 * r ≤ n := by
    have hx_le : x ≤ u ^ 2 := by
      rw [hu2]; exact Real.rpow_le_rpow (by positivity)
        (div_le_self hn_pos.le (by linarith)) (by norm_num)
    have hu6 : (64 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    have h2 : 4 * u ^ 2 ≤ u ^ 8 := by nlinarith [sq_nonneg u, show (4 : ℝ) ≤ 64 ^ 6 by norm_num]
    exact_mod_cast (show ((2 * r : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith)
  let mh : ℕ := Nat.ceil ((n : ℝ) / (2 * (r : ℝ)))
  have hmh_ge : (n : ℝ) / (2 * (r : ℝ)) ≤ (mh : ℝ) := Nat.le_ceil _
  have hmh_lt : (mh : ℝ) < (n : ℝ) / (2 * (r : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
  let m : ℕ := 2 * mh; let s : ℕ := r; let n' : ℕ := r * m
  have hm_even : Even m := ⟨mh, by ring⟩
  have hdiv2r : 2 * ((n : ℝ) / (2 * (r : ℝ))) = (n : ℝ) / (r : ℝ) := by ring
  have hm_ge_nr : (n : ℝ) / (r : ℝ) ≤ (m : ℝ) := by push_cast [m]; linarith
  have hm_le_nr2 : (m : ℝ) ≤ (n : ℝ) / (r : ℝ) + 2 := by push_cast [m]; linarith
  have hn_le_n' : n ≤ n' := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    exact_mod_cast (show (n : ℝ) ≤ (n' : ℝ) by
      push_cast [n']
      calc (n : ℝ) = (r : ℝ) * ((n : ℝ) / (r : ℝ)) := by field_simp [hr_pos.ne']
        _ ≤ (r : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge_nr hr_pos.le)
  have hn'_le_2n : n' ≤ 2 * n := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have h2r_r : (2 * (r : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h2r_le_n
    exact_mod_cast (show (n' : ℝ) ≤ (2 * n : ℝ) by
      push_cast [n']
      calc (r : ℝ) * (m : ℝ) ≤ (r : ℝ) * ((n : ℝ) / (r : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hm_le_nr2 hr_pos.le
        _ = (n : ℝ) + 2 * (r : ℝ) := by field_simp [hr_pos.ne']
        _ ≤ 2 * (n : ℝ) := by linarith)
  have hnr_ge : u ^ 6 / 2 ≤ (n : ℝ) / (r : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hx_le : x ≤ u ^ 2 := by
      rw [hu2]; exact Real.rpow_le_rpow (by positivity)
        (div_le_self hn_pos.le (by linarith)) (by norm_num)
    rw [le_div_iff₀ hr_pos]
    calc u ^ 6 / 2 * (r : ℝ) ≤ u ^ 6 / 2 * (2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = u ^ 8 := by ring
      _ = (n : ℝ) := hu8
  have hm_ge_M0 : M₀ ≤ m := by
    have hu5 : (64 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    exact_mod_cast (show (M₀ : ℝ) ≤ (m : ℝ) by
      nlinarith [show 0 ≤ u by positivity, show (2 : ℝ) ≤ 64 ^ 5 by norm_num])
  have hm_ge_16 : 16 ≤ m := by
    have hu6 : (64 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    exact_mod_cast (show (16 : ℝ) ≤ (m : ℝ) by linarith)
  have hm_le_2n : m ≤ 2 * n :=
    le_trans (Nat.le_mul_of_pos_left m (lt_of_lt_of_le (by decide) hr16)) hn'_le_2n
  have hm_le_2nr : (m : ℝ) ≤ 2 * ((n : ℝ) / (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have : 2 ≤ (n : ℝ) / (r : ℝ) := by rw [le_div_iff₀ hr_pos]; exact_mod_cast h2r_le_n
    linarith
  have hlogm_le : Real.logb 2 (m : ℝ) ≤ 2 * Ln := by
    have h1 : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hm_le_2n)
    rw [Real.logb_mul (by norm_num) hn_pos.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
    linarith
  have hδ_ub : (s : ℝ) / (m : ℝ) ≤ 1 / (C₀ * Real.logb 2 (m : ℝ)) := by
    have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by
      have h4 : (4 : ℝ) = Real.logb 2 16 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow]
        simp [Real.logb_self_eq_one]
      have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 16) (by exact_mod_cast hm_ge_16 : (16 : ℝ) ≤ (m : ℝ))
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h64 : 64 * C₀ ^ 2 * Ln ≤ (n : ℝ) := by
      have hu5 : (64 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      calc 64 * C₀ ^ 2 * Ln ≤ 64 * u ^ 2 * (16 * u) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC₀_pos.le (by linarith) 2)
              (by norm_num)) hLn_le_16u hLn_pos.le (by positivity)
        _ = 1024 * u ^ 3 := by ring
        _ ≤ u ^ 5 * u ^ 3 := by
            nlinarith [show 0 ≤ u ^ 3 by positivity, show (1024 : ℝ) ≤ 64 ^ 5 by norm_num]
        _ = (n : ℝ) := by rw [← hu8]; ring
    have h8sq : (8 * C₀ * x ^ 2 * Ln) ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc (8 * C₀ * x ^ 2 * Ln) ^ 2 = (64 * C₀ ^ 2 * Ln) * (x ^ 4 * Ln) := by ring
        _ = (64 * C₀ ^ 2 * Ln) * (n : ℝ) := by rw [hx4, div_mul_cancel₀ _ hLn_pos.ne']
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right h64 hn_pos.le
        _ = (n : ℝ) ^ 2 := by ring
    have h8 : 8 * C₀ * x ^ 2 * Ln ≤ (n : ℝ) := le_of_sq_le_sq h8sq hn_pos.le
    have h4 : 4 * C₀ * x * Ln ≤ (n : ℝ) / (2 * x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show 4 * C₀ * x * Ln * (2 * x) = 8 * C₀ * x ^ 2 * Ln by ring]
    have hLHS : C₀ * (s : ℝ) * Real.logb 2 (m : ℝ) ≤ 4 * C₀ * x * Ln := by
      calc C₀ * (s : ℝ) * Real.logb 2 (m : ℝ) ≤ C₀ * (2 * x) * (2 * Ln) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le_2x hC₀_pos.le) hlogm_le hlogm_pos.le
              (by positivity)
        _ = 4 * C₀ * x * Ln := by ring
    have hRHS : (n : ℝ) / (2 * x) ≤ (m : ℝ) := by
      have h1 : (n : ℝ) / (2 * x) ≤ (n : ℝ) / (r : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left hr_le_2x hn_pos.le
      exact h1.trans hm_ge_nr
    linarith [hLHS, h4, hRHS]
  obtain ⟨C', hC'_depth, hC'_or, hC'_size, hC'_eval⟩ :=
    lemma10_divisible (r := r) (s := s) (le_trans (by decide) hr16) hm_ge_M0 hm_ge_16 hm_even
      (le_trans (by decide) hr16) (by nlinarith) hδ_ub hAmano
  obtain ⟨k, hk⟩ := hn_even
  have hn'_even : Even n' := ⟨r * mh, by dsimp [n', m]; ring⟩
  obtain ⟨k', hk'⟩ := hn'_even
  let d : ℕ := (n' - n) / 2
  have hn'_eq : n' = n + 2 * d := by dsimp [d]; omega
  have hnd_half : n' / 2 = n / 2 + d := by omega
  let σ : Fin n' → Fin n ⊕ Bool := fun j ↦
    if h1 : j.val < n then .inl ⟨j.val, h1⟩
    else if j.val < n + d then .inr true else .inr false
  let C : AC0ParityCircuit n := substInputCircuit σ C'
  refine ⟨C, (substInputCircuit_altDepth_le σ C').trans hC'_depth,
    substInputCircuit_hasOrOutput σ hC'_or, ?_, ?_⟩
  · rw [substInputCircuit_size]
    let X : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) * Ln ^ ((3 : ℝ) / 4)
    have hX_eq : X = x * Ln := by
      dsimp [X, x]
      rw [Real.div_rpow hn_pos.le hLn_pos.le, div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      calc Ln ^ ((3 : ℝ) / 4) = Ln ^ ((1 : ℝ) - (1 : ℝ) / 4) := by norm_num
        _ = Ln ^ (1 : ℝ) / Ln ^ ((1 : ℝ) / 4) := Real.rpow_sub hLn_pos 1 ((1 : ℝ) / 4)
        _ = Ln / Ln ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]
    have hX_ge : 768 ≤ X := by
      rw [hX_eq]
      exact (by norm_num : (768 : ℝ) ≤ 16 * 48).trans
        (mul_le_mul hx_ge16 hLn_ge48 (by norm_num) (by positivity))
    have _hX_pos : 0 < X := by linarith
    have hLn_le_X : Ln ≤ X := by
      rw [hX_eq]
      calc Ln = 1 * Ln := (one_mul Ln).symm
        _ ≤ x * Ln := mul_le_mul_of_nonneg_right (by linarith) hLn_pos.le
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * Ln := by
      rw [Real.log_mul (by norm_num) hn_pos.ne']
      have hlog_n : Real.log (n : ℝ) ≤ Ln := by
        dsimp [Ln]; rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
        exact mul_le_of_le_one_right
          (Real.log_nonneg (by exact_mod_cast hn_pos_nat : (1 : ℝ) ≤ (n : ℝ)))
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog3n : Real.log (3 * (n : ℝ)) ≤ 3 * Ln := by
      rw [Real.log_mul (by norm_num) hn_pos.ne']
      have hlog_n : Real.log (n : ℝ) ≤ Ln := by
        dsimp [Ln]; rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
        exact mul_le_of_le_one_right
          (Real.log_nonneg (by exact_mod_cast hn_pos_nat : (1 : ℝ) ≤ (n : ℝ)))
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hgoal : (2 * K₁₁ + 30) * X =
        (2 * K₁₁ + 30) * (n : ℝ) ^ ((1 : ℝ) / 4) * Ln ^ ((3 : ℝ) / 4) := by dsimp [X]; ring
    rw [← hgoal]
    exact hC'_size.trans (lemma10_large_even_size hK₁₁_pos hX_eq hX_ge hLn_pos hLn_le_X
      hx_pos hx4 hr_ge_x hr_le_2x hm_ge_16 hm_le_2n hm_le_2nr hn'_le_2n h2r_le_n
      (by exact_mod_cast hn_pos_nat) hlogm_le hlog2n hlog3n)
  · intro x_in
    rw [substInputCircuit_eval]
    have hy'_eq : weight (fun j : Fin n' ↦ match σ j with | .inl i => x_in i | .inr b => b) =
        weight x_in + d := weight_pad_subst hn'_eq x_in
    rw [hC'_eval, Bool.eq_iff_iff, exactWeightFun_eq_true_iff, exactWeightFun_eq_true_iff]
    change weight (fun j : Fin n' ↦ match σ j with | .inl i => x_in i | .inr b => b) =
        n' / 2 ↔ weight x_in = n / 2
    rw [hy'_eq, hnd_half]
    omega

/-- **Lemma 10.** For every even `n ≥ 2`, there is a depth-4 `AC⁰[⊕]` circuit `C` with an OR
output gate (`HasOrOutput C`) computing `exactWeightFun n (n / 2)` of size at most
`exp (K * n^(1/4) * (logb 2 n)^(3/4))`. -/
theorem lemma10 :
    ∃ (K : ℝ), 0 < K ∧
      ∀ (n : ℕ), 2 ≤ n → Even n →
        ∃ C : AC0ParityCircuit n,
          C.altDepth ≤ 4 ∧
          HasOrOutput C ∧
          (C.size : ℝ) ≤
            Real.exp (K * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4)) ∧
          ∀ x : BitString n, C.eval x = exactWeightFun n (n / 2) x := by
  obtain ⟨M₀, C₀, K₁₁, hC₀_pos, hK₁₁_pos, hAmano⟩ := lemma11
  let N₀ : ℕ := (M₀ + Nat.ceil C₀ + 64) ^ 8
  let K_small : ℝ := (2 : ℝ) ^ (2 * N₀ + 1)
  let K : ℝ := max (2 * K₁₁ + 30) K_small
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro n hn hn_even
  have _hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hX_ge1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
      (Real.one_le_rpow hlog_ge1 (by norm_num))
  by_cases hbig : N₀ ≤ n
  · obtain ⟨C, hdepth, hor, hsize, heval⟩ :=
      lemma10_large_even hC₀_pos hK₁₁_pos hAmano hbig hn_even
    refine ⟨C, hdepth, hor, hsize.trans (Real.exp_le_exp.mpr ?_), heval⟩
    have := mul_le_mul_of_nonneg_right (le_max_left (2 * K₁₁ + 30) K_small)
      (by positivity : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4))
    linarith
  · push Not at hbig
    refine ⟨dnfCircuit (exactWeightFun n (n / 2)),
      (dnfCircuit_altDepth_le _).trans (by omega), dnfCircuit_hasOrOutput _, ?_,
      fun x ↦ dnfCircuit_eval _ x⟩
    have hsz : ((dnfCircuit (exactWeightFun n (n / 2))).size : ℝ) ≤
        (2 : ℝ) ^ n * ((n : ℝ) + 1) + 1 := by
      exact_mod_cast dnfCircuit_size_le (exactWeightFun n (n / 2))
    have hn1 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ']; omega
    have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N₀ := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_of_lt hbig)
    have hprod : (2 : ℝ) ^ n * ((n : ℝ) + 1) + 1 ≤ K_small := by
      have hn1_r : (n : ℝ) + 1 ≤ (2 : ℝ) ^ N₀ :=
        (by exact_mod_cast hn1 n : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n).trans h2n
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * N₀) := one_le_pow₀ (by norm_num)
      have hmul : (2 : ℝ) ^ n * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * N₀) := by
        calc (2 : ℝ) ^ n * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ N₀ * (2 : ℝ) ^ N₀ :=
              mul_le_mul h2n hn1_r (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 * N₀) := by rw [← pow_add, two_mul]
      have hKeq : K_small = (2 : ℝ) ^ (2 * N₀) + (2 : ℝ) ^ (2 * N₀) := by
        change (2 : ℝ) ^ (2 * N₀ + 1) = _; rw [pow_succ, mul_two]
      exact (add_le_add hmul h1_le).trans_eq hKeq.symm
    have hK_le_exp : K_small ≤ Real.exp (K * (n : ℝ) ^ ((1 : ℝ) / 4) *
        (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4)) := by
      have hK_le : K_small ≤ K := le_max_right _ _
      have hK_mul : K_small ≤
          K * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4) := by
        calc K_small ≤ K := hK_le
          _ = K * 1 := (mul_one K).symm
          _ ≤ K * ((n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left hX_ge1 (le_trans (by positivity) hK_le)
          _ = K * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4) := by ring
      have hexp := Real.add_one_le_exp
        (K * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4))
      exact (le_add_of_le_of_nonneg hK_mul zero_le_one).trans hexp
    exact hsz.trans (hprod.trans hK_le_exp)

/-- **Theorem 9.** Every symmetric Boolean function `f : BooleanFunction n` on `n ≥ 2` variables
has a depth-4 `AC⁰[⊕]` circuit of size at most `exp (K * n^(1/4) * (logb 2 n)^(3/4))`. -/
theorem theorem9 :
    ∃ (K : ℝ), 0 < K ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n), f.IsSymmetric →
        ∃ C : AC0ParityCircuit n,
          C.altDepth ≤ 4 ∧
          (C.size : ℝ) ≤
            Real.exp (K * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4)) ∧
          ∀ x : BitString n, C.eval x = f x := by
  obtain ⟨K₁₀, hK₁₀_pos, h10⟩ := lemma10
  refine ⟨2 * K₁₀ + 2, by positivity, ?_⟩
  intro n hn f hf
  obtain ⟨C₀, hC₀_depth, hC₀_or, hC₀_size, hC₀_eval⟩ :=
    h10 (2 * n) (by omega) ⟨n, by omega⟩
  let σ (i : ℕ) : Fin (2 * n) → Fin n ⊕ Bool := fun j ↦
    if hj : j.val < n then .inl ⟨j.val, hj⟩
    else if j.val < n + i then .inr false else .inr true
  let C_i (i : ℕ) : AC0ParityCircuit n := substInputCircuit (σ i) C₀
  have hC_i_eval : ∀ (i : ℕ), i ≤ n → ∀ x : BitString n,
      (C_i i).eval x = exactWeightFun n i x := by
    intro i hi x
    dsimp only [C_i]; rw [substInputCircuit_eval, hC₀_eval]
    let y : BitString (2 * n) := fun j ↦ match σ i j with | .inl k => x k | .inr b => b
    have hy_w : weight y = weight x + (n - i) := by
      let e2 : Fin (n + n) ≃ Fin (2 * n) := finCongr (by ring)
      rw [weight_eq_sum_ite, ← Equiv.sum_comp e2, Fin.sum_univ_add]
      have h1 : (∑ k : Fin n, if y (e2 (Fin.castAdd n k)) = true then 1 else 0) = weight x := by
        rw [weight_eq_sum_ite]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (e2 (Fin.castAdd n k)).val = k.val := rfl
        simp [y, σ, hk, k.isLt]
      have h2 : (∑ k : Fin n, if y (e2 (Fin.natAdd n k)) = true then 1 else 0) = n - i := by
        have hterm : ∀ k : Fin n, (if y (e2 (Fin.natAdd n k)) = true then 1 else 0) =
            (if i ≤ k.val then 1 else 0) := fun k ↦ by
          have hkval : (e2 (Fin.natAdd n k)).val = n + k.val := rfl
          have hy_eq : y (e2 (Fin.natAdd n k)) = if k.val < i then false else true := by
            dsimp only [y, σ]
            rw [dite_eq_right (by omega)]
            simp only [hkval, add_lt_add_iff_left]
            by_cases hlt : k.val < i <;> simp [hlt]
          simp only [hy_eq]
          by_cases hlt : k.val < i
          · simp [hlt, show ¬ (i ≤ k.val) by omega]
          · simp [hlt, show i ≤ k.val by omega]
        rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_boole, Nat.cast_id]
        have hflt : (univ.filter fun k : Fin n ↦ i ≤ k.val) =
            (Finset.Ico i n).attach.map
              ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩,
                fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
          ext k; simp only [mem_filter, mem_univ, true_and, mem_map,
            mem_attach, Subtype.exists, Finset.mem_Ico]
          exact ⟨fun h ↦ ⟨k.val, ⟨h, k.isLt⟩, Fin.ext rfl⟩, fun ⟨m, hm,
            hmk⟩ ↦ by subst hmk; exact hm.1⟩
        rw [hflt, Finset.card_map, Finset.card_attach, Nat.card_Ico]
      rw [h1, h2]
    rw [Bool.eq_iff_iff, exactWeightFun_eq_true_iff, exactWeightFun_eq_true_iff,
      Nat.mul_div_right _ (by norm_num)]
    change weight y = n ↔ weight x = i
    rw [hy_w]; omega
  let canon (i : ℕ) : BitString n := fun j ↦ decide (j.val < i)
  have hcanon_w : ∀ i ≤ n, weight (canon i) = i := fun i hi ↦ by
    have hflt : (univ.filter fun j : Fin n ↦ canon i j = true) =
        (Finset.range i).attach.map
          ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hi⟩,
            fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext j; simp only [canon, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_map,
        mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨j.val, h, Fin.ext rfl⟩, fun ⟨k, hk, hkj⟩ ↦ by subst hkj; exact hk⟩
    rw [weight, hflt, Finset.card_map, Finset.card_attach, Finset.card_range]
  let W : Finset ℕ := (Finset.range (n + 1)).filter fun i ↦ f (canon i) = true
  let D : Fin W.card → AC0ParityCircuit n := fun k ↦ C_i ((W.equivFin).symm k).1
  have hD_or : ∀ k : Fin W.card, HasOrOutput (D k) := fun k ↦
    substInputCircuit_hasOrOutput _ hC₀_or
  let C : AC0ParityCircuit n := bigOrCollapse D hD_or
  refine ⟨C, ?_, ?_, ?_⟩
  · refine (bigOrCollapse_altDepth_le D hD_or).trans ?_
    have hsup : (univ.sup fun k : Fin W.card ↦ (D k).altDepth) ≤ 4 :=
      Finset.sup_le fun k _ ↦ (substInputCircuit_altDepth_le _ C₀).trans hC₀_depth
    omega
  · rw [bigOrCollapse_size]
    have hD_sz : ∀ k : Fin W.card, (D k).size = C₀.size := fun k ↦ substInputCircuit_size _ C₀
    simp only [hD_sz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hW_le : W.card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    let Ln : ℝ := Real.logb 2 (n : ℝ)
    let X : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) * Ln ^ ((3 : ℝ) / 4)
    have hLn_ge1 : 1 ≤ Ln := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    have hLn_pos : 0 < Ln := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2n_exp : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 ((2 * n : ℕ) : ℝ)) ^
        ((3 : ℝ) / 4) ≤ 2 * X := by
      have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      rw [hcast, Real.mul_rpow (by norm_num) hn_pos.le,
        Real.logb_mul (by norm_num) hn_pos.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      have hrpow_log : (1 + Ln) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) * Ln ^ ((3 : ℝ) / 4) := by
        calc (1 + Ln) ^ ((3 : ℝ) / 4) ≤ (2 * Ln) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          _ = (2 : ℝ) ^ ((3 : ℝ) / 4) * Ln ^ ((3 : ℝ) / 4) := Real.mul_rpow (by norm_num) hLn_pos.le
      have h2prod : (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4) = 2 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      calc ((2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) * (1 + Ln) ^ ((3 : ℝ) / 4)
          ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
              ((2 : ℝ) ^ ((3 : ℝ) / 4) * Ln ^ ((3 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left hrpow_log (by positivity)
        _ = ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4)) * X := by dsimp [X]; ring
        _ = 2 * X := by rw [h2prod]
    have hC0_le : (C₀.size : ℝ) ≤ Real.exp (2 * K₁₀ * X) :=
      hC₀_size.trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left h2n_exp hK₁₀_pos.le; linarith))
    have hM_le : max (1 : ℝ) (C₀.size : ℝ) ≤ Real.exp (2 * K₁₀ * X) :=
      max_le (Real.one_le_exp (by positivity)) hC0_le
    have hn2_le : (n : ℝ) + 2 ≤ Real.exp (2 * X) := by
      have hLn_le_X : Ln ≤ X := by
        have h1 : Ln = Ln ^ ((1 : ℝ) / 4) * Ln ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hLn_pos]; norm_num
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hLn_pos.le (logb_two_le_self hn) (by norm_num)) (by positivity)
      have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ 2 * Ln := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1 := Real.log_le_log (by positivity) (show (n : ℝ) + 2 ≤ 2 * (n : ℝ) by linarith)
        rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
        have h3 : Real.log (n : ℝ) ≤ Ln := by
          dsimp [Ln]; rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
          exact mul_le_of_le_one_right
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ)))
            (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc (n : ℝ) + 2 = Real.exp (Real.log ((n : ℝ) + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (2 * Ln) := Real.exp_le_exp.mpr hlog_n2
        _ ≤ Real.exp (2 * X) := Real.exp_le_exp.mpr (by linarith)
    have hsz_le : ((W.card * C₀.size + 1 : ℕ) : ℝ) ≤
        ((n : ℝ) + 2) * max (1 : ℝ) (C₀.size : ℝ) := by
      push_cast
      have hW_r : (W.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hW_le
      have h1 : (W.card : ℝ) * (C₀.size : ℝ) + 1 ≤
          ((n : ℝ) + 1) * max (1 : ℝ) (C₀.size : ℝ) + max (1 : ℝ) (C₀.size : ℝ) := by
        nlinarith [le_max_left (1 : ℝ) (C₀.size : ℝ), le_max_right (1 : ℝ) (C₀.size : ℝ)]
      linarith
    calc ((W.card * C₀.size + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 2) * max (1 : ℝ) (C₀.size : ℝ) := hsz_le
      _ ≤ Real.exp (2 * X) * Real.exp (2 * K₁₀ * X) :=
          mul_le_mul hn2_le hM_le (by positivity) (by positivity)
      _ = Real.exp ((2 * K₁₀ + 2) * (n : ℝ) ^ ((1 : ℝ) / 4) *
            (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4)) := by
          rw [← Real.exp_add]; dsimp [X]; congr 1; ring
  · intro x
    rw [Bool.eq_iff_iff, bigOrCollapse_eval, decide_eq_true_eq]
    have hwx_le : weight x ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hsym : f x = f (canon (weight x)) :=
      hf x (canon (weight x)) (hcanon_w (weight x) hwx_le).symm
    constructor
    · rintro ⟨k, hk⟩; let i := ((W.equivFin).symm k).1; have hiW := ((W.equivFin).symm k).2
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_filter.mp hiW).1)
      rw [hsym, exactWeightFun_eq_true_iff.mp ((hC_i_eval i hi_le x).symm.trans hk)]
      exact (mem_filter.mp hiW).2
    · intro hx; rw [hsym] at hx
      have hwW : weight x ∈ W := mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩
      refine ⟨W.equivFin ⟨weight x, hwW⟩, ?_⟩
      dsimp [D]; simp only [Equiv.symm_apply_apply]
      rw [hC_i_eval (weight x) hwx_le x, exactWeightFun_eq_true_iff]

end Papers.lipics_ccc_2019_23
