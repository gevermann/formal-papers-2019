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

public import Papers.lipics_ccc_2019_23.CircuitCombinators
public import Papers.lipics_ccc_2019_23.CoinProblemUpperBound
public import Papers.lipics_ccc_2019_23.Defs
public import Papers.lipics_ccc_2019_23.DepthFourUpperBound
public import Papers.lipics_ccc_2019_23.SwitchingLowerBound
public import Papers.lipics_ccc_2019_23.ThresholdUpperBound
public import Papers.lipics_ccc_2019_23.UpperBoundLargeDepth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results for "Parity Helps to Compute Majority"

This module assembles the headline theorems and corollaries of Oliveira, Santhanam, and
Srinivasan (CCC 2019):

## Main results

* `theorem8`: There exists `c : ℕ` such that for every integer `d > c`, every linear threshold
  function on `n ≥ 2` bits is computed by an `AC⁰[⊕]` circuit of depth at most `d` and size
  `exp(Õ(n^(2 / (3 * (d - c)))))` (Theorem 8, Section 2.2).
* `theorem8_ac0_reduction` and `theorem8_polytope`: Extension noted after Theorem 8 to any
  Boolean function `AC⁰`-truth-table reducible to linear threshold functions, and in particular
  to polytopes (conjunctions of polynomially many linear threshold functions).
* `corollary3_i`: The depth-3 `AC⁰[⊕]` circuit size complexity of Majority is
  `exp(Θ̃(n^(1/2)))` (Corollary 3(i), Section 1.1).
* `corollary3_ii`: The depth-4 `AC⁰[⊕]` circuit size complexity of Majority is
  `exp(Θ̃(n^(1/4)))` (Corollary 3(ii), Section 1.1).
* `corollary3`: Combined statement of Corollary 3(i) and (ii).
* `mainResults_nonvacuity`: Unconditional non-degenerate witnesses on `n = 3` variables.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset
open Cslib (BitString BooleanFunction)
open Cslib.BitString (weight)

private lemma poly_le_exp_logb {n : ℕ} (hn : 2 ≤ n) (C₀ K₀ : ℕ) :
    2 * (C₀ : ℝ) * ((n : ℝ) + 1) ^ K₀ ≤
      Real.exp ((2 * (C₀ : ℝ) + 2 * (K₀ : ℝ)) * Real.logb 2 (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hnR
  have hC0 : 2 * (C₀ : ℝ) ≤ Real.exp (2 * (C₀ : ℝ) * Real.logb 2 (n : ℝ)) := by
    have h1 : 2 * (C₀ : ℝ) ≤ 2 * (C₀ : ℝ) * Real.logb 2 (n : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlogb_ge1
    linarith [Real.add_one_le_exp (2 * (C₀ : ℝ) * Real.logb 2 (n : ℝ))]
  have hn1_le : (n : ℝ) + 1 ≤ Real.exp (2 * Real.logb 2 (n : ℝ)) := by
    have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.logb 2 (n : ℝ) := by
      have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log (by positivity) hsq
      rw [Real.log_pow, show Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) by
        rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']] at h1
      push_cast at h1
      nlinarith
    calc (n : ℝ) + 1 = Real.exp (Real.log ((n : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * Real.logb 2 (n : ℝ)) := Real.exp_le_exp.mpr hlog_le
  have hpow : ((n : ℝ) + 1) ^ K₀ ≤ Real.exp (2 * (K₀ : ℝ) * Real.logb 2 (n : ℝ)) := by
    calc ((n : ℝ) + 1) ^ K₀
        ≤ (Real.exp (2 * Real.logb 2 (n : ℝ))) ^ K₀ :=
          pow_le_pow_left₀ (by positivity) hn1_le K₀
      _ = Real.exp ((K₀ : ℝ) * (2 * Real.logb 2 (n : ℝ))) := (Real.exp_nat_mul _ K₀).symm
      _ = Real.exp (2 * (K₀ : ℝ) * Real.logb 2 (n : ℝ)) := by ring_nf
  calc 2 * (C₀ : ℝ) * ((n : ℝ) + 1) ^ K₀
      ≤ Real.exp (2 * (C₀ : ℝ) * Real.logb 2 (n : ℝ)) *
          Real.exp (2 * (K₀ : ℝ) * Real.logb 2 (n : ℝ)) :=
        mul_le_mul hC0 hpow (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((2 * (C₀ : ℝ) + 2 * (K₀ : ℝ)) * Real.logb 2 (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Theorem 8** (Section 2.2): There exists a constant `c : ℕ` such that for every integer
`d > c`, every linear threshold function `f` on `n ≥ 2` variables can be computed by an
`AC⁰[⊕]` circuit of depth at most `d` and size `exp(Õ(n^(2 / (3 * (d - c)))))`. -/
theorem theorem8 :
    ∃ c : ℕ, ∀ (d : ℕ), c < d →
      ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n),
        IsLinearThresholdFun n f →
        ∃ circ : AC0ParityCircuit n,
          circ.altDepth ≤ d ∧
          (circ.size : ℝ) ≤ Real.exp (C * (Real.logb 2 (n : ℝ)) ^ K *
            (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - (c : ℝ))))) ∧
          ∀ x : BitString n, circ.eval x = f x := by
  obtain ⟨d₀, C₀, K₀, h67⟩ := lemma6_and_7_ltf_over_symmetric
  refine ⟨d₀ + 4, fun d hd ↦ ?_⟩
  set d' : ℕ := d - d₀
  have hd' : 5 ≤ d' := by omega
  obtain ⟨C₄, K₄, hC₄, h4⟩ := theorem4 d' hd'
  set K : ℕ := max K₄ 1
  set C_tot : ℝ := C₄ + 2 * (C₀ : ℝ) + 2 * (K₀ : ℝ)
  refine ⟨C_tot, K, by positivity, fun n hn f hf ↦ ?_⟩
  obtain ⟨M, sym, sel, top, hM_le, htop_dep, htop_sz, hsym, heval⟩ := h67 n f hf
  have hD : ∀ j : Fin M, ∃ G : AC0ParityCircuit n,
      G.altDepth ≤ d' ∧
      (G.size : ℝ) ≤ Real.exp (C₄ * (Real.logb 2 (n : ℝ)) ^ K₄ *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d' : ℝ) - 4)))) ∧
      ∀ x : BitString n, G.eval x = sym j x :=
    fun j ↦ h4 n hn (sym j) (hsym j)
  let D : Fin M → AC0ParityCircuit n := fun j ↦ substInputCircuit (sel j) (hD j).choose
  let C_top : AC0ParityCircuit M := ofUnboundedCircuit top
  let circ : AC0ParityCircuit n := composeCircuit C_top D
  have hd_sub : (d' : ℝ) - 4 = (d : ℝ) - ((d₀ + 4 : ℕ) : ℝ) := by
    have : (d' : ℝ) + (d₀ : ℝ) = (d : ℝ) := by exact_mod_cast (by omega : d' + d₀ = d)
    push_cast; linarith
  refine ⟨circ, ?_, ?_, ?_⟩
  · refine (composeCircuit_altDepth_le C_top D).trans ?_
    have htop_d : C_top.altDepth ≤ d₀ := by simpa [C_top] using htop_dep
    have hsup_d : (univ.sup fun j : Fin M ↦ (D j).altDepth) ≤ d' :=
      Finset.sup_le fun j _ ↦
        (substInputCircuit_altDepth_le (sel j) (hD j).choose).trans (hD j).choose_spec.1
    omega
  · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) hnR
    have hdc_pos : (0 : ℝ) < (d : ℝ) - ((d₀ + 4 : ℕ) : ℝ) := by
      have : (d₀ + 4 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      push_cast; linarith
    have hnpow_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((d₀ + 4 : ℕ) : ℝ)))) :=
      Real.one_le_rpow (by linarith) (by positivity)
    set B_exp : ℝ := C₄ * (Real.logb 2 (n : ℝ)) ^ K₄ *
      (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((d₀ + 4 : ℕ) : ℝ))))
    have hB_nn : 0 ≤ B_exp := by positivity
    have hexp_ge1 : 1 ≤ Real.exp B_exp := by rw [Real.one_le_exp_iff]; exact hB_nn
    have hD_sz : ∀ j : Fin M, ((D j).size : ℝ) ≤ Real.exp B_exp := fun j ↦ by
      dsimp only [D]
      rw [substInputCircuit_size]
      simpa [B_exp, hd_sub] using (hD j).choose_spec.2.1
    have hcirc_sz : (circ.size : ℝ) ≤ ((M : ℝ) + (C_top.size : ℝ)) * Real.exp B_exp := by
      dsimp only [circ]
      rw [composeCircuit_size]
      push_cast
      have hsum : (∑ j : Fin M, ((D j).size : ℝ)) ≤ (M : ℝ) * Real.exp B_exp := by
        calc (∑ j : Fin M, ((D j).size : ℝ))
            ≤ ∑ _j : Fin M, Real.exp B_exp := Finset.sum_le_sum fun j _ ↦ hD_sz j
          _ = (M : ℝ) * Real.exp B_exp := by simp
      have htop_le : (C_top.size : ℝ) ≤ (C_top.size : ℝ) * Real.exp B_exp :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hexp_ge1
      linarith
    have hMC_le : (M : ℝ) + (C_top.size : ℝ) ≤ 2 * (C₀ : ℝ) * ((n : ℝ) + 1) ^ K₀ := by
      have hM_r : (M : ℝ) ≤ (C₀ : ℝ) * ((n : ℝ) + 1) ^ K₀ := by exact_mod_cast hM_le
      have hT_r : (C_top.size : ℝ) ≤ (C₀ : ℝ) * ((n : ℝ) + 1) ^ K₀ := by
        dsimp only [C_top]; rw [ofUnboundedCircuit_size]; exact_mod_cast htop_sz
      linarith
    have hpoly_exp : (M : ℝ) + (C_top.size : ℝ) ≤
        Real.exp ((2 * (C₀ : ℝ) + 2 * (K₀ : ℝ)) * Real.logb 2 (n : ℝ)) :=
      hMC_le.trans (poly_le_exp_logb hn C₀ K₀)
    have hlogK4 : (Real.logb 2 (n : ℝ)) ^ K₄ ≤ (Real.logb 2 (n : ℝ)) ^ K :=
      pow_le_pow_right₀ hlogb_ge1 (le_max_left K₄ 1)
    have hlog1 : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ K := by
      simpa using pow_le_pow_right₀ hlogb_ge1 (le_max_right K₄ 1)
    have hlog_npow : Real.logb 2 (n : ℝ) ≤
        (Real.logb 2 (n : ℝ)) ^ K *
          (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((d₀ + 4 : ℕ) : ℝ)))) :=
      hlog1.trans (le_mul_of_one_le_right (by positivity) hnpow_ge1)
    have hB_le : B_exp ≤ C₄ * (Real.logb 2 (n : ℝ)) ^ K *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((d₀ + 4 : ℕ) : ℝ)))) := by
      dsimp only [B_exp]; gcongr
    calc (circ.size : ℝ)
        ≤ ((M : ℝ) + (C_top.size : ℝ)) * Real.exp B_exp := hcirc_sz
      _ ≤ Real.exp ((2 * (C₀ : ℝ) + 2 * (K₀ : ℝ)) * Real.logb 2 (n : ℝ)) *
            Real.exp B_exp :=
          mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_pos _).le
      _ = Real.exp ((2 * (C₀ : ℝ) + 2 * (K₀ : ℝ)) * Real.logb 2 (n : ℝ) + B_exp) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (C_tot * (Real.logb 2 (n : ℝ)) ^ K *
            (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((d₀ + 4 : ℕ) : ℝ))))) := by
          apply Real.exp_le_exp.mpr
          have h1 : (2 * (C₀ : ℝ) + 2 * (K₀ : ℝ)) * Real.logb 2 (n : ℝ) ≤
              (2 * (C₀ : ℝ) + 2 * (K₀ : ℝ)) * ((Real.logb 2 (n : ℝ)) ^ K *
                (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((d₀ + 4 : ℕ) : ℝ))))) :=
            mul_le_mul_of_nonneg_left hlog_npow (by positivity)
          dsimp only [C_tot]; linarith
  · intro x
    dsimp only [circ, C_top, D]
    rw [composeCircuit_eval, ofUnboundedCircuit_eval, heval x]
    congr 1; funext j
    rw [substInputCircuit_eval, (hD j).choose_spec.2.2]
    rfl

/-- Remark after **Theorem 8** (Section 2.2): Any Boolean function truth-table reducible to
linear threshold functions via a constant-depth `d₁`, polynomial-size `AC⁰` circuit (with query
width `n`) is computable by `AC⁰[⊕]` circuits of depth `d > c + d₁` and size
`exp(Õ(n^(2 / (3 * (d - (c + d₁))))))`. -/
theorem theorem8_ac0_reduction (d₁ C₁ K₁ : ℕ) :
    ∃ c : ℕ, ∀ (d : ℕ), c < d →
      ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
        ∀ (M : ℕ) (top : BooleanCircuit.UnboundedCircuit (Fin M))
          (g : Fin M → BooleanFunction n) (sel : Fin M → Fin n → Fin n ⊕ Bool),
          M ≤ C₁ * (n + 1) ^ K₁ →
          top.altDepth ≤ d₁ →
          top.size ≤ C₁ * (n + 1) ^ K₁ →
          (∀ j, IsLinearThresholdFun n (g j)) →
          ∃ circ : AC0ParityCircuit n,
            circ.altDepth ≤ d ∧
            (circ.size : ℝ) ≤ Real.exp (C * (Real.logb 2 (n : ℝ)) ^ K *
              (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - (c : ℝ))))) ∧
            ∀ x : BitString n,
              circ.eval x =
                top.eval (fun j ↦ g j (fun i ↦
                  match sel j i with | .inl q => x q | .inr b => b)) := by
  obtain ⟨c₈, h8⟩ := theorem8
  refine ⟨c₈ + d₁, fun d hd ↦ ?_⟩
  set d' : ℕ := d - d₁
  have hd' : c₈ < d' := by omega
  obtain ⟨C₈, K₈, hC₈, h8'⟩ := h8 d' hd'
  set K : ℕ := max K₈ 1
  set C_tot : ℝ := C₈ + 2 * (C₁ : ℝ) + 2 * (K₁ : ℝ)
  refine ⟨C_tot, K, by positivity, fun n hn M top g sel hM htop_dep htop_sz hg ↦ ?_⟩
  have hD : ∀ j : Fin M, ∃ G : AC0ParityCircuit n,
      G.altDepth ≤ d' ∧
      (G.size : ℝ) ≤ Real.exp (C₈ * (Real.logb 2 (n : ℝ)) ^ K₈ *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d' : ℝ) - (c₈ : ℝ))))) ∧
      ∀ x : BitString n, G.eval x = g j x :=
    fun j ↦ h8' n hn (g j) (hg j)
  let D : Fin M → AC0ParityCircuit n := fun j ↦ substInputCircuit (sel j) (hD j).choose
  let C_top : AC0ParityCircuit M := ofUnboundedCircuit top
  let circ : AC0ParityCircuit n := composeCircuit C_top D
  have hd_sub : (d' : ℝ) - (c₈ : ℝ) = (d : ℝ) - ((c₈ + d₁ : ℕ) : ℝ) := by
    have : (d' : ℝ) + (d₁ : ℝ) = (d : ℝ) := by exact_mod_cast (by omega : d' + d₁ = d)
    push_cast; linarith
  refine ⟨circ, ?_, ?_, ?_⟩
  · refine (composeCircuit_altDepth_le C_top D).trans ?_
    have htop_d : C_top.altDepth ≤ d₁ := by simpa [C_top] using htop_dep
    have hsup_d : (univ.sup fun j : Fin M ↦ (D j).altDepth) ≤ d' :=
      Finset.sup_le fun j _ ↦
        (substInputCircuit_altDepth_le (sel j) (hD j).choose).trans (hD j).choose_spec.1
    omega
  · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) hnR
    have hdc_pos : (0 : ℝ) < (d : ℝ) - ((c₈ + d₁ : ℕ) : ℝ) := by
      have : (c₈ + d₁ : ℝ) < (d : ℝ) := by exact_mod_cast hd
      push_cast; linarith
    have hnpow_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + d₁ : ℕ) : ℝ)))) :=
      Real.one_le_rpow (by linarith) (by positivity)
    set B_exp : ℝ := C₈ * (Real.logb 2 (n : ℝ)) ^ K₈ *
      (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + d₁ : ℕ) : ℝ))))
    have hexp_ge1 : 1 ≤ Real.exp B_exp := by rw [Real.one_le_exp_iff]; positivity
    have hD_sz : ∀ j : Fin M, ((D j).size : ℝ) ≤ Real.exp B_exp := fun j ↦ by
      dsimp only [D]; rw [substInputCircuit_size]
      simpa [B_exp, hd_sub] using (hD j).choose_spec.2.1
    have hcirc_sz : (circ.size : ℝ) ≤ ((M : ℝ) + (C_top.size : ℝ)) * Real.exp B_exp := by
      dsimp only [circ]; rw [composeCircuit_size]; push_cast
      have hsum : (∑ j : Fin M, ((D j).size : ℝ)) ≤ (M : ℝ) * Real.exp B_exp := by
        calc (∑ j : Fin M, ((D j).size : ℝ))
            ≤ ∑ _j : Fin M, Real.exp B_exp := Finset.sum_le_sum fun j _ ↦ hD_sz j
          _ = (M : ℝ) * Real.exp B_exp := by simp
      have htop_le : (C_top.size : ℝ) ≤ (C_top.size : ℝ) * Real.exp B_exp :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hexp_ge1
      linarith
    have hMC_le : (M : ℝ) + (C_top.size : ℝ) ≤ 2 * (C₁ : ℝ) * ((n : ℝ) + 1) ^ K₁ := by
      have hM_r : (M : ℝ) ≤ (C₁ : ℝ) * ((n : ℝ) + 1) ^ K₁ := by exact_mod_cast hM
      have hT_r : (C_top.size : ℝ) ≤ (C₁ : ℝ) * ((n : ℝ) + 1) ^ K₁ := by
        dsimp only [C_top]; rw [ofUnboundedCircuit_size]; exact_mod_cast htop_sz
      linarith
    have hpoly_exp : (M : ℝ) + (C_top.size : ℝ) ≤
        Real.exp ((2 * (C₁ : ℝ) + 2 * (K₁ : ℝ)) * Real.logb 2 (n : ℝ)) :=
      hMC_le.trans (poly_le_exp_logb hn C₁ K₁)
    have hlogK8 : (Real.logb 2 (n : ℝ)) ^ K₈ ≤ (Real.logb 2 (n : ℝ)) ^ K :=
      pow_le_pow_right₀ hlogb_ge1 (le_max_left K₈ 1)
    have hlog1 : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ K := by
      simpa using pow_le_pow_right₀ hlogb_ge1 (le_max_right K₈ 1)
    have hlog_npow : Real.logb 2 (n : ℝ) ≤
        (Real.logb 2 (n : ℝ)) ^ K *
          (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + d₁ : ℕ) : ℝ)))) :=
      hlog1.trans (le_mul_of_one_le_right (by positivity) hnpow_ge1)
    have hB_le : B_exp ≤ C₈ * (Real.logb 2 (n : ℝ)) ^ K *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + d₁ : ℕ) : ℝ)))) := by
      dsimp only [B_exp]; gcongr
    calc (circ.size : ℝ)
        ≤ ((M : ℝ) + (C_top.size : ℝ)) * Real.exp B_exp := hcirc_sz
      _ ≤ Real.exp ((2 * (C₁ : ℝ) + 2 * (K₁ : ℝ)) * Real.logb 2 (n : ℝ)) *
            Real.exp B_exp :=
          mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_pos _).le
      _ = Real.exp ((2 * (C₁ : ℝ) + 2 * (K₁ : ℝ)) * Real.logb 2 (n : ℝ) + B_exp) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (C_tot * (Real.logb 2 (n : ℝ)) ^ K *
            (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + d₁ : ℕ) : ℝ))))) := by
          apply Real.exp_le_exp.mpr
          have h1 : (2 * (C₁ : ℝ) + 2 * (K₁ : ℝ)) * Real.logb 2 (n : ℝ) ≤
              (2 * (C₁ : ℝ) + 2 * (K₁ : ℝ)) * ((Real.logb 2 (n : ℝ)) ^ K *
                (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + d₁ : ℕ) : ℝ))))) :=
            mul_le_mul_of_nonneg_left hlog_npow (by positivity)
          dsimp only [C_tot]; linarith
  · intro x
    dsimp only [circ, C_top, D]
    rw [composeCircuit_eval, ofUnboundedCircuit_eval]
    congr 1; funext j
    rw [substInputCircuit_eval, (hD j).choose_spec.2.2]
    rfl

/-- Polytope specialization of the remark after **Theorem 8**: any Boolean polytope defined as
the conjunction of `M ≤ C₁ * (n + 1) ^ K₁` linear threshold functions on `n` bits is computed by
an `AC⁰[⊕]` circuit of depth `d > c` and size `exp(Õ(n^(2 / (3 * (d - c)))))`. -/
theorem theorem8_polytope (C₁ K₁ : ℕ) :
    ∃ c : ℕ, ∀ (d : ℕ), c < d →
      ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
        ∀ (M : ℕ) (g : Fin M → BooleanFunction n),
          M ≤ C₁ * (n + 1) ^ K₁ →
          (∀ j, IsLinearThresholdFun n (g j)) →
          ∃ circ : AC0ParityCircuit n,
            circ.altDepth ≤ d ∧
            (circ.size : ℝ) ≤ Real.exp (C * (Real.logb 2 (n : ℝ)) ^ K *
              (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - (c : ℝ))))) ∧
            ∀ x : BitString n, circ.eval x = decide (∀ j : Fin M, g j x = true) := by
  obtain ⟨c₈, h8⟩ := theorem8
  refine ⟨c₈ + 1, fun d hd ↦ ?_⟩
  set d' : ℕ := d - 1
  have hd' : c₈ < d' := by omega
  obtain ⟨C₈, K₈, hC₈, h8'⟩ := h8 d' hd'
  set K : ℕ := max K₈ 1
  set C_tot : ℝ := C₈ + 2 * ((max C₁ 1 : ℕ) : ℝ) + 2 * (K₁ : ℝ)
  refine ⟨C_tot, K, by positivity, fun n hn M g hM hg ↦ ?_⟩
  have hD : ∀ j : Fin M, ∃ G : AC0ParityCircuit n,
      G.altDepth ≤ d' ∧
      (G.size : ℝ) ≤ Real.exp (C₈ * (Real.logb 2 (n : ℝ)) ^ K₈ *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d' : ℝ) - (c₈ : ℝ))))) ∧
      ∀ x : BitString n, G.eval x = g j x :=
    fun j ↦ h8' n hn (g j) (hg j)
  let D : Fin M → AC0ParityCircuit n := fun j ↦ (hD j).choose
  let circ : AC0ParityCircuit n := bigAndCircuit D
  have hd_sub : (d' : ℝ) - (c₈ : ℝ) = (d : ℝ) - ((c₈ + 1 : ℕ) : ℝ) := by
    have : (d' : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (by omega : d' + 1 = d)
    push_cast; linarith
  refine ⟨circ, ?_, ?_, ?_⟩
  · refine (bigAndCircuit_altDepth_le D).trans ?_
    have hsup : (univ.sup fun j : Fin M ↦ (D j).altDepth) ≤ d' :=
      Finset.sup_le fun j _ ↦ (hD j).choose_spec.1
    omega
  · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) hnR
    have hdc_pos : (0 : ℝ) < (d : ℝ) - ((c₈ + 1 : ℕ) : ℝ) := by
      have : (c₈ + 1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      push_cast; linarith
    have hnpow_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + 1 : ℕ) : ℝ)))) :=
      Real.one_le_rpow (by linarith) (by positivity)
    set B_exp : ℝ := C₈ * (Real.logb 2 (n : ℝ)) ^ K₈ *
      (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + 1 : ℕ) : ℝ))))
    have hexp_ge1 : 1 ≤ Real.exp B_exp := by rw [Real.one_le_exp_iff]; positivity
    have hD_sz : ∀ j : Fin M, ((D j).size : ℝ) ≤ Real.exp B_exp := fun j ↦ by
      simpa [D, B_exp, hd_sub] using (hD j).choose_spec.2.1
    have hcirc_sz : (circ.size : ℝ) ≤ ((M : ℝ) + 1) * Real.exp B_exp := by
      dsimp only [circ]; rw [bigAndCircuit_size]; push_cast
      have hsum : (∑ j : Fin M, ((D j).size : ℝ)) ≤ (M : ℝ) * Real.exp B_exp := by
        calc (∑ j : Fin M, ((D j).size : ℝ))
            ≤ ∑ _j : Fin M, Real.exp B_exp := Finset.sum_le_sum fun j _ ↦ hD_sz j
          _ = (M : ℝ) * Real.exp B_exp := by simp
      linarith
    have hM1_le : (M : ℝ) + 1 ≤ 2 * ((max C₁ 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ K₁ := by
      have hM_r : (M : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ K₁ := by
        exact_mod_cast hM.trans (Nat.mul_le_mul_right _ (le_max_left C₁ 1))
      have h1_r : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ K₁ := by
        have hC : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right C₁ 1
        have hp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ K₁ := one_le_pow₀ (by linarith)
        nlinarith
      linarith
    have hpoly_exp : (M : ℝ) + 1 ≤
        Real.exp ((2 * ((max C₁ 1 : ℕ) : ℝ) + 2 * (K₁ : ℝ)) * Real.logb 2 (n : ℝ)) :=
      hM1_le.trans (poly_le_exp_logb hn (max C₁ 1) K₁)
    have hlogK8 : (Real.logb 2 (n : ℝ)) ^ K₈ ≤ (Real.logb 2 (n : ℝ)) ^ K :=
      pow_le_pow_right₀ hlogb_ge1 (le_max_left K₈ 1)
    have hlog1 : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ K := by
      simpa using pow_le_pow_right₀ hlogb_ge1 (le_max_right K₈ 1)
    have hlog_npow : Real.logb 2 (n : ℝ) ≤
        (Real.logb 2 (n : ℝ)) ^ K *
          (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + 1 : ℕ) : ℝ)))) :=
      hlog1.trans (le_mul_of_one_le_right (by positivity) hnpow_ge1)
    have hB_le : B_exp ≤ C₈ * (Real.logb 2 (n : ℝ)) ^ K *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + 1 : ℕ) : ℝ)))) := by
      dsimp only [B_exp]; gcongr
    calc (circ.size : ℝ)
        ≤ ((M : ℝ) + 1) * Real.exp B_exp := hcirc_sz
      _ ≤ Real.exp ((2 * ((max C₁ 1 : ℕ) : ℝ) + 2 * (K₁ : ℝ)) * Real.logb 2 (n : ℝ)) *
            Real.exp B_exp :=
          mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_pos _).le
      _ = Real.exp ((2 * ((max C₁ 1 : ℕ) : ℝ) + 2 * (K₁ : ℝ)) * Real.logb 2 (n : ℝ) + B_exp) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (C_tot * (Real.logb 2 (n : ℝ)) ^ K *
            (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + 1 : ℕ) : ℝ))))) := by
          apply Real.exp_le_exp.mpr
          have h1 : (2 * ((max C₁ 1 : ℕ) : ℝ) + 2 * (K₁ : ℝ)) * Real.logb 2 (n : ℝ) ≤
              (2 * ((max C₁ 1 : ℕ) : ℝ) + 2 * (K₁ : ℝ)) * ((Real.logb 2 (n : ℝ)) ^ K *
                (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - ((c₈ + 1 : ℕ) : ℝ))))) :=
            mul_le_mul_of_nonneg_left hlog_npow (by positivity)
          dsimp only [C_tot]; linarith
  · intro x
    dsimp only [circ]
    rw [bigAndCircuit_eval]
    congr 1; apply propext
    exact forall_congr' fun j ↦ by rw [(hD j).choose_spec.2.2]

/-- **Corollary 3(i)** (Section 1.1): The depth-3 `AC⁰[⊕]` circuit size complexity of Majority on
`n` bits is `exp(Θ̃(n^(1/2)))`:
- Upper bound: `∃ C > 0`, for all `n ≥ 2`, a depth-3 circuit of size `≤ exp(C * √n * log₂ n)`.
- Lower bound: `∃ c > 0, N₀`, for all `n ≥ N₀`, every depth-3 circuit has size `≥ exp(c * √n)`. -/
theorem corollary3_i :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ 3 ∧
        (circ.size : ℝ) ≤ Real.exp (C * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
        ∀ x : BitString n, circ.eval x = Cslib.majority n x) ∧
    (∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ {n : ℕ}, N₀ ≤ n →
      ∀ C : AC0ParityCircuit n, C.altDepth ≤ 3 →
        (∀ x : BitString n, C.eval x = Cslib.majority n x) →
        Real.exp (c * Real.sqrt (n : ℝ)) ≤ (C.size : ℝ)) :=
  ⟨boppana_depth3_majority_upper, theorem21⟩

/-- **Corollary 3(ii)** (Section 1.1): The depth-4 `AC⁰[⊕]` circuit size complexity of Majority on
`n` bits is `exp(Θ̃(n^(1/4)))`:
- Upper bound: `∃ K > 0`, for all `n ≥ 2`, a depth-4 circuit of size
  `≤ exp(K * n^(1/4) * (log₂ n)^(3/4))`.
- Lower bound: `∃ c > 0, N₀`, for all `n ≥ N₀`, every depth-4 circuit has size
  `≥ exp(c * n^(1/4))`. -/
theorem corollary3_ii :
    (∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ 4 ∧
        (circ.size : ℝ) ≤
          Real.exp (K * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4)) ∧
        ∀ x : BitString n, circ.eval x = Cslib.majority n x) ∧
    (∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ {n : ℕ}, N₀ ≤ n →
      ∀ C : AC0ParityCircuit n, C.altDepth ≤ 4 →
        (∀ x : BitString n, C.eval x = Cslib.majority n x) →
        Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (C.size : ℝ)) := by
  constructor
  · obtain ⟨K, hK, h9⟩ := theorem9
    refine ⟨K, hK, fun n hn ↦ h9 n hn (Cslib.majority n) ?_⟩
    intro x y hxy
    rw [Bool.eq_iff_iff, Cslib.majority_eq_true_iff, Cslib.majority_eq_true_iff, hxy]
  · obtain ⟨c, N₀, hc, h2⟩ := theorem2 (d := 4) (by omega)
    refine ⟨c, N₀, hc, fun {n} hn C hdep hev ↦ ?_⟩
    have hexp : (1 : ℝ) / (2 * ((4 : ℕ) : ℝ) - 4) = (1 : ℝ) / 4 := by norm_num
    have h := h2 hn C hdep hev
    rwa [hexp] at h

/-- **Corollary 3** (Section 1.1): Combined near-optimal depth-3 and depth-4 `AC⁰[⊕]` circuit
size bounds for Majority: `exp(Θ̃(n^(1/2)))` at depth 3 and `exp(Θ̃(n^(1/4)))` at depth 4. -/
theorem corollary3 :
    ((∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ 3 ∧
        (circ.size : ℝ) ≤ Real.exp (C * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
        ∀ x : BitString n, circ.eval x = Cslib.majority n x) ∧
    (∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ {n : ℕ}, N₀ ≤ n →
      ∀ C : AC0ParityCircuit n, C.altDepth ≤ 3 →
        (∀ x : BitString n, C.eval x = Cslib.majority n x) →
        Real.exp (c * Real.sqrt (n : ℝ)) ≤ (C.size : ℝ))) ∧
    ((∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ 4 ∧
        (circ.size : ℝ) ≤
          Real.exp (K * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ ((3 : ℝ) / 4)) ∧
        ∀ x : BitString n, circ.eval x = Cslib.majority n x) ∧
    (∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ {n : ℕ}, N₀ ≤ n →
      ∀ C : AC0ParityCircuit n, C.altDepth ≤ 4 →
        (∀ x : BitString n, C.eval x = Cslib.majority n x) →
        Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (C.size : ℝ))) :=
  ⟨corollary3_i, corollary3_ii⟩

/-- Unconditional non-degenerate witnesses on `n = 3` variables confirming that the main
predicates (`IsSymmetric`, `IsLinearThresholdFun`, `IsExactThresholdFun`, and `AC0ParityCircuit`
computing `Cslib.majority 3`) are inhabited by non-trivial objects. -/
theorem mainResults_nonvacuity :
    (Cslib.majority 3).IsSymmetric ∧
    (∃ f : BooleanFunction 3, IsLinearThresholdFun 3 f ∧ ¬ f.IsSymmetric) ∧
    (∃ C : AC0ParityCircuit 3, C.altDepth ≤ 2 ∧ 0 < C.size ∧
      ∀ x : BitString 3, C.eval x = Cslib.majority 3 x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rw [Bool.eq_iff_iff, Cslib.majority_eq_true_iff, Cslib.majority_eq_true_iff, hxy]
  · refine ⟨fun x ↦ decide (2 * (if x 0 then (1 : ℝ) else 0) +
        (if x 1 then (1 : ℝ) else 0) + (if x 2 then (1 : ℝ) else 0) ≥ 2), ?_, ?_⟩
    · refine ⟨fun i ↦ if i = 0 then 2 else 1, 2, fun x ↦ ?_⟩
      simp only [decide_eq_true_eq, Fin.sum_univ_three]
      norm_num
    · intro hsym
      have h1 : weight (fun i : Fin 3 ↦ decide (i = 0)) =
          weight (fun i : Fin 3 ↦ decide (i = 1)) := by decide
      have h2 := hsym _ _ h1
      norm_num at h2
  · let pair (a b : Fin 3) : AC0ParityCircuit 3 :=
      bigAndCircuit (fun i : Fin 2 ↦ if i.val = 0 then varCircuit a else varCircuit b)
    let C : AC0ParityCircuit 3 :=
      bigOrCircuit (fun j : Fin 3 ↦
        match j with
        | ⟨0, _⟩ => pair 0 1
        | ⟨1, _⟩ => pair 0 2
        | ⟨2, _⟩ => pair 1 2)
    refine ⟨C, ?_, ?_, fun x ↦ ?_⟩
    · refine (bigOrCircuit_altDepth_le _).trans ?_
      have hsup : (univ.sup fun j : Fin 3 ↦
          (match j with
          | ⟨0, _⟩ => pair 0 1
          | ⟨1, _⟩ => pair 0 2
          | ⟨2, _⟩ => pair 1 2).altDepth) ≤ 1 := by
        refine Finset.sup_le fun j _ ↦ ?_
        have hpair : ∀ a b : Fin 3, (pair a b).altDepth ≤ 1 := fun a b ↦ by
          refine (bigAndCircuit_altDepth_le _).trans ?_
          have h0 : (univ.sup fun i : Fin 2 ↦
              (if i.val = 0 then varCircuit a else varCircuit b).altDepth) ≤ 0 := by
            refine Finset.sup_le fun i _ ↦ ?_
            split_ifs <;> simp
          omega
        fin_cases j <;> exact hpair _ _
      omega
    · dsimp only [C]; rw [bigOrCircuit_size]; omega
    · dsimp only [C]; rw [bigOrCircuit_eval]
      have hpair_ev : ∀ a b : Fin 3, (pair a b).eval x = (x a && x b) := fun a b ↦ by
        dsimp only [pair]; rw [bigAndCircuit_eval]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, Fin.forall_fin_two]
        simp
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Cslib.majority_eq_true_iff, Cslib.BitString.weight]
      have hex : (∃ j : Fin 3, (match j with
          | ⟨0, _⟩ => pair 0 1
          | ⟨1, _⟩ => pair 0 2
          | ⟨2, _⟩ => pair 1 2).eval x = true) ↔
          (x 0 && x 1) = true ∨ (x 0 && x 2) = true ∨ (x 1 && x 2) = true := by
        constructor
        · rintro ⟨j, hj⟩
          fin_cases j
          · left; rwa [hpair_ev] at hj
          · right; left; rwa [hpair_ev] at hj
          · right; right; rwa [hpair_ev] at hj
        · rintro (h | h | h)
          · exact ⟨⟨0, by omega⟩, by simpa [hpair_ev] using h⟩
          · exact ⟨⟨1, by omega⟩, by simpa [hpair_ev] using h⟩
          · exact ⟨⟨2, by omega⟩, by simpa [hpair_ev] using h⟩
      rw [hex]
      have hcard : (univ.filter fun i : Fin 3 ↦ x i = true).card =
          (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) +
          (if x 2 = true then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_three]
      rw [hcard]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

end Papers.lipics_ccc_2019_23
