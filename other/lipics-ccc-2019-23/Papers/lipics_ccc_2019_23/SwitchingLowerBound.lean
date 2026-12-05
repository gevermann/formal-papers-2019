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

public import Papers.lipics_ccc_2019_23.DepthTwoSimplification
public import Papers.lipics_ccc_2019_23.ApproxDegreeLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3: Switching Lower Bound for `AC⁰[⊕]` Computing Majority (Theorems 2 and 21)

Formalizes Theorem 2 (size lower bound `exp(c * n^(1 / (2d - 4)))` for depth-`d` `AC⁰[⊕]`
circuits computing `Majority_n` for all `d ≥ 3`) and Theorem 21 (`exp(c * √n)` for depth-3
`AC⁰[⊕]` circuits) of Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms.

## Main results

* `theorem2`: for every `d ≥ 3`, any depth-`d` `AC⁰[⊕]` circuit computing `Majority_n` has size at
  least `exp(c * n^(1 / (2d - 4)))` for all sufficiently large `n`.
* `theorem21`: depth-3 specialization `exp(c * √n)` for `Majority_n`.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset MvPolynomial PaperLib.BooleanCube BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction DecisionTree)
open Cslib.BitString (PartialAssignment bitVal)
open Cslib.Logic.PL


private lemma logb_ge_120_of_ge_pow120_slb {s : ℕ} (hs_ge120 : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ)) :
    (0 : ℝ) < (s : ℝ) ∧ (120 : ℝ) ≤ Real.logb 2 (s : ℝ) ∧ 0 < Real.logb 2 (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge120
  have hlogs_ge : (120 : ℝ) ≤ Real.logb 2 (s : ℝ) := by
    have h120 : (120 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (120 : ℝ)) :=
      (Real.logb_rpow (by norm_num) (by norm_num)).symm
    rw [h120]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hs_ge120
  exact ⟨hs_pos, hlogs_ge, by linarith⟩

private lemma theorem2_exists_good_bal {n s N₂ : ℕ} (hn2 : N₂ ≤ n) (hns : n ^ 2 ≤ s)
    (C : AC0ParityCircuit n) (hCsz : C.size ≤ s) (hs_ge120 : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ))
    (h1002 : 1002 ≤ (n : ℝ) / (500 * Real.logb 2 (s : ℝ)))
    (hlem24 : ∀ {n s : ℕ}, N₂ ≤ n → n ^ 2 ≤ s → ∀ C' : AC0ParityCircuit n,
      C'.altDepth ≤ 2 → C'.size ≤ s → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 / (500 * Real.logb 2 (s : ℝ)) →
      Even (n - Nat.floor (p * (n : ℝ))) → balancedWithFreeProb n (Nat.floor (p * (n : ℝ))) (fun ρ ↦
        10 * Real.logb 2 (s : ℝ) < (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
          (fun x ↦ C'.eval (ρ.fill x)) : ℝ)) < 1 / (10 * (s : ℝ))) :
    ∃ ℓ : ℕ, (n : ℝ) / (501 * Real.logb 2 (s : ℝ)) ≤ (ℓ : ℝ) ∧ ℓ ≤ n ∧ Even (n - ℓ) ∧
      ∃ ρ ∈ balancedWithFree n ℓ, ∀ k : Fin C.size, C.gateAltDepth k ≤ 2 →
        (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
          (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ) ≤ 10 * Real.logb 2 (s : ℝ) := by
  classical
  obtain ⟨_hs_pos, hlogs_ge, hlogs_pos⟩ := logb_ge_120_of_ge_pow120_slb hs_ge120
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < (n : ℝ) / (500 * Real.logb 2 (s : ℝ)) := by linarith
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  let p_raw : ℝ := 1 / (500 * Real.logb 2 (s : ℝ))
  have hpraw_n_ge : 1002 ≤ p_raw * (n : ℝ) := by
    dsimp only [p_raw]; rw [one_div_mul_eq_div]; exact h1002
  let ℓ_raw : ℕ := Nat.floor (p_raw * (n : ℝ))
  have hℓraw_ge : 1002 ≤ ℓ_raw := Nat.le_floor hpraw_n_ge
  let ℓ : ℕ := if Even (n - ℓ_raw) then ℓ_raw else ℓ_raw - 1
  have hℓ_le_raw : ℓ ≤ ℓ_raw := by dsimp only [ℓ]; split_ifs <;> omega
  have hℓ_ge_sub : ℓ_raw - 1 ≤ ℓ := by dsimp only [ℓ]; split_ifs <;> omega
  have hℓraw_le_n : ℓ_raw ≤ n := Nat.floor_le_of_le <| by
    calc p_raw * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right
          (div_le_one_of_le₀ (by linarith) (by positivity)) (Nat.cast_nonneg _)
      _ = (n : ℝ) := one_mul _
  have heven : Even (n - ℓ) := by
    dsimp only [ℓ]; split_ifs with he
    · exact he
    · rw [Nat.sub_sub_right _ (by omega : 1 ≤ ℓ_raw), Nat.even_iff]; rw [Nat.even_iff] at he; omega
  let p : ℝ := (ℓ : ℝ) / (n : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp_le_raw : p ≤ p_raw := by
    rw [show p = (ℓ : ℝ) / (n : ℝ) from rfl, div_le_iff₀ hn_pos]
    exact (Nat.cast_le.mpr hℓ_le_raw).trans (Nat.floor_le (by positivity))
  have hfl_p : Nat.floor (p * (n : ℝ)) = ℓ := by
    rw [show p * (n : ℝ) = (ℓ : ℝ) from div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast]
  have hℓ_gt : (n : ℝ) / (501 * Real.logb 2 (s : ℝ)) ≤ (ℓ : ℝ) := by
    have hfl_gt : p_raw * (n : ℝ) < (ℓ_raw : ℝ) + 1 := Nat.lt_floor_add_one (p_raw * (n : ℝ))
    have hℓ_ge_r : (ℓ_raw : ℝ) - 1 ≤ (ℓ : ℝ) := by
      have : ((ℓ_raw - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge_sub
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ_raw), Nat.cast_one] at this; exact this
    have hpraw_eq : p_raw * (n : ℝ) = (n : ℝ) / (500 * Real.logb 2 (s : ℝ)) := by
      dsimp only [p_raw]; ring
    have _h2 : (2 : ℝ) ≤ p_raw * (n : ℝ) / 501 := by linarith
    have h3 : (n : ℝ) / (501 * Real.logb 2 (s : ℝ)) = p_raw * (n : ℝ) - p_raw * (n : ℝ) / 501 := by
      rw [hpraw_eq]; field_simp [hlogs_pos.ne']; ring
    linarith
  let S₂ : Finset (Fin C.size) := univ.filter fun k ↦ C.gateAltDepth k ≤ 2
  have hprob_lt : balancedWithFreeProb n ℓ (fun ρ ↦ ∃ k ∈ S₂, 10 * Real.logb 2 (s : ℝ) <
      (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ)) < 1 := by
    have hb := balancedWithFreeProb_bUnion_le (n := n) (ℓ := ℓ) S₂
      (fun k ρ ↦ 10 * Real.logb 2 (s : ℝ) <
        (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
          (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ))
    by_cases hne : S₂.Nonempty
    · have hbad_sum : balancedWithFreeProb n ℓ (fun ρ ↦ ∃ k ∈ S₂, 10 * Real.logb 2 (s : ℝ) <
          (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
            (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ)) < (#S₂ : ℝ) / (10 * (s : ℝ)) := by
        refine hb.trans_lt ?_
        calc ∑ k ∈ S₂, balancedWithFreeProb n ℓ _ < ∑ _k ∈ S₂, 1 / (10 * (s : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ by
                have h24 := hlem24 hn2 hns (gateSubCircuit C k)
                  (by rw [gateSubCircuit_altDepth]; exact (mem_filter.mp hk).2)
                  hCsz hp0 hp_le_raw (by rwa [hfl_p])
                rw [hfl_p] at h24; simpa only [gateSubCircuit_eval] using h24
          _ = (#S₂ : ℝ) / (10 * (s : ℝ)) := by simp [div_eq_mul_inv]
      have hS₂_le_s : (#S₂ : ℝ) / (10 * (s : ℝ)) ≤ 1 / 10 := by
        have hS₂_le : (#S₂ : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (card_le_univ S₂).trans (by simpa using hCsz)
        rw [div_le_iff₀ (by positivity)]
        calc (#S₂ : ℝ) ≤ (s : ℝ) := hS₂_le
          _ = 1 / 10 * (10 * (s : ℝ)) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : balancedWithFreeProb n ℓ (fun ρ ↦ ∃ k ∈ S₂, 10 * Real.logb 2 (s : ℝ) <
          (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
            (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ)) = 0 := by
        rw [balancedWithFreeProb_eq_card_div]
        have hemp : (balancedWithFree n ℓ).filter (fun ρ ↦ ∃ k ∈ S₂, 10 * Real.logb 2 (s : ℝ) <
            (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
              (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro ρ hρ; rcases (mem_filter.mp hρ).2 with ⟨k, hk, _⟩
          rw [hne] at hk; exact notMem_empty k hk
        rw [hemp, card_empty, Nat.cast_zero, zero_div]
      linarith
  have hgood_ex : ∃ ρ ∈ balancedWithFree n ℓ, ∀ k ∈ S₂, (twoSidedProbDegree (1 / (s : ℝ) ^ 2)
      (1 / (s : ℝ) ^ 2) (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ) ≤ 10 * Real.logb 2 (s : ℝ) := by
    by_contra! hall
    have hfull : (balancedWithFree n ℓ).filter (fun ρ ↦ ∃ k ∈ S₂, 10 * Real.logb 2 (s : ℝ) <
        (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
          (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ)) = balancedWithFree n ℓ := by
      ext ρ; simp only [mem_filter, and_iff_left_iff_imp]; exact hall ρ
    have hB_pos : (0 : ℝ) < #(balancedWithFree n ℓ) := by
      rw [card_balancedWithFree (by omega : ℓ ≤ n) heven]
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (Nat.div_le_self _ _))
    rw [balancedWithFreeProb_eq_card_div, hfull, div_self hB_pos.ne'] at hprob_lt
    exact lt_irrefl 1 hprob_lt
  rcases hgood_ex with ⟨ρ, hρ_mem, hρ_good⟩
  exact ⟨ℓ, hℓ_gt, by omega, heven, ρ, hρ_mem, fun k hk ↦ hρ_good k (mem_filter.mpr ⟨mem_univ _,
    hk⟩)⟩

private lemma theorem2_contradiction {d n s ℓ : ℕ} (hd : 3 ≤ d) {α β c₁ : ℝ} {N₁ : ℕ}
    (hβ : 0 < β) (hc₁ : 0 < c₁) (hℓ_ge : (n : ℝ) / (501 * Real.logb 2 (s : ℝ)) ≤ (ℓ : ℝ))
    (hlem16 : ∀ {n : ℕ}, N₁ ≤ n → ∀ {ε : ℝ}, 1 / 2 ^ (α * (n : ℝ)) < ε → ε < β →
      c₁ * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε)) ≤
        (min (twoSidedProbDegree (1 / 10) ε (Cslib.majority n))
            (twoSidedProbDegree ε (1 / 10) (Cslib.majority n)) : ℝ))
    (C : AC0ParityCircuit n) (hdepth : C.altDepth ≤ d) (heval : ∀ x, C.eval x = Cslib.majority n x)
    (hCsz : C.size ≤ s) (hs_ge120 : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ))
    (hN1_le : (N₁ : ℝ) ≤ (n : ℝ) / (501 * Real.logb 2 (s : ℝ))) (hβ_s : 1 / β < (s : ℝ))
    (hlogs_lt : Real.logb 2 (s : ℝ) < (α / 501) * (n : ℝ) / Real.logb 2 (s : ℝ))
    (hA_bound : (40 * (3 : ℝ) ^ (d - 2) * (Real.logb 2 (s : ℝ)) ^ (d - 2)) ^ 2 <
      c₁ ^ 2 / 501 * (n : ℝ))
    {ρ : PartialAssignment (Fin n)} (hρ_mem : ρ ∈ balancedWithFree n ℓ)
    (hρ_good : ∀ k : Fin C.size, C.gateAltDepth k ≤ 2 →
      (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C.gateVal (ρ.fill x) k) : ℝ) ≤ 10 * Real.logb 2 (s : ℝ)) : False := by
  classical
  obtain ⟨hs_pos, hlogs_ge, hlogs_pos⟩ := logb_ge_120_of_ge_pow120_slb hs_ge120
  have hfr := PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ_mem).1
  have hbal := (mem_balancedWithFree.mp hρ_mem).2
  let C_free := restrictToFree ρ hfr C
  let D₀ : ℕ := Nat.floor (10 * Real.logb 2 (s : ℝ))
  have hD₀_ge1 : 1 ≤ D₀ := Nat.le_floor (by norm_num; linarith)
  have hbase_ex : ∀ k : Fin C_free.size, C_free.gateAltDepth k ≤ 2 →
      ∃ P : ProbPoly (ZMod 2) ℓ, P.degree ≤ D₀ ∧
        ApproximatesTwoSided P (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2) (C_free.gateVal · k) :=
          fun k hk ↦ by
    have hdeg_k := hρ_good k (by rwa [← restrictToFree_gateAltDepth ρ hfr C k])
    have hfree_deg : twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun y ↦ C_free.gateVal y k) ≤ D₀ := Nat.le_floor <| by
      calc (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2) (fun y ↦ C_free.gateVal y k) : ℝ)
          = (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
              (fun y ↦ C.gateVal (ρ.fill (extendFreeL ρ hfr y)) k) : ℝ) := by
            congr 2; funext y; exact restrictToFree_gateVal ρ hfr C y k
        _ ≤ (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2) (fun x ↦ C.gateVal (ρ.fill x) k)
          : ℝ) :=
            Nat.cast_le.mpr (twoSidedProbDegree_restrict_le ρ hfr
              (ε₀ := 1 / (s : ℝ) ^ 2) (ε₁ := 1 / (s : ℝ) ^ 2) (by positivity) (by positivity)
              (fun x ↦ C.gateVal (ρ.fill x) k))
        _ ≤ 10 * Real.logb 2 (s : ℝ) := hdeg_k
    obtain ⟨Pk, hPk_deg, hPk_app⟩ := exists_probPoly_twoSidedProbDegree
      (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ) ^ 2) (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ) ^ 2)
      (fun y ↦ C_free.gateVal y k)
    exact ⟨Pk, hPk_deg.trans hfree_deg, hPk_app⟩
  let baseP : Fin C_free.size → ProbPoly (ZMod 2) ℓ := fun k ↦
    if h : C_free.gateAltDepth k ≤
      2 then (hbase_ex k h).choose else multilinearizeProbPoly (ProbPoly.pure 0)
  let ℓ_in : ℕ := Nat.ceil (2 * Real.logb 2 (s : ℝ))
  have hℓ_in_ge1 : 1 ≤ ℓ_in := by
    have : (1 : ℝ) ≤ (ℓ_in : ℝ) :=
      (by linarith : (1 : ℝ) ≤ 2 * Real.logb 2 (s : ℝ)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hℓ_in_pow : (1 / 2 : ℝ) ^ ℓ_in ≤ 1 / (s : ℝ) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ^ ℓ_in ≤ (1 / 2 : ℝ) ^ (2 * Real.logb 2 (s : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Nat.le_ceil _)
    have h2 : (1 / 2 : ℝ) ^ (2 * Real.logb 2 (s : ℝ)) = 1 / (s : ℝ) ^ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(2 * Real.logb 2 (s : ℝ)) = Real.logb 2 (s : ℝ) * (-2) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hs_pos,
        show (-2 : ℝ) =
          -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast, one_div]
    exact h1.trans_eq h2
  obtain ⟨P, hP_deg, hP_app⟩ := approx_circuit_top_layers (h₀ := 2) (δ₀ := 1 / (s : ℝ) ^ 2) hd
    hD₀_ge1 C_free ((restrictToFree_altDepth_le ρ hfr C).trans hdepth) baseP (by positivity)
    (fun k h ↦ by simp only [baseP, h, ↓reduceDIte]; exact (hbase_ex k h).choose_spec.1)
    (fun k h ↦ by simp only [baseP, h, ↓reduceDIte]; exact (hbase_ex k h).choose_spec.2)
    hℓ_in_ge1 (by norm_num : 1 ≤ 4)
  have hCf_ev : C_free.eval = Cslib.majority ℓ := funext fun y ↦ by
    rw [restrictToFree_eval, heval, majority_extendFreeL_of_isBalanced hbal hfr y]
  have herr_in : (C_free.size : ℝ) * max (1 / (s : ℝ) ^ 2) ((1 / 2 : ℝ) ^ ℓ_in) ≤ 1 / (s : ℝ) := by
    rw [max_eq_left hℓ_in_pow]
    calc (C_free.size : ℝ) * (1 / (s : ℝ) ^ 2) ≤ (s : ℝ) * (1 / (s : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCsz) (by positivity)
      _ = 1 / (s : ℝ) := by field_simp [hs_pos.ne']
  have htop_le : (1 / 2 : ℝ) ^ 4 + (C_free.size : ℝ) * max (1 / (s : ℝ) ^ 2) ((1 / 2 : ℝ) ^ ℓ_in) ≤
    1 / 10 := by
    have h1s_le : 1 / (s : ℝ) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) hs_ge120)
    have _h16 : (1 / 2 : ℝ) ^ 4 = 1 / 16 := by norm_num
    linarith
  have hmin_le : (min (twoSidedProbDegree (1 / 10) (1 / (s : ℝ)) (Cslib.majority ℓ))
      (twoSidedProbDegree (1 / (s : ℝ)) (1 / 10) (Cslib.majority ℓ)) : ℝ) ≤ (P.degree : ℝ) := by
    rw [hCf_ev] at hP_app; rcases hP_app with hPl | hPr
    · exact le_trans (min_le_right _ _)
        (Nat.cast_le.mpr (twoSidedProbDegree_le_of_approximates le_rfl
          ⟨hPl.1, fun y hy ↦ (hPl.2.1 y hy).trans herr_in,
            fun y hy ↦ (hPl.2.2 y hy).trans htop_le⟩))
    · exact le_trans (min_le_left _ _)
        (Nat.cast_le.mpr (twoSidedProbDegree_le_of_approximates le_rfl
          ⟨hPr.1, fun y hy ↦ (hPr.2.1 y hy).trans htop_le,
            fun y hy ↦ (hPr.2.2 y hy).trans herr_in⟩))
  have hP_deg_r : (P.degree : ℝ) ≤ 40 * (3 : ℝ) ^ (d - 2) * (Real.logb 2 (s : ℝ)) ^ (d - 2) := by
    have hD₀_le : (D₀ : ℝ) ≤ 10 * Real.logb 2 (s : ℝ) := Nat.floor_le (by positivity)
    have hℓ_in_le : (ℓ_in : ℝ) ≤ 3 * Real.logb 2 (s : ℝ) := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.logb 2 (s : ℝ) by positivity); linarith
    have hP_r : (P.degree : ℝ) ≤ 4 * (ℓ_in : ℝ) ^ (d - 2 - 1) * (D₀ : ℝ) := by exact_mod_cast hP_deg
    have h1 : (ℓ_in : ℝ) ^ (d - 2 - 1) ≤ (3 * Real.logb 2 (s : ℝ)) ^ (d - 2 - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_in_le _
    calc (P.degree : ℝ)
        ≤ 4 * (ℓ_in : ℝ) ^ (d - 2 - 1) * (D₀ : ℝ) := hP_r
      _ ≤ 4 * (3 * Real.logb 2 (s : ℝ)) ^ (d - 2 - 1) * (10 * Real.logb 2 (s : ℝ)) := by gcongr
      _ = 40 * (3 : ℝ) ^ (d - 2 - 1) * ((Real.logb 2 (s : ℝ)) ^ (d - 2 -
        1) * Real.logb 2 (s : ℝ)) := by
          rw [mul_pow]; ring
      _ ≤ 40 * (3 : ℝ) ^ (d - 2) * (Real.logb 2 (s : ℝ)) ^ (d - 2) := by
          have hpow3 : (3 : ℝ) ^ (d - 2 - 1) ≤ (3 : ℝ) ^ (d - 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hpowL : (Real.logb 2 (s : ℝ)) ^ (d - 2 - 1) * Real.logb 2 (s : ℝ) =
              (Real.logb 2 (s : ℝ)) ^ (d - 2) := by rw [← pow_succ]; congr 1; omega
          rw [hpowL]; gcongr
  have hα_nn : 0 ≤ α := by
    by_contra! hlt
    have hle : (α / 501) * (n : ℝ) / Real.logb 2 (s : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) hlogs_pos.le
    linarith
  have hlog_s_lt : Real.logb 2 (s : ℝ) < α * (ℓ : ℝ) := by
    have h1 : (α / 501) * (n : ℝ) / Real.logb 2 (s : ℝ) =
        α * ((n : ℝ) / (501 * Real.logb 2 (s : ℝ))) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hℓ_ge hα_nn]
  have hε_lo : 1 / (2 : ℝ) ^ (α * (ℓ : ℝ)) < 1 / (s : ℝ) := by
    have hlt : (s : ℝ) < (2 : ℝ) ^ (α * (ℓ : ℝ)) := by
      rw [← Real.logb_lt_iff_lt_rpow (by norm_num) hs_pos]; exact hlog_s_lt
    exact one_div_lt_one_div_of_lt hs_pos hlt
  have h16 := hlem16 (by exact_mod_cast hN1_le.trans hℓ_ge) hε_lo
    (by rw [one_div_lt hs_pos hβ]; exact hβ_s)
  rw [one_div_one_div] at h16
  have h_sq : (c₁ * Real.sqrt ((ℓ : ℝ) * Real.logb 2 (s : ℝ))) ^ 2 ≤
      (40 * (3 : ℝ) ^ (d - 2) * (Real.logb 2 (s : ℝ)) ^ (d - 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (h16.trans (hmin_le.trans hP_deg_r)) 2
  have h_lhs_ge : c₁ ^ 2 / 501 * (n : ℝ) ≤
    (c₁ * Real.sqrt ((ℓ : ℝ) * Real.logb 2 (s : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlogs_pos.le)]
    calc c₁ ^ 2 / 501 * (n : ℝ) =
      c₁ ^ 2 * ((n : ℝ) / (501 * Real.logb 2 (s : ℝ)) * Real.logb 2 (s : ℝ)) := by
          field_simp [hlogs_pos.ne']
      _ ≤ c₁ ^ 2 * ((ℓ : ℝ) * Real.logb 2 (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓ_ge hlogs_pos.le) (sq_nonneg _)
  linarith

/-- **Theorem 2 (Oliveira–Santhanam–Srinivasan 2019).** For every `d ≥ 3`, there exist
`c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, every `AC⁰[⊕]` circuit of depth at most `d`
computing `Majority_n` has size at least `exp(c * n^(1 / (2d - 4)))`. -/
theorem theorem2 {d : ℕ} (hd : 3 ≤ d) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ {n : ℕ}, N₀ ≤ n →
      ∀ C : AC0ParityCircuit n, C.altDepth ≤ d →
      (∀ x : BitString n, C.eval x = Cslib.majority n x) →
      Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ) - 4))) ≤ (C.size : ℝ) := by
  obtain ⟨α, β, c₁, N₁, hα, hβ, hc₁, hlem16⟩ := lemma16
  obtain ⟨N₂, hlem24⟩ := lemma24
  let M : ℕ := 2 * d - 4
  have hM_ge2 : 2 ≤ M := by omega
  have hM_r : (M : ℝ) = 2 * (d : ℝ) - 4 := by
    have hr : ((2 * d - 4 : ℕ) : ℝ) + 4 = 2 * (d : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 4 ≤ 2 * d)
    linarith
  let p_exp : ℝ := 1 / (M : ℝ); have hp_pos : 0 < p_exp := by positivity
  let γ : ℝ := min (α / 2000) (Real.sqrt (α / 501) / 2); have hγ_pos : 0 < γ :=
    lt_min (by positivity) (by positivity)
  let A : ℝ := c₁ ^ 2 / (501 * (40 * (3 : ℝ) ^ (d - 2)) ^ 2)
  have _hA_pos : 0 < A := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := min (γ * Real.log 2) (Real.log 2 * (A / 2) ^ p_exp)
  have hc_pos : 0 < c :=
    lt_min (mul_pos hγ_pos hlog2_pos) (mul_pos hlog2_pos (Real.rpow_pos_of_pos (by positivity) _))
  let Texp : ℕ := (Nat.ceil ((Nat.factorial (2 * M + 1) : ℝ) / c ^ (2 * M + 1)) + 1) ^ M
  let Tβ : ℕ := Nat.ceil (1 / β) + 16
  let Tγ₁ : ℕ := Nat.ceil ((1002 * (500 * γ)) ^ 2) + 1
  let Tγ₂ : ℕ := Nat.ceil (((N₁ : ℝ) * (501 * γ)) ^ 2) + 1
  let N₀ : ℕ := max (max (max N₁ N₂) (max (2 ^ 60) Texp)) (max Tβ (max Tγ₁ Tγ₂))
  refine ⟨c, N₀, hc_pos, ?_⟩; intro n hn C hdepth heval
  have hn2 : N₂ ≤ n :=
    le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right le_rfl))) hn
  have hn60 : 2 ^ 60 ≤ n :=
    le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_left le_rfl))) hn
  have hnexp : Texp ≤ n :=
    le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right le_rfl))) hn
  have hnβ : Tβ ≤ n := le_trans (le_max_of_le_right (le_max_of_le_left le_rfl)) hn
  have hnγ₁ : Tγ₁ ≤ n :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))) hn
  have hnγ₂ : Tγ₂ ≤ n :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right le_rfl))) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have : 2 ^ 60 ≤ n := hn60; exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by have : 2 ^ 60 ≤ n := hn60; exact_mod_cast (by omega : 1 ≤ n)
  have hsq_lt_exp : (n : ℝ) ^ 2 < Real.exp (c * (n : ℝ) ^ p_exp) := by
    let Kexp := Nat.ceil ((Nat.factorial (2 * M + 1) : ℝ) / c ^ (2 * M + 1)) + 1
    have hK_gt : (Nat.factorial (2 * M + 1) : ℝ) / c ^ (2 * M + 1) < (Kexp : ℝ) := by
      have hceil := Nat.le_ceil ((Nat.factorial (2 * M + 1) : ℝ) / c ^ (2 * M + 1))
      have h1 : ((Nat.ceil ((Nat.factorial (2 * M + 1) : ℝ) / c ^ (2 * M +
        1)) : ℕ) : ℝ) < (Kexp : ℝ) := by
        exact_mod_cast Nat.lt_succ_self _
      linarith
    have hK_lt : (Nat.factorial (2 * M + 1) : ℝ) / c ^ (2 * M + 1) < (n : ℝ) ^ p_exp := by
      have h1 : (Kexp : ℝ) = ((Kexp : ℝ) ^ M) ^ p_exp := by
        rw [← Real.rpow_natCast (Kexp : ℝ) M, ← Real.rpow_mul (Nat.cast_nonneg _),
          show (M : ℝ) * p_exp = 1 by dsimp only [p_exp]; field_simp, Real.rpow_one]
      exact hK_gt.trans_le
        (h1 ▸ Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnexp) hp_pos.le)
    have hsum := Real.sum_le_exp_of_nonneg
      (show 0 ≤ c * (n : ℝ) ^ p_exp by positivity) (2 * M + 2)
    have hterm_le :=
      (Finset.single_le_sum (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr (show 2 * M + 1 < 2 * M + 2 by omega))).trans hsum
    have hpow_np : ((n : ℝ) ^ p_exp) ^ (2 * M) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ p_exp) (2 * M), ← Real.rpow_mul hn_pos.le,
        show p_exp * ((2 * M : ℕ) : ℝ) =
          2 by dsimp only [p_exp]; push_cast; field_simp, Real.rpow_two]
    have hc_mul : (Nat.factorial (2 * M + 1) : ℝ) < c ^ (2 * M + 1) * (n : ℝ) ^ p_exp := by
      rw [div_lt_iff₀ (pow_pos hc_pos _), mul_comm ((n : ℝ) ^ p_exp)] at hK_lt; exact hK_lt
    have hlt_term : (n : ℝ) ^ 2 < (c * (n : ℝ) ^ p_exp) ^ (2 * M + 1) / (Nat.factorial (2 * M +
      1) : ℝ) := by
      rw [lt_div_iff₀ (by positivity)]
      calc (n : ℝ) ^ 2 * (Nat.factorial (2 * M + 1) : ℝ)
          = ((n : ℝ) ^ p_exp) ^ (2 * M) * (Nat.factorial (2 * M + 1) : ℝ) := by rw [hpow_np]
        _ < ((n : ℝ) ^ p_exp) ^ (2 * M) * (c ^ (2 * M + 1) * (n : ℝ) ^ p_exp) :=
            mul_lt_mul_of_pos_left hc_mul (by positivity)
        _ = (c * (n : ℝ) ^ p_exp) ^ (2 * M + 1) := by rw [mul_pow, pow_succ]; ring
    exact hlt_term.trans_le hterm_le
  by_contra! hC_lt
  have hC_lt' : (C.size : ℝ) < Real.exp (c * (n : ℝ) ^ p_exp) := by
    rwa [show p_exp = 1 / (2 * (d : ℝ) - 4) by dsimp only [p_exp]; rw [hM_r]]
  let s : ℕ := max C.size (n ^ 2); have hns : n ^ 2 ≤ s :=
    le_max_right _ _; have hCsz : C.size ≤ s := le_max_left _ _
  have hs_ge120 : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast le_trans (by calc (2 : ℕ) ^ 120 = (2 ^ 60) ^ 2 := by norm_num
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn60 2) hns
  obtain ⟨hs_pos, _hlogs_ge, hlogs_pos⟩ := logb_ge_120_of_ge_pow120_slb hs_ge120
  have hs_lt_exp : (s : ℝ) < Real.exp (c * (n : ℝ) ^ p_exp) := by
    rcases le_total C.size (n ^ 2) with hle | hle
    · rw [show s = n ^ 2 from max_eq_right hle]; push_cast; exact hsq_lt_exp
    · rw [show s = C.size from max_eq_left hle]; exact hC_lt'
  have hlogs_lt_γ : Real.logb 2 (s : ℝ) < γ * Real.sqrt (n : ℝ) := by
    have hp_le_half : p_exp ≤ 1 / 2 := by
      dsimp only [p_exp]; rw [one_div_le (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
      linarith
    have hnp_le_sqrt : (n : ℝ) ^ p_exp ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hp_le_half
    have hlog_s : Real.log (s : ℝ) < c * (n : ℝ) ^ p_exp :=
      Real.log_lt_iff_lt_exp hs_pos |>.mpr hs_lt_exp
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    calc Real.log (s : ℝ) < c * (n : ℝ) ^ p_exp := hlog_s
      _ ≤ (γ * Real.log 2) * Real.sqrt (n : ℝ) :=
        mul_le_mul (min_le_left _ _) hnp_le_sqrt (by positivity) (by positivity)
      _ = γ * Real.sqrt (n : ℝ) * Real.log 2 := by ring
  have hlogs_lt_sq : Real.logb 2 (s : ℝ) < (α / 501) * (n : ℝ) / Real.logb 2 (s : ℝ) := by
    have h1 : (Real.logb 2 (s : ℝ)) ^ 2 < (γ * Real.sqrt (n : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlogs_lt_γ hlogs_pos.le (by norm_num)
    have h2 : (γ * Real.sqrt (n : ℝ)) ^ 2 ≤ (α / 501) * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hsq : γ ^ 2 ≤ α / 501 := by
        calc γ ^ 2 ≤ (Real.sqrt (α / 501) / 2) ^ 2 :=
          pow_le_pow_left₀ hγ_pos.le (min_le_right _ _) 2
          _ = (α / 501) / 4 := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
          _ ≤ α / 501 := div_le_self (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right hsq hn_pos.le
    rw [lt_div_iff₀ hlogs_pos]; nlinarith
  have h1002 : 1002 ≤ (n : ℝ) / (500 * Real.logb 2 (s : ℝ)) := by
    have h_r : (1002 * (500 * γ)) ^ 2 ≤ (n : ℝ) := by
      have h1 : ((Nat.ceil ((1002 * (500 * γ)) ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hnγ₁
      push_cast at h1; linarith [Nat.le_ceil ((1002 * (500 * γ)) ^ 2)]
    have hsqrt_le : 1002 * (500 * γ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1002 * (500 * γ))]; exact Real.sqrt_le_sqrt h_r
    rw [le_div_iff₀ (by positivity)]
    have hmul : 1002 * (500 * Real.logb 2 (s : ℝ)) ≤ 1002 * (500 * (γ * Real.sqrt (n : ℝ))) := by
      nlinarith [hlogs_lt_γ]
    calc 1002 * (500 * Real.logb 2 (s : ℝ)) ≤ 1002 * (500 * (γ * Real.sqrt (n : ℝ))) := hmul
      _ = (1002 * (500 * γ)) * Real.sqrt (n : ℝ) := by ring
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) / (501 * Real.logb 2 (s : ℝ)) := by
    have h_r : ((N₁ : ℝ) * (501 * γ)) ^ 2 ≤ (n : ℝ) := by
      have h1 : ((Nat.ceil (((N₁ : ℝ) * (501 * γ)) ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hnγ₂
      push_cast at h1; linarith [Nat.le_ceil (((N₁ : ℝ) * (501 * γ)) ^ 2)]
    have hsqrt_le : (N₁ : ℝ) * (501 * γ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (N₁ : ℝ) * (501 * γ))]; exact Real.sqrt_le_sqrt h_r
    rw [le_div_iff₀ (by positivity)]
    calc (N₁ : ℝ) * (501 * Real.logb 2 (s : ℝ)) ≤ (N₁ : ℝ) * (501 * (γ * Real.sqrt (n : ℝ))) := by
          nlinarith [hlogs_lt_γ]
      _ = ((N₁ : ℝ) * (501 * γ)) * Real.sqrt (n : ℝ) := by ring
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hβ_s : 1 / β < (s : ℝ) := by
    have h1 : (Nat.ceil (1 / β) : ℝ) + 16 ≤ (n : ℝ) := by exact_mod_cast hnβ
    have hn_le_s : (n : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast le_trans (Nat.le_mul_self n) (by simpa [sq] using hns)
    linarith [Nat.le_ceil (1 / β)]
  have hA_bound : (40 * (3 : ℝ) ^ (d - 2) * (Real.logb 2 (s : ℝ)) ^ (d -
    2)) ^ 2 < c₁ ^ 2 / 501 * (n : ℝ) := by
    have hlog_s_le : Real.logb 2 (s : ℝ) ≤ (A / 2) ^ p_exp * (n : ℝ) ^ p_exp := by
      have hlog_s : Real.log (s : ℝ) < c * (n : ℝ) ^ p_exp :=
        Real.log_lt_iff_lt_exp hs_pos |>.mpr hs_lt_exp
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      calc Real.log (s : ℝ) ≤ c * (n : ℝ) ^ p_exp := hlog_s.le
        _ ≤ (Real.log 2 * (A / 2) ^ p_exp) * (n : ℝ) ^ p_exp :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (A / 2) ^ p_exp * (n : ℝ) ^ p_exp * Real.log 2 := by ring
    have hpow_M : (Real.logb 2 (s : ℝ)) ^ M ≤ (A / 2) * (n : ℝ) := by
      have h1 : (Real.logb 2 (s : ℝ)) ^ M ≤ ((A / 2) ^ p_exp * (n : ℝ) ^ p_exp) ^ M :=
        pow_le_pow_left₀ hlogs_pos.le hlog_s_le M
      have h2 : ((A / 2) ^ p_exp * (n : ℝ) ^ p_exp) ^ M = (A / 2) * (n : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((A / 2) ^ p_exp) M, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((n : ℝ) ^ p_exp) M, ← Real.rpow_mul hn_pos.le,
          show p_exp * (M : ℝ) = 1 by dsimp only [p_exp]; field_simp, Real.rpow_one, Real.rpow_one]
      exact h1.trans_eq h2
    have h_lhs_eq : (40 * (3 : ℝ) ^ (d - 2) * (Real.logb 2 (s : ℝ)) ^ (d - 2)) ^ 2 =
        (40 * (3 : ℝ) ^ (d - 2)) ^ 2 * (Real.logb 2 (s : ℝ)) ^ M := by
      have : M = 2 * (d - 2) := by omega
      rw [this, mul_pow, ← pow_mul, mul_comm (d - 2) 2]
    rw [h_lhs_eq]
    have hA_eq : (40 * (3 : ℝ) ^ (d - 2)) ^ 2 * (A / 2) = c₁ ^ 2 / 501 / 2 := by
      dsimp only [A]; field_simp
    have hpos_m : 0 < c₁ ^ 2 / 501 * (n : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow_M (by positivity : 0 ≤ (40 * (3 : ℝ) ^ (d - 2)) ^ 2)]
  obtain ⟨ℓ, hℓ_ge, _, _, ρ, hρ_mem, hρ_good⟩ :=
    theorem2_exists_good_bal hn2 hns C hCsz hs_ge120 h1002 hlem24
  exact theorem2_contradiction hd hβ hc₁ hℓ_ge
    (fun {m} hm {ε} h1 h2 ↦ hlem16 hm h1 h2)
    C hdepth heval hCsz hs_ge120 hN1_le hβ_s hlogs_lt_sq hA_bound hρ_mem hρ_good

/-- **Theorem 21.** Depth-3 `AC⁰[⊕]` circuits computing `Majority_n` require size `exp(c * √n)`
for some `c > 0` and all sufficiently large `n`. -/
theorem theorem21 :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ {n : ℕ}, N₀ ≤ n →
      ∀ C : AC0ParityCircuit n, C.altDepth ≤ 3 →
      (∀ x : BitString n, C.eval x = Cslib.majority n x) →
      Real.exp (c * Real.sqrt (n : ℝ)) ≤ (C.size : ℝ) := by
  obtain ⟨c, N₀, hc, hthm2⟩ := theorem2 (d := 3) (by omega)
  refine ⟨c, N₀, hc, fun {n} hn C hdep hev ↦ ?_⟩
  have hexp : (1 : ℝ) / (2 * ((3 : ℕ) : ℝ) - 4) = 1 / 2 := by norm_num
  have h := hthm2 hn C hdep hev
  rwa [hexp, ← Real.sqrt_eq_rpow] at h

end Papers.lipics_ccc_2019_23
