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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combinatorial Coin-Problem Upper Bound and Boppana Depth-3 Majority

This module proves the deterministic constant-depth $\mathrm{AC}^0$ upper bound for the Coin
Problem (`PromiseThreshold`) via layered random AND/OR amplification and derandomization by the
union bound, as well as Boppana's depth-3 $\mathrm{AC}^0$ upper bound for Majority.

## Main results

* `coinProblem_upperBound`: depth-`d'` (`d' ≥ 3`) `AC0ParityCircuit m` solving
  `PromiseThreshold m a b` for `a ≤ m/2 - δ m`, `b ≥ m/2 + δ m` in size
  $\exp(O_{d'}(\log_2(m+2) + (\log_2(m+2)/\delta)^{1/(d'-2)}))$.
* `boppana_depth3_majority_upper`: depth-3 `AC0ParityCircuit n` computing `Cslib.majority n` in
  size $\exp(O(\sqrt{n} \log_2 n))$.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset
open Cslib (BitString BooleanFunction)
open Cslib.BitString (weight)

/-! ### Elementary real and counting helpers -/

private lemma one_sub_le_one_add_mul_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ≤ (1 + x) * Real.exp (-x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp (-x) ≤ (1 + x) * Real.exp (-x) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  exact h1.trans h2

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
    have hpow : (1 + x) ^ 2 ≤ (Real.exp x) ^ 2 := by nlinarith
    rw [sq (Real.exp x), ← Real.exp_add, ← two_mul] at hpow
    exact hpow
  have hpoly : 1 ≤ (1 + x) ^ 2 * (1 - x) := by
    have hrem : 0 ≤ x * (1 - x - x ^ 2) := mul_nonneg hx0 (by nlinarith)
    linarith
  have hmul : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    hpoly.trans (mul_le_mul_of_nonneg_right hsq (by linarith))
  have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-2 * x)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul2
  simpa using hmul2

private lemma half_mul_le_one_sub_exp_neg_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpoly : 1 ≤ (1 - x / 2) * (1 + x) := by
    have hrem : 0 ≤ x * (1 - x) / 2 := by nlinarith
    linarith
  have hmul : 1 ≤ (1 - x / 2) * Real.exp x :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-x)).le
  rw [one_mul, mul_assoc, ← Real.exp_add] at hmul2
  simp only [add_neg_cancel, Real.exp_zero, mul_one] at hmul2
  linarith

private lemma half_le_one_sub_exp_neg_of_one_le {x : ℝ} (hx1 : 1 ≤ x) :
    (1 : ℝ) / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : (1 : ℝ) / 2 ≤ 1 - Real.exp (-1) :=
    half_mul_le_one_sub_exp_neg_of_le_one zero_le_one le_rfl
  have h2 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (w : ℕ) :
    1 - (w : ℝ) * x ≤ (1 - x) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, Nat.cast_succ]
    by_cases hneg : 1 - (w : ℝ) * x < 0
    · have hpow : 0 ≤ (1 - x) ^ w * (1 - x) :=
        mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
      linarith
    · push Not at hneg
      have hmul : (1 - (w : ℝ) * x) * (1 - x) ≤ (1 - x) ^ w * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hsq : 0 ≤ (w : ℝ) * x ^ 2 := by positivity
      linarith

private lemma exp_neg_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (w : ℕ) :
    (1 - x) ^ w ≤ Real.exp (-x * w) := by
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ w ≤ (Real.exp (-x)) ^ w := pow_le_pow_left₀ h1 h2 w
    _ = Real.exp ((w : ℝ) * (-x)) := (Real.exp_nat_mul (-x) w).symm
    _ = Real.exp (-x * w) := by ring_nf

private lemma card_pi_bool_filter {Ω : Type*} [Fintype Ω] (w : ℕ) (P : Ω → Bool) :
    (#(univ.filter fun ω : Fin w → Ω ↦ ∀ t : Fin w, P (ω t) = true) : ℝ) /
        (Fintype.card (Fin w → Ω) : ℝ) =
      ((#(univ.filter fun a : Ω ↦ P a = true) : ℝ) / (Fintype.card Ω : ℝ)) ^ w := by
  classical
  let S : Finset Ω := univ.filter fun a : Ω ↦ P a = true
  have heq : (univ.filter fun ω : Fin w → Ω ↦ ∀ t : Fin w, P (ω t) = true) =
      Fintype.piFinset (fun _ : Fin w ↦ S) := by
    ext ω; simp [S, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, div_pow]

/-! ### Layered random AND/OR circuit family for the Coin Problem -/

private def coinSpace (m : ℕ) (w : ℕ → ℕ) : ℕ → Type
  | 0 => Fin m
  | j + 1 => Fin (w (j + 1)) → coinSpace m w j

private noncomputable instance instFintypeCoinSpace (m : ℕ) (w : ℕ → ℕ) :
    ∀ j : ℕ, Fintype (coinSpace m w j)
  | 0 => inferInstanceAs (Fintype (Fin m))
  | j + 1 => by
    let := instFintypeCoinSpace m w j
    exact inferInstanceAs (Fintype (Fin (w (j + 1)) → coinSpace m w j))

private lemma nonempty_coinSpace (m : ℕ) (hm : 1 ≤ m) (w : ℕ → ℕ) :
    ∀ j : ℕ, Nonempty (coinSpace m w j)
  | 0 => ⟨⟨0, hm⟩⟩
  | j + 1 => by
    have := nonempty_coinSpace m hm w j
    exact ⟨fun _ ↦ Classical.arbitrary (coinSpace m w j)⟩

private noncomputable def coinCircuit (m : ℕ) (w : ℕ → ℕ) :
    ∀ j : ℕ, coinSpace m w j → AC0ParityCircuit m
  | 0, i => varCircuit i
  | j + 1, ω =>
    if (j + 1) % 2 = 1 then bigAndCircuit (fun t ↦ coinCircuit m w j (ω t))
    else bigOrCircuit (fun t ↦ coinCircuit m w j (ω t))

private lemma coinCircuit_altDepth_le (m : ℕ) (w : ℕ → ℕ) :
    ∀ (j : ℕ) (ω : coinSpace m w j), (coinCircuit m w j ω).altDepth ≤ j
  | 0, i => le_of_eq (varCircuit_altDepth (n := m) i)
  | j + 1, ω => by
    dsimp only [coinCircuit]
    split_ifs
    · refine (bigAndCircuit_altDepth_le _).trans ?_
      have hsup : univ.sup (fun t : Fin (w (j + 1)) ↦ (coinCircuit m w j (ω t)).altDepth) ≤ j :=
        Finset.sup_le fun t _ ↦ coinCircuit_altDepth_le m w j (ω t)
      omega
    · refine (bigOrCircuit_altDepth_le _).trans ?_
      have hsup : univ.sup (fun t : Fin (w (j + 1)) ↦ (coinCircuit m w j (ω t)).altDepth) ≤ j :=
        Finset.sup_le fun t _ ↦ coinCircuit_altDepth_le m w j (ω t)
      omega

private def coinSizeBound (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => w (j + 1) * coinSizeBound w j + 1

private lemma coinCircuit_size_le (m : ℕ) (w : ℕ → ℕ) :
    ∀ (j : ℕ) (ω : coinSpace m w j), (coinCircuit m w j ω).size ≤ coinSizeBound w j
  | 0, i => le_of_eq (varCircuit_size (n := m) i)
  | j + 1, ω => by
    dsimp only [coinCircuit, coinSizeBound]
    split_ifs
    · rw [bigAndCircuit_size]
      have hsum : ∑ t : Fin (w (j + 1)), (coinCircuit m w j (ω t)).size ≤
          w (j + 1) * coinSizeBound w j :=
        (Finset.sum_le_sum fun t _ ↦ coinCircuit_size_le m w j (ω t)).trans_eq (by simp)
      omega
    · rw [bigOrCircuit_size]
      have hsum : ∑ t : Fin (w (j + 1)), (coinCircuit m w j (ω t)).size ≤
          w (j + 1) * coinSizeBound w j :=
        (Finset.sum_le_sum fun t _ ↦ coinCircuit_size_le m w j (ω t)).trans_eq (by simp)
      omega

private noncomputable def coinAcceptProb (m : ℕ) (w : ℕ → ℕ) (j : ℕ) (x : BitString m) : ℝ :=
  (#(univ.filter fun ω : coinSpace m w j ↦ (coinCircuit m w j ω).eval x = true) : ℝ) /
    (Fintype.card (coinSpace m w j) : ℝ)

private lemma coinAcceptProb_zero (m : ℕ) (w : ℕ → ℕ) (x : BitString m) :
    coinAcceptProb m w 0 x = (weight x : ℝ) / (m : ℝ) := by
  unfold coinAcceptProb
  have h1 : #(univ.filter fun ω : coinSpace m w 0 ↦ (coinCircuit m w 0 ω).eval x = true) =
      weight x := by
    rw [Cslib.BitString.weight]
    change #(univ.filter fun ω : Fin m ↦ (coinCircuit m w 0 ω).eval x = true) =
      #(univ.filter fun i : Fin m ↦ x i = true)
    congr 1
    ext ω
    simp [coinCircuit, varCircuit_eval]
  have h2 : Fintype.card (coinSpace m w 0) = m := Fintype.card_fin m
  rw [h1, h2]

private lemma coinAcceptProb_succ_odd (m : ℕ) (w : ℕ → ℕ) {j : ℕ} (hodd : (j + 1) % 2 = 1)
    (x : BitString m) :
    coinAcceptProb m w (j + 1) x = (coinAcceptProb m w j x) ^ (w (j + 1)) := by
  unfold coinAcceptProb
  have hev : ∀ ω : coinSpace m w (j + 1),
      ((coinCircuit m w (j + 1) ω).eval x = true) ↔
        ∀ t : Fin (w (j + 1)), (coinCircuit m w j (ω t)).eval x = true := by
    intro ω; dsimp only [coinCircuit]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), bigAndCircuit_eval, decide_eq_true_eq]
  have hcard : #(univ.filter fun ω : coinSpace m w (j + 1) ↦
      (coinCircuit m w (j + 1) ω).eval x = true) =
      #(univ.filter fun ω : Fin (w (j + 1)) → coinSpace m w j ↦
        ∀ t : Fin (w (j + 1)), (coinCircuit m w j (ω t)).eval x = true) := by
    refine Finset.card_bij (fun ω _ ↦ ω) (fun ω hω ↦ ?_) (fun _ _ _ _ h ↦ h) (fun ω hω ↦ ?_)
    · have hmem : (coinCircuit m w (j + 1) ω).eval x = true := (mem_filter.mp hω).2
      have hres : (ω : Fin (w (j + 1)) → coinSpace m w j) ∈
          univ.filter fun ω : Fin (w (j + 1)) → coinSpace m w j ↦
            ∀ t : Fin (w (j + 1)), (coinCircuit m w j (ω t)).eval x = true :=
        mem_filter.mpr ⟨mem_univ _, (hev ω).mp hmem⟩
      exact hres
    · have hmem : ∀ t : Fin (w (j + 1)), (coinCircuit m w j (ω t)).eval x = true :=
        (mem_filter.mp hω).2
      have hres : (ω : coinSpace m w (j + 1)) ∈
          univ.filter fun ω : coinSpace m w (j + 1) ↦
            (coinCircuit m w (j + 1) ω).eval x = true :=
        mem_filter.mpr ⟨mem_univ _, (hev ω).mpr hmem⟩
      exact ⟨ω, hres, rfl⟩
  rw [hcard]
  exact card_pi_bool_filter (w (j + 1)) (fun a ↦ (coinCircuit m w j a).eval x)

private lemma one_sub_card_filter_div {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Bool) :
    1 - (#(univ.filter fun a : Ω ↦ P a = true) : ℝ) / (Fintype.card Ω : ℝ) =
      (#(univ.filter fun a : Ω ↦ (!P a) = true) : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  have hdisj : Disjoint (univ.filter fun a : Ω ↦ P a = true)
      (univ.filter fun a : Ω ↦ (!P a) = true) := by
    rw [Finset.disjoint_filter]; intro a _ h1 h2; simp [h1] at h2
  have hsum : #(univ.filter fun a : Ω ↦ P a = true) +
      #(univ.filter fun a : Ω ↦ (!P a) = true) = Fintype.card Ω := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : (univ.filter fun a : Ω ↦ P a = true) ∪
        (univ.filter fun a : Ω ↦ (!P a) = true) = univ := by
      rw [Finset.eq_univ_iff_forall]; intro a; cases P a <;> simp
    rw [hu, card_univ]
  have _hposR : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hsumR : (#(univ.filter fun a : Ω ↦ P a = true) : ℝ) +
      (#(univ.filter fun a : Ω ↦ (!P a) = true) : ℝ) = Fintype.card Ω := by
    exact_mod_cast hsum
  field_simp; linarith

private lemma coinAcceptProb_succ_even (m : ℕ) (hm : 1 ≤ m) (w : ℕ → ℕ) {j : ℕ}
    (heven : (j + 1) % 2 = 0) (x : BitString m) :
    1 - coinAcceptProb m w (j + 1) x = (1 - coinAcceptProb m w j x) ^ (w (j + 1)) := by
  have := nonempty_coinSpace m hm w j
  have := nonempty_coinSpace m hm w (j + 1)
  unfold coinAcceptProb
  rw [one_sub_card_filter_div, one_sub_card_filter_div]
  have hne_odd : (j + 1) % 2 ≠ 1 := by omega
  have hev : ∀ ω : coinSpace m w (j + 1),
      ((!(coinCircuit m w (j + 1) ω).eval x) = true) ↔
        ∀ t : Fin (w (j + 1)), (!(coinCircuit m w j (ω t)).eval x) = true := by
    intro ω; dsimp only [coinCircuit]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_odd), Bool.not_eq_true',
      bigOrCircuit_eval, decide_eq_false_iff_not]
    push Not
    exact ⟨fun h t ↦ by simp [h t], fun h t ↦ by have := h t; simp_all⟩
  have hcard : #(univ.filter fun ω : coinSpace m w (j + 1) ↦
      (!(coinCircuit m w (j + 1) ω).eval x) = true) =
      #(univ.filter fun ω : Fin (w (j + 1)) → coinSpace m w j ↦
        ∀ t : Fin (w (j + 1)), (!(coinCircuit m w j (ω t)).eval x) = true) := by
    refine Finset.card_bij (fun ω _ ↦ ω) (fun ω hω ↦ ?_) (fun _ _ _ _ h ↦ h) (fun ω hω ↦ ?_)
    · have hmem : (!(coinCircuit m w (j + 1) ω).eval x) = true := (mem_filter.mp hω).2
      have hres : (ω : Fin (w (j + 1)) → coinSpace m w j) ∈
          univ.filter fun ω : Fin (w (j + 1)) → coinSpace m w j ↦
            ∀ t : Fin (w (j + 1)), (!(coinCircuit m w j (ω t)).eval x) = true :=
        mem_filter.mpr ⟨mem_univ _, (hev ω).mp hmem⟩
      exact hres
    · have hmem : ∀ t : Fin (w (j + 1)), (!(coinCircuit m w j (ω t)).eval x) = true :=
        (mem_filter.mp hω).2
      have hres : (ω : coinSpace m w (j + 1)) ∈
          univ.filter fun ω : coinSpace m w (j + 1) ↦
            (!(coinCircuit m w (j + 1) ω).eval x) = true :=
        mem_filter.mpr ⟨mem_univ _, (hev ω).mpr hmem⟩
      exact ⟨ω, hres, rfl⟩
  rw [hcard]
  exact card_pi_bool_filter (w (j + 1)) (fun a ↦ !(coinCircuit m w j a).eval x)

/-! ### Deterministic amplification sequence and parameters -/

private noncomputable def coinLayerState (k : ℕ) (δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1 / 2 - δ, 1 / 2 + δ)
  | j + 1 =>
    let prev := coinLayerState k δ j
    if (j + 1) % 2 = 1 then
      let w := if j = 0 then k else Nat.ceil ((k : ℝ) / (1 - prev.1))
      (prev.1 ^ w, prev.2 ^ w)
    else
      let w := Nat.ceil ((k : ℝ) / prev.2)
      (1 - (1 - prev.1) ^ w, 1 - (1 - prev.2) ^ w)

private noncomputable def coinLayerFanin (k : ℕ) (δ : ℝ) (j : ℕ) : ℕ :=
  if j = 0 then 0
  else
    let prev := coinLayerState k δ (j - 1)
    if j % 2 = 1 then
      if j = 1 then k else Nat.ceil ((k : ℝ) / (1 - prev.1))
    else
      Nat.ceil ((k : ℝ) / prev.2)

private lemma coinLayerFanin_one (k : ℕ) (δ : ℝ) : coinLayerFanin k δ 1 = k := by
  simp [coinLayerFanin]

private lemma coinLayerFanin_succ_odd (k : ℕ) (δ : ℝ) {j : ℕ} (hj : j ≠ 0)
    (hodd : (j + 1) % 2 = 1) :
    coinLayerFanin k δ (j + 1) = Nat.ceil ((k : ℝ) / (1 - (coinLayerState k δ j).1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  simp [coinLayerFanin, hodd]

private lemma coinLayerFanin_succ_even (k : ℕ) (δ : ℝ) {j : ℕ} (heven : (j + 1) % 2 = 0) :
    coinLayerFanin k δ (j + 1) = Nat.ceil ((k : ℝ) / (coinLayerState k δ j).2) := by
  have hne : (j + 1) % 2 ≠ 1 := by omega
  simp [coinLayerFanin, hne]

private lemma coinLayerState_succ_odd (k : ℕ) (δ : ℝ) {j : ℕ} (hodd : (j + 1) % 2 = 1) :
    coinLayerState k δ (j + 1) =
      ((coinLayerState k δ j).1 ^ coinLayerFanin k δ (j + 1),
       (coinLayerState k δ j).2 ^ coinLayerFanin k δ (j + 1)) := by
  rw [coinLayerState, ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coinLayerFanin_one]
  · rw [coinLayerFanin_succ_odd k δ hj hodd]; simp [hj]

private lemma coinLayerState_succ_even (k : ℕ) (δ : ℝ) {j : ℕ} (heven : (j + 1) % 2 = 0) :
    coinLayerState k δ (j + 1) =
      (1 - (1 - (coinLayerState k δ j).1) ^ coinLayerFanin k δ (j + 1),
       1 - (1 - (coinLayerState k δ j).2) ^ coinLayerFanin k δ (j + 1)) := by
  have hne : (j + 1) % 2 ≠ 1 := by omega
  rw [coinLayerState, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    coinLayerFanin_succ_even k δ heven]

private lemma coinLayerStep_bounds {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (ha_half : a ≤ 1 / 2)
    (hb_low : Real.exp (-(2 * (k : ℝ) + 1)) ≤ b) :
    let w := Nat.ceil ((k : ℝ) / b)
    (1 - b) ^ w ≤ 1 / 2 ∧
    Real.exp (-(2 * (k : ℝ) + 1)) ≤ (1 - a) ^ w ∧
    w ≤ Nat.ceil ((k : ℝ) * Real.exp (2 * (k : ℝ) + 1)) := by
  intro w
  have hb_pos : 0 < b := lt_of_lt_of_le (Real.exp_pos _) hb_low
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1b_up : (1 - b) ^ w ≤ 1 / 2 := by
    have h1 : (1 - b) ^ w ≤ Real.exp (-b * w) := exp_neg_mul_le_one_sub_pow hb1 w
    have hkw : (k : ℝ) ≤ b * (w : ℝ) := (div_le_iff₀' hb_pos).mp (Nat.le_ceil _)
    have h2 : Real.exp (-b * w) ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(k : ℝ)) ≤ 1 / 2 := by linarith [half_le_one_sub_exp_neg_of_one_le hk1R]
    exact h1.trans (h2.trans h3)
  have h1a_low : Real.exp (-(2 * (k : ℝ) + 1)) ≤ (1 - a) ^ w := by
    have h1 : Real.exp (-2 * a) ≤ 1 - a := exp_neg_two_mul_le_one_sub ha0 ha_half
    have h2 : Real.exp (-2 * a * w) ≤ (1 - a) ^ w := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 w
      rw [← Real.exp_nat_mul] at hpow
      have heq : (w : ℝ) * (-2 * a) = -2 * a * w := by ring
      rwa [heq] at hpow
    have hw_le : (w : ℝ) ≤ (k : ℝ) / b + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have haw : a * (w : ℝ) ≤ (k : ℝ) + 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hw_le ha0
      have hab_div : a * ((k : ℝ) / b) ≤ k := by
        rw [mul_div_assoc', div_le_iff₀ hb_pos]
        calc a * (k : ℝ) ≤ b * (k : ℝ) := mul_le_mul_of_nonneg_right hab (by positivity)
          _ = (k : ℝ) * b := mul_comm _ _
      linarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans h2
  have hw_bd : w ≤ Nat.ceil ((k : ℝ) * Real.exp (2 * (k : ℝ) + 1)) := by
    apply Nat.ceil_mono; rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_le_iff_one_le_mul₀ hb_pos]
    have := mul_le_mul_of_nonneg_left hb_low (Real.exp_pos (2 * (k : ℝ) + 1)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  exact ⟨h1b_up, h1a_low, hw_bd⟩

private lemma coinLayerState_bounds {k : ℕ} (hk : 4 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∀ j : ℕ, 1 ≤ j →
      let u := (coinLayerState k δ j).1
      let v := (coinLayerState k δ j).2
      0 ≤ u ∧ u ≤ v ∧ v ≤ 1 ∧
      (j % 2 = 1 → u ≤ 1 / 2 ∧ Real.exp (-(2 * (k : ℝ) + 1)) ≤ v) ∧
      (j % 2 = 0 → 1 - v ≤ 1 / 2 ∧ Real.exp (-(2 * (k : ℝ) + 1)) ≤ 1 - u) ∧
      coinLayerFanin k δ j ≤ Nat.ceil ((k : ℝ) * Real.exp (2 * (k : ℝ) + 1)) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hjpos
    · rw [coinLayerState_succ_odd k δ (by decide), coinLayerFanin_one]
      dsimp only [coinLayerState]
      have hu0 : 0 ≤ 1 / 2 - δ := by linarith
      have huv : 1 / 2 - δ ≤ 1 / 2 + δ := by linarith
      have hu_half : (1 / 2 - δ) ^ k ≤ 1 / 2 :=
        (pow_le_pow_left₀ hu0 (by linarith) k).trans
          (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
      have hv_low : Real.exp (-(2 * (k : ℝ) + 1)) ≤ (1 / 2 + δ) ^ k := by
        have hhalf : Real.exp (-2) ≤ (1 / 2 : ℝ) := by
          have h1 := exp_neg_two_mul_le_one_sub (x := 1 / 2) (by norm_num) le_rfl
          have h2 : Real.exp (-2) ≤ Real.exp (-2 * (1 / 2)) := Real.exp_le_exp.mpr (by norm_num)
          linarith
        have hhalfk : (Real.exp (-2)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (Real.exp_pos _).le hhalf k
        rw [← Real.exp_nat_mul] at hhalfk
        exact (Real.exp_le_exp.mpr (by linarith)).trans
          (hhalfk.trans (pow_le_pow_left₀ (by norm_num) (by linarith) k))
      refine ⟨pow_nonneg hu0 k, pow_le_pow_left₀ hu0 huv k, pow_le_one₀ (by linarith) (by linarith),
        fun _ ↦ ⟨hu_half, hv_low⟩, fun h ↦ by omega, ?_⟩
      have hexp1 : (1 : ℝ) ≤ Real.exp (2 * (k : ℝ) + 1) := by
        rw [Real.one_le_exp_iff]; positivity
      have hk_le : (k : ℝ) ≤ (Nat.ceil ((k : ℝ) * Real.exp (2 * (k : ℝ) + 1)) : ℝ) :=
        (le_mul_of_one_le_right (by positivity) hexp1).trans (Nat.le_ceil _)
      exact_mod_cast hk_le
    · obtain ⟨hu0, huv, hv1, hodd_ih, heven_ih, _⟩ := ih (by omega)
      set u := (coinLayerState k δ j).1
      set v := (coinLayerState k δ j).2
      rcases Nat.mod_two_eq_zero_or_one (j + 1) with hev | hod
      · obtain ⟨hu_half, hv_low⟩ := hodd_ih (by omega)
        rw [coinLayerState_succ_even k δ hev, coinLayerFanin_succ_even k δ hev]
        obtain ⟨h1v_up, h1u_low, hw_bd⟩ :=
          coinLayerStep_bounds (by omega) hu0 huv hv1 hu_half hv_low
        have hpow_le := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - v) (by linarith : 1 - v ≤ 1 - u)
          (Nat.ceil ((k : ℝ) / v))
        have hpow1 := pow_le_one₀ (by linarith : 0 ≤ 1 - u) (by linarith : 1 - u ≤ 1)
          (n := Nat.ceil ((k : ℝ) / v))
        have hpow0 : 0 ≤ (1 - v) ^ Nat.ceil ((k : ℝ) / v) := pow_nonneg (by linarith) _
        refine ⟨by linarith, by linarith, by linarith,
          fun h ↦ by omega, fun _ ↦ ⟨by linarith, by linarith⟩, hw_bd⟩
      · obtain ⟨h1v_half, h1u_low⟩ := heven_ih (by omega)
        rw [coinLayerState_succ_odd k δ hod, coinLayerFanin_succ_odd k δ hjpos hod]
        obtain ⟨hu_up, hv_low, hw_bd⟩ := coinLayerStep_bounds (by omega)
          (by linarith : 0 ≤ 1 - v) (by linarith : 1 - v ≤ 1 - u) (by linarith : 1 - u ≤ 1)
          h1v_half h1u_low
        have hvu_eq : 1 - (1 - u) = u ∧ 1 - (1 - v) = v := ⟨by ring, by ring⟩
        rw [hvu_eq.1] at hu_up
        rw [hvu_eq.2] at hv_low
        refine ⟨pow_nonneg hu0 _, pow_le_pow_left₀ hu0 huv _, pow_le_one₀ (by linarith) hv1,
          fun _ ↦ ⟨hu_up, hv_low⟩, fun h ↦ by omega, hw_bd⟩

private lemma coinAcceptProb_le_and_ge {m : ℕ} (hm : 1 ≤ m) {a b : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (ha : (a : ℝ) ≤ (m : ℝ) / 2 - δ * (m : ℝ))
    (hb : (m : ℝ) / 2 + δ * (m : ℝ) ≤ (b : ℝ)) (k : ℕ) (hk : 4 ≤ k) :
    ∀ j : ℕ,
      (∀ x : BitString m, weight x ≤ a →
        coinAcceptProb m (coinLayerFanin k δ) j x ≤ (coinLayerState k δ j).1) ∧
      (∀ x : BitString m, b ≤ weight x →
        (coinLayerState k δ j).2 ≤ coinAcceptProb m (coinLayerFanin k δ) j x) := by
  intro j
  induction j with
  | zero =>
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [coinAcceptProb_zero, coinLayerState]
      have hxR : (weight x : ℝ) ≤ (a : ℝ) := by exact_mod_cast hx
      rw [div_le_iff₀ hmpos]; nlinarith
    · rw [coinAcceptProb_zero, coinLayerState]
      have hxR : (b : ℝ) ≤ (weight x : ℝ) := by exact_mod_cast hx
      rw [le_div_iff₀ hmpos]; nlinarith
  | succ j ih =>
    have := nonempty_coinSpace m hm (coinLayerFanin k δ) j
    have hprob01 : ∀ x : BitString m,
        0 ≤ coinAcceptProb m (coinLayerFanin k δ) j x ∧
        coinAcceptProb m (coinLayerFanin k δ) j x ≤ 1 := by
      intro x; unfold coinAcceptProb
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    have hst : (coinLayerState k δ j).1 ≤ 1 ∧ 0 ≤ (coinLayerState k δ j).2 := by
      rcases eq_or_ne j 0 with rfl | hj
      · dsimp [coinLayerState]; constructor <;> linarith
      · have h := coinLayerState_bounds hk hδ0 hδ1 j (by omega)
        exact ⟨h.2.1.trans h.2.2.1, h.1.trans h.2.1⟩
    rcases Nat.mod_two_eq_zero_or_one (j + 1) with hev | hod
    · rw [coinLayerState_succ_even k δ hev]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have h1 := coinAcceptProb_succ_even m hm (coinLayerFanin k δ) hev x
        have h2 : 1 - (coinLayerState k δ j).1 ≤
            1 - coinAcceptProb m (coinLayerFanin k δ) j x := by linarith [ih.1 x hx]
        have hpow := pow_le_pow_left₀ (by linarith [hst.1]) h2 (coinLayerFanin k δ (j + 1))
        linarith
      · have h1 := coinAcceptProb_succ_even m hm (coinLayerFanin k δ) hev x
        have h2 : 1 - coinAcceptProb m (coinLayerFanin k δ) j x ≤
            1 - (coinLayerState k δ j).2 := by linarith [ih.2 x hx]
        have hpow := pow_le_pow_left₀ (by linarith [(hprob01 x).2]) h2 (coinLayerFanin k δ (j + 1))
        linarith
    · rw [coinLayerState_succ_odd k δ hod]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [coinAcceptProb_succ_odd m (coinLayerFanin k δ) hod x]
        exact pow_le_pow_left₀ (hprob01 x).1 (ih.1 x hx) _
      · rw [coinAcceptProb_succ_odd m (coinLayerFanin k δ) hod x]
        exact pow_le_pow_left₀ hst.2 (ih.2 x hx) _

private noncomputable def coinGapSeq (k : ℕ) (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 2 * (k : ℝ) * δ
  | j + 2 => (k : ℝ) * (1 - Real.exp (-coinGapSeq k δ (j + 1)))

private lemma coinGapSeq_nonneg (k : ℕ) {δ : ℝ} (hδ0 : 0 < δ) : ∀ j : ℕ, 0 ≤ coinGapSeq k δ j
  | 0 => le_rfl
  | 1 => by simp only [coinGapSeq]; positivity
  | j + 2 => by
    have ih := coinGapSeq_nonneg k hδ0 (j + 1)
    rw [coinGapSeq]
    have hexp : Real.exp (-coinGapSeq k δ (j + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (by positivity) (by linarith)

private lemma coinGapSeq_succ (k : ℕ) (δ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    coinGapSeq k δ (j + 1) = (k : ℝ) * (1 - Real.exp (-coinGapSeq k δ j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [coinGapSeq]

private lemma coinGapSeq_lower (k : ℕ) (hk : 4 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) :
    ∀ j : ℕ, 1 ≤ j →
      min ((k : ℝ) / 2) (4 * ((k : ℝ) / 2) ^ j * δ) ≤ coinGapSeq k δ j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hjpos
    · rw [coinGapSeq]
      refine min_le_of_right_le ?_
      rw [pow_one]; linarith
    · have ih' := ih (by omega)
      rw [coinGapSeq_succ k δ (by omega)]
      by_cases hge1 : 1 ≤ coinGapSeq k δ j
      · refine min_le_of_left_le ?_
        have hhalf := half_le_one_sub_exp_neg_of_one_le hge1
        have := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ k)
        linarith
      · push Not at hge1
        have hhalf := half_mul_le_one_sub_exp_neg_of_le_one
          (coinGapSeq_nonneg k hδ0 j) hge1.le
        have hmul : (k : ℝ) * (coinGapSeq k δ j / 2) ≤
            (k : ℝ) * (1 - Real.exp (-coinGapSeq k δ j)) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
        have hkm : ((k : ℝ) / 2) * coinGapSeq k δ j ≤
            (k : ℝ) * (1 - Real.exp (-coinGapSeq k δ j)) := by linarith
        rcases min_cases ((k : ℝ) / 2) (4 * ((k : ℝ) / 2) ^ j * δ) with ⟨_, _⟩ | ⟨_, _⟩
        · have hk2 : (1 : ℝ) ≤ (k : ℝ) / 2 := by
            have : (4 : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          have h1 : (k : ℝ) / 2 ≤ (k : ℝ) / 2 * coinGapSeq k δ j := by
            have : (k : ℝ) / 2 ≤ coinGapSeq k δ j := by linarith
            nlinarith
          exact min_le_of_left_le (h1.trans hkm)
        · have h1 : 4 * ((k : ℝ) / 2) ^ (j + 1) * δ =
              ((k : ℝ) / 2) * (4 * ((k : ℝ) / 2) ^ j * δ) := by rw [pow_succ]; ring
          have h2 : ((k : ℝ) / 2) * (4 * ((k : ℝ) / 2) ^ j * δ) ≤
              ((k : ℝ) / 2) * coinGapSeq k δ j :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact min_le_of_right_le (h1.le.trans (h2.trans hkm))

private lemma coinLayerStep_gap (k : ℕ) {a b Δ : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hΔ0 : 0 ≤ Δ) (hb_pos : 0 < b) (hstep : a ≤ b * Real.exp (-Δ)) :
    let w := Nat.ceil ((k : ℝ) / b)
    (1 - b) ^ w ≤ (1 - a) ^ w * Real.exp (-((k : ℝ) * (1 - Real.exp (-Δ)))) := by
  intro w
  have hgap_nonneg : 0 ≤ 1 - Real.exp (-Δ) := by
    have hexp_le1 : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have _hba : b * (1 - Real.exp (-Δ)) ≤ b - a := by nlinarith
  have h1ba : 1 - b ≤ (1 - a) * (1 - (b - a)) := by
    have : 0 ≤ a * (b - a) := mul_nonneg ha0 (by linarith)
    linarith
  have h1ba_exp : 1 - b ≤ (1 - a) * Real.exp (-(b * (1 - Real.exp (-Δ)))) := by
    have hexp : 1 - (b - a) ≤ Real.exp (-(b * (1 - Real.exp (-Δ)))) :=
      (by linarith : 1 - (b - a) ≤ 1 - b * (1 - Real.exp (-Δ))).trans
        (by linarith [Real.add_one_le_exp (-(b * (1 - Real.exp (-Δ))))])
    exact h1ba.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hpow := pow_le_pow_left₀ (by linarith) h1ba_exp w
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hkw : (k : ℝ) ≤ b * (w : ℝ) := (div_le_iff₀' hb_pos).mp (Nat.le_ceil _)
  have hexp_le : Real.exp ((w : ℝ) * -(b * (1 - Real.exp (-Δ)))) ≤
      Real.exp (-((k : ℝ) * (1 - Real.exp (-Δ)))) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hkw hgap_nonneg
    linarith
  exact hpow.trans (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (by linarith) w))

private lemma coinLayerState_gap {k : ℕ} (hk : 4 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∀ j : ℕ, 1 ≤ j →
      (j % 2 = 1 →
        (coinLayerState k δ j).1 ≤
          (coinLayerState k δ j).2 * Real.exp (-coinGapSeq k δ j)) ∧
      (j % 2 = 0 →
        1 - (coinLayerState k δ j).2 ≤
          (1 - (coinLayerState k δ j).1) * Real.exp (-coinGapSeq k δ j)) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hjpos
    · refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
      rw [coinLayerState_succ_odd k δ (by decide), coinLayerFanin_one, coinGapSeq]
      dsimp only [coinLayerState]
      have h1 : 1 - 2 * δ ≤ (1 + 2 * δ) * Real.exp (-2 * δ) := by
        simpa [neg_mul] using one_sub_le_one_add_mul_exp_neg (x := 2 * δ) (by linarith)
      have hbase : 1 / 2 - δ ≤ (1 / 2 + δ) * Real.exp (-2 * δ) := by linarith
      have hpow := pow_le_pow_left₀ (by linarith) hbase k
      rw [mul_pow, ← Real.exp_nat_mul] at hpow
      have heq : (k : ℝ) * (-2 * δ) = -(2 * (k : ℝ) * δ) := by ring
      rwa [heq] at hpow
    · obtain ⟨hodd_ih, heven_ih⟩ := ih (by omega)
      obtain ⟨hu0, huv, hv1, hodd_b, heven_b, _⟩ := coinLayerState_bounds hk hδ0 hδ1 j (by omega)
      set u := (coinLayerState k δ j).1
      set v := (coinLayerState k δ j).2
      have hgap_eq := coinGapSeq_succ k δ (by omega : 1 ≤ j)
      have hΔ0 := coinGapSeq_nonneg k hδ0 j
      rcases Nat.mod_two_eq_zero_or_one (j + 1) with hev | hod
      · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
        rw [coinLayerState_succ_even k δ hev, coinLayerFanin_succ_even k δ hev, hgap_eq]
        have hv_pos : 0 < v :=
          lt_of_lt_of_le (Real.exp_pos (-(2 * (k : ℝ) + 1))) (hodd_b (by omega)).2
        simpa using coinLayerStep_gap k hu0 huv hv1 hΔ0 hv_pos (hodd_ih (by omega))
      · refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
        rw [coinLayerState_succ_odd k δ hod, coinLayerFanin_succ_odd k δ hjpos hod, hgap_eq]
        have h1u_pos : 0 < 1 - u :=
          lt_of_lt_of_le (Real.exp_pos (-(2 * (k : ℝ) + 1))) (heven_b (by omega)).2
        have hres := coinLayerStep_gap k (by linarith : 0 ≤ 1 - v) (by linarith : 1 - v ≤ 1 - u)
          (by linarith : 1 - u ≤ 1) hΔ0 h1u_pos (heven_ih (by omega))
        simpa [sub_sub_cancel] using hres

/-! ### Union bound for deterministic circuit extraction -/

private lemma exists_deterministic_coinCircuit {m : ℕ} (hm : 1 ≤ m) {a b : ℕ} (hab : a < b)
    (w : ℕ → ℕ) (d' : ℕ)
    (hno : ∀ x : BitString m, weight x ≤ a →
      coinAcceptProb m w d' x < (2 : ℝ) ^ (-(m : ℤ)))
    (hyes : ∀ x : BitString m, b ≤ weight x →
      1 - coinAcceptProb m w d' x < (2 : ℝ) ^ (-(m : ℤ))) :
    ∃ C : AC0ParityCircuit m,
      C.altDepth ≤ d' ∧ C.size ≤ coinSizeBound w d' ∧ PromiseThreshold m a b C.eval := by
  classical
  have := nonempty_coinSpace m hm w d'
  let bad (x : BitString m) (ω : coinSpace m w d') : Prop :=
    (weight x ≤ a ∧ (coinCircuit m w d' ω).eval x = true) ∨
    (b ≤ weight x ∧ (coinCircuit m w d' ω).eval x = false)
  have hcard_x : ∀ x : BitString m,
      (#(univ.filter fun ω : coinSpace m w d' ↦ bad x ω) : ℝ) /
        (Fintype.card (coinSpace m w d') : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by
    intro x
    by_cases hle : weight x ≤ a
    · have hnotb : ¬ b ≤ weight x := by omega
      have hcard : #(univ.filter fun ω : coinSpace m w d' ↦ bad x ω) =
          #(univ.filter fun ω : coinSpace m w d' ↦ (coinCircuit m w d' ω).eval x = true) := by
        congr 1; ext ω; simp [bad, hle, hnotb]
      rw [hcard]; exact hno x hle
    · by_cases hge : b ≤ weight x
      · have hcard : #(univ.filter fun ω : coinSpace m w d' ↦ bad x ω) =
            #(univ.filter fun ω : coinSpace m w d' ↦
              (!(coinCircuit m w d' ω).eval x) = true) := by
          congr 1; ext ω; simp [bad, hle, hge]
        rw [hcard, ← one_sub_card_filter_div]
        exact hyes x hge
      · have hflt : (univ.filter fun ω : coinSpace m w d' ↦ bad x ω) = ∅ := by
          ext ω; simp [bad, hle, hge]
        rw [hflt, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity
  have hsum_lt : (∑ x : BitString m,
      (#(univ.filter fun ω : coinSpace m w d' ↦ bad x ω) : ℝ) /
        (Fintype.card (coinSpace m w d') : ℝ)) < 1 := by
    calc ∑ x : BitString m,
          (#(univ.filter fun ω : coinSpace m w d' ↦ bad x ω) : ℝ) /
            (Fintype.card (coinSpace m w d') : ℝ)
        < ∑ _x : BitString m, (2 : ℝ) ^ (-(m : ℤ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ ↦ hcard_x x)
      _ = (Fintype.card (BitString m) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by simp
      _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) := by
          congr 1
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          norm_cast
      _ = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hexists : ∃ ω : coinSpace m w d', ∀ x : BitString m, ¬ bad x ω := by
    by_contra hnone
    push Not at hnone
    have hcover : (univ : Finset (coinSpace m w d')) =
        univ.biUnion (fun x : BitString m ↦ univ.filter fun ω ↦ bad x ω) := by
      ext ω; simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]; exact hnone ω
    have hcard_le : Fintype.card (coinSpace m w d') ≤
        ∑ x : BitString m, #(univ.filter fun ω : coinSpace m w d' ↦ bad x ω) := by
      calc Fintype.card (coinSpace m w d')
          = #(univ : Finset (coinSpace m w d')) := (Finset.card_univ).symm
        _ = #(univ.biUnion (fun x : BitString m ↦ univ.filter fun ω ↦ bad x ω)) :=
            congrArg Finset.card hcover
        _ ≤ ∑ x : BitString m, #(univ.filter fun ω : coinSpace m w d' ↦ bad x ω) :=
            Finset.card_biUnion_le
    have hpos : (0 : ℝ) < Fintype.card (coinSpace m w d') := by exact_mod_cast Fintype.card_pos
    have hge1 : 1 ≤ ∑ x : BitString m,
        (#(univ.filter fun ω : coinSpace m w d' ↦ bad x ω) : ℝ) /
          (Fintype.card (coinSpace m w d') : ℝ) := by
      rw [← Finset.sum_div, one_le_div hpos]; exact_mod_cast hcard_le
    linarith
  obtain ⟨ω, hω⟩ := hexists
  refine ⟨coinCircuit m w d' ω, coinCircuit_altDepth_le m w d' ω,
    coinCircuit_size_le m w d' ω, ?_, ?_⟩
  · intro x hx
    cases hval : (coinCircuit m w d' ω).eval x
    · rfl
    · exfalso; exact hω x (Or.inl ⟨hx, hval⟩)
  · intro x hx
    cases hval : (coinCircuit m w d' ω).eval x
    · exfalso; exact hω x (Or.inr ⟨hx, hval⟩)
    · rfl

/-! ### Top two amplification layers (unified helper) -/

private lemma coinTopTwo_error {m : ℕ} (hm : 1 ≤ m) {a b h : ℕ}
    (w : ℕ → ℕ) (L r_good r_bad Δ : ℝ)
    (hL1 : 1 < L) (hm_exp : (m : ℝ) + 2 = Real.exp L) (hΔ : 40 * L ≤ Δ)
    (hr_good_pos : 0 < r_good) (hr_good_le1 : r_good ≤ 1)
    (hr_bad_nonneg : 0 ≤ r_bad) (hr_bad_le : r_bad ≤ r_good * Real.exp (-Δ))
    (hw1_val : w (h + 1) = Nat.ceil (2 * ((m : ℝ) + 2) / r_good))
    (hw2_val : w (h + 2) = m + 2)
    (heven_case : ((h + 1) % 2 = 1 ∧ (h + 2) % 2 = 0 ∧
        (∀ x : BitString m, weight x ≤ a → coinAcceptProb m w h x ≤ 1 - r_good) ∧
        (∀ x : BitString m, b ≤ weight x → 1 - r_bad ≤ coinAcceptProb m w h x)) ∨
      ((h + 1) % 2 = 0 ∧ (h + 2) % 2 = 1 ∧
        (∀ x : BitString m, weight x ≤ a → coinAcceptProb m w h x ≤ r_bad) ∧
        (∀ x : BitString m, b ≤ weight x → r_good ≤ coinAcceptProb m w h x))) :
    (∀ x : BitString m, weight x ≤ a → coinAcceptProb m w (h + 2) x < (2 : ℝ) ^ (-(m : ℤ))) ∧
    (∀ x : BitString m, b ≤ weight x →
      1 - coinAcceptProb m w (h + 2) x < (2 : ℝ) ^ (-(m : ℤ))) := by
  have := nonempty_coinSpace m hm w h
  have := nonempty_coinSpace m hm w (h + 1)
  have hprob01 : ∀ j (x : BitString m),
      0 ≤ coinAcceptProb m w j x ∧ coinAcceptProb m w j x ≤ 1 := by
    intro j x; unfold coinAcceptProb
    rcases Nat.eq_zero_or_pos (Fintype.card (coinSpace m w j)) with h0 | hpos
    · simp [h0]
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (by exact_mod_cast hpos)]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hexp_m2 : ((m : ℝ) + 2) * Real.exp (-2 * ((m : ℝ) + 2)) < (2 : ℝ) ^ (-(m : ℤ)) := by
    have hm1 : (m : ℝ) + 2 ≤ Real.exp ((m : ℝ) + 2) := by
      linarith [Real.add_one_le_exp ((m : ℝ) + 2)]
    have hmul : ((m : ℝ) + 2) * Real.exp (-2 * ((m : ℝ) + 2)) ≤
        Real.exp ((m : ℝ) + 2) * Real.exp (-2 * ((m : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    have hexp_lt : Real.exp (-((m : ℝ) + 2)) < Real.exp (-(m : ℝ) * Real.log 2) := by
      apply Real.exp_lt_exp.mpr
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have _hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      nlinarith
    have h2eq : (2 : ℝ) ^ (-(m : ℤ)) = Real.exp (-(m : ℝ) * Real.log 2) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
      simp [mul_comm]
    rw [h2eq]
    calc ((m : ℝ) + 2) * Real.exp (-2 * ((m : ℝ) + 2))
        ≤ Real.exp ((m : ℝ) + 2 + -2 * ((m : ℝ) + 2)) := hmul
      _ = Real.exp (-((m : ℝ) + 2)) := by ring_nf
      _ < Real.exp (-(m : ℝ) * Real.log 2) := hexp_lt
  have hhalf_lt : ((1 : ℝ) / 2) ^ (m + 2) < (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [one_div, inv_pow, zpow_neg, zpow_natCast, inv_lt_inv₀ (by positivity) (by positivity)]
    norm_cast
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw1_le : (w (h + 1) : ℝ) ≤ 2 * ((m : ℝ) + 2) / r_good + 1 := by
    rw [hw1_val]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hkw : 2 * ((m : ℝ) + 2) ≤ r_good * (w (h + 1) : ℝ) := by
    rw [hw1_val]; exact (div_le_iff₀' hr_good_pos).mp (Nat.le_ceil _)
  have hprod_half : (w (h + 1) : ℝ) * r_bad ≤ 1 / 2 := by
    have hmul1 : (w (h + 1) : ℝ) * r_bad ≤
        (2 * ((m : ℝ) + 2) / r_good + 1) * (r_good * Real.exp (-Δ)) :=
      mul_le_mul hw1_le hr_bad_le hr_bad_nonneg (by positivity)
    have hsimpl : (2 * ((m : ℝ) + 2) / r_good + 1) * r_good ≤ 3 * ((m : ℝ) + 2) := by
      rw [add_mul, div_mul_cancel₀ _ hr_good_pos.ne']
      linarith
    have h3 : 3 * ((m : ℝ) + 2) ≤ Real.exp (2 * L) := by
      rw [hm_exp, ← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlog3 : Real.log 3 ≤ L := by
        rw [← Real.log_exp L, ← hm_exp]; exact Real.log_le_log (by norm_num) hm3
      linarith
    have hexp_g : Real.exp (-Δ) ≤ Real.exp (-40 * L) := Real.exp_le_exp.mpr (by linarith)
    have hprod := mul_le_mul h3 hexp_g (Real.exp_pos _).le (by positivity)
    rw [← Real.exp_add] at hprod
    have hhalf : Real.exp (2 * L + -40 * L) ≤ 1 / 2 := by
      have := half_le_one_sub_exp_neg_of_one_le (by linarith : (1 : ℝ) ≤ -(2 * L + -40 * L))
      rw [neg_neg] at this; linarith
    have hmul2 : (2 * ((m : ℝ) + 2) / r_good + 1) * (r_good * Real.exp (-Δ)) ≤
        3 * ((m : ℝ) + 2) * Real.exp (-Δ) := by
      have heq : (2 * ((m : ℝ) + 2) / r_good + 1) * (r_good * Real.exp (-Δ)) =
          ((2 * ((m : ℝ) + 2) / r_good + 1) * r_good) * Real.exp (-Δ) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hsimpl (Real.exp_pos _).le
    exact hmul1.trans (hmul2.trans (hprod.trans hhalf))
  have hr_bad_le1 : r_bad ≤ 1 := by
    have hexp1 : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : r_good * Real.exp (-Δ) ≤ r_good * 1 :=
      mul_le_mul_of_nonneg_left hexp1 hr_good_pos.le
    linarith
  have hcast_m2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hexp_m2_le1 : Real.exp (-2 * ((m : ℝ) + 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp_m2_pos : 0 ≤ Real.exp (-2 * ((m : ℝ) + 2)) := (Real.exp_pos _).le
  rcases heven_case with ⟨h1_od, h2_ev, hno_h, hyes_h⟩ | ⟨h1_ev, h2_od, hno_h, hyes_h⟩
  · have hno_1 : ∀ x : BitString m, weight x ≤ a →
        coinAcceptProb m w (h + 1) x ≤ Real.exp (-2 * ((m : ℝ) + 2)) := by
      intro x hx
      rw [coinAcceptProb_succ_odd m w h1_od x]
      have hpow := pow_le_pow_left₀ (hprob01 h x).1 (hno_h x hx) (w (h + 1))
      have hexp := exp_neg_mul_le_one_sub_pow hr_good_le1 (w (h + 1))
      exact hpow.trans (hexp.trans (Real.exp_le_exp.mpr (by linarith)))
    have hyes_1 : ∀ x : BitString m, b ≤ weight x → 1 - coinAcceptProb m w (h + 1) x ≤ 1 / 2 := by
      intro x hx
      rw [coinAcceptProb_succ_odd m w h1_od x]
      have hpow := pow_le_pow_left₀ (by linarith) (hyes_h x hx) (w (h + 1))
      have hbern := one_sub_mul_le_one_sub_pow hr_bad_nonneg hr_bad_le1 (w (h + 1))
      linarith
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := coinAcceptProb_succ_even m hm w h2_ev x
      rw [show h + 1 + 1 = h + 2 by ring, hw2_val] at h1
      have hle := hno_1 x hx
      have hbase : 1 - Real.exp (-2 * ((m : ℝ) + 2)) ≤ 1 - coinAcceptProb m w (h + 1) x := by
        linarith
      have hbern := one_sub_mul_le_one_sub_pow hexp_m2_pos hexp_m2_le1 (m + 2)
      have hp := pow_le_pow_left₀ (by linarith) hbase (m + 2)
      rw [hcast_m2] at hbern
      linarith
    · have h1 := coinAcceptProb_succ_even m hm w h2_ev x
      rw [show h + 1 + 1 = h + 2 by ring, hw2_val] at h1
      have hp := pow_le_pow_left₀ (by linarith [(hprob01 (h + 1) x).2]) (hyes_1 x hx) (m + 2)
      linarith
  · have hyes_1 : ∀ x : BitString m, b ≤ weight x →
        1 - coinAcceptProb m w (h + 1) x ≤ Real.exp (-2 * ((m : ℝ) + 2)) := by
      intro x hx
      rw [coinAcceptProb_succ_even m hm w h1_ev x]
      have hpow := pow_le_pow_left₀ (by linarith [(hprob01 h x).2])
        (by linarith [hyes_h x hx] : 1 - coinAcceptProb m w h x ≤ 1 - r_good) (w (h + 1))
      have hexp := exp_neg_mul_le_one_sub_pow hr_good_le1 (w (h + 1))
      exact hpow.trans (hexp.trans (Real.exp_le_exp.mpr (by linarith)))
    have hno_1 : ∀ x : BitString m, weight x ≤ a → coinAcceptProb m w (h + 1) x ≤ 1 / 2 := by
      intro x hx
      have h1 := coinAcceptProb_succ_even m hm w h1_ev x
      have hpow := pow_le_pow_left₀ (by linarith)
        (by linarith [hno_h x hx] : 1 - r_bad ≤ 1 - coinAcceptProb m w h x) (w (h + 1))
      have hbern := one_sub_mul_le_one_sub_pow hr_bad_nonneg hr_bad_le1 (w (h + 1))
      linarith
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [show h + 2 = h + 1 + 1 by ring, coinAcceptProb_succ_odd m w h2_od x, hw2_val]
      have hp := pow_le_pow_left₀ (hprob01 (h + 1) x).1 (hno_1 x hx) (m + 2)
      linarith
    · rw [show h + 2 = h + 1 + 1 by ring, coinAcceptProb_succ_odd m w h2_od x, hw2_val]
      have hle := hyes_1 x hx
      have hbase : 1 - Real.exp (-2 * ((m : ℝ) + 2)) ≤ coinAcceptProb m w (h + 1) x := by linarith
      have hbern := one_sub_mul_le_one_sub_pow hexp_m2_pos hexp_m2_le1 (m + 2)
      have hp := pow_le_pow_left₀ (by linarith) hbase (m + 2)
      rw [hcast_m2] at hbern
      linarith

/-! ### Main Coin-Problem upper bound -/

/-- Deterministic depth-`d'` (`d' ≥ 3`) `AC⁰` circuit solving `PromiseThreshold m a b` when
`a ≤ m / 2 - δ * m` and `b ≥ m / 2 + δ * m` (`0 < δ ≤ 1/2`), with size
$\exp(C \cdot (\log_2(m+2) + (\log_2(m+2)/\delta)^{1/(d'-2)}))$. -/
theorem coinProblem_upperBound (d' : ℕ) (hd' : 3 ≤ d') :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (a b : ℕ) (δ : ℝ),
      0 < δ → δ ≤ 1 / 2 →
      (a : ℝ) ≤ (m : ℝ) / 2 - δ * (m : ℝ) →
      (m : ℝ) / 2 + δ * (m : ℝ) ≤ (b : ℝ) →
      ∃ circ : AC0ParityCircuit m,
        circ.altDepth ≤ d' ∧
        PromiseThreshold m a b circ.eval ∧
        (circ.size : ℝ) ≤ Real.exp (C * (Real.logb 2 ((m : ℝ) + 2) +
          (Real.logb 2 ((m : ℝ) + 2) / δ) ^ (1 / ((d' : ℝ) - 2)))) := by
  refine ⟨400 * (d' : ℝ), by positivity, ?_⟩
  intro m hm a b δ hδ0 hδ1 ha hb
  set h : ℕ := d' - 2
  have hh1 : 1 ≤ h := by omega
  have hd'_eq : d' = h + 2 := by omega
  have hab : a < b := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    exact_mod_cast (by linarith [mul_pos hδ0 hmpos] : (a : ℝ) < (b : ℝ))
  set L : ℝ := Real.log ((m : ℝ) + 2)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hL1 : 1 < L := by
    have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) (h3.trans_le hm3)
    simpa [L] using this
  set k : ℕ := max 4 (max (Nat.ceil (80 * L)) (Nat.ceil (2 * (10 * L / δ) ^ (1 / (h : ℝ)))))
  have hk4 : 4 ≤ k := le_max_left _ _
  have hkL : 80 * L ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have hkδ : 2 * (10 * L / δ) ^ (1 / (h : ℝ)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  have hΔh : 40 * L ≤ coinGapSeq k δ h := by
    have hlow := coinGapSeq_lower k hk4 hδ0 h hh1
    have h1 : 40 * L ≤ (k : ℝ) / 2 := by linarith
    have h2 : 40 * L ≤ 4 * ((k : ℝ) / 2) ^ h * δ := by
      have hdiv : (10 * L / δ) ^ (1 / (h : ℝ)) ≤ (k : ℝ) / 2 := by linarith
      have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
      have hbase : 0 ≤ 10 * L / δ := by positivity
      have hpow := Real.rpow_le_rpow (by positivity) hdiv hhpos.le
      rw [← Real.rpow_mul hbase, one_div_mul_cancel hhpos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow
      have hmul := mul_le_mul_of_nonneg_right hpow hδ0.le
      rw [div_mul_cancel₀ _ hδ0.ne'] at hmul
      linarith
    exact (le_min h1 h2).trans hlow
  obtain ⟨hu0, huv, hv1, hodd_b, heven_b, _⟩ := coinLayerState_bounds hk4 hδ0 hδ1 h hh1
  set u_h := (coinLayerState k δ h).1
  set v_h := (coinLayerState k δ h).2
  let w_top1 : ℕ :=
    if h % 2 = 1 then Nat.ceil (2 * ((m : ℝ) + 2) / v_h)
    else Nat.ceil (2 * ((m : ℝ) + 2) / (1 - u_h))
  let w : ℕ → ℕ := fun j ↦
    if j ≤ h then coinLayerFanin k δ j else if j = h + 1 then w_top1 else m + 2
  have hw_le : ∀ j ≤ h, w j = coinLayerFanin k δ j := fun j hj ↦
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hj hnot)
  have hprob_eq : ∀ j ≤ h, ∀ x : BitString m,
      coinAcceptProb m w j x = coinAcceptProb m (coinLayerFanin k δ) j x := by
    intro j hj
    induction j with
    | zero => intro x; rw [coinAcceptProb_zero, coinAcceptProb_zero]
    | succ j ih =>
      intro x
      have hweq : w (j + 1) = coinLayerFanin k δ (j + 1) := hw_le (j + 1) hj
      rcases Nat.mod_two_eq_zero_or_one (j + 1) with hev | hod
      · have h1 := coinAcceptProb_succ_even m hm w hev x
        have h2 := coinAcceptProb_succ_even m hm (coinLayerFanin k δ) hev x
        rw [ih (by omega), hweq] at h1; linarith
      · rw [coinAcceptProb_succ_odd m w hod x,
          coinAcceptProb_succ_odd m (coinLayerFanin k δ) hod x, ih (by omega), hweq]
  have hbase_h := coinAcceptProb_le_and_ge hm hδ0 hδ1 ha hb k hk4 h
  have hgap_h := coinLayerState_gap hk4 hδ0 hδ1 h hh1
  have hprob_no_h : ∀ x : BitString m, weight x ≤ a → coinAcceptProb m w h x ≤ u_h := fun x hx ↦ by
    rw [hprob_eq h le_rfl x]; exact hbase_h.1 x hx
  have hprob_yes_h : ∀ x : BitString m, b ≤ weight x → v_h ≤ coinAcceptProb m w h x := fun x hx ↦ by
    rw [hprob_eq h le_rfl x]; exact hbase_h.2 x hx
  have hm_exp : (m : ℝ) + 2 = Real.exp L := (Real.exp_log (by positivity)).symm
  have hw1_eq : w (h + 1) = w_top1 := by simp [w]
  have hw2_eq : w (h + 2) = m + 2 := by simp [w, show ¬ h + 2 ≤ h by omega]
  have htop_err :
      (∀ x : BitString m, weight x ≤ a → coinAcceptProb m w d' x < (2 : ℝ) ^ (-(m : ℤ))) ∧
      (∀ x : BitString m, b ≤ weight x → 1 - coinAcceptProb m w d' x < (2 : ℝ) ^ (-(m : ℤ))) := by
    rw [hd'_eq]
    rcases Nat.mod_two_eq_zero_or_one h with hh_ev | hh_od
    · refine coinTopTwo_error hm w L (1 - u_h) (1 - v_h) (coinGapSeq k δ h) hL1 hm_exp hΔh
        (lt_of_lt_of_le (Real.exp_pos _) (heven_b hh_ev).2) (by linarith)
        (by linarith) (hgap_h.2 hh_ev) (by simp [hw1_eq, w_top1, hh_ev]) hw2_eq
        (Or.inl ⟨by omega, by omega,
          fun x hx ↦ by linarith [hprob_no_h x hx],
          fun x hx ↦ by linarith [hprob_yes_h x hx]⟩)
    · refine coinTopTwo_error hm w L v_h u_h (coinGapSeq k δ h) hL1 hm_exp hΔh
        (lt_of_lt_of_le (Real.exp_pos _) (hodd_b hh_od).2) hv1
        hu0 (hgap_h.1 hh_od) (by simp [hw1_eq, w_top1, hh_od]) hw2_eq
        (Or.inr ⟨by omega, by omega, hprob_no_h, hprob_yes_h⟩)
  obtain ⟨circ, hdepth, hsize, hprom⟩ :=
    exists_deterministic_coinCircuit hm hab w d' htop_err.1 htop_err.2
  refine ⟨circ, hdepth, hprom, ?_⟩
  have hw_exp : ∀ j, 2 ≤ j → j ≤ h + 2 → (w j : ℝ) + 1 ≤ Real.exp (4 * (k : ℝ)) := by
    intro j hj2 hjh
    have hexp_k : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have _hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hm2_exp : 2 * ((m : ℝ) + 2) ≤ Real.exp (k : ℝ) := by
      rw [hm_exp]
      calc 2 * Real.exp L ≤ Real.exp 1 * Real.exp L :=
            mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
        _ = Real.exp (1 + L) := (Real.exp_add 1 L).symm
        _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have hexp_pos2k : (0 : ℝ) ≤ Real.exp (2 * (k : ℝ) + 1) := (Real.exp_pos _).le
    have hcoeff : (w j : ℝ) ≤ Real.exp (k : ℝ) * Real.exp (2 * (k : ℝ) + 1) + 1 := by
      by_cases hj_le : j ≤ h
      · have hbd := (coinLayerState_bounds hk4 hδ0 hδ1 j (by omega)).2.2.2.2.2
        have hceil : (w j : ℝ) ≤ (k : ℝ) * Real.exp (2 * (k : ℝ) + 1) + 1 := by
          rw [hw_le j hj_le]
          exact (by exact_mod_cast hbd : (coinLayerFanin k δ j : ℝ) ≤ _).trans
            (Nat.ceil_lt_add_one (by positivity)).le
        have hmul := mul_le_mul_of_nonneg_right hexp_k hexp_pos2k
        linarith
      · by_cases hj_top : j = h + 1
        · have hweq : w j = w_top1 := by subst hj_top; simp [w, hj_le]
          have hw1_bd : (w_top1 : ℝ) ≤ 2 * ((m : ℝ) + 2) * Real.exp (2 * (k : ℝ) + 1) + 1 := by
            rcases Nat.mod_two_eq_zero_or_one h with hh_ev | hh_od
            · have h1u := (heven_b hh_ev).2
              have h1u_pos : 0 < 1 - u_h := lt_of_lt_of_le (Real.exp_pos _) h1u
              have hw1_val : w_top1 = Nat.ceil (2 * ((m : ℝ) + 2) / (1 - u_h)) := by
                simp [w_top1, hh_ev]
              rw [hw1_val]
              refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
              have hinv : (1 - u_h)⁻¹ ≤ Real.exp (2 * (k : ℝ) + 1) := by
                rw [inv_le_iff_one_le_mul₀ h1u_pos]
                have := mul_le_mul_of_nonneg_left h1u hexp_pos2k
                rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
              have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * ((m : ℝ) + 2))
              rw [← div_eq_mul_inv] at hmul; linarith
            · have hv := (hodd_b hh_od).2
              have hv_pos : 0 < v_h := lt_of_lt_of_le (Real.exp_pos _) hv
              have hw1_val : w_top1 = Nat.ceil (2 * ((m : ℝ) + 2) / v_h) := by
                simp [w_top1, hh_od]
              rw [hw1_val]
              refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
              have hinv : v_h⁻¹ ≤ Real.exp (2 * (k : ℝ) + 1) := by
                rw [inv_le_iff_one_le_mul₀ hv_pos]
                have := mul_le_mul_of_nonneg_left hv hexp_pos2k
                rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
              have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * ((m : ℝ) + 2))
              rw [← div_eq_mul_inv] at hmul; linarith
          have hmul := mul_le_mul_of_nonneg_right hm2_exp hexp_pos2k
          rw [hweq]; linarith
        · have hj_top2 : j = h + 2 := by omega
          have hweq : w j = m + 2 := by subst hj_top2; simp [w, hj_le]
          rw [hweq]
          have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * (k : ℝ) + 1) := by
            rw [Real.one_le_exp_iff]; positivity
          have hle1 : ((m + 2 : ℕ) : ℝ) ≤ Real.exp (k : ℝ) := by push_cast; linarith
          have hle2 := le_mul_of_one_le_right (Real.exp_pos (k : ℝ)).le hexp_ge1
          linarith
    rw [← Real.exp_add] at hcoeff
    have h2_bd : (2 : ℝ) ≤ Real.exp ((k : ℝ) + (2 * (k : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp ((k : ℝ) + (2 * (k : ℝ) + 1))]
    calc (w j : ℝ) + 1 ≤ 2 * Real.exp ((k : ℝ) + (2 * (k : ℝ) + 1)) := by linarith
      _ ≤ Real.exp 1 * Real.exp ((k : ℝ) + (2 * (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
      _ = Real.exp (3 * (k : ℝ) + 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (4 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hS_bound : ∀ j : ℕ, 1 ≤ j → j ≤ h + 2 →
      (coinSizeBound w j : ℝ) ≤ Real.exp (4 * ((j - 1 : ℕ) : ℝ) * (k : ℝ)) := by
    intro j hj1 hjh
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hjpos
      · simp [coinSizeBound]
      · have ih' := ih (by omega) (by omega)
        have hS1 : 1 ≤ coinSizeBound w j := by
          cases j with | zero => omega | succ j' => simp [coinSizeBound]
        have hstep : (coinSizeBound w (j + 1) : ℝ) ≤
            ((w (j + 1) : ℝ) + 1) * (coinSizeBound w j : ℝ) := by
          dsimp only [coinSizeBound]
          have h1R : (1 : ℝ) ≤ (coinSizeBound w j : ℝ) := by exact_mod_cast hS1
          push_cast; linarith
        have hmul := mul_le_mul (hw_exp (j + 1) (by omega) hjh) ih' (by positivity) (by positivity)
        rw [← Real.exp_add] at hmul
        refine hstep.trans (hmul.trans (Real.exp_le_exp.mpr ?_))
        have hcast : (((j + 1 - 1 : ℕ) : ℝ)) = ((j - 1 : ℕ) : ℝ) + 1 := by
          have : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]; linarith
  have hsizeR : (circ.size : ℝ) ≤ Real.exp (4 * (d' : ℝ) * (k : ℝ)) := by
    have h1 : (circ.size : ℝ) ≤ (coinSizeBound w d' : ℝ) := by exact_mod_cast hsize
    have h2 := hS_bound d' (by omega) (by omega)
    have h3 : Real.exp (4 * ((d' - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ Real.exp (4 * (d' : ℝ) * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have : ((d' - 1 : ℕ) : ℝ) ≤ (d' : ℝ) := by exact_mod_cast Nat.sub_le d' 1
      nlinarith
    exact h1.trans (h2.trans h3)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlogb_ge1 : 1 ≤ Real.logb 2 ((m : ℝ) + 2) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hlogb_nn : 0 ≤ Real.logb 2 ((m : ℝ) + 2) := zero_le_one.trans hlogb_ge1
  have hL_eq : L = Real.log 2 * Real.logb 2 ((m : ℝ) + 2) := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  have hk_bound : (k : ℝ) ≤ 100 * (Real.logb 2 ((m : ℝ) + 2) +
      (Real.logb 2 ((m : ℝ) + 2) / δ) ^ (1 / ((d' : ℝ) - 2))) := by
    have hh_eq : (d' : ℝ) - 2 = (h : ℝ) := by
      have : ((h : ℕ) : ℝ) + 2 = (d' : ℝ) := by exact_mod_cast hd'_eq.symm
      linarith
    rw [hh_eq]
    have hpow_nn : 0 ≤ (Real.logb 2 ((m : ℝ) + 2) / δ) ^ (1 / (h : ℝ)) := by positivity
    have h4 : (4 : ℝ) ≤ 100 * (Real.logb 2 ((m : ℝ) + 2) +
        (Real.logb 2 ((m : ℝ) + 2) / δ) ^ (1 / (h : ℝ))) := by linarith
    have h80 : (Nat.ceil (80 * L) : ℝ) ≤ 100 * (Real.logb 2 ((m : ℝ) + 2) +
        (Real.logb 2 ((m : ℝ) + 2) / δ) ^ (1 / (h : ℝ))) := by
      have h1 : (Nat.ceil (80 * L) : ℝ) ≤ 80 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : L ≤ Real.logb 2 ((m : ℝ) + 2) := by
        rw [hL_eq]; exact mul_le_of_le_one_left hlogb_nn hlog2_lt1.le
      linarith
    have hdel : (Nat.ceil (2 * (10 * L / δ) ^ (1 / (h : ℝ))) : ℝ) ≤
        100 * (Real.logb 2 ((m : ℝ) + 2) +
          (Real.logb 2 ((m : ℝ) + 2) / δ) ^ (1 / (h : ℝ))) := by
      have h1 : (Nat.ceil (2 * (10 * L / δ) ^ (1 / (h : ℝ))) : ℝ) ≤
          2 * (10 * L / δ) ^ (1 / (h : ℝ)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hL_le : 10 * L / δ ≤ 10 * (Real.logb 2 ((m : ℝ) + 2) / δ) := by
        rw [hL_eq]
        have hmul_log : 10 * (Real.log 2 * Real.logb 2 ((m : ℝ) + 2)) ≤
            10 * Real.logb 2 ((m : ℝ) + 2) := by
          have h1 := mul_le_of_le_one_left hlogb_nn hlog2_lt1.le
          nlinarith
        calc 10 * (Real.log 2 * Real.logb 2 ((m : ℝ) + 2)) / δ
            ≤ 10 * Real.logb 2 ((m : ℝ) + 2) / δ := div_le_div_of_nonneg_right hmul_log hδ0.le
          _ = 10 * (Real.logb 2 ((m : ℝ) + 2) / δ) := by ring
      have hpow1 := Real.rpow_le_rpow (by positivity) hL_le (by positivity : 0 ≤ 1 / (h : ℝ))
      rw [Real.mul_rpow (by positivity) (by positivity)] at hpow1
      have h10 : (10 : ℝ) ^ (1 / (h : ℝ)) ≤ 10 := by
        have hexp_le : 1 / (h : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hh1)]; exact_mod_cast hh1
        calc (10 : ℝ) ^ (1 / (h : ℝ)) ≤ (10 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = 10 := Real.rpow_one 10
      have hmul := hpow1.trans (mul_le_mul_of_nonneg_right h10 (by positivity))
      linarith
    have hk_cast : (k : ℝ) = max 4 (max (Nat.ceil (80 * L) : ℝ)
        (Nat.ceil (2 * (10 * L / δ) ^ (1 / (h : ℝ))) : ℝ)) := by
      dsimp only [k]; push_cast; rfl
    rw [hk_cast]
    exact max_le h4 (max_le h80 hdel)
  refine hsizeR.trans (Real.exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_left hk_bound (by positivity : 0 ≤ 4 * (d' : ℝ))
  linarith

/-! ### Boppana depth-3 Majority upper bound -/

private lemma exists_threshold_partition {b m : ℕ} (w : Fin b → ℕ) (hw : ∀ j, w j ≤ m)
    {M : ℕ} (hM : M ≤ ∑ j : Fin b, w j) :
    ∃ t : Fin b → Fin (m + 1), (∀ j, (t j).val ≤ w j) ∧ (∑ j : Fin b, (t j).val = M) := by
  induction b generalizing M with
  | zero =>
    have h0 : M = 0 := by simpa using hM
    exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by simp [h0]⟩
  | succ b ih =>
    let w' : Fin b → ℕ := fun j ↦ w j.castSucc
    set k := min (w (Fin.last b)) M
    have hk_le_w : k ≤ w (Fin.last b) := min_le_left _ _
    have hk_le_m : k ≤ m := hk_le_w.trans (hw (Fin.last b))
    have hsum : ∑ j : Fin (b + 1), w j = (∑ j : Fin b, w' j) + w (Fin.last b) :=
      Fin.sum_univ_castSucc w
    have hM' : M - k ≤ ∑ j : Fin b, w' j := by
      have : k = w (Fin.last b) ∨ k = M := min_choice (w (Fin.last b)) M
      omega
    obtain ⟨t', ht'le, ht'sum⟩ := ih w' (fun j ↦ hw j.castSucc) hM'
    let t : Fin (b + 1) → Fin (m + 1) := Fin.snoc t' ⟨k, by omega⟩
    refine ⟨t, Fin.lastCases (by simpa [t] using hk_le_w) (fun i ↦ by simpa [t, w'] using ht'le i),
      ?_⟩
    rw [Fin.sum_univ_castSucc]; simp only [t, Fin.snoc_castSucc, Fin.snoc_last]; omega

private noncomputable def blockClause {n : ℕ} (B : Finset (Fin n)) (y : (i : B) → Bool) :
    AC0ParityCircuit n :=
  bigOrCircuit fun j : Fin B.card ↦
    if y ((B.equivFin).symm j) then complCircuit (varCircuit ((B.equivFin).symm j).val)
    else varCircuit ((B.equivFin).symm j).val

private lemma blockClause_altDepth_le {n : ℕ} (B : Finset (Fin n)) (y : (i : B) → Bool) :
    (blockClause B y).altDepth ≤ 1 := by
  unfold blockClause
  refine (bigOrCircuit_altDepth_le _).trans (Nat.succ_le_succ (Finset.sup_le fun j _ ↦ ?_))
  by_cases h : y ((B.equivFin).symm j) = true <;> simp [h]

private lemma blockClause_size_le {n : ℕ} (B : Finset (Fin n)) (y : (i : B) → Bool) :
    (blockClause B y).size ≤ B.card + 1 := by
  unfold blockClause; rw [bigOrCircuit_size]
  have hterm : ∀ j : Fin B.card,
      (if y ((B.equivFin).symm j) then complCircuit (varCircuit ((B.equivFin).symm j).val)
       else varCircuit ((B.equivFin).symm j).val).size ≤ 1 := fun j ↦ by
    by_cases h : y ((B.equivFin).symm j) = true <;> simp [h]
  have hsum : (∑ j : Fin B.card,
      (if y ((B.equivFin).symm j) then complCircuit (varCircuit ((B.equivFin).symm j).val)
       else varCircuit ((B.equivFin).symm j).val).size) ≤ B.card :=
    (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp)
  omega

private lemma blockClause_eval {n : ℕ} (B : Finset (Fin n)) (y : (i : B) → Bool)
    (x : BitString n) :
    (blockClause B y).eval x = true ↔ ∃ i : B, x i.val ≠ y i := by
  unfold blockClause; rw [bigOrCircuit_eval, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩; refine ⟨(B.equivFin).symm j, ?_⟩
    cases hyi : y ((B.equivFin).symm j) <;> simp_all [complCircuit_eval]
  · rintro ⟨i, hi⟩; refine ⟨B.equivFin i, ?_⟩
    rw [Equiv.symm_apply_apply]
    cases hyi : y i <;> simp_all [complCircuit_eval]

private noncomputable def blockGeCircuit {n : ℕ} (B : Finset (Fin n)) (k : ℕ) :
    AC0ParityCircuit n :=
  let badY := univ.filter fun y : (i : B) → Bool ↦
    (univ.filter fun i : B ↦ y i = true).card < k
  bigAndCircuit (fun y : Fin badY.card ↦ blockClause B ((badY.equivFin).symm y).1)

private lemma blockGeCircuit_hasAndOutput {n : ℕ} (B : Finset (Fin n)) (k : ℕ) :
    HasAndOutput (blockGeCircuit B k) := by
  unfold blockGeCircuit; exact bigAndCircuit_hasAndOutput _

private lemma blockGeCircuit_altDepth_le {n : ℕ} (B : Finset (Fin n)) (k : ℕ) :
    (blockGeCircuit B k).altDepth ≤ 2 := by
  classical
  unfold blockGeCircuit
  refine (bigAndCircuit_altDepth_le _).trans (Nat.succ_le_succ ?_)
  exact Finset.sup_le fun y _ ↦ blockClause_altDepth_le B _

private lemma blockGeCircuit_size_le {n : ℕ} (B : Finset (Fin n)) (k : ℕ) :
    (blockGeCircuit B k).size ≤ 2 ^ B.card * (B.card + 1) + 1 := by
  classical
  unfold blockGeCircuit
  rw [bigAndCircuit_size]
  set badY := univ.filter fun y : (i : B) → Bool ↦
    (univ.filter fun i : B ↦ y i = true).card < k
  have hcard : badY.card ≤ 2 ^ B.card :=
    (Finset.card_filter_le _ _ |>.trans_eq card_univ).trans_eq (by simp)
  calc ∑ y : Fin badY.card, (blockClause B ((badY.equivFin).symm y).1).size + 1
      ≤ ∑ _y : Fin badY.card, (B.card + 1) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun y _ ↦ blockClause_size_le B _) 1
    _ = badY.card * (B.card + 1) + 1 := by simp
    _ ≤ 2 ^ B.card * (B.card + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1

private lemma blockGeCircuit_eval {n : ℕ} (B : Finset (Fin n)) (k : ℕ) (x : BitString n) :
    (blockGeCircuit B k).eval x = true ↔ k ≤ (B.filter fun i : Fin n ↦ x i = true).card := by
  classical
  unfold blockGeCircuit
  rw [bigAndCircuit_eval, decide_eq_true_eq]
  simp_rw [blockClause_eval]
  let badY := univ.filter fun y : (i : B) → Bool ↦
    (univ.filter fun i : B ↦ y i = true).card < k
  have hequiv : (∀ idx : Fin badY.card, ∃ i : B, x i.val ≠ ((badY.equivFin).symm idx).1 i) ↔
      ∀ y : (i : B) → Bool, (univ.filter fun i : B ↦ y i = true).card < k →
        ∃ i : B, x i.val ≠ y i := by
    refine ⟨fun h y hy ↦ ?_, fun h idx ↦ h ((badY.equivFin).symm idx).1
      (mem_filter.mp ((badY.equivFin).symm idx).2).2⟩
    let ys : badY := ⟨y, mem_filter.mpr ⟨mem_univ y, hy⟩⟩
    have hys := h (badY.equivFin ys)
    rw [Equiv.symm_apply_apply] at hys
    exact hys
  rw [hequiv]
  have hcard_eq : (univ.filter fun i : B ↦ x i.val = true).card =
      (B.filter fun i : Fin n ↦ x i = true).card := by
    refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ mem_filter.mpr ⟨i.2, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_)
    obtain ⟨hiB, hix⟩ := mem_filter.mp hi
    exact ⟨⟨i, hiB⟩, mem_filter.mpr ⟨mem_univ _, hix⟩, rfl⟩
  rw [← hcard_eq]
  refine ⟨fun h ↦ by by_contra hlt; push Not at hlt; exact (h _ hlt).choose_spec rfl,
    fun hk y hy ↦ by
      by_contra hnone; push Not at hnone
      have heq : (univ.filter fun i : B ↦ y i = true) =
          univ.filter fun i : B ↦ x i.val = true := by
        ext i; simp only [mem_filter, mem_univ, true_and, hnone i]
      rw [heq] at hy; omega⟩

/-- **Boppana's depth-3 Majority upper bound** (Section 1 / Corollary 3(i)):
Majority on `n ≥ 2` bits is computed by a depth-3 $\mathrm{AC}^0$ circuit of size
$\exp(O(\sqrt{n} \log_2 n))$. -/
theorem boppana_depth3_majority_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ 3 ∧
        (circ.size : ℝ) ≤ Real.exp (C * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
        ∀ x : BitString n, circ.eval x = Cslib.majority n x := by
  classical
  refine ⟨20, by norm_num, ?_⟩
  intro n hn
  set m : ℕ := Nat.sqrt n + 1
  set b : ℕ := Nat.sqrt n + 1
  have hnbm : n < b * m := Nat.lt_succ_sqrt n
  let block : Fin b → Finset (Fin n) := fun j ↦ univ.filter fun i : Fin n ↦ i.val / m = j.val
  have hblock_card : ∀ j : Fin b, (block j).card ≤ m := by
    intro j
    have hinj : (block j).card ≤ Fintype.card (Fin m) := by
      refine Finset.card_le_card_of_injOn (fun i ↦ ⟨i.val % m, Nat.mod_lt _ (by omega)⟩)
        (fun _ _ ↦ mem_univ _) ?_
      intro i₁ hi₁ i₂ hi₂ h
      simp only [block, mem_coe, mem_filter, mem_univ, true_and] at hi₁ hi₂
      ext
      have hmod : i₁.val % m = i₂.val % m := congrArg Fin.val h
      have h1 := Nat.div_add_mod i₁.val m
      have h2 := Nat.div_add_mod i₂.val m
      rw [← h1, ← h2, hi₁, hi₂, hmod]
    simpa using hinj
  have hblock_disj : ∀ j₁ j₂ : Fin b, j₁ ≠ j₂ → Disjoint (block j₁) (block j₂) := by
    intro j₁ j₂ hne; rw [Finset.disjoint_filter]
    intro i _ h1 h2; exact hne (Fin.ext (h1.symm.trans h2))
  have hweight_sum : ∀ x : BitString n,
      weight x = ∑ j : Fin b, ((block j).filter fun i : Fin n ↦ x i = true).card := by
    intro x; rw [Cslib.BitString.weight]
    have hfilt : (univ.filter fun i : Fin n ↦ x i = true) =
        univ.biUnion (fun j : Fin b ↦ (block j).filter fun i : Fin n ↦ x i = true) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_biUnion, block]
      exact ⟨fun hx ↦ ⟨⟨i.val / m, Nat.div_lt_of_lt_mul (lt_trans i.isLt hnbm)⟩, rfl, hx⟩,
        fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [hfilt, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hblock_disj j₁ j₂ hne))
  let goodTuples := univ.filter fun t : Fin b → Fin (m + 1) ↦
    ∑ j : Fin b, (t j).val = (n + 1) / 2
  let tupleCirc : goodTuples → AC0ParityCircuit n := fun t ↦
    bigAndCollapse (fun j : Fin b ↦ blockGeCircuit (block j) (t.1 j).val)
      (fun j ↦ blockGeCircuit_hasAndOutput (block j) (t.1 j).val)
  let circ : AC0ParityCircuit n :=
    bigOrCircuit (fun idx : Fin goodTuples.card ↦ tupleCirc ((goodTuples.equivFin).symm idx))
  refine ⟨circ, ?_, ?_, ?_⟩
  · refine (bigOrCircuit_altDepth_le _).trans (Nat.succ_le_succ (Finset.sup_le fun idx _ ↦ ?_))
    refine (bigAndCollapse_altDepth_le _ _).trans ?_
    have hsup2 : univ.sup (fun j : Fin b ↦
        (blockGeCircuit (block j) (((goodTuples.equivFin).symm idx).1 j).val).altDepth) ≤ 2 :=
      Finset.sup_le fun j _ ↦ blockGeCircuit_altDepth_le (block j) _
    omega
  · have htuple_sz : ∀ t : goodTuples, (tupleCirc t).size ≤ b * (2 ^ m * (m + 1) + 1) + 1 := by
      intro t; dsimp only [tupleCirc]; rw [bigAndCollapse_size]
      have hsum : ∑ j : Fin b, (blockGeCircuit (block j) (t.1 j).val).size ≤
          b * (2 ^ m * (m + 1) + 1) :=
        (Finset.sum_le_sum fun j _ ↦ (blockGeCircuit_size_le (block j) _).trans
          (Nat.add_le_add_right (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by norm_num) (hblock_card j))
            (Nat.add_le_add_right (hblock_card j) 1)) 1)).trans_eq (by simp)
      omega
    have hcard_tuples : goodTuples.card ≤ (m + 1) ^ b :=
      (Finset.card_filter_le _ _ |>.trans_eq card_univ).trans_eq (by simp)
    have hcirc_sz : circ.size ≤ (m + 1) ^ b * (b * (2 ^ m * (m + 1) + 1) + 1) + 1 := by
      dsimp only [circ]; rw [bigOrCircuit_size]
      calc ∑ idx : Fin goodTuples.card, (tupleCirc _).size + 1
          ≤ goodTuples.card * (b * (2 ^ m * (m + 1) + 1) + 1) + 1 := by
            have := Finset.sum_le_sum fun idx (_ : idx ∈ univ) ↦
              htuple_sz ((goodTuples.equivFin).symm idx)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
            omega
        _ ≤ (m + 1) ^ b * (b * (2 ^ m * (m + 1) + 1) + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard_tuples) 1
    have hcirc_szR : (circ.size : ℝ) ≤
        ((m : ℝ) + 1) ^ b * ((b : ℝ) * ((2 : ℝ) ^ m * ((m : ℝ) + 1) + 1) + 1) + 1 := by
      exact_mod_cast hcirc_sz
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hnat_sqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast Nat.sqrt_le' n
    have hm_le : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have : (m : ℝ) = (Nat.sqrt n : ℝ) + 1 := by dsimp [m]; push_cast; ring
      linarith
    have hb_eq : (b : ℝ) = (m : ℝ) := rfl
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (Nat.sqrt n : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
      have : (m : ℝ) + 1 = (Nat.sqrt n : ℝ) + 2 := by dsimp [m]; push_cast; ring
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) hnR
    have hlog_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
    have hterm1 : ((m : ℝ) + 1) ^ b ≤
        Real.exp (4 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
        have hsq : (m : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
        calc Real.log ((m : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
              Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      calc Real.log ((m : ℝ) + 1) * (b : ℝ)
          ≤ (2 * Real.log (n : ℝ)) * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul hlog_m1 (hb_eq ▸ hm_le) (by positivity) (by positivity)
        _ = 4 * Real.log 2 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by rw [hlog_eq]; ring
        _ ≤ 4 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by
            have : 0 ≤ Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
            nlinarith
    have hterm2 : (2 : ℝ) ^ m ≤ Real.exp (2 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log 2 * (m : ℝ) ≤ 1 * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul hlog2_lt1.le hm_le (by positivity) zero_le_one
      have h2 : 2 * Real.sqrt (n : ℝ) * 1 ≤ 2 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlogb_ge1 (by positivity)
      linarith
    have hpoly : ((b : ℝ) * ((2 : ℝ) ^ m * ((m : ℝ) + 1) + 1) + 1) ≤
        8 * (n : ℝ) ^ 2 * (2 : ℝ) ^ m := by
      have hb_le : (b : ℝ) ≤ 2 * (n : ℝ) := by linarith
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hmul := mul_le_mul hb_le (by nlinarith : (2 : ℝ) ^ m * ((m : ℝ) + 1) + 1 ≤
        (2 : ℝ) ^ m * (2 * (n : ℝ)) + 1) (by positivity) (by positivity)
      nlinarith
    have h8n2 : 8 * (n : ℝ) ^ 2 ≤ Real.exp (6 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hle : 8 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (5 : ℕ) := by
        have : (n : ℝ) ^ (5 : ℕ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by ring
        have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
        nlinarith
      have hexp : (n : ℝ) ^ (5 : ℕ) = Real.exp (5 * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; ring_nf
      refine hle.trans (hexp.le.trans (Real.exp_le_exp.mpr ?_))
      rw [hlog_eq]
      have hmul2 : 6 * Real.logb 2 (n : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) * Real.sqrt (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) hsqrt_ge1
      have hmul : 5 * Real.log 2 * Real.logb 2 (n : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hprod_sz : ((m : ℝ) + 1) ^ b * ((b : ℝ) * ((2 : ℝ) ^ m * ((m : ℝ) + 1) + 1) + 1) ≤
        Real.exp (12 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      calc ((m : ℝ) + 1) ^ b * ((b : ℝ) * ((2 : ℝ) ^ m * ((m : ℝ) + 1) + 1) + 1)
          ≤ ((m : ℝ) + 1) ^ b * (8 * (n : ℝ) ^ 2 * (2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ ≤ Real.exp (4 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) *
              (Real.exp (6 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) *
               Real.exp (2 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ))) :=
            mul_le_mul hterm1 (mul_le_mul h8n2 hterm2 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = Real.exp (12 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hge1 : 1 ≤ Real.exp (12 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      rw [Real.one_le_exp_iff]; positivity
    have hmul : 2 * Real.exp (12 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) ≤
        Real.exp (1 + 12 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      calc 2 * Real.exp _ ≤ Real.exp 1 * Real.exp _ :=
            mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
        _ = Real.exp (1 + _) := (Real.exp_add 1 _).symm
    have h1sl : 1 ≤ Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) :=
      (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul hsqrt_ge1 hlogb_ge1 zero_le_one (by positivity))
    have hstep1 : (circ.size : ℝ) ≤
      Real.exp (12 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) + 1 := by
      linarith
    have hstep2 : Real.exp (12 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) + 1 ≤
        2 * Real.exp (12 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by linarith
    exact hstep1.trans (hstep2.trans (hmul.trans (Real.exp_le_exp.mpr (by linarith))))
  · intro x
    rw [Bool.eq_iff_iff, Cslib.majority_eq_true_iff]
    dsimp only [circ]
    rw [bigOrCircuit_eval, decide_eq_true_eq]
    constructor
    · rintro ⟨idx, hidx⟩
      dsimp only [tupleCirc] at hidx
      rw [bigAndCollapse_eval, decide_eq_true_eq] at hidx
      set t := (goodTuples.equivFin).symm idx
      have htsum : ∑ j : Fin b, (t.1 j).val = (n + 1) / 2 := (mem_filter.mp t.2).2
      rw [hweight_sum x, ← htsum]
      exact Finset.sum_le_sum fun j _ ↦
        (blockGeCircuit_eval (block j) (t.1 j).val x).mp (hidx j)
    · intro hmaj
      let wx : Fin b → ℕ := fun j ↦ ((block j).filter fun i : Fin n ↦ x i = true).card
      have hwx_le : ∀ j : Fin b, wx j ≤ m := fun j ↦
        (Finset.card_filter_le _ _).trans (hblock_card j)
      have hwx_sum : (n + 1) / 2 ≤ ∑ j : Fin b, wx j := by
        simpa [wx, ← hweight_sum x] using hmaj
      obtain ⟨t, htle, htsum⟩ := exists_threshold_partition wx hwx_le hwx_sum
      let ts : goodTuples := ⟨t, mem_filter.mpr ⟨mem_univ t, htsum⟩⟩
      refine ⟨goodTuples.equivFin ts, ?_⟩
      dsimp only [tupleCirc]
      rw [Equiv.symm_apply_apply, bigAndCollapse_eval, decide_eq_true_eq]
      intro j
      exact (blockGeCircuit_eval (block j) (t j).val x).mpr (htle j)

end Papers.lipics_ccc_2019_23
