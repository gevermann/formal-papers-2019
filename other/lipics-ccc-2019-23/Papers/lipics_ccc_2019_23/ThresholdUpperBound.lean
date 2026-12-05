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
public import Papers.lipics_ccc_2019_23.ThresholdWeights
public import PaperLib.Computability.Circuit.UnboundedFanIn
import Papers.lipics_ccc_2019_23.ThresholdNC1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 2.2: Exact Thresholds and LTFs Over a Single Layer of Symmetric Gates

This module formalizes **Lemma 7** and the combined **Lemma 6 + Lemma 7** reduction of
Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

## Main definitions

* `SymLayerCircuit`: an unbounded-fan-in De Morgan circuit (`BooleanCircuit.UnboundedCircuit`)
  over a single bottom layer of fan-in-`n` symmetric gates.

## Main results

* `lemma7_exactThreshold_over_symmetric`: **Lemma 7**, showing every exact threshold function on
  `n` variables is computed by a constant-depth polynomial-size `SymLayerCircuit`.
* `lemma6_and_7_ltf_symLayer`: packaged **Lemma 6 + Lemma 7** corollary for `SymLayerCircuit`.
* `lemma6_and_7_ltf_over_symmetric`: unpacked **Lemma 6 + Lemma 7** corollary showing every
  linear threshold function on `n` variables is computed by a constant-depth polynomial-size
  `UnboundedCircuit` over a single bottom layer of fan-in-`n` symmetric gates.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset BooleanCircuit
open Cslib (BitString BooleanFunction)
open Cslib.BitString (weight)

/-- An unbounded-fan-in De Morgan circuit (`BooleanCircuit.UnboundedCircuit`) over a single
bottom layer of `numSym` fan-in-`n` symmetric gates, where each input wire of each symmetric gate
is either a primary input variable `.inl idx` or a Boolean constant `.inr b`. -/
@[ext]
structure SymLayerCircuit (n : ℕ) where
  /-- Number of bottom-layer fan-in-`n` symmetric gates. -/
  numSym : ℕ
  /-- Symmetric Boolean function computed by each bottom-layer gate. -/
  sym : Fin numSym → BooleanFunction n
  /-- Proof that each bottom-layer gate computes a symmetric Boolean function. -/
  sym_isSymmetric : ∀ j, (sym j).IsSymmetric
  /-- Input wiring of each bottom-layer symmetric gate (primary variable or constant). -/
  sel : Fin numSym → Fin n → Fin n ⊕ Bool
  /-- Top unbounded-fan-in De Morgan circuit reading the `numSym` symmetric gate outputs. -/
  top : UnboundedCircuit (Fin numSym)

/-- Evaluate a `SymLayerCircuit` on an `n`-bit input string `x`. -/
def SymLayerCircuit.eval {n : ℕ} (C : SymLayerCircuit n) (x : BitString n) : Bool :=
  C.top.eval (fun j ↦ C.sym j (fun i ↦ match C.sel j i with | .inl idx => x idx | .inr b => b))

theorem SymLayerCircuit.eval_apply {n : ℕ} (C : SymLayerCircuit n) (x : BitString n) :
    C.eval x =
      C.top.eval
        (fun j ↦ C.sym j (fun i ↦ match C.sel j i with | .inl idx => x idx | .inr b => b)) := by
  unfold SymLayerCircuit.eval; rfl

private lemma isSymmetric_weight_testBit (n ℓ : ℕ) :
    BooleanFunction.IsSymmetric (fun z : BitString n ↦ (weight z).testBit ℓ) := by
  intro x y hxy
  simp [hxy]

private lemma clog_two_le (k : ℕ) : Nat.clog 2 k ≤ k :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)

private lemma two_pow_clog_le_two_mul {m : ℕ} (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  have hclog : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
    Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) m))
  calc 2 ^ Nat.clog 2 m ≤ 2 ^ (Nat.log 2 m + 1) := Nat.pow_le_pow_right (by norm_num) hclog
    _ = 2 * 2 ^ Nat.log 2 m := by rw [pow_succ']
    _ ≤ 2 * m := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

private lemma clog_mul_two_pow_le (a k : ℕ) :
    Nat.clog 2 (2 ^ k * a) ≤ Nat.clog 2 a + k := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add, mul_comm (2 ^ Nat.clog 2 a)]
  exact Nat.mul_le_mul_left (2 ^ k) (Nat.le_pow_clog (by norm_num) a)

private lemma prime_mod_circuit_exists (n : ℕ) (w : Fin n → ℤ) (t : ℤ) (p : ℕ)
    (hp_pos : 0 < p) (hp_le : p ≤ 16 * (n + 5) ^ 2) :
    let N := 16 * (n + 5) ^ 2
    let Lp := Nat.clog 2 (N + 1)
    let Ln := Nat.clog 2 (n + 1) + 1
    let M := Lp * Ln
    ∃ (sym : Fin M → BooleanFunction n) (sel : Fin M → Fin n → Fin n ⊕ Bool)
      (U : UnboundedCircuit (Fin M)),
      (∀ j, (sym j).IsSymmetric) ∧
      U.altDepth ≤ 156 ∧
      U.size ≤ 3090 * (n + 8) ^ 80 ∧
      ∀ x : BitString n,
        U.eval (fun j ↦ sym j (fun i ↦ match sel j i with | .inl idx => x idx | .inr b => b)) =
          decide (((∑ i : Fin n, if x i then w i else 0) % (p : ℤ)) = t % (p : ℤ)) := by
  intro N Lp Ln M
  let B : ℕ := Lp + Ln
  let wp : Fin n → ℕ := fun i ↦ (w i % (p : ℤ)).toNat
  let tp : ℕ := (t % (p : ℤ)).toNat
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  have hwp_cast : ∀ i : Fin n, (wp i : ℤ) = w i % (p : ℤ) := fun i ↦
    Int.toNat_of_nonneg (Int.emod_nonneg (w i) (ne_of_gt hpZ))
  have htp_cast : (tp : ℤ) = t % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hpZ))
  have hwp_lt : ∀ i : Fin n, wp i < p := fun i ↦ by
    have := Int.emod_lt_of_pos (w i) hpZ
    have := hwp_cast i
    omega
  have htp_lt : tp < p := by
    have := Int.emod_lt_of_pos t hpZ
    have := htp_cast
    omega
  have hN_lt_pow : N < 2 ^ Lp := by
    have h : N + 1 ≤ 2 ^ Lp := Nat.le_pow_clog (by norm_num : 1 < 2) (N + 1)
    omega
  have hn_lt_pow : n < 2 ^ Ln := by
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)
    have : 2 ^ Ln = 2 * 2 ^ Nat.clog 2 (n + 1) := by dsimp only [Ln]; rw [pow_succ']
    omega
  have hLn_pos : 0 < Ln := by dsimp only [Ln]; omega
  let sym : Fin M → BooleanFunction n := fun idx z ↦ (weight z).testBit (idx.val % Ln)
  let sel : Fin M → Fin n → Fin n ⊕ Bool := fun idx i ↦
    if (wp i).testBit (idx.val / Ln) then .inl i else .inr false
  have hsym_isSym : ∀ idx, (sym idx).IsSymmetric := fun idx ↦
    isSymmetric_weight_testBit n (idx.val % Ln)
  let xs : Fin Lp → Fin B → Circuit (Fin M) := fun k j ↦
    if h : k.val ≤ j.val ∧ j.val - k.val < Ln then
      Circuit.var ⟨k.val * Ln + (j.val - k.val), by
        dsimp only [M]; have hk : k.val + 1 ≤ Lp := k.isLt; nlinarith⟩
    else Circuit.const false
  have hxs_bd : ∀ k j, BoundedCircuit 0 (xs k j) := by
    intro k j; dsimp only [xs]; split_ifs
    · exact boundedCircuit_var _
    · exact boundedCircuit_const false
  let addOut : Fin B → Circuit (Fin M) := multiAddCircuit xs
  let D : ℕ := 12 * Nat.clog 2 (max Lp 1) + 2 * Nat.clog 2 (max B 1) + 7
  have hadd_bd : ∀ j : Fin B, BoundedCircuit D (addOut j) := fun j ↦ by
    simpa [D] using multiAddCircuit_bounded xs hxs_bd j
  let L : ℕ := Nat.clog 2 (n + 5) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_le : L ≤ n + 6 := by
    have h1 : Nat.clog 2 (n + 5) ≤ n + 5 := clog_two_le (n + 5)
    dsimp only [L]; omega
  have hLp_le : Lp ≤ 7 * L := by
    dsimp only [Lp, N]
    refine Nat.clog_le_of_le_pow ?_
    have hpow : n + 5 ≤ 2 ^ Nat.clog 2 (n + 5) := Nat.le_pow_clog (by norm_num) (n + 5)
    have hsq : (n + 5) ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (n + 5)) := by
      calc (n + 5) ^ 2 ≤ (2 ^ Nat.clog 2 (n + 5)) ^ 2 := Nat.pow_le_pow_left hpow 2
        _ = 2 ^ (2 * Nat.clog 2 (n + 5)) := by rw [← pow_mul, mul_comm]
    have h32 : 16 * (n + 5) ^ 2 + 1 ≤ 2 ^ (2 * Nat.clog 2 (n + 5) + 5) := by
      rw [pow_add]
      have hpos : 1 ≤ 2 ^ (2 * Nat.clog 2 (n + 5)) := Nat.one_le_two_pow
      nlinarith [show (2 : ℕ) ^ 5 = 32 by norm_num]
    refine le_trans h32 (Nat.pow_le_pow_right (by norm_num) ?_)
    dsimp only [L]; omega
  have hLn_le : Ln ≤ L := by
    dsimp only [Ln, L]
    exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
  have hB_le : B ≤ 8 * L := by dsimp only [B]; omega
  let b : ℕ := max (Nat.log 2 L) 1
  have hb_pos : 1 ≤ b := le_max_right _ _
  have hclogL_le : Nat.clog 2 L ≤ b + 1 := by
    have h1 : Nat.clog 2 L ≤ Nat.log 2 L + 1 := by
      refine Nat.clog_le_of_le_pow ?_
      exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) L)
    dsimp only [b]; omega
  have hD_le : D ≤ 77 * b := by
    have h1 : Nat.clog 2 (max Lp 1) ≤ Nat.clog 2 L + 3 := by
      have hm : max Lp 1 ≤ 2 ^ 3 * L := by omega
      exact le_trans (Nat.clog_mono_right 2 hm) (clog_mul_two_pow_le L 3)
    have h2 : Nat.clog 2 (max B 1) ≤ Nat.clog 2 L + 3 := by
      have hm : max B 1 ≤ 2 ^ 3 * L := by omega
      exact le_trans (Nat.clog_mono_right 2 hm) (clog_mul_two_pow_le L 3)
    dsimp only [D]
    omega
  have h2b_le : 2 ^ b ≤ L + 2 := by
    dsimp only [b]
    by_cases hlog : 1 ≤ Nat.log 2 L
    · rw [max_eq_left hlog]
      exact le_trans (Nat.pow_log_le_self 2 (by omega)) (by omega)
    · have : Nat.log 2 L = 0 := by omega
      rw [this]; norm_num
  have h22b_le : 2 ^ (2 ^ b) ≤ 4 * (n + 5) := by
    dsimp only [b]
    by_cases hlog : 1 ≤ Nat.log 2 L
    · rw [max_eq_left hlog]
      have h1 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
      calc 2 ^ (2 ^ Nat.log 2 L) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h1
        _ = 2 * 2 ^ Nat.clog 2 (n + 5) := by dsimp only [L]; rw [pow_succ']
        _ ≤ 2 * (2 * (n + 5)) := Nat.mul_le_mul_left 2 (two_pow_clog_le_two_mul (by omega))
        _ = 4 * (n + 5) := by ring
    · have : Nat.log 2 L = 0 := by omega
      rw [this]; norm_num
  have hadd_size : ∀ j : Fin B, (addOut j).size ≤ (n + 8) ^ 77 := by
    intro j
    have hsz := (hadd_bd j).2
    calc (addOut j).size ≤ 2 ^ D := by omega
      _ ≤ 2 ^ (77 * b) := Nat.pow_le_pow_right (by norm_num) hD_le
      _ = (2 ^ b) ^ 77 := by rw [mul_comm, pow_mul]
      _ ≤ (L + 2) ^ 77 := Nat.pow_le_pow_left h2b_le 77
      _ ≤ (n + 8) ^ 77 := Nat.pow_le_pow_left (by omega) 77
  have hUbit_exists : ∀ j : Fin B, ∃ Uj : UnboundedCircuit (Fin M),
      Uj.altDepth ≤ 154 ∧
      Uj.size ≤ 77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) ∧
      ∀ v : Fin M → Bool, Uj.eval v = (addOut j).eval v := by
    intro j
    have hdep : (addOut j).depth ≤ 77 * b := le_trans (hadd_bd j).1 hD_le
    obtain ⟨Uj, hUj_dep, hUj_sz, hUj_ev⟩ := circuit_to_unbounded_blockDNF (addOut j) 77 b hdep
    refine ⟨Uj, hUj_dep, ?_, hUj_ev⟩
    calc Uj.size ≤ 77 * (addOut j).size * (2 ^ b + 2 ^ (2 ^ b) + 1) := hUj_sz
      _ ≤ 77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left 77 (hadd_size j)) ?_
          omega
  let Ubit : Fin B → UnboundedCircuit (Fin M) := fun j ↦ (hUbit_exists j).choose
  have hUbit_dep : ∀ j, (Ubit j).altDepth ≤ 154 := fun j ↦ (hUbit_exists j).choose_spec.1
  have hUbit_sz : ∀ j, (Ubit j).size ≤ 77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) :=
    fun j ↦ (hUbit_exists j).choose_spec.2.1
  have hUbit_ev : ∀ j v, (Ubit j).eval v = (addOut j).eval v :=
    fun j v ↦ (hUbit_exists j).choose_spec.2.2 v
  have hq_exists : ∀ q : Fin (n + 1), ∃ Uq : UnboundedCircuit (Fin M),
      Uq.altDepth ≤ 155 ∧
      Uq.size ≤ B * (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) + 1 ∧
      ∀ v : Fin M → Bool, Uq.eval v =
        decide (q.val * p + tp < 2 ^ B ∧
          bitsVal (fun j ↦ (addOut j).eval v) = q.val * p + tp) := by
    intro q
    let target : ℕ := q.val * p + tp
    by_cases hlt : target < 2 ^ B
    · let bitEq : Fin B → UnboundedCircuit (Fin M) := fun j ↦
        if target.testBit j.val then Ubit j else ucCompl (Ubit j)
      obtain ⟨Uq, hUq_sz, hUq_dep, hUq_ev⟩ := ucBigInf_exists bitEq
      refine ⟨Uq, ?_, ?_, ?_⟩
      · refine le_trans hUq_dep ?_
        have hsup : (Finset.univ.sup fun j : Fin B ↦ (bitEq j).altDepth) ≤ 154 := by
          refine Finset.sup_le fun j _ ↦ ?_
          dsimp only [bitEq]; split_ifs
          · exact hUbit_dep j
          · rw [ucCompl_altDepth]; exact hUbit_dep j
        omega
      · rw [hUq_sz]
        have hsum : ∑ j : Fin B, (bitEq j).size ≤
            B * (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) := by
          calc ∑ j : Fin B, (bitEq j).size
              ≤ ∑ _j : Fin B, (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                dsimp only [bitEq]; split_ifs
                · exact le_trans (hUbit_sz j) (Nat.le_succ _)
                · rw [ucCompl_size]; exact Nat.add_le_add_right (hUbit_sz j) 1
            _ = B * (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) := by simp
        omega
      · intro v
        rw [hUq_ev, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro hall
          refine ⟨hlt, eq_of_testBit_eq (bitsVal_lt _) hlt fun j ↦ ?_⟩
          rw [testBit_bitsVal]
          have hj := hall j
          dsimp only [bitEq] at hj
          split_ifs at hj with htb
          · rw [hUbit_ev] at hj; rw [hj, htb]
          · rw [ucCompl_eval, hUbit_ev] at hj
            have htf : target.testBit j.val = false := Bool.eq_false_iff.mpr htb
            cases h : (addOut j).eval v
            · exact htf.symm
            · simp [h] at hj
        · rintro ⟨_, heq⟩ j
          dsimp only [bitEq]
          have htb : (addOut j).eval v = target.testBit j.val := by
            rw [← testBit_bitsVal B (fun r ↦ (addOut r).eval v) j, heq]
          split_ifs with ht
          · rw [hUbit_ev, htb, ht]
          · rw [ucCompl_eval, hUbit_ev, htb, Bool.eq_false_iff.mpr ht]; rfl
    · refine ⟨ucConst false, by simp [ucConst_altDepth], by simp [ucConst_size], fun v ↦ ?_⟩
      simp [ucConst_eval, target, hlt]
  let Uq : Fin (n + 1) → UnboundedCircuit (Fin M) := fun q ↦ (hq_exists q).choose
  obtain ⟨U, hU_sz, hU_dep, hU_ev⟩ := ucBigSup_exists Uq
  refine ⟨sym, sel, U, hsym_isSym, ?_, ?_, ?_⟩
  · refine le_trans hU_dep ?_
    have hsup : (Finset.univ.sup fun q : Fin (n + 1) ↦ (Uq q).altDepth) ≤ 155 :=
      Finset.sup_le fun q _ ↦ (hq_exists q).choose_spec.1
    omega
  · rw [hU_sz]
    have hsum : ∑ q : Fin (n + 1), (Uq q).size ≤
        (n + 1) * (B * (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) + 1) := by
      calc ∑ q : Fin (n + 1), (Uq q).size
          ≤ ∑ _q : Fin (n + 1), (B * (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) + 1) :=
            Finset.sum_le_sum fun q _ ↦ (hq_exists q).choose_spec.2.1
        _ = (n + 1) * (B * (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) + 1) := by simp
    have hbound1 : B * (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) + 1 ≤
        3089 * (n + 8) ^ 79 := by
      have h5 : 5 * (n + 5) + 4 ≤ 5 * (n + 8) := by omega
      have h8 : B ≤ 8 * (n + 8) := by omega
      have h1 : 77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1 ≤ 386 * (n + 8) ^ 78 := by
        have hstep : 77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) ≤ 385 * (n + 8) ^ 78 := by
          calc 77 * (n + 8) ^ 77 * (5 * (n + 5) + 4)
              ≤ 77 * (n + 8) ^ 77 * (5 * (n + 8)) := Nat.mul_le_mul_left _ h5
            _ = 385 * (n + 8) ^ 78 := by
                rw [mul_mul_mul_comm, ← pow_succ]; rfl
        have h78 : 1 ≤ (n + 8) ^ 78 := one_le_pow₀ (by omega)
        omega
      have h79 : 1 ≤ (n + 8) ^ 79 := one_le_pow₀ (by omega)
      calc B * (77 * (n + 8) ^ 77 * (5 * (n + 5) + 4) + 1) + 1
          ≤ (8 * (n + 8)) * (386 * (n + 8) ^ 78) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul h8 h1) 1
        _ = 3088 * (n + 8) ^ 79 + 1 := by rw [mul_mul_mul_comm, ← pow_succ']; rfl
        _ ≤ 3089 * (n + 8) ^ 79 := by omega
    have h80 : 1 ≤ (n + 8) ^ 80 := one_le_pow₀ (by omega)
    calc (∑ q : Fin (n + 1), (Uq q).size) + 1
        ≤ (n + 1) * (3089 * (n + 8) ^ 79) + 1 :=
          Nat.add_le_add_right (le_trans hsum (Nat.mul_le_mul_left _ hbound1)) 1
      _ ≤ (n + 8) * (3089 * (n + 8) ^ 79) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1
      _ = 3089 * (n + 8) ^ 80 + 1 := by rw [mul_left_comm, ← pow_succ']
      _ ≤ 3090 * (n + 8) ^ 80 := by omega
  · intro x
    let v : Fin M → Bool := fun idx ↦
      sym idx (fun i ↦ match sel idx i with | .inl j => x j | .inr b => b)
    let Sp : ℕ := ∑ i : Fin n, if x i then wp i else 0
    have hSp_lt : Sp < 2 ^ B := by
      have hle : Sp ≤ n * N := by
        calc Sp ≤ ∑ _i : Fin n, N := Finset.sum_le_sum fun i _ ↦ by
                split_ifs
                · exact le_trans (le_of_lt (hwp_lt i)) hp_le
                · exact Nat.zero_le _
          _ = n * N := by simp
      calc Sp ≤ n * N := hle
        _ < 2 ^ Ln * 2 ^ Lp := Nat.mul_lt_mul'' hn_lt_pow hN_lt_pow
        _ = 2 ^ B := by rw [← pow_add]; dsimp only [B]; ring_nf
    have hadd_eq : bitsVal (fun j ↦ (addOut j).eval v) = Sp := by
      dsimp only [addOut]
      rw [multiAddCircuit_eval]
      have hterm : ∀ k : Fin Lp,
          bitsVal (fun j ↦ (xs k j).eval v) =
            2 ^ k.val * weight (fun i : Fin n ↦ if (wp i).testBit k.val then x i else false) := by
        intro k
        let zk : BitString n := fun i ↦ if (wp i).testBit k.val then x i else false
        have hw_lt : weight zk < 2 ^ Ln :=
          lt_of_le_of_lt ((Finset.card_filter_le _ _).trans_eq (by simp)) hn_lt_pow
        have hv_bit : ∀ (ℓ : Fin Ln),
            v ⟨k.val * Ln + ℓ.val, by dsimp only [M]; have hk := k.isLt; nlinarith [ℓ.isLt]⟩ =
              (weight zk).testBit ℓ.val := fun ℓ ↦ by
          dsimp only [v, sym, sel]
          have hdiv : (k.val * Ln + ℓ.val) / Ln = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hLn_pos, Nat.div_eq_of_lt ℓ.isLt, Nat.add_zero]
          have hmod : (k.val * Ln + ℓ.val) % Ln = ℓ.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ℓ.isLt]
          simp only [hdiv, hmod]
          congr 2; funext i; dsimp only [zk]; split_ifs <;> rfl
        have hxs_eval : ∀ j : Fin B, (xs k j).eval v =
            if _h : k.val ≤ j.val ∧ j.val - k.val < Ln then
              (weight zk).testBit (j.val - k.val)
            else false := fun j ↦ by
          dsimp only [xs]; split_ifs with h
          · rw [Circuit.eval_var]; exact hv_bit ⟨j.val - k.val, h.2⟩
          · exact Circuit.eval_const false v
        have hbits : bitsVal (fun j ↦ (xs k j).eval v) =
            ∑ ℓ : Fin Ln, if (weight zk).testBit ℓ.val then 2 ^ (k.val + ℓ.val) else 0 := by
          rw [bitsVal_eq_sum]
          symm
          refine Finset.sum_bij_ne_zero (fun ℓ _ _ ↦ ⟨k.val + ℓ.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _ _; exact Finset.mem_univ _
          · intro ℓ₁ _ _ ℓ₂ _ _ heq
            ext; have := congr_arg Fin.val heq; dsimp at this; omega
          · intro j _ hne
            simp only [hxs_eval] at hne
            by_cases hcond : k.val ≤ j.val ∧ j.val - k.val < Ln
            · simp only [hcond] at hne
              refine ⟨⟨j.val - k.val, hcond.2⟩, Finset.mem_univ _, ?_, by ext; dsimp; omega⟩
              simpa [show k.val + (j.val - k.val) = j.val by omega] using hne
            · simp [hcond] at hne
          · intro ℓ _ _
            have hcond : k.val ≤ k.val + ℓ.val ∧ (k.val + ℓ.val) - k.val < Ln := by omega
            simp [hxs_eval, hcond]
        rw [hbits]
        conv_rhs => rw [← bitsVal_testBit Ln (weight zk) hw_lt]
        rw [bitsVal_eq_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        split_ifs <;> simp [pow_add]
      simp_rw [hterm]
      have hswap : ∑ k : Fin Lp, 2 ^ k.val *
            weight (fun i : Fin n ↦ if (wp i).testBit k.val then x i else false) = Sp := by
        have hw_sum : ∀ k : Fin Lp,
            weight (fun i : Fin n ↦ if (wp i).testBit k.val then x i else false) =
              ∑ i : Fin n, if x i ∧ (wp i).testBit k.val then 1 else 0 := by
          intro k
          rw [Cslib.BitString.weight, Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          cases x i <;> cases (wp i).testBit k.val <;> simp
        simp_rw [hw_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        dsimp only [Sp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases hx : x i
        · simp
        · simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
          exact bitsVal_testBit Lp (wp i)
            (lt_of_lt_of_le (hwp_lt i) (le_trans hp_le (le_of_lt hN_lt_pow)))
      rw [hswap, Nat.mod_eq_of_lt hSp_lt]
    rw [hU_ev v, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hSp_mod : ((∑ i : Fin n, if x i then w i else 0) % (p : ℤ)) = ((Sp % p : ℕ) : ℤ) := by
      have hcong : ((Sp : ℤ) % (p : ℤ)) = ((∑ i : Fin n, if x i then w i else 0) % (p : ℤ)) := by
        dsimp only [Sp]
        rw [Nat.cast_sum]
        conv_lhs => rw [Finset.sum_int_mod]
        conv_rhs => rw [Finset.sum_int_mod]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases x i
        · simp
        · simp [hwp_cast i]
      rw [← hcong, Int.natCast_emod]
    rw [hSp_mod, ← htp_cast, Int.ofNat_inj]
    constructor
    · rintro ⟨q, hq⟩
      rw [(hq_exists q).choose_spec.2.2 v, decide_eq_true_eq, hadd_eq] at hq
      rw [hq.2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt htp_lt]
    · intro hmod
      have hdiv_le : Sp / p < n + 1 := by
        have hle : Sp ≤ n * p := by
          calc Sp ≤ ∑ _i : Fin n, p := Finset.sum_le_sum fun i _ ↦ by
                  split_ifs
                  · exact le_of_lt (hwp_lt i)
                  · exact Nat.zero_le _
            _ = n * p := by simp
        have h1 : Sp / p ≤ n := Nat.div_le_of_le_mul (by linarith)
        omega
      refine ⟨⟨Sp / p, hdiv_le⟩, ?_⟩
      rw [(hq_exists ⟨Sp / p, hdiv_le⟩).choose_spec.2.2 v, decide_eq_true_eq, hadd_eq]
      have hdm : Sp = Sp / p * p + tp := by
        have := Nat.div_add_mod Sp p
        rw [hmod, mul_comm] at this
        omega
      exact ⟨hdm ▸ hSp_lt, hdm⟩

private lemma abs_weighted_sum_sub_le {n : ℕ} (w : Fin n → ℤ) (t : ℤ) (x : BitString n)
    (hw_bd : ∀ i : Fin n, |w i| ≤ ((n + 1).factorial : ℤ))
    (ht_bd : |t| ≤ ((n + 1).factorial : ℤ)) :
    |(∑ i : Fin n, if x i then w i else 0) - t| ≤ ((n + 1) * (n + 1).factorial : ℤ) := by
  have h1 : |∑ i : Fin n, if x i then w i else 0| ≤ ∑ i : Fin n, |if x i then w i else 0| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i : Fin n, |if x i then w i else 0| ≤ ∑ _i : Fin n, ((n + 1).factorial : ℤ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact hw_bd i
    · simp
  have h3 : |(∑ i : Fin n, if x i then w i else 0) - t| ≤
      |∑ i : Fin n, if x i then w i else 0| + |t| := abs_sub _ _
  have hsum : (∑ _i : Fin n, ((n + 1).factorial : ℤ)) + ((n + 1).factorial : ℤ) =
      ((n + 1) * (n + 1).factorial : ℤ) := by simp; ring
  linarith

private lemma lemma7_top_size_bound (n P : ℕ) (hP : P ≤ 17 * (n + 8) ^ 2) :
    P * (3090 * (n + 8) ^ 80) + 1 ≤ 52531 * 8 ^ 82 * (n + 1) ^ 82 := by
  have hn8_pow : (n + 8) ^ 82 ≤ 8 ^ 82 * (n + 1) ^ 82 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 82
  have h82 : 1 ≤ (n + 8) ^ 82 := one_le_pow₀ (by omega)
  calc P * (3090 * (n + 8) ^ 80) + 1
      ≤ (17 * (n + 8) ^ 2) * (3090 * (n + 8) ^ 80) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hP) 1
    _ = 52530 * (n + 8) ^ 82 + 1 := by rw [mul_mul_mul_comm, ← pow_add]; rfl
    _ ≤ 52531 * (n + 8) ^ 82 := by omega
    _ ≤ 52531 * (8 ^ 82 * (n + 1) ^ 82) := Nat.mul_le_mul_left _ hn8_pow
    _ = 52531 * 8 ^ 82 * (n + 1) ^ 82 := by rw [← mul_assoc]

private lemma lemma7_numSym_bound (n P : ℕ) (hP : P ≤ 17 * (n + 8) ^ 2) :
    P * (Nat.clog 2 (16 * (n + 5) ^ 2 + 1) * (Nat.clog 2 (n + 1) + 1)) ≤
      52531 * 8 ^ 82 * (n + 1) ^ 82 := by
  have hn8_pow : (n + 8) ^ 82 ≤ 8 ^ 82 * (n + 1) ^ 82 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 82
  have hLp_le : Nat.clog 2 (16 * (n + 5) ^ 2 + 1) ≤ 7 * (n + 8) := by
    refine Nat.clog_le_of_le_pow ?_
    have hsq : (n + 5) ^ 2 ≤ 2 ^ (n + 5) := sq_le_two_pow_of_four_le (n + 5) (by omega)
    have hpos : 1 ≤ 2 ^ (n + 5) := Nat.one_le_two_pow
    calc 16 * (n + 5) ^ 2 + 1 ≤ 16 * 2 ^ (n + 5) + 1 := by omega
      _ ≤ 32 * 2 ^ (n + 5) := by omega
      _ = 2 ^ 5 * 2 ^ (n + 5) := rfl
      _ = 2 ^ (5 + (n + 5)) := (pow_add 2 5 (n + 5)).symm
      _ ≤ 2 ^ (7 * (n + 8)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLn_le : Nat.clog 2 (n + 1) + 1 ≤ n + 8 := by
    have := clog_two_le (n + 1); omega
  have hM_le : Nat.clog 2 (16 * (n + 5) ^ 2 + 1) * (Nat.clog 2 (n + 1) + 1) ≤
      7 * (n + 8) ^ 2 := by
    calc _ ≤ (7 * (n + 8)) * (n + 8) := Nat.mul_le_mul hLp_le hLn_le
      _ = 7 * (n + 8) ^ 2 := by rw [mul_assoc, sq]
  have h4_le_82 : (n + 8) ^ 4 ≤ (n + 8) ^ 82 := Nat.pow_le_pow_right (by omega) (by omega)
  calc P * (Nat.clog 2 (16 * (n + 5) ^ 2 + 1) * (Nat.clog 2 (n + 1) + 1))
      ≤ (17 * (n + 8) ^ 2) * (7 * (n + 8) ^ 2) := Nat.mul_le_mul hP hM_le
    _ = 119 * (n + 8) ^ 4 := by rw [mul_mul_mul_comm, ← pow_add]; rfl
    _ ≤ 52531 * (n + 8) ^ 82 := Nat.mul_le_mul (by decide) h4_le_82
    _ ≤ 52531 * (8 ^ 82 * (n + 1) ^ 82) := Nat.mul_le_mul_left _ hn8_pow
    _ = 52531 * 8 ^ 82 * (n + 1) ^ 82 := by rw [← mul_assoc]

/-- **Lemma 7** (Oliveira–Santhanam–Srinivasan, CCC 2019). Any exact threshold function on `n`
variables can be computed by a constant-depth, polynomial-size unbounded-fan-in circuit over a
single bottom layer of fan-in-`n` symmetric gates. -/
theorem lemma7_exactThreshold_over_symmetric :
    ∃ (d₀ C₀ K₀ : ℕ), ∀ (n : ℕ) (f : BooleanFunction n),
      IsExactThresholdFun n f →
      ∃ C : SymLayerCircuit n,
        C.top.altDepth ≤ d₀ ∧
        C.top.size ≤ C₀ * (n + 1) ^ K₀ ∧
        C.numSym ≤ C₀ * (n + 1) ^ K₀ ∧
        ∀ x : BitString n, C.eval x = f x := by
  refine ⟨157, 52531 * 8 ^ 82, 82, fun n f hf ↦ ?_⟩
  obtain ⟨w, t, hw_bd, ht_bd, hfw⟩ := exists_int_weights_of_isExactThresholdFun hf
  let N : ℕ := 16 * (n + 5) ^ 2
  let Lp : ℕ := Nat.clog 2 (N + 1)
  let Ln : ℕ := Nat.clog 2 (n + 1) + 1
  let M : ℕ := Lp * Ln
  have hLp_pos : 0 < Lp := Nat.clog_pos (by norm_num) (by
    dsimp only [N]
    have : 0 < (n + 5) ^ 2 := by positivity
    omega)
  have hLn_pos : 0 < Ln := by dsimp only [Ln]; omega
  have hM_pos : 0 < M := Nat.mul_pos hLp_pos hLn_pos
  let Pset : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let Plist : List ℕ := Pset.toList
  have hPlist_len : Plist.length ≤ N + 1 := by
    calc Plist.length = Pset.card := Finset.length_toList _
      _ ≤ (Finset.range (N + 1)).card := Finset.card_filter_le _ _
      _ = N + 1 := Finset.card_range _
  have hprime_data : ∀ idx : Fin Plist.length,
      ∃ (sym : Fin M → BooleanFunction n) (sel : Fin M → Fin n → Fin n ⊕ Bool)
        (U : UnboundedCircuit (Fin M)),
        (∀ j, (sym j).IsSymmetric) ∧
        U.altDepth ≤ 156 ∧
        U.size ≤ 3090 * (n + 8) ^ 80 ∧
        ∀ x : BitString n,
          U.eval (fun j ↦ sym j (fun i ↦ match sel j i with | .inl r => x r | .inr b => b)) =
            decide (((∑ i : Fin n, if x i then w i else 0) % (Plist[idx.val] : ℤ)) =
              t % (Plist[idx.val] : ℤ)) := by
    intro idx
    have hmem : Plist[idx.val] ∈ Pset := Finset.mem_toList.mp (List.getElem_mem _)
    have hp_lt : Plist[idx.val] < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    have hp_prime : Plist[idx.val].Prime := (Finset.mem_filter.mp hmem).2
    exact prime_mod_circuit_exists n w t Plist[idx.val] hp_prime.pos (by omega)
  let symP : Fin Plist.length → Fin M → BooleanFunction n := fun idx ↦ (hprime_data idx).choose
  let selP : Fin Plist.length → Fin M → Fin n → Fin n ⊕ Bool :=
    fun idx ↦ (hprime_data idx).choose_spec.choose
  let UP : Fin Plist.length → UnboundedCircuit (Fin M) :=
    fun idx ↦ (hprime_data idx).choose_spec.choose_spec.choose
  have hsymP_sym : ∀ idx j, (symP idx j).IsSymmetric :=
    fun idx ↦ (hprime_data idx).choose_spec.choose_spec.choose_spec.1
  have hUP_dep : ∀ idx, (UP idx).altDepth ≤ 156 :=
    fun idx ↦ (hprime_data idx).choose_spec.choose_spec.choose_spec.2.1
  have hUP_sz : ∀ idx, (UP idx).size ≤ 3090 * (n + 8) ^ 80 :=
    fun idx ↦ (hprime_data idx).choose_spec.choose_spec.choose_spec.2.2.1
  have hUP_ev : ∀ (idx : Fin Plist.length) (x : BitString n),
      (UP idx).eval (fun j ↦ symP idx j
        (fun i ↦ match selP idx j i with | .inl r => x r | .inr b => b)) =
      decide (((∑ i : Fin n, if x i then w i else 0) % (Plist[idx.val] : ℤ)) =
        t % (Plist[idx.val] : ℤ)) :=
    fun idx ↦ (hprime_data idx).choose_spec.choose_spec.choose_spec.2.2.2
  let numSym : ℕ := Plist.length * M
  let symAll : Fin numSym → BooleanFunction n := fun r ↦
    symP ⟨r.val / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr r.isLt⟩ ⟨r.val % M, Nat.mod_lt _ hM_pos⟩
  let selAll : Fin numSym → Fin n → Fin n ⊕ Bool := fun r ↦
    selP ⟨r.val / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr r.isLt⟩ ⟨r.val % M, Nat.mod_lt _ hM_pos⟩
  let liftedU : Fin Plist.length → UnboundedCircuit (Fin numSym) := fun idx ↦
    ucMapInput (fun j : Fin M ↦ ⟨idx.val * M + j.val, by
      dsimp only [numSym]; have hidx : idx.val + 1 ≤ Plist.length := idx.isLt
      nlinarith [j.isLt]⟩) (UP idx)
  obtain ⟨top, htop_sz, htop_dep, htop_ev⟩ := ucBigInf_exists liftedU
  let C : SymLayerCircuit n :=
    { numSym := numSym
      sym := symAll
      sym_isSymmetric := fun r ↦ hsymP_sym _ _
      sel := selAll
      top := top }
  have hP_le : Plist.length ≤ 17 * (n + 8) ^ 2 := by
    have h1 : N + 1 ≤ 17 * (n + 8) ^ 2 := by
      dsimp only [N]
      have hsq : (n + 5) ^ 2 ≤ (n + 8) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hpos : 1 ≤ (n + 8) ^ 2 := one_le_pow₀ (by omega)
      omega
    exact le_trans hPlist_len h1
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · refine le_trans htop_dep ?_
    have hsup : (Finset.univ.sup fun idx : Fin Plist.length ↦ (liftedU idx).altDepth) ≤ 156 := by
      refine Finset.sup_le fun idx _ ↦ ?_
      dsimp only [liftedU]; rw [ucMapInput_altDepth]
      exact hUP_dep idx
    omega
  · change top.size ≤ 52531 * 8 ^ 82 * (n + 1) ^ 82
    rw [htop_sz]
    have hsum : ∑ idx : Fin Plist.length, (liftedU idx).size ≤
        Plist.length * (3090 * (n + 8) ^ 80) := by
      calc ∑ idx : Fin Plist.length, (liftedU idx).size
          ≤ ∑ _idx : Fin Plist.length, (3090 * (n + 8) ^ 80) := Finset.sum_le_sum fun idx _ ↦ by
              dsimp only [liftedU]; rw [ucMapInput_size]; exact hUP_sz idx
        _ = Plist.length * (3090 * (n + 8) ^ 80) := by simp
    exact le_trans (Nat.add_le_add_right hsum 1) (lemma7_top_size_bound n Plist.length hP_le)
  · exact lemma7_numSym_bound n Plist.length hP_le
  · intro x
    rw [SymLayerCircuit.eval_apply]
    dsimp only [C]
    rw [htop_ev, Bool.eq_iff_iff, decide_eq_true_eq, hfw x]
    have hbd := abs_weighted_sum_sub_le w t x hw_bd ht_bd
    rw [int_eq_iff_mod_primes_eq n (∑ i : Fin n, if x i then w i else 0) t hbd]
    have hlift_ev : ∀ idx : Fin Plist.length,
        (liftedU idx).eval (fun r ↦ symAll r
          (fun i ↦ match selAll r i with | .inl q => x q | .inr b => b)) =
        decide (((∑ i : Fin n, if x i then w i else 0) % (Plist[idx.val] : ℤ)) =
          t % (Plist[idx.val] : ℤ)) := by
      intro idx
      dsimp only [liftedU]; rw [ucMapInput_eval, ← hUP_ev idx x]
      congr 1; funext j
      dsimp only [Function.comp_apply, symAll, selAll]
      have hdiv : (idx.val * M + j.val) / M = idx.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (idx.val * M + j.val) % M = j.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hlt : idx.val * M + j.val < Plist.length * M := by
        have := idx.isLt; nlinarith [j.isLt]
      have hidx_eq : (⟨(idx.val * M + j.val) / M,
          (Nat.div_lt_iff_lt_mul hM_pos).mpr hlt⟩ : Fin Plist.length) = idx := Fin.ext hdiv
      have hj_eq : (⟨(idx.val * M + j.val) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = j := Fin.ext hmod
      rw [hidx_eq, hj_eq]
    constructor
    · intro hall p hp
      have hmem : p ∈ Plist := Finset.mem_toList.mpr hp
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      have h := (congrArg (· = true) (hlift_ev ⟨idx, hidx⟩)).mp (hall ⟨idx, hidx⟩)
      exact decide_eq_true_eq.mp h
    · intro hall idx
      exact (congrArg (· = true) (hlift_ev idx)).mpr
        (decide_eq_true_eq.mpr (hall Plist[idx.val] (Finset.mem_toList.mp (List.getElem_mem _))))

/-- Combined Section 2.2 corollary (**Lemmas 6 and 7**, packaged as `SymLayerCircuit`): any linear
threshold function on `n` variables can be computed by a constant-depth, polynomial-size
unbounded-fan-in circuit over a single bottom layer of fan-in-`n` symmetric gates. -/
theorem lemma6_and_7_ltf_symLayer :
    ∃ (d₀ C₀ K₀ : ℕ), ∀ (n : ℕ) (f : BooleanFunction n),
      IsLinearThresholdFun n f →
      ∃ C : SymLayerCircuit n,
        C.top.altDepth ≤ d₀ ∧
        C.top.size ≤ C₀ * (n + 1) ^ K₀ ∧
        C.numSym ≤ C₀ * (n + 1) ^ K₀ ∧
        ∀ x : BitString n, C.eval x = f x := by
  obtain ⟨C₆, K₆, h6⟩ := lemma6_ltf_or_of_exactThreshold
  obtain ⟨d₇, C₇, K₇, h7⟩ := lemma7_exactThreshold_over_symmetric
  refine ⟨d₇ + 1, C₆ * (C₇ + 1) + 1, K₆ + K₇, fun n f hf ↦ ?_⟩
  obtain ⟨m, g, hm_le, hg_exact, hg_or⟩ := h6 n f hf
  have hCj : ∀ j : Fin m, ∃ Cj : SymLayerCircuit n,
      Cj.top.altDepth ≤ d₇ ∧
      Cj.top.size ≤ C₇ * (n + 1) ^ K₇ ∧
      Cj.numSym ≤ C₇ * (n + 1) ^ K₇ ∧
      ∀ x : BitString n, Cj.eval x = g j x :=
    fun j ↦ h7 n (g j) (hg_exact j)
  let Cs : Fin m → SymLayerCircuit n := fun j ↦ (hCj j).choose
  have hCs_dep : ∀ j, (Cs j).top.altDepth ≤ d₇ := fun j ↦ (hCj j).choose_spec.1
  have hCs_sz : ∀ j, (Cs j).top.size ≤ C₇ * (n + 1) ^ K₇ := fun j ↦ (hCj j).choose_spec.2.1
  have hCs_ns : ∀ j, (Cs j).numSym ≤ C₇ * (n + 1) ^ K₇ := fun j ↦ (hCj j).choose_spec.2.2.1
  have hCs_ev : ∀ j x, (Cs j).eval x = g j x := fun j ↦ (hCj j).choose_spec.2.2.2
  let S : ℕ := C₇ * (n + 1) ^ K₇ + 1
  have hS_pos : 0 < S := by dsimp only [S]; omega
  let numSym : ℕ := m * S
  let symAll : Fin numSym → BooleanFunction n := fun r ↦
    let j : Fin m := ⟨r.val / S, (Nat.div_lt_iff_lt_mul hS_pos).mpr r.isLt⟩
    let q : ℕ := r.val % S
    if hq : q < (Cs j).numSym then (Cs j).sym ⟨q, hq⟩ else fun _ ↦ false
  let selAll : Fin numSym → Fin n → Fin n ⊕ Bool := fun r ↦
    let j : Fin m := ⟨r.val / S, (Nat.div_lt_iff_lt_mul hS_pos).mpr r.isLt⟩
    let q : ℕ := r.val % S
    if hq : q < (Cs j).numSym then (Cs j).sel ⟨q, hq⟩ else fun _ ↦ .inr false
  have hsymAll_isSym : ∀ r : Fin numSym, (symAll r).IsSymmetric := by
    intro r
    dsimp only [symAll]
    split_ifs with hq
    · exact (Cs _).sym_isSymmetric _
    · intro x y _; rfl
  let liftedU : Fin m → UnboundedCircuit (Fin numSym) := fun j ↦
    ucMapInput (fun k : Fin (Cs j).numSym ↦ ⟨j.val * S + k.val, by
      dsimp only [numSym]
      have hj : j.val + 1 ≤ m := j.isLt
      have hk : k.val < S := lt_of_lt_of_le k.isLt (Nat.le_succ_of_le (hCs_ns j))
      nlinarith⟩) (Cs j).top
  obtain ⟨top, htop_sz, htop_dep, htop_ev⟩ := ucBigSup_exists liftedU
  let C : SymLayerCircuit n :=
    { numSym := numSym
      sym := symAll
      sym_isSymmetric := hsymAll_isSym
      sel := selAll
      top := top }
  have hS_le : S ≤ (C₇ + 1) * (n + 1) ^ K₇ := by
    have h1 : 1 ≤ (n + 1) ^ K₇ := one_le_pow₀ (by omega)
    dsimp only [S]; nlinarith
  have hmS_le : m * S ≤ C₆ * (C₇ + 1) * (n + 1) ^ (K₆ + K₇) := by
    calc m * S ≤ (C₆ * (n + 1) ^ K₆) * ((C₇ + 1) * (n + 1) ^ K₇) := Nat.mul_le_mul hm_le hS_le
      _ = C₆ * (C₇ + 1) * ((n + 1) ^ K₆ * (n + 1) ^ K₇) := by rw [mul_mul_mul_comm]
      _ = C₆ * (C₇ + 1) * (n + 1) ^ (K₆ + K₇) := by rw [pow_add]
  have hpow1 : 1 ≤ (n + 1) ^ (K₆ + K₇) := one_le_pow₀ (by omega)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · refine le_trans htop_dep ?_
    have hsup : (Finset.univ.sup fun j : Fin m ↦ (liftedU j).altDepth) ≤ d₇ := by
      refine Finset.sup_le fun j _ ↦ ?_
      dsimp only [liftedU]; rw [ucMapInput_altDepth]
      exact hCs_dep j
    omega
  · change top.size ≤ (C₆ * (C₇ + 1) + 1) * (n + 1) ^ (K₆ + K₇)
    rw [htop_sz]
    have hsum : ∑ j : Fin m, (liftedU j).size ≤ m * S := by
      calc ∑ j : Fin m, (liftedU j).size
          ≤ ∑ _j : Fin m, S := Finset.sum_le_sum fun j _ ↦ by
              dsimp only [liftedU]; rw [ucMapInput_size]
              exact le_trans (hCs_sz j) (Nat.le_succ _)
        _ = m * S := by simp
    nlinarith
  · change numSym ≤ (C₆ * (C₇ + 1) + 1) * (n + 1) ^ (K₆ + K₇)
    dsimp only [numSym]
    nlinarith
  · intro x
    rw [SymLayerCircuit.eval_apply]
    dsimp only [C]
    rw [htop_ev, hg_or x]
    congr 1; apply propext
    refine exists_congr fun j ↦ ?_
    have hl : (liftedU j).eval (fun r ↦ symAll r
        (fun i ↦ match selAll r i with | .inl q => x q | .inr b => b)) = (Cs j).eval x := by
      dsimp only [liftedU]; rw [ucMapInput_eval, SymLayerCircuit.eval_apply]
      congr 1; funext k
      have hkS : k.val < S := lt_of_lt_of_le k.isLt (Nat.le_succ_of_le (hCs_ns j))
      have hdiv : (j.val * S + k.val) / S = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hkS, Nat.add_zero]
      have hmod : (j.val * S + k.val) % S = k.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hkS]
      have hlt : j.val * S + k.val < m * S := by
        have := j.isLt; nlinarith
      dsimp only [Function.comp_apply, symAll, selAll]
      have hstep : ∀ (j' : Fin m) (q : ℕ), j' = j → q = k.val →
          (if hq : q < (Cs j').numSym then (Cs j').sym ⟨q, hq⟩ else fun _ ↦ false)
            (fun i ↦ match (if hq : q < (Cs j').numSym then (Cs j').sel ⟨q, hq⟩
              else fun _ ↦ .inr false) i with | .inl q => x q | .inr b => b) =
          (Cs j).sym k (fun i ↦ match (Cs j).sel k i with | .inl q => x q | .inr b => b) := by
        rintro j' q rfl rfl
        simp only [k.isLt, ↓reduceDIte, Fin.eta]
      exact hstep ⟨(j.val * S + k.val) / S, (Nat.div_lt_iff_lt_mul hS_pos).mpr hlt⟩
        ((j.val * S + k.val) % S) (Fin.ext hdiv) hmod
    exact (congrArg (· = true) (hl.trans (hCs_ev j x))).to_iff

/-- Combined Section 2.2 corollary (**Lemmas 6 and 7**): any linear threshold function on `n`
variables can be computed by a constant-depth, polynomial-size unbounded-fan-in circuit over a
single bottom layer of fan-in-`n` symmetric gates. -/
theorem lemma6_and_7_ltf_over_symmetric :
    ∃ (d₀ C₀ K₀ : ℕ), ∀ (n : ℕ) (f : BooleanFunction n),
      IsLinearThresholdFun n f →
      ∃ (M : ℕ) (sym : Fin M → BooleanFunction n) (sel : Fin M → Fin n → Fin n ⊕ Bool)
        (C : BooleanCircuit.UnboundedCircuit (Fin M)),
        M ≤ C₀ * (n + 1) ^ K₀ ∧
        C.altDepth ≤ d₀ ∧
        C.size ≤ C₀ * (n + 1) ^ K₀ ∧
        (∀ j, (sym j).IsSymmetric) ∧
        ∀ x : BitString n,
          f x = C.eval
            (fun j ↦ sym j (fun i ↦ match sel j i with | .inl idx => x idx | .inr b => b)) := by
  obtain ⟨d₀, C₀, K₀, h⟩ := lemma6_and_7_ltf_symLayer
  refine ⟨d₀, C₀, K₀, fun n f hf ↦ ?_⟩
  obtain ⟨S, hdep, hsz, hnum, hev⟩ := h n f hf
  exact ⟨S.numSym, S.sym, S.sel, S.top, hnum, hdep, hsz, S.sym_isSymmetric,
    fun x ↦ (hev x).symm⟩

end Papers.lipics_ccc_2019_23
