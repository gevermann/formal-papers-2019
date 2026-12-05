module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.Defs
public import Papers.lipics_icalp_2019_96.TwoSidedSepEvenDT

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Totient
import Papers.lipics_icalp_2019_96.OracleLifting
import Papers.lipics_icalp_2019_96.PrefixWeightOracle
import Papers.lipics_icalp_2019_96.SeparationTools

/-!
# Relativized Two-Sided Error Separation for Even `q, k` (Theorem 1(iii))

This module lifts **Lemma 5** via `OracleLifting` and an exact-binary-coin
`BPP_{1/(k-1)}^{NP[1], A}` algorithm to prove **Theorem 1(iii)** of Watson (ICALP 2019).

## Main results

* `Papers.«lipics-icalp-2019-96».theorem1_iii_relativized`:
  `∃ A, BPPNPWithOracle A 1 (fun _ => 1 / (k - 1)) ⊈ BPPNPAboveWithOracle A q (q / k)`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

public section

/-! ### Theorem 1(iii): Relativized Oracle Separation -/

private theorem natToBits_eq_cons {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) :
    natToBits ℓ n = (n % 2 == 1) :: natToBits (ℓ - 1) (n / 2) := by
  cases ℓ with
  | zero => omega
  | succ ℓ' => rfl

private theorem two_pow_ge_mul_sq_add {h ℓ : ℕ} (hh : 2 ≤ h) (hℓ : 1 ≤ ℓ) (ϕ : ℕ) (hϕ : 1 ≤ ϕ) :
    (2 * h - 3) * (2 ^ (2 * (ℓ - 1)) + 1) * h ≤ 2 ^ (ϕ * (4 * ℓ + 4 * h + 4)) - 1 := by
  have hexp_ge : 4 * ℓ + 4 * h + 4 ≤ ϕ * (4 * ℓ + 4 * h + 4) :=
    Nat.le_mul_of_pos_left _ hϕ
  have hpow_ge : 2 ^ (4 * ℓ + 4 * h + 4) ≤ 2 ^ (ϕ * (4 * ℓ + 4 * h + 4)) :=
    Nat.pow_le_pow_right (by decide) hexp_ge
  have h2h_sq : 4 * h * h < 2 ^ (4 * h + 4) := by
    clear hℓ hϕ hexp_ge hpow_ge
    induction h with
    | zero => omega
    | succ h ih =>
      by_cases hh2 : h < 2
      · have h1 : h = 1 := by omega
        subst h1; decide
      · have hih := ih (by omega)
        have hstep : 4 * (h + 1) * (h + 1) ≤ 16 * (4 * h * h) := by nlinarith
        have hpow : 2 ^ (4 * (h + 1) + 4) = 16 * 2 ^ (4 * h + 4) := by
          rw [show 4 * (h + 1) + 4 = (4 * h + 4) + 4 by omega, pow_add]; ring
        omega
  have h1 : 2 ^ (2 * (ℓ - 1)) + 1 ≤ 2 * 2 ^ (4 * ℓ) := by
    have : 2 ^ (2 * (ℓ - 1)) ≤ 2 ^ (4 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 1 ≤ 2 ^ (4 * ℓ) := Nat.one_le_two_pow
    omega
  have h2 : (2 * h - 3) * h ≤ 2 * h * h := Nat.mul_le_mul_right h (by omega)
  have hprod : (2 * h - 3) * (2 ^ (2 * (ℓ - 1)) + 1) * h < 2 ^ (4 * ℓ + 4 * h + 4) := by
    calc (2 * h - 3) * (2 ^ (2 * (ℓ - 1)) + 1) * h
        = ((2 * h - 3) * h) * (2 ^ (2 * (ℓ - 1)) + 1) := by ring
      _ ≤ (2 * h * h) * (2 * 2 ^ (4 * ℓ)) := Nat.mul_le_mul h2 h1
      _ = (4 * h * h) * 2 ^ (4 * ℓ) := by ring
      _ < 2 ^ (4 * h + 4) * 2 ^ (4 * ℓ) :=
          Nat.mul_lt_mul_of_pos_right h2h_sq (Nat.two_pow_pos (4 * ℓ))
      _ = 2 ^ (4 * ℓ + 4 * h + 4) := by
          rw [← pow_add, show (4 * h + 4) + 4 * ℓ = 4 * ℓ + 4 * h + 4 by omega]
  omega

private theorem ladder_goodIdx_main_card {h N : ℕ} (hh2 : 2 ≤ h) {α : Fin N → Bool}
    (hα_dom : α ∈ (ladderFn (h + h) N).dom) :
    (Finset.univ.filter fun idx : Fin (2 * h - 1) =>
      (if idx.val < h then decide (idx.val + 1 ≤ ladderWtX α)
       else !(decide (idx.val - h + 1 ≤ ladderWtY α))) = (ladderFn (h + h) N).val α).card = h := by
  have h2h : (h + h) / 2 = h := by omega
  rw [mem_ladderFn_dom_iff] at hα_dom
  rcases hα_dom with ⟨hxy, hxle⟩ | ⟨hxy, hxle⟩
  · rw [h2h] at hxle
    have hval : (ladderFn (h + h) N).val α = true := by rw [ladderFn_val_eq]; simp [hxy]
    have hset : (Finset.univ.filter fun idx : Fin (2 * h - 1) =>
          (if idx.val < h then decide (idx.val + 1 ≤ ladderWtX α)
           else !(decide (idx.val - h + 1 ≤ ladderWtY α))) = (ladderFn (h + h) N).val α) =
        (Finset.univ.filter fun s : Fin (2 * h - 1) => s.val < ladderWtX α) ∪
        (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          h ≤ s.val ∧ ladderWtY α < s.val - h + 1) := by
      ext s
      simp only [hval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hs
      · simp only [decide_eq_true_eq]; omega
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun s : Fin (2 * h - 1) => s.val < ladderWtX α)
        (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          h ≤ s.val ∧ ladderWtY α < s.val - h + 1) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; omega
    have hc1 : (Finset.univ.filter fun s : Fin (2 * h - 1) => s.val < ladderWtX α).card =
        ladderWtX α := by
      have hb : (Finset.univ.filter fun s : Fin (2 * h - 1) => s.val < ladderWtX α).card =
          (Finset.range (ladderWtX α)).card :=
        Finset.card_bij (fun s _ => s.val)
          (fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
            exact hs)
          (fun _ _ _ _ he => Fin.ext he)
          (fun u hu => ⟨⟨u, by simp only [Finset.mem_range] at hu; omega⟩, by
            simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact hu, rfl⟩)
      rw [hb, Finset.card_range]
    have hc2 : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
        h ≤ s.val ∧ ladderWtY α < s.val - h + 1).card = h - ladderWtX α := by
      have hb : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          h ≤ s.val ∧ ladderWtY α < s.val - h + 1).card =
          (Finset.range (h - ladderWtX α)).card :=
        Finset.card_bij (fun s _ => s.val - h - ladderWtY α)
          (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hs ⊢; omega)
          (fun s₁ hs₁ s₂ hs₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
            exact Fin.ext (by omega))
          (fun u hu => ⟨⟨h + ladderWtY α + u, by simp at hu; omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hu ⊢; omega, by dsimp only; omega⟩)
      rw [hb, Finset.card_range]
    rw [hset, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
  · rw [h2h] at hxle
    have hval : (ladderFn (h + h) N).val α = false := by
      rw [ladderFn_val_eq, decide_eq_false_iff_not]; omega
    have hset : (Finset.univ.filter fun idx : Fin (2 * h - 1) =>
          (if idx.val < h then decide (idx.val + 1 ≤ ladderWtX α)
           else !(decide (idx.val - h + 1 ≤ ladderWtY α))) = (ladderFn (h + h) N).val α) =
        (Finset.univ.filter fun s : Fin (2 * h - 1) => ladderWtX α ≤ s.val ∧ s.val < h) ∪
        (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          h ≤ s.val ∧ s.val - h + 1 ≤ ladderWtY α) := by
      ext s
      simp only [hval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hs
      · simp only [decide_eq_false_iff_not]; omega
      · simp only [Bool.not_eq_false', decide_eq_true_eq]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun s : Fin (2 * h - 1) => ladderWtX α ≤ s.val ∧ s.val < h)
        (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          h ≤ s.val ∧ s.val - h + 1 ≤ ladderWtY α) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; omega
    have hc1 : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
        ladderWtX α ≤ s.val ∧ s.val < h).card = h - ladderWtX α := by
      have hb : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          ladderWtX α ≤ s.val ∧ s.val < h).card = (Finset.range (h - ladderWtX α)).card :=
        Finset.card_bij (fun s _ => s.val - ladderWtX α)
          (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hs ⊢; omega)
          (fun s₁ hs₁ s₂ hs₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
            exact Fin.ext (by omega))
          (fun u hu => ⟨⟨ladderWtX α + u, by simp at hu; omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hu ⊢; omega, by dsimp only; omega⟩)
      rw [hb, Finset.card_range]
    have hc2 : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
        h ≤ s.val ∧ s.val - h + 1 ≤ ladderWtY α).card = ladderWtY α := by
      have hb : (Finset.univ.filter fun s : Fin (2 * h - 1) =>
          h ≤ s.val ∧ s.val - h + 1 ≤ ladderWtY α).card =
          (Finset.range (ladderWtY α)).card :=
        Finset.card_bij (fun s _ => s.val - h)
          (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hs ⊢; omega)
          (fun s₁ hs₁ s₂ hs₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
            exact Fin.ext (by omega))
          (fun u hu => ⟨⟨h + u, by simp at hu; omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hu ⊢; omega, by dsimp only; omega⟩)
      rw [hb, Finset.card_range]
    rw [hset, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega

private theorem ladder_goodIdx_sub_card {h N : ℕ} (hh2 : 2 ≤ h) {α : Fin N → Bool}
    (hα_dom : α ∈ (ladderFn (h + h) N).dom) (_hwtX_ge1 : 1 ≤ ladderWtX α)
    (hwtY_ge1 : 1 ≤ ladderWtY α) :
    (Finset.univ.filter fun idx : Fin (2 * h - 3) =>
      (if idx.val < h - 1 then decide (idx.val + 2 ≤ ladderWtX α)
       else !(decide (idx.val - (h - 1) + 2 ≤ ladderWtY α))) =
        (ladderFn (h + h) N).val α).card = h - 1 := by
  have h2h : (h + h) / 2 = h := by omega
  rw [mem_ladderFn_dom_iff] at hα_dom
  rcases hα_dom with ⟨hxy, hxle⟩ | ⟨hxy, hxle⟩
  · rw [h2h] at hxle
    have hval : (ladderFn (h + h) N).val α = true := by rw [ladderFn_val_eq]; simp [hxy]
    have hset : (Finset.univ.filter fun idx : Fin (2 * h - 3) =>
          (if idx.val < h - 1 then decide (idx.val + 2 ≤ ladderWtX α)
           else !(decide (idx.val - (h - 1) + 2 ≤ ladderWtY α))) =
            (ladderFn (h + h) N).val α) =
        (Finset.univ.filter fun s : Fin (2 * h - 3) => s.val < ladderWtX α - 1) ∪
        (Finset.univ.filter fun s : Fin (2 * h - 3) =>
          h - 1 ≤ s.val ∧ ladderWtY α - 1 < s.val - (h - 1) + 1) := by
      ext s
      simp only [hval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hs
      · simp only [decide_eq_true_eq]; omega
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun s : Fin (2 * h - 3) => s.val < ladderWtX α - 1)
        (Finset.univ.filter fun s : Fin (2 * h - 3) =>
          h - 1 ≤ s.val ∧ ladderWtY α - 1 < s.val - (h - 1) + 1) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; omega
    have hc1 : (Finset.univ.filter fun s : Fin (2 * h - 3) => s.val < ladderWtX α - 1).card =
        ladderWtX α - 1 := by
      have hb : (Finset.univ.filter fun s : Fin (2 * h - 3) => s.val < ladderWtX α - 1).card =
          (Finset.range (ladderWtX α - 1)).card :=
        Finset.card_bij (fun s _ => s.val)
          (fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
            exact hs)
          (fun _ _ _ _ he => Fin.ext he)
          (fun u hu => ⟨⟨u, by simp only [Finset.mem_range] at hu; omega⟩, by
            simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact hu, rfl⟩)
      rw [hb, Finset.card_range]
    have hc2 : (Finset.univ.filter fun s : Fin (2 * h - 3) =>
        h - 1 ≤ s.val ∧ ladderWtY α - 1 < s.val - (h - 1) + 1).card =
        h - ladderWtX α := by
      have hb : (Finset.univ.filter fun s : Fin (2 * h - 3) =>
          h - 1 ≤ s.val ∧ ladderWtY α - 1 < s.val - (h - 1) + 1).card =
          (Finset.range (h - ladderWtX α)).card :=
        Finset.card_bij (fun s _ => s.val - (h - 1) - (ladderWtY α - 1))
          (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hs ⊢; omega)
          (fun s₁ hs₁ s₂ hs₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
            exact Fin.ext (by omega))
          (fun u hu => ⟨⟨(h - 1) + (ladderWtY α - 1) + u, by simp at hu; omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hu ⊢; omega, by dsimp only; omega⟩)
      rw [hb, Finset.card_range]
    rw [hset, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
  · rw [h2h] at hxle
    have hval : (ladderFn (h + h) N).val α = false := by
      rw [ladderFn_val_eq, decide_eq_false_iff_not]; omega
    have hset : (Finset.univ.filter fun idx : Fin (2 * h - 3) =>
          (if idx.val < h - 1 then decide (idx.val + 2 ≤ ladderWtX α)
           else !(decide (idx.val - (h - 1) + 2 ≤ ladderWtY α))) =
            (ladderFn (h + h) N).val α) =
        (Finset.univ.filter fun s : Fin (2 * h - 3) => ladderWtX α - 1 ≤ s.val ∧ s.val < h - 1) ∪
        (Finset.univ.filter fun s : Fin (2 * h - 3) =>
          h - 1 ≤ s.val ∧ s.val - (h - 1) + 1 ≤ ladderWtY α - 1) := by
      ext s
      simp only [hval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hs
      · simp only [decide_eq_false_iff_not]; omega
      · simp only [Bool.not_eq_false', decide_eq_true_eq]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun s : Fin (2 * h - 3) => ladderWtX α - 1 ≤ s.val ∧ s.val < h - 1)
        (Finset.univ.filter fun s : Fin (2 * h - 3) =>
          h - 1 ≤ s.val ∧ s.val - (h - 1) + 1 ≤ ladderWtY α - 1) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; omega
    have hc1 : (Finset.univ.filter fun s : Fin (2 * h - 3) =>
        ladderWtX α - 1 ≤ s.val ∧ s.val < h - 1).card = h - ladderWtX α := by
      have hb : (Finset.univ.filter fun s : Fin (2 * h - 3) =>
          ladderWtX α - 1 ≤ s.val ∧ s.val < h - 1).card =
          (Finset.range (h - ladderWtX α)).card :=
        Finset.card_bij (fun s _ => s.val - (ladderWtX α - 1))
          (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hs ⊢; omega)
          (fun s₁ hs₁ s₂ hs₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
            exact Fin.ext (by omega))
          (fun u hu => ⟨⟨(ladderWtX α - 1) + u, by simp at hu; omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hu ⊢; omega, by dsimp only; omega⟩)
      rw [hb, Finset.card_range]
    have hc2 : (Finset.univ.filter fun s : Fin (2 * h - 3) =>
        h - 1 ≤ s.val ∧ s.val - (h - 1) + 1 ≤ ladderWtY α - 1).card =
        ladderWtY α - 1 := by
      have hb : (Finset.univ.filter fun s : Fin (2 * h - 3) =>
          h - 1 ≤ s.val ∧ s.val - (h - 1) + 1 ≤ ladderWtY α - 1).card =
          (Finset.range (ladderWtY α - 1)).card :=
        Finset.card_bij (fun s _ => s.val - (h - 1))
          (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hs ⊢; omega)
          (fun s₁ hs₁ s₂ hs₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
            exact Fin.ext (by omega))
          (fun u hu => ⟨⟨(h - 1) + u, by simp at hu; omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hu ⊢; omega, by dsimp only; omega⟩)
      rw [hb, Finset.card_range]
    rw [hset, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega

/-- For even `k ≥ 4`, if every slice of oracle `A` lies in `(ladderFn k (2 ^ ℓ)).dom`, then
`unarySliceLang A (ladderFn k) ∈ BPP_{1/(k-1)}^{NP[1], A}`. -/
private theorem unarySliceLang_ladder_mem_BPPNPWithOracle {k : ℕ} (hk4 : 4 ≤ k) (hk_even : Even k)
    (A : Set (List Bool)) (hA : ∀ ℓ, sliceOfOracle A ℓ ∈ (ladderFn k (2 ^ ℓ)).dom) :
    unarySliceLang A (ladderFn k) ∈ BPPNPWithOracle A 1 (fun _ => 1 / ((k : ℝ) - 1)) := by
  classical
  obtain ⟨h, rfl⟩ := hk_even
  have hh2 : 2 ≤ h := by omega
  let dMain : ℕ := 2 * h - 1
  let dSub : ℕ := 2 * h - 3
  have hdMain_pos : 0 < dMain := by omega
  have hdSub_pos : 0 < dSub := by omega
  have hdMain_odd : Odd dMain := ⟨h - 1, by omega⟩
  have hdSub_odd : Odd dSub := ⟨h - 2, by omega⟩
  let ϕ : ℕ := Nat.totient dMain * Nat.totient dSub
  have hϕ_pos : 1 ≤ ϕ :=
    Nat.mul_pos (Nat.totient_pos.mpr hdMain_pos) (Nat.totient_pos.mpr hdSub_pos)
  let tLen (ℓ : ℕ) : ℕ := ϕ * (4 * ℓ + 4 * h + 4)
  let r : Polynomial ℕ :=
    Polynomial.C (2 + 4 * ϕ) * Polynomial.X + Polynomial.C (ϕ * (4 * h + 4))
  let L' : Set (List Bool) := prefixWeightNP A h
  have hL' : L' ∈ NPWithOracle A encBits := prefixWeightNP_mem_NPWithOracle A h
  let mkPlan (x : List Bool) (pref : List Bool) (thr : ℕ) (negOut : Bool) : QueryPlan 1 Bool :=
    (fun _ => encPrefixWeightQuery (x, ((pref, thr), ([], 0)), ((pref, thr), ([], 0))),
     fun ans => if negOut then !ans 0 else ans 0)
  let aBits (p : List Bool × List Bool) : List Bool := p.2.take (p.1.length - 1)
  let bBits (p : List Bool × List Bool) : List Bool :=
    (p.2.drop (p.1.length - 1)).take (p.1.length - 1)
  let uBits (p : List Bool × List Bool) : List Bool :=
    (p.2.drop (2 * (p.1.length - 1))).take (tLen p.1.length)
  let post (inp : (List Bool × List Bool) × (Bool × Bool)) : QueryPlan 1 Bool :=
    let x := inp.1.1
    let u := uBits inp.1
    if x != List.replicate x.length true then
      (fun _ => [], fun _ => false)
    else if decide (x.length = 0) then
      mkPlan x [] 1 false
    else if inp.2.1 && inp.2.2 then
      if !(u.any id) then mkPlan x [false] 1 false
      else
        let idx := sampleMod dSub hdSub_pos u
        if idx.val < h - 1 then mkPlan x [false] (idx.val + 2) false
        else mkPlan x [true] (idx.val - (h - 1) + 2) true
    else
      if !(u.any id) then mkPlan x [false] 1 false
      else
        let idx := sampleMod dMain hdMain_pos u
        if idx.val < h then mkPlan x [false] (idx.val + 1) false
        else mkPlan x [true] (idx.val - h + 1) true
  let M (p : List Bool × List Bool) : QueryPlan 1 Bool :=
    post (p, (decide ((false :: aBits p) ∈ A), decide ((true :: bBits p) ∈ A)))
  have hM : ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
      (encQueryPlan 1 encBool) := by
    have hp1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hp2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hxlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary := ComputableInPolyTime.length_bits.comp hp1
    have hxm1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length - 1)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_sub' hxlen (ComputableInPolyTime.const 1)
    have haB : ComputableInPolyTime aBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hp2 hxm1
    have hbB : ComputableInPolyTime bBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hp2 hxm1) hxm1
    have htLen : ComputableInPolyTime (fun p : List Bool × List Bool => tLen p.1.length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ϕ)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hxlen)
            (ComputableInPolyTime.const (4 * h)))
          (ComputableInPolyTime.const 4))
    have huB : ComputableInPolyTime uBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hp2
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hxm1))
        htLen
    have hwa : ComputableInPolyTime (fun p : List Bool × List Bool => false :: aBits p)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) haB
    have hwb : ComputableInPolyTime (fun p : List Bool × List Bool => true :: bBits p)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hbB
    have hbits : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool =>
          (decide ((false :: aBits p) ∈ A), decide ((true :: bBits p) ∈ A)))
        (encPair encBits encBits) (encPair encBool encBool) :=
      ((computableInPolyTimeWithOracle_mem A).preprocess hwa).prod
        ((computableInPolyTimeWithOracle_mem A).preprocess hwb)
    let encIn := encPair (encPair encBits encBits) (encPair encBool encBool)
    have hpost : ComputableInPolyTime post encIn (encQueryPlan 1 encBool) := by
      have hfst : ComputableInPolyTime (fun i : (List Bool × List Bool) × (Bool × Bool) => i.1)
          encIn (encPair encBits encBits) := ComputableInPolyTime.fst _ _
      have hsnd : ComputableInPolyTime (fun i : (List Bool × List Bool) × (Bool × Bool) => i.2)
          encIn (encPair encBool encBool) := ComputableInPolyTime.snd _ _
      have hx : ComputableInPolyTime (fun i : (List Bool × List Bool) × (Bool × Bool) => i.1.1)
          encIn encBits := hp1.comp hfst
      have hxl : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × (Bool × Bool) => i.1.1.length) encIn encUnary :=
        hxlen.comp hfst
      have hu : ComputableInPolyTime (fun i : (List Bool × List Bool) × (Bool × Bool) => uBits i.1)
          encIn encBits := huB.comp hfst
      have hmkPlan : ∀ (pref : List Bool) (thr : ℕ) (negOut : Bool),
          ComputableInPolyTime (fun i : (List Bool × List Bool) × (Bool × Bool) =>
            mkPlan i.1.1 pref thr negOut) encIn (encQueryPlan 1 encBool) := by
        intro pref thr negOut
        have hq : ComputableInPolyTime (fun i : (List Bool × List Bool) × (Bool × Bool) =>
            encPrefixWeightQuery (i.1.1, ((pref, thr), ([], 0)), ((pref, thr), ([], 0))))
            encIn encBits := by
          have hc : ComputableInPolyTime
              (fun _ : (List Bool × List Bool) × (Bool × Bool) =>
                (((pref, thr), ([], 0)), ((pref, thr), ([], 0))) :
                  (List Bool × List Bool) × (Bool × Bool) → PrefixClause × PrefixClause)
              encIn (encPair encPrefixClause encPrefixClause) :=
            ComputableInPolyTime.const _
          exact ComputableInPolyTime.encoding_comp (hx.prod hc)
        exact (ComputableInPolyTime.pi fun _ => hq).prod (ComputableInPolyTime.const _)
      have hne_rep : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × (Bool × Bool) =>
            i.1.1 != List.replicate i.1.1.length true) encIn encBool := by
        have hrep : ComputableInPolyTime
            (fun i : (List Bool × List Bool) × (Bool × Bool) => List.replicate i.1.1.length true)
            encIn encBits := (ComputableInPolyTime.bitsReplicate true).comp hxl
        exact ComputableInPolyTime.bne hx hrep
      have hlen0 : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × (Bool × Bool) => decide (i.1.1.length = 0))
          encIn encBool := by
        have : (fun i : (List Bool × List Bool) × (Bool × Bool) => decide (i.1.1.length = 0)) =
            (fun i => i.1.1.length == 0) := by
          funext i; rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
        rw [this]
        exact ComputableInPolyTime.unary_beq hxl (ComputableInPolyTime.const 0)
      have hxy_and : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × (Bool × Bool) => i.2.1 && i.2.2) encIn encBool :=
        (ComputableInPolyTime.of_finite fun p : Bool × Bool => p.1 && p.2).comp hsnd
      have hany_u : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × (Bool × Bool) => !(uBits i.1).any id)
          encIn encBool := by
        have hz : ComputableInPolyTime
            (fun i : (List Bool × List Bool) × (Bool × Bool) =>
              !((uBits i.1) != List.replicate (uBits i.1).length false)) encIn encBool := by
          have hrep : ComputableInPolyTime
              (fun i : (List Bool × List Bool) × (Bool × Bool) =>
                List.replicate (uBits i.1).length false) encIn encBits :=
            (ComputableInPolyTime.bitsReplicate false).comp
              (ComputableInPolyTime.length_bits.comp hu)
          exact (ComputableInPolyTime.of_finite Bool.not).comp (ComputableInPolyTime.bne hu hrep)
        convert hz using 1
        funext i
        rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', bne_eq_false_iff_eq]
        constructor
        · intro h
          refine List.ext_getElem (by simp) fun j hj _ => ?_
          simp only [List.getElem_replicate]
          by_contra hne
          have ht : (uBits i.1)[j] = true := Bool.eq_true_of_not_eq_false hne
          have hany : (uBits i.1).any id = true :=
            List.any_eq_true.mpr ⟨true, ht ▸ List.getElem_mem hj, rfl⟩
          rw [h] at hany; cases hany
        · intro heq
          rw [heq, Bool.eq_false_iff]
          intro hany
          obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
          rw [List.eq_of_mem_replicate hb] at hbt; cases hbt
      have hfinBranch : ∀ {K : ℕ} (hK : 0 < K)
          (sel : Fin K → (List Bool × List Bool) × (Bool × Bool) → QueryPlan 1 Bool),
          (∀ j : Fin K, ComputableInPolyTime (sel j) encIn (encQueryPlan 1 encBool)) →
          ComputableInPolyTime
            (fun i : (List Bool × List Bool) × (Bool × Bool) => sel (sampleMod K hK (uBits i.1)) i)
            encIn (encQueryPlan 1 encBool) := by
        intro K hK sel hsel
        have hmod : ComputableInPolyTime
            (fun i : (List Bool × List Bool) × (Bool × Bool) => sampleMod K hK (uBits i.1))
            encIn (encFinite (Fin K)) := (computableInPolyTime_sampleMod K hK).comp hu
        have haux : ∀ (l : List (Fin K)) (dflt : Fin K),
            ComputableInPolyTime
              (fun i : (List Bool × List Bool) × (Bool × Bool) =>
                (l.foldr (fun j acc => if sampleMod K hK (uBits i.1) == j then sel j i else acc)
                  (sel dflt i))) encIn (encQueryPlan 1 encBool) := by
          intro l dflt
          induction l with
          | nil => exact hsel dflt
          | cons j tl ih =>
            have hcond : ComputableInPolyTime
                (fun i : (List Bool × List Bool) × (Bool × Bool) =>
                  sampleMod K hK (uBits i.1) == j) encIn encBool :=
              (ComputableInPolyTime.of_finite fun x : Fin K => x == j).comp hmod
            exact ComputableInPolyTime.ite' hcond (hsel j) ih
        have hfold := haux (List.finRange K) ⟨0, hK⟩
        convert hfold using 1
        funext i
        have hmem : sampleMod K hK (uBits i.1) ∈ List.finRange K := List.mem_finRange _
        have hgen : ∀ (l : List (Fin K)) (y dflt : Fin K), y ∈ l →
            l.foldr (fun j acc => if y == j then sel j i else acc) (sel dflt i) = sel y i := by
          intro l y dflt hl
          induction l with
          | nil => cases hl
          | cons j tl ih =>
            simp only [List.foldr_cons]
            by_cases hyj : y = j
            · subst hyj; simp
            · have : (y == j) = false := beq_false_of_ne hyj
              rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih ((List.mem_cons.mp hl).resolve_left hyj)
        exact (hgen _ _ _ hmem).symm
      have hsub : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × (Bool × Bool) =>
            let idx := sampleMod dSub hdSub_pos (uBits i.1)
            if idx.val < h - 1 then mkPlan i.1.1 [false] (idx.val + 2) false
            else mkPlan i.1.1 [true] (idx.val - (h - 1) + 2) true)
          encIn (encQueryPlan 1 encBool) :=
        hfinBranch hdSub_pos
          (fun idx i => if idx.val < h - 1 then mkPlan i.1.1 [false] (idx.val + 2) false
            else mkPlan i.1.1 [true] (idx.val - (h - 1) + 2) true)
          (fun idx => by split_ifs <;> exact hmkPlan _ _ _)
      have hmain : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × (Bool × Bool) =>
            let idx := sampleMod dMain hdMain_pos (uBits i.1)
            if idx.val < h then mkPlan i.1.1 [false] (idx.val + 1) false
            else mkPlan i.1.1 [true] (idx.val - h + 1) true)
          encIn (encQueryPlan 1 encBool) :=
        hfinBranch hdMain_pos
          (fun idx i => if idx.val < h then mkPlan i.1.1 [false] (idx.val + 1) false
            else mkPlan i.1.1 [true] (idx.val - h + 1) true)
          (fun idx => by split_ifs <;> exact hmkPlan _ _ _)
      have hbr1 := ComputableInPolyTime.ite' hany_u (hmkPlan [false] 1 false) hsub
      have hbr2 := ComputableInPolyTime.ite' hany_u (hmkPlan [false] 1 false) hmain
      exact ComputableInPolyTime.ite' hne_rep
        (ComputableInPolyTime.const (fun _ => [], fun _ => false))
        (ComputableInPolyTime.ite' hlen0 (hmkPlan [] 1 false)
          (ComputableInPolyTime.ite' hxy_and hbr1 hbr2))
    exact (((hp1.prod hp2).computableInPolyTimeWithOracle A).prod hbits).map hpost
  rw [mem_BPPNPWithOracle_iff]
  refine ⟨r, M, L', hM, hL', fun x => ?_⟩
  have h1le : (1 : ℝ) / 2 + 1 / 2 * (1 / (((h + h : ℕ) : ℝ) - 1)) ≤ 1 := by
    have : (4 : ℝ) ≤ ((h + h : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ h + h)
    have hinv : 1 / (((h + h : ℕ) : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have heval_mkPlan : ∀ (u pref : List Bool) (thr : ℕ) (negOut : Bool), thr ≤ h →
      evalQueryPlan L' (mkPlan u pref thr negOut) =
        if negOut then !(decide (prefixCountGe A u.length pref thr))
        else decide (prefixCountGe A u.length pref thr) := by
    intro u pref thr negOut hthr
    rw [evalQueryPlan_eq L']
    dsimp only [mkPlan]
    have hiff : encPrefixWeightQuery (u, ((pref, thr), ([], 0)), ((pref, thr), ([], 0))) ∈ L' ↔
        prefixCountGe A u.length pref thr := by
      rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff, or_self,
        prefixClauseHolds_iff]
      exact ⟨fun hc => hc.2.2.1,
        fun hc => ⟨hthr, Nat.zero_le h, hc, prefixCountGe_zero A u.length []⟩⟩
    split_ifs <;> simp only [decide_eq_decide.mpr hiff]
  by_cases hrep : x ≠ List.replicate x.length true
  · have hnotmem : x ∉ unarySliceLang A (ladderFn (h + h)) := fun hm =>
      hrep ((mem_unarySliceLang_iff A (ladderFn (h + h)) x).mp hm).1
    have hall : acceptCount (bppCorrect M L' (unarySliceLang A (ladderFn (h + h)))) x
        (r.eval x.length) = 2 ^ (r.eval x.length) := by
      rw [acceptCount]
      have hfilt : (Finset.univ.filter fun s : BitString (r.eval x.length) =>
          bppCorrect M L' (unarySliceLang A (ladderFn (h + h))) (x, List.ofFn s) = true) =
          Finset.univ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [bppCorrect_eq_true_iff]
        have hne : (x != List.replicate x.length true) = true := bne_iff_ne.mpr hrep
        simp only [M, post, hne, ↓reduceIte, evalQueryPlan_eq L', decide_eq_false hnotmem]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hall, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) by positivity]
  · push Not at hrep
    by_cases h0 : x.length = 0
    · have hxnil : x = [] := List.length_eq_zero_iff.mp h0
      subst hxnil
      have hmem_iff : ([] : List Bool) ∈ unarySliceLang A (ladderFn (h + h)) ↔
          prefixCountGe A 0 [] 1 := by
        rw [show ([] : List Bool) = List.replicate 0 true from rfl,
          replicate_mem_unarySliceLang_iff, ladderFn_val_eq, decide_eq_true_eq,
          prefixCountGe_iff]
        have hY0 : ladderWtY (sliceOfOracle A 0) = 0 := by
          rw [ladderWtY_eq, Finset.card_eq_zero]; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := j.isLt; omega
        have hXeq : ladderWtX (sliceOfOracle A 0) =
            (Finset.univ.filter fun j : Fin (2 ^ 0) =>
              ([] : List Bool) <+: natToBits 0 j.val ∧ natToBits 0 j.val ∈ A).card := by
          rw [ladderWtX_eq]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.nil_prefix,
            sliceOfOracle_eq_true_iff]
          have hj0 : j.val = 0 := by have := j.isLt; omega
          simp only [hj0, Nat.zero_mod, true_and]
        have hXle : ladderWtX (sliceOfOracle A 0) ≤ 1 := by
          rw [ladderWtX_eq]; exact (Finset.card_filter_le _ _).trans (by simp)
        rw [show List.replicate 0 true = [] from rfl, hY0, ← hXeq]
        omega
      have hall : acceptCount (bppCorrect M L' (unarySliceLang A (ladderFn (h + h)))) []
          (r.eval 0) = 2 ^ (r.eval 0) := by
        rw [acceptCount]
        have hfilt : (Finset.univ.filter fun s : BitString (r.eval 0) =>
            bppCorrect M L' (unarySliceLang A (ladderFn (h + h))) ([], List.ofFn s) = true) =
            Finset.univ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [bppCorrect_eq_true_iff]
          have hM0 : M ([], List.ofFn s) = mkPlan [] [] 1 false := by simp [M, post]
          rw [hM0, heval_mkPlan [] [] 1 false (by omega)]
          simp [decide_eq_decide.mpr hmem_iff]
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [List.length_nil, hall, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval 0) by positivity]
    · let ℓ := x.length
      have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero h0
      have hx_eq : x = List.replicate ℓ true := hrep
      let m := 2 ^ (ℓ - 1)
      let t := tLen ℓ
      have hr_eq : r.eval ℓ = (ℓ - 1) + (ℓ - 1) + t + 2 := by
        simp only [r, t, tLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        calc (2 + 4 * ϕ) * ℓ + ϕ * (4 * h + 4)
            = 2 * ℓ + ϕ * (4 * ℓ + 4 * h + 4) := by ring
          _ = (ℓ - 1) + (ℓ - 1) + ϕ * (4 * ℓ + 4 * h + 4) + 2 := by omega
      let α := sliceOfOracle A ℓ
      have hα_dom : α ∈ (ladderFn (h + h) (2 ^ ℓ)).dom := hA ℓ
      have hprefX : ∀ thr, prefixCountGe A ℓ [false] thr ↔ thr ≤ ladderWtX α := by
        intro thr
        rw [prefixCountGe_iff, ladderWtX_eq]
        have hset : (Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
            [false] <+: natToBits ℓ j.val ∧ natToBits ℓ j.val ∈ A) =
            (Finset.univ.filter fun j : Fin (2 ^ ℓ) => j.val % 2 = 0 ∧ α j = true) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, α, sliceOfOracle_eq_true_iff]
          refine and_congr ?_ Iff.rfl
          rw [natToBits_eq_cons hℓ1]
          simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
          cases hmod : j.val % 2 == 1
          · simp only [beq_eq_false_iff_ne] at hmod
            simp only [true_iff]; omega
          · simp only [beq_iff_eq] at hmod
            simp only [Bool.false_eq_true, false_iff]; omega
        rw [hset]
      have hprefY : ∀ thr, prefixCountGe A ℓ [true] thr ↔ thr ≤ ladderWtY α := by
        intro thr
        rw [prefixCountGe_iff, ladderWtY_eq]
        have hset : (Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
            [true] <+: natToBits ℓ j.val ∧ natToBits ℓ j.val ∈ A) =
            (Finset.univ.filter fun j : Fin (2 ^ ℓ) => j.val % 2 = 1 ∧ α j = true) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, α, sliceOfOracle_eq_true_iff]
          refine and_congr ?_ Iff.rfl
          rw [natToBits_eq_cons hℓ1]
          simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
          cases hmod : j.val % 2 == 1
          · simp only [beq_eq_false_iff_ne] at hmod
            simp only [Bool.true_eq_false, false_iff]; omega
          · simp only [beq_iff_eq] at hmod
            simp only [true_iff]; omega
        rw [hset]
      have hmemL : x ∈ unarySliceLang A (ladderFn (h + h)) ↔
          (ladderFn (h + h) (2 ^ ℓ)).val α = true := by
        conv_lhs => rw [hx_eq]
        exact replicate_mem_unarySliceLang_iff A (ladderFn (h + h)) ℓ
      -- Split `BitString (r.eval ℓ)` into `(sa, sb, su, sp)` of lengths `ℓ - 1`, `ℓ - 1`, `t`, `2`.
      let split : BitString (r.eval ℓ) ≃
          BitString (ℓ - 1) × BitString (ℓ - 1) × BitString t × BitString 2 :=
        { toFun := fun s =>
            (fun i => s ⟨i.val, by omega⟩,
             fun i => s ⟨(ℓ - 1) + i.val, by omega⟩,
             fun i => s ⟨2 * (ℓ - 1) + i.val, by omega⟩,
             fun i => s ⟨2 * (ℓ - 1) + t + i.val, by omega⟩)
          invFun := fun ⟨sa, sb, su, sp⟩ i =>
            if h1 : i.val < ℓ - 1 then sa ⟨i.val, h1⟩
            else if h2 : i.val < 2 * (ℓ - 1) then sb ⟨i.val - (ℓ - 1), by omega⟩
            else if h3 : i.val < 2 * (ℓ - 1) + t then su ⟨i.val - 2 * (ℓ - 1), by omega⟩
            else sp ⟨i.val - (2 * (ℓ - 1) + t), by omega⟩
          left_inv := fun s => by
            funext i
            dsimp only
            split_ifs with h1 h2 h3
            · rfl
            · congr 1; apply Fin.ext; dsimp only; omega
            · congr 1; apply Fin.ext; dsimp only; omega
            · congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨sa, sb, su, sp⟩ => by
            apply Prod.ext
            · funext i; simp [i.isLt]
            · apply Prod.ext
              · funext i
                have h1 : ¬ ((ℓ - 1) + i.val < ℓ - 1) := by omega
                have h2 : (ℓ - 1) + i.val < 2 * (ℓ - 1) := by omega
                simp [h1, h2]
              · apply Prod.ext
                · funext i
                  have h1 : ¬ (2 * (ℓ - 1) + i.val < ℓ - 1) := by omega
                  have h2 : ¬ (2 * (ℓ - 1) + i.val < 2 * (ℓ - 1)) := by omega
                  have h3 : 2 * (ℓ - 1) + i.val < 2 * (ℓ - 1) + t := by omega
                  simp [h1, h2, h3]
                · funext i
                  have h1 : ¬ (2 * (ℓ - 1) + t + i.val < ℓ - 1) := by omega
                  have h2 : ¬ (2 * (ℓ - 1) + t + i.val < 2 * (ℓ - 1)) := by omega
                  have h3 : ¬ (2 * (ℓ - 1) + t + i.val < 2 * (ℓ - 1) + t) := by omega
                  simp [h1, h2, h3] }
      have hslice_eq : ∀ s : BitString (r.eval ℓ),
          aBits (x, List.ofFn s) = List.ofFn (split s).1 ∧
          bBits (x, List.ofFn s) = List.ofFn (split s).2.1 ∧
          uBits (x, List.ofFn s) = List.ofFn (split s).2.2.1 := by
        intro s
        refine ⟨?_, ?_, ?_⟩
        · refine List.ext_getElem ?_ fun i hi _ => by simp [aBits, split, ℓ]
          simp only [aBits, List.length_take, List.length_ofFn, ℓ, hr_eq]; omega
        · refine List.ext_getElem ?_ fun i hi _ => by simp [bBits, split, ℓ]
          simp only [bBits, List.length_take, List.length_drop, List.length_ofFn, ℓ, hr_eq]; omega
        · refine List.ext_getElem ?_ fun i hi _ => by simp [uBits, split, ℓ, t]
          simp only [uBits, List.length_take, List.length_drop, List.length_ofFn, ℓ, t, hr_eq]
          omega
      let okABU (sa sb : BitString (ℓ - 1)) (su : BitString t) : Prop :=
        evalQueryPlan L' (post ((x, List.ofFn (split.symm (sa, sb, su, fun _ => false))),
          (decide ((false :: List.ofFn sa) ∈ A), decide ((true :: List.ofFn sb) ∈ A)))) =
          (ladderFn (h + h) (2 ^ ℓ)).val α
      have hacc_split : acceptCount (bppCorrect M L' (unarySliceLang A (ladderFn (h + h)))) x
          (r.eval ℓ) =
          4 * ∑ sa : BitString (ℓ - 1), ∑ sb : BitString (ℓ - 1),
            (Finset.univ.filter fun su : BitString t => okABU sa sb su).card := by
        have hpred : ∀ s : BitString (r.eval ℓ),
            bppCorrect M L' (unarySliceLang A (ladderFn (h + h))) (x, List.ofFn s) = true ↔
              okABU (split s).1 (split s).2.1 (split s).2.2.1 := by
          intro s
          rw [bppCorrect_eq_true_iff]
          have hdecL : decide (x ∈ unarySliceLang A (ladderFn (h + h))) =
              (ladderFn (h + h) (2 ^ ℓ)).val α := by
            rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hmemL
          rw [hdecL]
          have ⟨ha, hb, hu⟩ := hslice_eq s
          have hsu_symm : uBits (x, List.ofFn (split.symm ((split s).1, (split s).2.1,
              (split s).2.2.1, fun _ => false))) = List.ofFn (split s).2.2.1 := by
            have := (hslice_eq (split.symm ((split s).1, (split s).2.1, (split s).2.2.1,
              fun _ => false))).2.2
            simpa using this
          have hpost_eq : M (x, List.ofFn s) =
              post ((x, List.ofFn (split.symm ((split s).1, (split s).2.1, (split s).2.2.1,
                fun _ => false))),
                (decide ((false :: List.ofFn (split s).1) ∈ A),
                 decide ((true :: List.ofFn (split s).2.1) ∈ A))) := by
            simp only [M, post, ha, hb, hu, hsu_symm]
          rw [hpost_eq]
        rw [acceptCount]
        have h1 : (Finset.univ.filter fun s : BitString (r.eval ℓ) =>
            bppCorrect M L' (unarySliceLang A (ladderFn (h + h))) (x, List.ofFn s) = true).card =
            (Finset.univ.filter fun p : BitString (ℓ - 1) × BitString (ℓ - 1) × BitString t ×
              BitString 2 => okABU p.1 p.2.1 p.2.2.1).card := by
          rw [← Fintype.card_subtype, ← Fintype.card_subtype]
          exact Fintype.card_congr
            { toFun := fun ⟨s, hs⟩ => ⟨split s, (hpred s).mp hs⟩
              invFun := fun ⟨p, hp⟩ =>
                ⟨split.symm p, (hpred (split.symm p)).mpr (by simpa using hp)⟩
              left_inv := fun ⟨s, _⟩ => Subtype.ext (split.left_inv s)
              right_inv := fun ⟨p, _⟩ => Subtype.ext (split.right_inv p) }
        rw [h1, Finset.card_filter]
        simp only [Fintype.sum_prod_type]
        have h4 : (Finset.univ : Finset (BitString 2)).card = 4 := by
          simp [Fintype.card_bool, Fintype.card_fin]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sa _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sb _ => ?_
        rw [Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun su _ => ?_
        split_ifs <;> simp [Finset.sum_const, smul_eq_mul, h4]
      -- Divisibility for exact nonzero `sampleMod` counts
      have hdivMain : dMain ∣ 2 ^ t - 1 := by
        have h1 : dMain ∣ 2 ^ (Nat.totient dMain * (Nat.totient dSub * (4 * ℓ + 4 * h + 4))) - 1 :=
          odd_dvd_two_pow_totient_mul_sub_one hdMain_odd _
        have h2 : t = Nat.totient dMain * (Nat.totient dSub * (4 * ℓ + 4 * h + 4)) := by
          dsimp [t, tLen, ϕ]; ring
        rwa [h2]
      have hdivSub : dSub ∣ 2 ^ t - 1 := by
        have h1 : dSub ∣ 2 ^ (Nat.totient dSub * (Nat.totient dMain * (4 * ℓ + 4 * h + 4))) - 1 :=
          odd_dvd_two_pow_totient_mul_sub_one hdSub_odd _
        have h2 : t = Nat.totient dSub * (Nat.totient dMain * (4 * ℓ + 4 * h + 4)) := by
          dsimp [t, tLen, ϕ]; ring
        rwa [h2]
      let qMain := (2 ^ t - 1) / dMain
      let qSub := (2 ^ t - 1) / dSub
      have h2t_main : 2 ^ t = qMain * dMain + 1 := by
        obtain ⟨q', hq'⟩ := hdivMain
        have h1 : qMain = q' := by dsimp [qMain]; rw [hq', Nat.mul_div_cancel_left _ hdMain_pos]
        have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        rw [h1, Nat.mul_comm, ← hq', Nat.sub_add_cancel hpow]
      have h2t_sub : 2 ^ t = qSub * dSub + 1 := by
        obtain ⟨q', hq'⟩ := hdivSub
        have h1 : qSub = q' := by dsimp [qSub]; rw [hq', Nat.mul_div_cancel_left _ hdSub_pos]
        have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        rw [h1, Nat.mul_comm, ← hq', Nat.sub_add_cancel hpow]
      -- Lower bound on per-`(sa, sb)` correct count
      have hcnt_branch2 : ∀ sa sb : BitString (ℓ - 1),
          ¬ ((false :: List.ofFn sa) ∈ A ∧ (true :: List.ofFn sb) ∈ A) →
          qMain * h + (if ladderWtX α = ladderWtY α + 1 ∨ ladderWtX α = 0 then 1 else 0) ≤
            (Finset.univ.filter fun su : BitString t => okABU sa sb su).card := by
        intro sa sb hnot
        have hnot_bool : (decide ((false :: List.ofFn sa) ∈ A) &&
            decide ((true :: List.ofFn sb) ∈ A)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          tauto
        let goodIdx : Finset (Fin dMain) := Finset.univ.filter fun idx : Fin dMain =>
          (if idx.val < h then decide (idx.val + 1 ≤ ladderWtX α)
           else !(decide (idx.val - h + 1 ≤ ladderWtY α))) = (ladderFn (h + h) (2 ^ ℓ)).val α
        have hgoodIdx_card : goodIdx.card = h := ladder_goodIdx_main_card hh2 hα_dom
        have hnz_sub : (goodIdx.biUnion fun j => Finset.univ.filter fun su : BitString t =>
            (List.ofFn su).any id = true ∧ sampleMod dMain hdMain_pos (List.ofFn su) = j) ⊆
            (Finset.univ.filter fun su : BitString t => okABU sa sb su) := by
          intro su hsu
          obtain ⟨j, hj, hsuj⟩ := Finset.mem_biUnion.mp hsu
          simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj hsuj ⊢
          dsimp only [okABU]
          have hu_eq : uBits (x, List.ofFn (split.symm (sa, sb, su, fun _ => false))) =
              List.ofFn su := by
            have := (hslice_eq (split.symm (sa, sb, su, fun _ => false))).2.2
            simpa using this
          have hne_rep : (x != List.replicate x.length true) = false :=
            bne_eq_false_iff_eq.mpr hx_eq
          have hlen_ne : decide (x.length = 0) = false := decide_eq_false (by omega)
          simp only [post, hne_rep, hlen_ne, hnot_bool, hu_eq, hsuj.1, hsuj.2,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hjh
          · rw [heval_mkPlan x [false] (j.val + 1) false (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hd : decide (prefixCountGe A x.length [false] (j.val + 1)) =
                decide (j.val + 1 ≤ ladderWtX α) := by
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hprefX _
            rw [hd]; simpa [hjh] using hj
          · rw [heval_mkPlan x [true] (j.val - h + 1) true (by omega)]
            simp only [↓reduceIte]
            have hd : decide (prefixCountGe A x.length [true] (j.val - h + 1)) =
                decide (j.val - h + 1 ≤ ladderWtY α) := by
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hprefY _
            rw [hd]; simpa [hjh] using hj
        have hnz_card : (goodIdx.biUnion fun j => Finset.univ.filter fun su : BitString t =>
            (List.ofFn su).any id = true ∧ sampleMod dMain hdMain_pos (List.ofFn su) = j).card =
            qMain * h := by
          rw [Finset.card_biUnion]
          · calc ∑ j ∈ goodIdx, (Finset.univ.filter fun su : BitString t =>
                    (List.ofFn su).any id = true ∧
                      sampleMod dMain hdMain_pos (List.ofFn su) = j).card
                = ∑ _ ∈ goodIdx, qMain := Finset.sum_congr rfl fun j _ =>
                    card_filter_sampleMod_nonzero_eq hdMain_pos hdivMain j
              _ = qMain * h := by rw [Finset.sum_const, smul_eq_mul, hgoodIdx_card, mul_comm]
          · intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro su hs1 hs2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
            exact hne (hs1.2.symm.trans hs2.2)
        split_ifs with hcase
        · let su0 : BitString t := fun _ => false
          have hsu0_any : (List.ofFn su0).any id = false := by
            rw [Bool.eq_false_iff]; intro hany
            obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
            rw [List.mem_ofFn] at hb; obtain ⟨_, rfl⟩ := hb; cases hbt
          have hsu0_ok : okABU sa sb su0 := by
            dsimp only [okABU]
            have hu_eq : uBits (x, List.ofFn (split.symm (sa, sb, su0, fun _ => false))) =
                List.ofFn su0 := by
              have := (hslice_eq (split.symm (sa, sb, su0, fun _ => false))).2.2
              simpa using this
            have hne_rep : (x != List.replicate x.length true) = false :=
              bne_eq_false_iff_eq.mpr hx_eq
            have hlen_ne : decide (x.length = 0) = false := decide_eq_false (by omega)
            simp only [post, hne_rep, hlen_ne, hnot_bool, hu_eq, hsu0_any,
              Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            rw [heval_mkPlan x [false] 1 false (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ladderFn_val_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            change prefixCountGe A ℓ [false] 1 ↔ _
            rw [hprefX 1]; omega
          have hsu0_notmem : su0 ∉ (goodIdx.biUnion fun j =>
              Finset.univ.filter fun su : BitString t =>
                (List.ofFn su).any id = true ∧ sampleMod dMain hdMain_pos (List.ofFn su) = j) := by
            intro hm
            obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hm
            have h1 := (Finset.mem_filter.mp h2).2.1
            rw [hsu0_any] at h1; cases h1
          have hsub2 : insert su0 (goodIdx.biUnion fun j =>
              Finset.univ.filter fun su : BitString t =>
                (List.ofFn su).any id = true ∧ sampleMod dMain hdMain_pos (List.ofFn su) = j) ⊆
              (Finset.univ.filter fun su : BitString t => okABU sa sb su) :=
            Finset.insert_subset (by simp [hsu0_ok]) hnz_sub
          have := Finset.card_le_card hsub2
          rw [Finset.card_insert_of_notMem hsu0_notmem, hnz_card] at this
          omega
        · rw [add_zero, ← hnz_card]
          exact Finset.card_le_card hnz_sub
      have hcnt_branch1 : ∀ sa sb : BitString (ℓ - 1),
          (false :: List.ofFn sa) ∈ A ∧ (true :: List.ofFn sb) ∈ A →
          qSub * (h - 1) ≤ (Finset.univ.filter fun su : BitString t => okABU sa sb su).card := by
        intro sa sb ⟨haA, hbA⟩
        have hwtX_ge1 : 1 ≤ ladderWtX α := by
          rw [ladderWtX_eq]
          have hj : (⟨2 * lsbToNat (List.ofFn sa), by
              have := lsbToNat_lt (List.ofFn sa)
              rw [List.length_ofFn] at this
              have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
                conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
              omega⟩ : Fin (2 ^ ℓ)) ∈ Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
                j.val % 2 = 0 ∧ α j = true := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, α, sliceOfOracle_eq_true_iff]
            refine ⟨by omega, ?_⟩
            have hnat : natToBits ℓ (2 * lsbToNat (List.ofFn sa)) = false :: List.ofFn sa := by
              rw [natToBits_eq_cons hℓ1]
              have hmod : (2 * lsbToNat (List.ofFn sa) % 2 == 1) = false := by
                rw [Nat.mul_mod_right]; rfl
              have hdiv : 2 * lsbToNat (List.ofFn sa) / 2 = lsbToNat (List.ofFn sa) :=
                Nat.mul_div_right _ (by decide)
              have hinv := natToBits_lsbToNat (List.ofFn sa)
              rw [List.length_ofFn] at hinv
              rw [hmod, hdiv, hinv]
            rwa [hnat]
          exact Finset.card_pos.mpr ⟨_, hj⟩
        have hwtY_ge1 : 1 ≤ ladderWtY α := by
          rw [ladderWtY_eq]
          have hj : (⟨1 + 2 * lsbToNat (List.ofFn sb), by
              have := lsbToNat_lt (List.ofFn sb)
              rw [List.length_ofFn] at this
              have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
                conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
              omega⟩ : Fin (2 ^ ℓ)) ∈ Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
                j.val % 2 = 1 ∧ α j = true := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, α, sliceOfOracle_eq_true_iff]
            refine ⟨by omega, ?_⟩
            have hnat : natToBits ℓ (1 + 2 * lsbToNat (List.ofFn sb)) = true :: List.ofFn sb := by
              rw [natToBits_eq_cons hℓ1]
              have hmod : ((1 + 2 * lsbToNat (List.ofFn sb)) % 2 == 1) = true := by
                have : (1 + 2 * lsbToNat (List.ofFn sb)) % 2 = 1 := by omega
                simp [this]
              have hdiv : (1 + 2 * lsbToNat (List.ofFn sb)) / 2 = lsbToNat (List.ofFn sb) := by
                omega
              have hinv := natToBits_lsbToNat (List.ofFn sb)
              rw [List.length_ofFn] at hinv
              rw [hmod, hdiv, hinv]
            rwa [hnat]
          exact Finset.card_pos.mpr ⟨_, hj⟩
        have hand_true : (decide ((false :: List.ofFn sa) ∈ A) &&
            decide ((true :: List.ofFn sb) ∈ A)) = true := by simp [haA, hbA]
        let goodIdx : Finset (Fin dSub) := Finset.univ.filter fun idx : Fin dSub =>
          (if idx.val < h - 1 then decide (idx.val + 2 ≤ ladderWtX α)
           else !(decide (idx.val - (h - 1) + 2 ≤ ladderWtY α))) =
            (ladderFn (h + h) (2 ^ ℓ)).val α
        have hgoodIdx_card : goodIdx.card = h - 1 :=
          ladder_goodIdx_sub_card hh2 hα_dom hwtX_ge1 hwtY_ge1
        have hnz_sub : (goodIdx.biUnion fun j => Finset.univ.filter fun su : BitString t =>
            (List.ofFn su).any id = true ∧ sampleMod dSub hdSub_pos (List.ofFn su) = j) ⊆
            (Finset.univ.filter fun su : BitString t => okABU sa sb su) := by
          intro su hsu
          obtain ⟨j, hj, hsuj⟩ := Finset.mem_biUnion.mp hsu
          simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj hsuj ⊢
          dsimp only [okABU]
          have hu_eq : uBits (x, List.ofFn (split.symm (sa, sb, su, fun _ => false))) =
              List.ofFn su := by
            have := (hslice_eq (split.symm (sa, sb, su, fun _ => false))).2.2
            simpa using this
          have hne_rep : (x != List.replicate x.length true) = false :=
            bne_eq_false_iff_eq.mpr hx_eq
          have hlen_ne : decide (x.length = 0) = false := decide_eq_false (by omega)
          simp only [post, hne_rep, hlen_ne, hand_true, hu_eq, hsuj.1, hsuj.2,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hjh
          · rw [heval_mkPlan x [false] (j.val + 2) false (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hd : decide (prefixCountGe A x.length [false] (j.val + 2)) =
                decide (j.val + 2 ≤ ladderWtX α) := by
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hprefX _
            rw [hd]; simpa [hjh] using hj
          · rw [heval_mkPlan x [true] (j.val - (h - 1) + 2) true (by omega)]
            simp only [↓reduceIte]
            have hd : decide (prefixCountGe A x.length [true] (j.val - (h - 1) + 2)) =
                decide (j.val - (h - 1) + 2 ≤ ladderWtY α) := by
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hprefY _
            rw [hd]; simpa [hjh] using hj
        have hnz_card : (goodIdx.biUnion fun j => Finset.univ.filter fun su : BitString t =>
            (List.ofFn su).any id = true ∧ sampleMod dSub hdSub_pos (List.ofFn su) = j).card =
            qSub * (h - 1) := by
          rw [Finset.card_biUnion]
          · calc ∑ j ∈ goodIdx, (Finset.univ.filter fun su : BitString t =>
                    (List.ofFn su).any id = true ∧ sampleMod dSub hdSub_pos (List.ofFn su) = j).card
                = ∑ _ ∈ goodIdx, qSub := Finset.sum_congr rfl fun j _ =>
                    card_filter_sampleMod_nonzero_eq hdSub_pos hdivSub j
              _ = qSub * (h - 1) := by rw [Finset.sum_const, smul_eq_mul, hgoodIdx_card, mul_comm]
          · intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro su hs1 hs2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
            exact hne (hs1.2.symm.trans hs2.2)
        rw [← hnz_card]
        exact Finset.card_le_card hnz_sub
      -- Key `qSub` dominance bound from `two_pow_ge_mul_sq_add`
      have hqSub_ge : (m * m + 1) * h ≤ qSub := by
        have h1 := two_pow_ge_mul_sq_add hh2 hℓ1 ϕ hϕ_pos
        have hm2 : 2 ^ (2 * (ℓ - 1)) = m * m := by
          dsimp only [m]; rw [two_mul, pow_add]
        rw [hm2] at h1
        have h2ts : 2 ^ t - 1 = dSub * qSub := by
          rw [Nat.mul_comm]; omega
        have h2 : dSub * ((m * m + 1) * h) ≤ dSub * qSub := by
          have h1' : dSub * (m * m + 1) * h ≤ dSub * qSub := by
            simpa only [dSub, t, tLen, h2ts] using h1
          nlinarith
        exact Nat.le_of_mul_le_mul_left h2 hdSub_pos
      have hrel_dm : dMain * (h - 1) = h * dSub + 1 := by
        dsimp only [dMain, dSub]
        have h1 : 1 ≤ h := by omega
        have h2 : 1 ≤ 2 * h := by omega
        have h3 : 3 ≤ 2 * h := by omega
        zify [h1, h2, h3]
        ring
      -- Now prove pure ℕ inequality: `dMain * sum ≥ h * (m * m * 2 ^ t)`!
      have hnat_main : h * (m * m * 2 ^ t) ≤ dMain *
          (∑ sa : BitString (ℓ - 1), ∑ sb : BitString (ℓ - 1),
            (Finset.univ.filter fun su : BitString t => okABU sa sb su).card) := by
        by_cases hcase : ladderWtX α = ladderWtY α + 1 ∨ ladderWtX α = 0
        · have hper : ∀ sa sb : BitString (ℓ - 1),
              h * 2 ^ t ≤
                dMain * (Finset.univ.filter fun su : BitString t => okABU sa sb su).card := by
            intro sa sb
            by_cases hab : (false :: List.ofFn sa) ∈ A ∧ (true :: List.ofFn sb) ∈ A
            · have h1 := hcnt_branch1 sa sb hab
              have h2 : dMain * (qSub * (h - 1)) = h * (qSub * dSub) + qSub := by
                calc dMain * (qSub * (h - 1)) = qSub * (dMain * (h - 1)) := by ring
                  _ = qSub * (h * dSub + 1) := by rw [hrel_dm]
                  _ = h * (qSub * dSub) + qSub := by ring
              have h3 : h * 2 ^ t ≤ dMain * (qSub * (h - 1)) := by
                rw [h2, h2t_sub]
                have hqle : h ≤ qSub := by nlinarith
                calc h * (qSub * dSub + 1) = h * (qSub * dSub) + h := by ring
                  _ ≤ h * (qSub * dSub) + qSub := Nat.add_le_add_left hqle _
              exact h3.trans (Nat.mul_le_mul_left dMain h1)
            · have h1 := hcnt_branch2 sa sb hab
              rw [ite_eq_left_iff.mpr (fun h => absurd hcase h)] at h1
              have h2 : h * 2 ^ t ≤ dMain * (qMain * h + 1) := by
                rw [h2t_main]
                have hhd : h ≤ dMain := by dsimp only [dMain]; omega
                calc h * (qMain * dMain + 1) = dMain * (qMain * h) + h := by ring
                  _ ≤ dMain * (qMain * h) + dMain := Nat.add_le_add_left hhd _
                  _ = dMain * (qMain * h + 1) := by ring
              exact h2.trans (Nat.mul_le_mul_left dMain h1)
          rw [Finset.mul_sum]
          calc h * (m * m * 2 ^ t)
              = ∑ _ : BitString (ℓ - 1), ∑ _ : BitString (ℓ - 1), h * 2 ^ t := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_fin, smul_eq_mul, m]; ring
            _ ≤ ∑ sa : BitString (ℓ - 1), ∑ sb : BitString (ℓ - 1),
                  dMain * (Finset.univ.filter fun su : BitString t => okABU sa sb su).card :=
                Finset.sum_le_sum fun sa _ => Finset.sum_le_sum fun sb _ => hper sa sb
            _ = ∑ sa : BitString (ℓ - 1), dMain * ∑ sb : BitString (ℓ - 1),
                  (Finset.univ.filter fun su : BitString t => okABU sa sb su).card :=
                Finset.sum_congr rfl fun sa _ => (Finset.mul_sum ..).symm
        · -- Case `wtX = wtY ≥ 1`: there exists at least one `(sa₀, sb₀)` entering Branch 1!
          have hwtX1 : 1 ≤ ladderWtX α := by omega
          have hwtY1 : 1 ≤ ladderWtY α := by
            rw [mem_ladderFn_dom_iff] at hα_dom
            rcases hα_dom with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd (Or.inl h1) hcase
            · omega
          rw [ladderWtX_eq] at hwtX1
          rw [ladderWtY_eq] at hwtY1
          obtain ⟨jX, hjX⟩ := Finset.card_pos.mp hwtX1
          obtain ⟨jY, hjY⟩ := Finset.card_pos.mp hwtY1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, α,
            sliceOfOracle_eq_true_iff] at hjX hjY
          let sa₀ : BitString (ℓ - 1) := fun i =>
            ((natToBits ℓ jX.val).drop 1)[i.val]'(by rw [List.length_drop, length_natToBits]; omega)
          let sb₀ : BitString (ℓ - 1) := fun i =>
            ((natToBits ℓ jY.val).drop 1)[i.val]'(by rw [List.length_drop, length_natToBits]; omega)
          have hsa₀ : false :: List.ofFn sa₀ = natToBits ℓ jX.val := by
            rw [natToBits_eq_cons hℓ1]
            have hmod : (jX.val % 2 == 1) = false := by
              simp only [beq_eq_false_iff_ne]; omega
            rw [hmod]
            congr 1
            refine List.ext_getElem (by rw [List.length_ofFn, length_natToBits]) fun i hi _ => ?_
            rw [List.length_ofFn] at hi
            simp only [sa₀, List.getElem_ofFn, List.getElem_drop]
            have hcons := natToBits_eq_cons (n := jX.val) hℓ1
            have : (natToBits ℓ jX.val)[1 + i]'(by rw [length_natToBits]; omega) =
                ((jX.val % 2 == 1) :: natToBits (ℓ - 1) (jX.val / 2))[1 + i]'(by
                  rw [List.length_cons, length_natToBits]; omega) := by
              congr 1
            rw [this]; simp [Nat.add_comm]
          have hsb₀ : true :: List.ofFn sb₀ = natToBits ℓ jY.val := by
            rw [natToBits_eq_cons hℓ1]
            have hmod : (jY.val % 2 == 1) = true := by simp [hjY.1]
            rw [hmod]
            congr 1
            refine List.ext_getElem (by rw [List.length_ofFn, length_natToBits]) fun i hi _ => ?_
            rw [List.length_ofFn] at hi
            simp only [sb₀, List.getElem_ofFn, List.getElem_drop]
            have hcons := natToBits_eq_cons (n := jY.val) hℓ1
            have : (natToBits ℓ jY.val)[1 + i]'(by rw [length_natToBits]; omega) =
                ((jY.val % 2 == 1) :: natToBits (ℓ - 1) (jY.val / 2))[1 + i]'(by
                  rw [List.length_cons, length_natToBits]; omega) := by
              congr 1
            rw [this]; simp [Nat.add_comm]
          have hab₀ : (false :: List.ofFn sa₀) ∈ A ∧ (true :: List.ofFn sb₀) ∈ A :=
            ⟨hsa₀.symm ▸ hjX.2, hsb₀.symm ▸ hjY.2⟩
          have hbr1_eq : dMain * (qSub * (h - 1)) = h * (2 ^ t - 1) + qSub := by
            have h2ts : qSub * dSub = 2 ^ t - 1 := by omega
            calc dMain * (qSub * (h - 1)) = qSub * (dMain * (h - 1)) := by ring
              _ = qSub * (h * dSub + 1) := by rw [hrel_dm]
              _ = h * (qSub * dSub) + qSub := by ring
              _ = h * (2 ^ t - 1) + qSub := by rw [h2ts]
          have hbr2_eq : dMain * (qMain * h) = h * (2 ^ t - 1) := by
            have h2tm : qMain * dMain = 2 ^ t - 1 := by omega
            calc dMain * (qMain * h) = h * (qMain * dMain) := by ring
              _ = h * (2 ^ t - 1) := by rw [h2tm]
          have hbase : ∀ p : BitString (ℓ - 1) × BitString (ℓ - 1),
              h * (2 ^ t - 1) + (if p = (sa₀, sb₀) then qSub else 0) ≤
                dMain * (Finset.univ.filter fun su : BitString t => okABU p.1 p.2 su).card := by
            intro p
            by_cases hp0 : p = (sa₀, sb₀)
            · subst hp0
              simp only [↓reduceIte, ← hbr1_eq]
              exact Nat.mul_le_mul_left dMain (hcnt_branch1 sa₀ sb₀ hab₀)
            · simp only [hp0, ↓reduceIte, add_zero]
              by_cases hab : (false :: List.ofFn p.1) ∈ A ∧ (true :: List.ofFn p.2) ∈ A
              · calc h * (2 ^ t - 1) ≤ h * (2 ^ t - 1) + qSub := Nat.le_add_right _ _
                  _ = dMain * (qSub * (h - 1)) := hbr1_eq.symm
                  _ ≤ dMain * _ := Nat.mul_le_mul_left dMain (hcnt_branch1 p.1 p.2 hab)
              · calc h * (2 ^ t - 1) = dMain * (qMain * h) := hbr2_eq.symm
                  _ ≤ dMain * (qMain * h +
                      if ladderWtX α = ladderWtY α + 1 ∨ ladderWtX α = 0 then 1 else 0) :=
                    Nat.mul_le_mul_left dMain (Nat.le_add_right _ _)
                  _ ≤ dMain * _ := Nat.mul_le_mul_left dMain (hcnt_branch2 p.1 p.2 hab)
          have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (BitString (ℓ - 1) ×
              BitString (ℓ - 1)))) fun p _ => hbase p
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, smul_eq_mul] at hsum_all
          have hrhs_eq : (∑ p : BitString (ℓ - 1) × BitString (ℓ - 1),
              dMain * (Finset.univ.filter fun su : BitString t => okABU p.1 p.2 su).card) =
              dMain * (∑ sa : BitString (ℓ - 1), ∑ sb : BitString (ℓ - 1),
                (Finset.univ.filter fun su : BitString t => okABU sa sb su).card) := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun sa _ => (Finset.mul_sum ..).symm
          rw [hrhs_eq] at hsum_all
          have hpow1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          have hgoal_le : h * (m * m * 2 ^ t) ≤ m * m * (h * (2 ^ t - 1)) + qSub := by
            have hsub1 : h * (2 ^ t - 1) + h = h * 2 ^ t := by
              rw [Nat.mul_sub_left_distrib, mul_one]
              exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right h hpow1)
            calc h * (m * m * 2 ^ t) = m * m * (h * 2 ^ t) := by ring
              _ = m * m * (h * (2 ^ t - 1) + h) := by rw [hsub1]
              _ = m * m * (h * (2 ^ t - 1)) + m * m * h := by ring
              _ ≤ m * m * (h * (2 ^ t - 1)) + qSub :=
                  Nat.add_le_add_left
                    ((Nat.mul_le_mul_right h (Nat.le_succ (m * m))).trans hqSub_ge) _
          exact hgoal_le.trans (by simpa only [m] using hsum_all)
      -- Translate pure ℕ inequality to the real `DecidesBPPNP` bound!
      rw [hacc_split]
      generalize hS_eq : (∑ sa : BitString (ℓ - 1), ∑ sb : BitString (ℓ - 1),
          (Finset.univ.filter fun su : BitString t => okABU sa sb su).card) = S at hnat_main ⊢
      have h2r : (2 : ℝ) ^ (r.eval ℓ) = 4 * (m : ℝ) * (m : ℝ) * (2 : ℝ) ^ t := by
        rw [hr_eq]
        dsimp only [m]
        push_cast [pow_add]
        ring
      have hdMainR : ((dMain : ℕ) : ℝ) = ((h + h : ℕ) : ℝ) - 1 := by
        dsimp only [dMain]
        have : (2 * h - 1 : ℕ) + 1 = h + h := by omega
        have hcast : ((2 * h - 1 : ℕ) : ℝ) + 1 = ((h + h : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hdMain_posR : (0 : ℝ) < (dMain : ℝ) := Nat.cast_pos.mpr hdMain_pos
      have hcoef : ((1 : ℝ) / 2 + 1 / 2 * (1 / (((h + h : ℕ) : ℝ) - 1))) =
          (h : ℝ) / (dMain : ℝ) := by
        rw [← hdMainR]
        have hne : (dMain : ℝ) ≠ 0 := ne_of_gt hdMain_posR
        have h2hd : (dMain : ℝ) + 1 = 2 * (h : ℝ) := by
          have : dMain + 1 = 2 * h := by dsimp [dMain]; omega
          exact_mod_cast this
        field_simp [hne]
        linarith
      have hnatR : (h : ℝ) * ((m : ℝ) * (m : ℝ) * (2 : ℝ) ^ t) ≤ (dMain : ℝ) * (S : ℝ) := by
        exact_mod_cast hnat_main
      change ((1 : ℝ) / 2 + 1 / 2 * (1 / (((h + h : ℕ) : ℝ) - 1))) * (2 : ℝ) ^ (r.eval ℓ) ≤
        ((4 * S : ℕ) : ℝ)
      rw [hcoef, h2r, Nat.cast_mul, Nat.cast_ofNat]
      rw [div_mul_eq_mul_div, div_le_iff₀ hdMain_posR]
      linarith

/-- **Theorem 1(iii) (Relativized Oracle Separation)** (Watson, ICALP 2019):
for even `1 ≤ q ≤ k`, there exists an oracle `A` such that
`BPP_{1/(k-1)}^{NP[1], A} ⊈ BPP_{>q/k}^{NP||[q], A}`. -/
theorem theorem1_iii_relativized {q k : ℕ} (hq1 : 1 ≤ q) (hqk : q ≤ k) (hq_even : Even q)
    (hk_even : Even k) :
    ∃ A : Set (List Bool),
      ¬ (BPPNPWithOracle A 1 (fun _ => 1 / ((k : ℝ) - 1)) ⊆
        BPPNPAboveWithOracle A q ((q : ℝ) / (k : ℝ))) := by
  have hk2 : 2 ≤ k := by obtain ⟨a, rfl⟩ := hk_even; omega
  by_cases hqeq : q = k
  · subst hqeq
    refine ⟨∅, fun hsub => ?_⟩
    have hmem : (∅ : Set (List Bool)) ∈ BPPNPWithOracle ∅ 1 (fun _ => 1 / ((q : ℝ) - 1)) := by
      refine BPPNPWithOracle_mono (fun _ => ?_) (empty_mem_BPPNPWithOracle ∅ 1)
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk2
      rw [div_le_one (by linarith)]; linarith
    have habove := hsub hmem
    have hdiv1 : (q : ℝ) / (q : ℝ) = 1 := div_self (by positivity)
    rw [hdiv1, BPPNPAboveWithOracle_one_eq_empty] at habove
    exact habove
  · have hqlt : q < k := lt_of_le_of_ne hqk hqeq
    have hk4 : 4 ≤ k := by
      obtain ⟨a, rfl⟩ := hq_even; obtain ⟨b, rfl⟩ := hk_even; omega
    obtain ⟨A, hAdom, hnotAbove⟩ := exists_oracle_not_mem_BPPNPAbove (q := q)
      (ε := (q : ℝ) / (k : ℝ)) (ladderFn k) (fun ℓ _ => false)
      (fun ℓ => allFalse_mem_ladderFn_dom hk2 (2 ^ ℓ))
      fun P cAdv N₀ => by
        obtain ⟨ℓ, hℓge, hℓgt⟩ :=
          exists_large_two_pow_gt_poly P (12 * k * (q + 2)) cAdv (max (max N₀ 2) (4 * k * k))
        have h2ge : ℓ ≤ 2 ^ ℓ := le_of_lt Nat.lt_two_pow_self
        have hn0 : N₀ ≤ ℓ := (le_max_left _ _).trans ((le_max_left _ _).trans hℓge)
        have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans ((le_max_left _ _).trans hℓge)
        have hn4 : 4 * k * k ≤ 2 ^ ℓ := ((le_max_right _ _).trans hℓge).trans h2ge
        refine ⟨ℓ, hn0, fun T hTcost hTcomp => ?_⟩
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hδpos : (0 : ℝ) < ((ℓ : ℝ) ^ cAdv)⁻¹ := by positivity
        have hlb := lemma5_ladder_lb hq1 hqlt hq_even hk_even hδpos hn4 T hTcomp
        have hpos : (0 : ℝ) < (ℓ : ℝ) ^ cAdv := by positivity
        have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt hpos)
        rw [mul_comm (((ℓ : ℝ) ^ cAdv)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos),
          mul_one] at hmul
        have hle_nat : 2 ^ ℓ ≤ 12 * k * (q + 2) * T.cost * ℓ ^ cAdv := by exact_mod_cast hmul
        have hle_big : 12 * k * (q + 2) * T.cost * ℓ ^ cAdv ≤
            12 * k * (q + 2) * (P.eval ℓ + 1) * (ℓ ^ cAdv + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (hTcost.trans (Nat.le_succ _))) (Nat.le_succ _)
        omega
    exact ⟨A, fun hsub =>
      hnotAbove (hsub (unarySliceLang_ladder_mem_BPPNPWithOracle hk4 hk_even A hAdom))⟩

end

end Papers.lipics_icalp_2019_96

