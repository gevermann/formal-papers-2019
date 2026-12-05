module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_41.TardosAccuracy
public import Papers.lipics_stacs_2019_41.DeMorganAdapters
public import Papers.lipics_stacs_2019_41.Reduction
import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tardos's Function, Corollary 6.5, and Example A.2

This module completes the Tardos circuit formalization and derives the two paper results relying
on Tardos's function:

1. Exact projection match `fxProjBox_exact` and fixed-point PGD Cesàro average approximation
   `fxPgdAvg_approx`: `|fxVal B (fxPgdAvg v G) - psi hv1 G| ≤ 3 / (16 * v ^ 2)`.
2. Exact threshold characterization (`tardosFunc_eq_true_iff`), monotonicity
   (`tardosFunc_monotone`), clique-coloring separation (`tardosFunc_separates`), and polynomial
   DeMorgan circuit upper bound (`exists_demorgan_circuit_tardosFunc`).
3. **Corollary 6.5 (`corollary_6_5`)**: An explicit monotone Boolean function family `T_n` on
   `n = edgeCount v` variables computable by polynomial-size DeMorgan circuits, yet requiring
   DeMorgan circuits of size `2 ^ Ω(n ^ (1 / 7))` whenever the negation width satisfies
   `w ≤ n ^ (1 / 7)`.
4. **Example A.2 (`example_a_2`)**: The OR of `r` disjoint copies of Tardos's function on
   `r * edgeCount v` variables has exponential monotone circuit complexity yet admits a
   polynomial-size DeMorgan circuit of negation width at most `edgeCount v`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.Circuits.Clique Cslib.BitString.Graph Matrix Finset

/-! ### Part 1: Exact Projection Match and Fixed-Point PGD Accuracy -/

section PgdAccuracy

private theorem int_nat_mul_two_pow_lt {a b c : ℕ} (h : a * 2 ^ b < 2 ^ c) :
    (a : ℤ) * (2 ^ b : ℕ) < (2 ^ c : ℤ) := by
  have h' := Int.ofNat_lt.mpr h
  rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'

private theorem toInt_fxInt_of_natAbs_lt {W B : ℕ} (hW : 1 ≤ W) {z : ℤ}
    (hlt : z.natAbs * 2 ^ B < 2 ^ (W - 1)) :
    (fxInt W B z).toInt = z * (2 ^ B : ℕ) := by
  rw [fxInt_eq]
  have hltZ := int_nat_mul_two_pow_lt hlt
  have habs : |z * (2 ^ B : ℕ)| = (z.natAbs : ℤ) * (2 ^ B : ℕ) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Int.abs_eq_natAbs]
  have hb := abs_lt.mp (habs.symm ▸ hltZ)
  exact toInt_ofInt_of_bounds hW hb.1.le hb.2

private theorem fxVal_fxInt_of_natAbs_lt {W B : ℕ} (hW : 1 ≤ W) {z : ℤ}
    (hlt : z.natAbs * 2 ^ B < 2 ^ (W - 1)) :
    fxVal B (fxInt W B z) = (z : ℝ) := by
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  rw [fxVal_eq, toInt_fxInt_of_natAbs_lt hW hlt, Int.cast_mul, Int.cast_natCast, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp [h2B.ne']

/-- Exact agreement between `fxProjBox v G X` and `projBox G (fxMatVal B X)` on symmetric
matrices `X`. -/
theorem fxProjBox_exact {v : ℕ} (hv : 2 ≤ v) (G : BitString (edgeCount v))
    (X : Fin v → Fin v → BitVec (tardosWidth v)) (hXsym : ∀ i j, X i j = X j i) :
    let B := tardosFracBits v
    (∀ i j, fxProjBox v G X i j = fxProjBox v G X j i) ∧
    fxMatVal B (fxProjBox v G X) = projBox G (fxMatVal B X) ∧
    fxMatVal B (fxProjBox v G X) ∈ BoxDomain G := by
  let W := tardosWidth v
  let B := tardosFracBits v
  have hv1 : 1 ≤ v := by omega
  have hW : 1 ≤ W := one_le_tardosWidth v
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hhr := two_pow_width_sub_one_ge hv
  have hv_lt : v * 2 ^ B < 2 ^ (W - 1) := by
    have hv12 : v ≤ v ^ 12 := by
      calc v = v ^ 1 := (pow_one v).symm
        _ ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
    calc v * 2 ^ B = 2 ^ B * v * 1 := by ring
      _ ≤ 2 ^ B * v ^ 12 * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ hv12)
      _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
          Nat.mul_lt_mul_of_pos_left (by norm_num)
            (Nat.mul_pos (Nat.one_le_pow B 2 (by norm_num)) (Nat.one_le_pow 12 v hv1))
      _ ≤ 2 ^ (W - 1) := hhr
  have h1_lt : 1 * 2 ^ B < 2 ^ (W - 1) := lt_of_le_of_lt (Nat.mul_le_mul_right _ hv1) hv_lt
  have hone_val : fxVal B (fxInt W B 1) = 1 := by
    simpa using fxVal_fxInt_of_natAbs_lt hW (z := 1) h1_lt
  have hlo_toInt : (fxInt W B (-(v : ℤ))).toInt = -(v : ℤ) * (2 ^ B : ℕ) :=
    toInt_fxInt_of_natAbs_lt hW (z := -(v : ℤ)) (by simpa using hv_lt)
  have hhi_toInt : (fxInt W B (v : ℤ)).toInt = (v : ℤ) * (2 ^ B : ℕ) :=
    toInt_fxInt_of_natAbs_lt hW (z := (v : ℤ)) (by simpa using hv_lt)
  have hsym : ∀ i j, fxProjBox v G X i j = fxProjBox v G X j i := by
    intro i j
    rw [fxProjBox_apply, fxProjBox_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceDIte]
      have hpair : (⟨s(i, j), by simp [hij]⟩ : Edge v) =
          ⟨s(j, i), by simp [hji]⟩ := Subtype.ext Sym2.eq_swap
      rw [hpair, hXsym i j]
  have hmat : fxMatVal B (fxProjBox v G X) = projBox G (fxMatVal B X) := by
    ext i j
    rw [fxMatVal_apply, fxProjBox_apply, projBox_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceDIte]
      exact hone_val
    · simp only [hij, ↓reduceDIte]
      by_cases hGe : G (edgeEquiv v ⟨s(i, j), by simp [hij]⟩) = true
      · simp only [hGe, ↓reduceIte]
        exact hone_val
      · simp only [hGe, Bool.false_eq_true, ↓reduceIte]
        rw [fxMatVal_apply, fxMatVal_apply, hXsym j i, add_self_div_two]
        have hle : (fxInt W B (-(v : ℤ))).toInt ≤ (fxInt W B (v : ℤ)).toInt := by
          rw [hlo_toInt, hhi_toInt]
          have : (0 : ℤ) ≤ (v : ℤ) * (2 ^ B : ℕ) := by positivity
          linarith
        simp only [fxVal_eq]
        rw [fxClamp_toInt hW hle, hlo_toInt, hhi_toInt]
        have hmax : ((max (-(v : ℤ) * (2 ^ B : ℕ))
              (min ((v : ℤ) * (2 ^ B : ℕ)) (X i j).toInt) : ℤ) : ℝ) =
            max (-(v : ℝ) * (2 : ℝ) ^ B)
              (min ((v : ℝ) * (2 : ℝ) ^ B) ((X i j).toInt : ℝ)) := by
          rw [Int.cast_max, Int.cast_min, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
            Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_natCast,
            Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
        rw [hmax, div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr h2B.le),
          min_mul_of_nonneg _ _ (inv_nonneg.mpr h2B.le), ← div_eq_mul_inv, ← div_eq_mul_inv,
          ← div_eq_mul_inv]
        have hneg_div : (-(v : ℝ) * (2 : ℝ) ^ B) / (2 : ℝ) ^ B = -(v : ℝ) := by
          field_simp [h2B.ne']
        have hpos_div : ((v : ℝ) * (2 : ℝ) ^ B) / (2 : ℝ) ^ B = (v : ℝ) := by
          field_simp [h2B.ne']
        rw [hneg_div, hpos_div]
  exact ⟨hsym, hmat, hmat.symm ▸ projBox_mem hv1 G (fxMatVal B X)⟩

/-- Fixed-point Frobenius inner product accuracy on bounded symmetric matrices `A, C`. -/
private theorem fxFrobInner_approx {v : ℕ} (hv : 2 ≤ v)
    {A C : Fin v → Fin v → BitVec (tardosWidth v)}
    (hA : ∀ i j, |fxVal (tardosFracBits v) (A i j)| ≤ 4)
    (hC : ∀ i j, |fxVal (tardosFracBits v) (C i j)| ≤ (v : ℝ)) :
    let B := tardosFracBits v
    (fxFrobInner B A C).toInt.natAbs ≤ 4 * v ^ 3 * 2 ^ B ∧
    |fxVal B (fxFrobInner B A C) - frobInner (fxMatVal B A) (fxMatVal B C)| ≤
      (v : ℝ) ^ 2 / (2 : ℝ) ^ B := by
  let W := tardosWidth v
  let B := tardosFracBits v
  have hv1 : 1 ≤ v := by omega
  have hW : 1 ≤ W := one_le_tardosWidth v
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hhr := two_pow_width_sub_one_ge hv
  have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
  have hv12 : 1 ≤ v ^ 12 := Nat.one_le_pow 12 v hv1
  have h4v3_lt : 4 * v ^ 3 * 2 ^ B < 2 ^ (W - 1) := by
    have hv3 : v ^ 3 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
    calc 4 * v ^ 3 * 2 ^ B = 2 ^ B * v ^ 3 * 4 := by ring
      _ ≤ 2 ^ B * v ^ 12 * 4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left _ hv3)
      _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
          Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
      _ ≤ 2 ^ (W - 1) := hhr
  have hprod : ∀ i j : Fin v,
      (fxMul B (A i j) (C i j)).toInt.natAbs ≤ 4 * v * 2 ^ B ∧
      |fxVal B (fxMul B (A i j) (C i j)) - fxVal B (A i j) * fxVal B (C i j)| ≤
        1 / (2 : ℝ) ^ B := by
    intro i j
    have ha := toInt_lt_of_fxVal_abs_le hv (M := 4)
      (by have : 2 ^ 10 ≤ v ^ 10 := Nat.pow_le_pow_left hv 10; omega) (by simpa using hA i j)
    have hc := toInt_lt_of_fxVal_abs_le hv (M := v)
      (by calc v = v ^ 1 := (pow_one v).symm
            _ ≤ v ^ 10 := Nat.pow_le_pow_right hv1 (by norm_num)) (hC i j)
    have hdiv : (A i j).toInt.natAbs * (C i j).toInt.natAbs / 2 ^ B ≤ 4 * v * 2 ^ B := by
      have h1 := Nat.mul_le_mul ha.1 hc.1
      have heq : (4 * 2 ^ B) * (v * 2 ^ B) = (4 * v * 2 ^ B) * 2 ^ B := by ring
      exact (Nat.div_le_div_right (h1.trans_eq heq)).trans_eq (Nat.mul_div_cancel _ (by positivity))
    have hlt : (A i j).toInt.natAbs * (C i j).toInt.natAbs / 2 ^ B < 2 ^ (W - 1) := by
      have hvv : 4 * v * 2 ^ B ≤ 4 * v ^ 3 * 2 ^ B := by
        have : v ≤ v ^ 3 := by
          calc v = v ^ 1 := (pow_one v).symm
            _ ≤ v ^ 3 := Nat.pow_le_pow_right hv1 (by norm_num)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 this)
      exact lt_of_le_of_lt (hdiv.trans hvv) h4v3_lt
    have hm := fxMul_toInt_and_err hW B ha.2 hc.2 hlt
    exact ⟨hm.1.le.trans hdiv, fxVal_fxMul_err hW B ha.2 hc.2 hlt⟩
  let rowSum : Fin v → BitVec W := fun i =>
    fxSumList ((List.finRange v).map fun j => fxMul B (A i j) (C i j))
  have hrow : ∀ i : Fin v,
      (rowSum i).toInt = ∑ j : Fin v, (fxMul B (A i j) (C i j)).toInt ∧
      (rowSum i).toInt.natAbs ≤ 4 * v ^ 2 * 2 ^ B := by
    intro i
    have hsum_le : ∑ j : Fin v, (fxMul B (A i j) (C i j)).toInt.natAbs ≤ 4 * v ^ 2 * 2 ^ B := by
      calc ∑ j : Fin v, (fxMul B (A i j) (C i j)).toInt.natAbs
          ≤ ∑ _j : Fin v, 4 * v * 2 ^ B := Finset.sum_le_sum fun j _ => (hprod i j).1
        _ = 4 * v ^ 2 * 2 ^ B := by simp; ring
    have hsum_lt : ∑ j : Fin v, (fxMul B (A i j) (C i j)).toInt.natAbs < 2 ^ (W - 1) := by
      have : 4 * v ^ 2 * 2 ^ B ≤ 4 * v ^ 3 * 2 ^ B :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hv1 (by norm_num)))
      exact lt_of_le_of_lt (hsum_le.trans this) h4v3_lt
    have heq := fxSumList_finRange_toInt hW (fun j => fxMul B (A i j) (C i j)) hsum_lt
    have habs : (rowSum i).toInt.natAbs ≤
        ∑ j : Fin v, (fxMul B (A i j) (C i j)).toInt.natAbs := by
      rw [heq]
      have h1 : |∑ j : Fin v, (fxMul B (A i j) (C i j)).toInt| ≤
          ∑ j : Fin v, |(fxMul B (A i j) (C i j)).toInt| := Finset.abs_sum_le_sum_abs _ _
      simp_rw [Int.abs_eq_natAbs] at h1
      exact Int.ofNat_le.mp (by simpa only [Nat.cast_sum] using h1)
    exact ⟨heq, habs.trans hsum_le⟩
  have houter_le : ∑ i : Fin v, (rowSum i).toInt.natAbs ≤ 4 * v ^ 3 * 2 ^ B := by
    calc ∑ i : Fin v, (rowSum i).toInt.natAbs
        ≤ ∑ _i : Fin v, 4 * v ^ 2 * 2 ^ B := Finset.sum_le_sum fun i _ => (hrow i).2
      _ = 4 * v ^ 3 * 2 ^ B := by simp; ring
  have houter_eq : (fxFrobInner B A C).toInt =
      ∑ i : Fin v, ∑ j : Fin v, (fxMul B (A i j) (C i j)).toInt := by
    rw [fxFrobInner_eq, fxSumList_finRange_toInt hW rowSum (lt_of_le_of_lt houter_le h4v3_lt)]
    exact Finset.sum_congr rfl fun i _ => (hrow i).1
  have hnatAbs : (fxFrobInner B A C).toInt.natAbs ≤ 4 * v ^ 3 * 2 ^ B := by
    have h1 : |(fxFrobInner B A C).toInt| ≤ ∑ i : Fin v, |(rowSum i).toInt| := by
      have heq : (fxFrobInner B A C).toInt = ∑ i : Fin v, (rowSum i).toInt :=
        fxSumList_finRange_toInt hW rowSum (lt_of_le_of_lt houter_le h4v3_lt)
      rw [heq]; exact Finset.abs_sum_le_sum_abs _ _
    simp_rw [Int.abs_eq_natAbs] at h1
    exact (Int.ofNat_le.mp (by simpa only [Nat.cast_sum] using h1)).trans houter_le
  refine ⟨hnatAbs, ?_⟩
  have hval : fxVal B (fxFrobInner B A C) =
      ∑ i : Fin v, ∑ j : Fin v, fxVal B (fxMul B (A i j) (C i j)) := by
    simp only [fxVal_eq]
    rw [houter_eq, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_sum, Finset.sum_div]
  rw [hval, frobInner_eq, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin v, (∑ j : Fin v, fxVal B (fxMul B (A i j) (C i j)) -
          ∑ j : Fin v, fxMatVal B A i j * fxMatVal B C i j)|
      ≤ ∑ i : Fin v, |∑ j : Fin v, (fxVal B (fxMul B (A i j) (C i j)) -
          fxVal B (A i j) * fxVal B (C i j))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_sub_distrib]; rfl
    _ ≤ ∑ i : Fin v, ∑ j : Fin v, |fxVal B (fxMul B (A i j) (C i j)) -
          fxVal B (A i j) * fxVal B (C i j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin v, ∑ _j : Fin v, (1 / (2 : ℝ) ^ B) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hprod i j).2
    _ = (v : ℝ) ^ 2 / (2 : ℝ) ^ B := by simp; ring

/-- Fixed-point PGD Cesàro average approximates `psi hv1 G` within `3 / (16 * v ^ 2)`. -/
theorem fxPgdAvg_approx {v : ℕ} (hv : 2 ≤ v) (G : BitString (edgeCount v)) :
    |fxVal (tardosFracBits v) (fxPgdAvg v G) - psi (by omega) G| ≤ 3 / (16 * (v : ℝ) ^ 2) := by
  let W := tardosWidth v
  let B := tardosFracBits v
  let q := tardosQExp v
  let R := tardosPExp v
  let tExp := tardosTExp v
  let T := 2 ^ tExp
  have hv1 : 1 ≤ v := by omega
  have hW : 1 ≤ W := one_le_tardosWidth v
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hhr := two_pow_width_sub_one_ge hv
  have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
  have hv12 : 1 ≤ v ^ 12 := Nat.one_le_pow 12 v hv1
  have hT_ge : 4096 * v ^ 8 ≤ T := Nat.le_pow_clog (by norm_num) (4096 * v ^ 8)
  have hT_lt : T < 8192 * v ^ 8 := by
    have h1 : 1 < 4096 * v ^ 8 := by
      have : 1 ≤ v ^ 8 := Nat.one_le_pow 8 v hv1; omega
    have h2 : 2 ^ (tExp - 1) < 4096 * v ^ 8 := by
      simpa only [tExp, tardosTExp_eq, Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 h1
    have ht_pos : 1 ≤ tExp := by
      by_contra h0
      have ht0 : tExp = 0 := by omega
      have hle := hT_ge
      rw [show T = 2 ^ 0 from by dsimp only [T]; rw [ht0], pow_zero] at hle
      omega
    have heq : T = 2 * 2 ^ (tExp - 1) := by
      dsimp only [T]; conv_lhs => rw [show tExp = (tExp - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hT_pos : 0 < T := by positivity
  have h1_2B : 1 / (2 : ℝ) ^ B ≤ 1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by
    have hB_ge : ((64 * (v : ℝ)) ^ R * (v : ℝ) ^ 16 * (2 : ℝ) ^ 64) ≤ (2 : ℝ) ^ B := by
      exact_mod_cast two_pow_fracBits_ge hv
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h64 : (1 : ℝ) ≤ (64 * (v : ℝ)) ^ R := one_le_pow₀ (by linarith)
    calc (2 : ℝ) ^ 64 * (v : ℝ) ^ 16 = 1 * (v : ℝ) ^ 16 * (2 : ℝ) ^ 64 := by ring
      _ ≤ (64 * (v : ℝ)) ^ R * (v : ℝ) ^ 16 * (2 : ℝ) ^ 64 := by gcongr
      _ ≤ (2 : ℝ) ^ B := hB_ge
  let M : ℕ → Matrix (Fin v) (Fin v) ℝ := fun t => fxMatVal B (fxPgdState v G t).1
  let Gt : ℕ → Matrix (Fin v) (Fin v) ℝ := fun t =>
    fxMatVal B (fxSubgradQuant v (fxPgdState v G t).1)
  have hstate : ∀ t ≤ T,
      (∀ i j, (fxPgdState v G t).1 i j = (fxPgdState v G t).1 j i) ∧
      M t ∈ BoxDomain G ∧
      (fxPgdState v G t).2.toInt.natAbs ≤ t * (4 * v ^ 3 * 2 ^ B) ∧
      |fxVal B (fxPgdState v G t).2 - ∑ s ∈ Finset.range t, frobInner (Gt s) (M s)| ≤
        (t : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B) := by
    intro t ht
    induction t with
    | zero =>
      have h1_lt : 1 * 2 ^ B < 2 ^ (W - 1) := by
        calc 1 * 2 ^ B = 2 ^ B * 1 * 1 := by ring
          _ ≤ 2 ^ B * v ^ 12 * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ hv12)
          _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
              Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
          _ ≤ 2 ^ (W - 1) := hhr
      have hM0_eq : M 0 = Matrix.of fun _ _ => (1 : ℝ) := by
        ext i j; simp only [M, fxPgdState_zero, fxMatVal_apply, fxInitMat_apply, Matrix.of_apply]
        simpa using fxVal_fxInt_of_natAbs_lt hW (z := 1) h1_lt
      have hM0_box : M 0 ∈ BoxDomain G := by
        rw [hM0_eq]
        exact allOnes_mem_boxDomain hv1 G
      refine ⟨fun _ _ => rfl, hM0_box, by simp [fxPgdState_zero], ?_⟩
      simp [fxPgdState_zero, fxVal_eq]
    | succ t ih =>
      obtain ⟨hMt_sym, hMt_box, hacc_nat, hacc_err⟩ := ih (by omega)
      set Mt := (fxPgdState v G t).1
      set acct := (fxPgdState v G t).2
      have hsub := fxSubgradQuant_approx hv Mt hMt_sym hMt_box
      obtain ⟨hgs_sym, _, hgs_abs, hgq_abs, _, _⟩ := hsub
      have hMt_abs : ∀ i j, |fxVal B (Mt i j)| ≤ (v : ℝ) :=
        fun i j => abs_le.mpr (hMt_box.2.2.2 i j)
      have hip := fxFrobInner_approx hv hgq_abs hMt_abs
      have hdiff_sym : ∀ i j, Mt i j - fxSubgradStep v Mt i j = Mt j i - fxSubgradStep v Mt j i :=
        fun i j => by rw [hMt_sym i j, hgs_sym i j]
      have hproj := fxProjBox_exact hv G (fun i j => Mt i j - fxSubgradStep v Mt i j) hdiff_sym
      -- No overflow in acc + ip
      have hacc_next_le : acct.toInt.natAbs +
          (fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt.natAbs ≤
          (t + 1) * (4 * v ^ 3 * 2 ^ B) := by
        calc acct.toInt.natAbs + (fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt.natAbs
            ≤ t * (4 * v ^ 3 * 2 ^ B) + 4 * v ^ 3 * 2 ^ B := Nat.add_le_add hacc_nat hip.1
          _ = (t + 1) * (4 * v ^ 3 * 2 ^ B) := by ring
      have hacc_next_lt : (t + 1) * (4 * v ^ 3 * 2 ^ B) < 2 ^ (W - 1) := by
        have hv11 : v ^ 11 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
        calc (t + 1) * (4 * v ^ 3 * 2 ^ B)
            ≤ T * (4 * v ^ 3 * 2 ^ B) := Nat.mul_le_mul_right _ ht
          _ ≤ (8192 * v ^ 8) * (4 * v ^ 3 * 2 ^ B) := Nat.mul_le_mul_right _ hT_lt.le
          _ = 2 ^ B * v ^ 11 * 32768 := by ring
          _ ≤ 2 ^ B * v ^ 12 * 32768 := Nat.mul_le_mul_right 32768 (Nat.mul_le_mul_left _ hv11)
          _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
              Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
          _ ≤ 2 ^ (W - 1) := hhr
      have hsum_ltZ :
          ((acct.toInt.natAbs +
            (fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt.natAbs : ℕ) : ℤ) <
          (2 ^ (W - 1) : ℤ) := by
        have h := Int.ofNat_lt.mpr (lt_of_le_of_lt hacc_next_le hacc_next_lt)
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h
      have hadd_bounds : -(2 ^ (W - 1) : ℤ) <
          acct.toInt + (fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt ∧
          acct.toInt + (fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt < (2 ^ (W - 1) : ℤ) := by
        apply abs_lt.mp
        calc |acct.toInt + (fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt|
            ≤ |acct.toInt| + |(fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt| := abs_add_le _ _
          _ = ((acct.toInt.natAbs +
              (fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt.natAbs : ℕ) : ℤ) := by
              rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_add]
          _ < (2 ^ (W - 1) : ℤ) := hsum_ltZ
      have hadd_toInt : (acct + fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt =
          acct.toInt + (fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt :=
        toInt_add_of_bounds hW hadd_bounds.1.le hadd_bounds.2
      have hadd_natAbs : (acct + fxFrobInner B (fxSubgradQuant v Mt) Mt).toInt.natAbs ≤
          (t + 1) * (4 * v ^ 3 * 2 ^ B) := by
        rw [hadd_toInt]
        exact (Int.natAbs_add_le _ _).trans hacc_next_le
      have hadd_val : fxVal B (acct + fxFrobInner B (fxSubgradQuant v Mt) Mt) =
          fxVal B acct + fxVal B (fxFrobInner B (fxSubgradQuant v Mt) Mt) := by
        simp only [fxVal_eq]; rw [hadd_toInt, Int.cast_add, add_div]
      refine ⟨hproj.1, hproj.2.2, hadd_natAbs, ?_⟩
      change |fxVal B (acct + fxFrobInner B (fxSubgradQuant v Mt) Mt) -
          ∑ s ∈ Finset.range (t + 1), frobInner (Gt s) (M s)| ≤ _
      rw [hadd_val, Finset.sum_range_succ]
      have hid : (fxVal B acct + fxVal B (fxFrobInner B (fxSubgradQuant v Mt) Mt)) -
            ((∑ s ∈ Finset.range t, frobInner (Gt s) (M s)) + frobInner (Gt t) (M t)) =
          (fxVal B acct - ∑ s ∈ Finset.range t, frobInner (Gt s) (M s)) +
          (fxVal B (fxFrobInner B (fxSubgradQuant v Mt) Mt) - frobInner (Gt t) (M t)) := by ring
      rw [hid]
      calc |(fxVal B acct - ∑ s ∈ Finset.range t, frobInner (Gt s) (M s)) +
            (fxVal B (fxFrobInner B (fxSubgradQuant v Mt) Mt) - frobInner (Gt t) (M t))|
          ≤ |fxVal B acct - ∑ s ∈ Finset.range t, frobInner (Gt s) (M s)| +
            |fxVal B (fxFrobInner B (fxSubgradQuant v Mt) Mt) - frobInner (Gt t) (M t)| :=
          abs_add_le _ _
        _ ≤ (t : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B) + (v : ℝ) ^ 2 / (2 : ℝ) ^ B :=
          add_le_add hacc_err hip.2
        _ = ((t + 1 : ℕ) : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B) := by push_cast; ring
  -- Verify inexact_pgd_approx hypotheses
  have hη_lo : 1 / (128 * (v : ℝ) ^ 2) ≤ 1 / (2 : ℝ) ^ q := by
    have h1 : 1 < 64 * v ^ 2 := by have : 4 ≤ v ^ 2 := Nat.pow_le_pow_left hv 2; omega
    have h2 : 2 ^ (q - 1) < 64 * v ^ 2 := by
      simpa only [q, tardosQExp_eq, Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 h1
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      have hq_ge : 64 * v ^ 2 ≤ 2 ^ q := Nat.le_pow_clog (by norm_num : 1 < 2) (64 * v ^ 2)
      rw [hq0, pow_zero] at hq_ge; omega
    have h3 : 2 ^ q ≤ 128 * v ^ 2 := by
      have heq : 2 ^ q = 2 * 2 ^ (q - 1) := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h3R := Nat.cast_le (α := ℝ).mpr h3
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h3R
  have hη_hi : 1 / (2 : ℝ) ^ q ≤ 1 / (64 * (v : ℝ) ^ 2) := by
    have h3 : 64 * v ^ 2 ≤ 2 ^ q := Nat.le_pow_clog (by norm_num : 1 < 2) (64 * v ^ 2)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h3R := Nat.cast_le (α := ℝ).mpr h3
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h3R
  have hstep : ∀ t < T, M (t + 1) = projBox G (M t - (1 / (2 : ℝ) ^ q) • Gt t) := by
    intro t ht
    obtain ⟨hMt_sym, hMt_box, _, _⟩ := hstate t ht.le
    set Mt := (fxPgdState v G t).1
    obtain ⟨hgs_sym, _, hgs_abs, _, hgs_eq, _⟩ := fxSubgradQuant_approx hv Mt hMt_sym hMt_box
    have hdiff_sym : ∀ i j, Mt i j - fxSubgradStep v Mt i j = Mt j i - fxSubgradStep v Mt j i :=
      fun i j => by rw [hMt_sym i j, hgs_sym i j]
    have hproj := (fxProjBox_exact hv G (fun i j => Mt i j - fxSubgradStep v Mt i j) hdiff_sym).2.1
    change fxMatVal B (fxProjBox v G (fun i j => Mt i j - fxSubgradStep v Mt i j)) = _
    rw [hproj]
    refine congrArg (projBox G) ?_
    rw [← hgs_eq]
    ext i j
    have hMb := toInt_lt_of_fxVal_abs_le hv (M := v)
      (by calc v = v ^ 1 := (pow_one v).symm
            _ ≤ v ^ 10 := Nat.pow_le_pow_right hv1 (by norm_num))
      (abs_le.mpr (hMt_box.2.2.2 i j))
    have hgb := toInt_lt_of_fxVal_abs_le hv (M := 4)
      (by have : 2 ^ 10 ≤ v ^ 10 := Nat.pow_le_pow_left hv 10; omega)
      (by simpa using hgs_abs i j)
    have hsub_lt : (Mt i j).toInt.natAbs + (fxSubgradStep v Mt i j).toInt.natAbs < 2 ^ (W - 1) := by
      have hv4 : v + 4 ≤ v ^ 12 := by
        have : v ^ 3 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
        have : 8 ≤ v ^ 3 := Nat.pow_le_pow_left hv 3
        have : v ≤ v ^ 2 := by rw [sq]; exact Nat.le_mul_self v
        have : v ^ 2 * 2 ≤ v ^ 2 * v := Nat.mul_le_mul_left _ hv
        have : v ^ 2 * v = v ^ 3 := by ring
        omega
      calc (Mt i j).toInt.natAbs + (fxSubgradStep v Mt i j).toInt.natAbs
          ≤ v * 2 ^ B + 4 * 2 ^ B := Nat.add_le_add hMb.1 hgb.1
        _ = 2 ^ B * (v + 4) * 1 := by ring
        _ ≤ 2 ^ B * v ^ 12 * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ hv4)
        _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
            Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
        _ ≤ 2 ^ (W - 1) := hhr
    have hsub_ltZ : (((Mt i j).toInt.natAbs + (fxSubgradStep v Mt i j).toInt.natAbs : ℕ) : ℤ) <
        (2 ^ (W - 1) : ℤ) := by
      have h := Int.ofNat_lt.mpr hsub_lt; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have hsub_bounds : -(2 ^ (W - 1) : ℤ) <
        (Mt i j).toInt - (fxSubgradStep v Mt i j).toInt ∧
        (Mt i j).toInt - (fxSubgradStep v Mt i j).toInt < (2 ^ (W - 1) : ℤ) := by
      apply abs_lt.mp
      calc |(Mt i j).toInt - (fxSubgradStep v Mt i j).toInt|
          ≤ |(Mt i j).toInt| + |(fxSubgradStep v Mt i j).toInt| := abs_sub _ _
        _ = (((Mt i j).toInt.natAbs + (fxSubgradStep v Mt i j).toInt.natAbs : ℕ) : ℤ) := by
            rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_add]
        _ < (2 ^ (W - 1) : ℤ) := hsub_ltZ
    simp only [Matrix.sub_apply, fxMatVal_apply, fxVal_eq]
    rw [toInt_sub_of_bounds hW hsub_bounds.1.le hsub_bounds.2, Int.cast_sub, sub_div]; rfl
  have hGt_sym : ∀ t < T, (Gt t).IsHermitian := fun t ht => by
    obtain ⟨hMt_sym, hMt_box, _, _⟩ := hstate t ht.le
    have hgq_sym := (fxSubgradQuant_approx hv _ hMt_sym hMt_box).2.1
    rw [isHermitian_iff_symm]; intro i j
    simp only [Gt, fxMatVal_apply]; rw [hgq_sym i j]
  have hGt_err : ∀ t < T, frobNormSq (Gt t - subgradExact v (2 ^ R) (M t)) ≤
      (1 / (512 * (v : ℝ) ^ 4)) ^ 2 := fun t ht => by
    obtain ⟨hMt_sym, hMt_box, _, _⟩ := hstate t ht.le
    exact (fxSubgradQuant_approx hv _ hMt_sym hMt_box).2.2.2.2.2
  have hpgd := inexact_pgd_approx hv (G := G) (p := 2 ^ R) (T := T)
    (Nat.le_pow_clog (by norm_num) (2000 * v ^ 5)) hT_ge hη_lo hη_hi
    M Gt (hstate 0 (Nat.zero_le T)).2.1 hstep hGt_sym hGt_err
  -- Combine with accumulator rounding and final right shift by tExp
  obtain ⟨_, _, haccT_nat, haccT_err⟩ := hstate T le_rfl
  have haccT_lt : (fxPgdState v G T).2.toInt.natAbs < 2 ^ (W - 1) := by
    have hv11 : v ^ 11 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
    calc (fxPgdState v G T).2.toInt.natAbs
        ≤ T * (4 * v ^ 3 * 2 ^ B) := haccT_nat
      _ ≤ (8192 * v ^ 8) * (4 * v ^ 3 * 2 ^ B) := Nat.mul_le_mul_right _ hT_lt.le
      _ = 2 ^ B * v ^ 11 * 32768 := by ring
      _ ≤ 2 ^ B * v ^ 12 * 32768 := Nat.mul_le_mul_right 32768 (Nat.mul_le_mul_left _ hv11)
      _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
          Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
      _ ≤ 2 ^ (W - 1) := hhr
  have haccT_ltZ : ((fxPgdState v G T).2.toInt.natAbs : ℤ) < (2 ^ (W - 1) : ℤ) := by
    have h := Int.ofNat_lt.mpr haccT_lt; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have haccT_lo : -(2 ^ (W - 1) : ℤ) < (fxPgdState v G T).2.toInt :=
    (abs_lt.mp (by rw [Int.abs_eq_natAbs]; exact haccT_ltZ)).1
  have hshr_err : |fxVal B (fxPgdAvg v G) - fxVal B (fxPgdState v G T).2 / (T : ℝ)| ≤
      1 / (2 : ℝ) ^ B := by
    have h := fxVal_fxShr_err hW B tExp (a := (fxPgdState v G T).2) haccT_lo
    simpa only [fxPgdAvg_eq, T, tExp, Nat.cast_pow, Nat.cast_ofNat] using h
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hdiv_err : |fxVal B (fxPgdState v G T).2 / (T : ℝ) -
      (1 / (T : ℝ)) * ∑ s ∈ Finset.range T, frobInner (Gt s) (M s)| ≤
      (v : ℝ) ^ 2 / (2 : ℝ) ^ B := by
    have hid : fxVal B (fxPgdState v G T).2 / (T : ℝ) -
        (1 / (T : ℝ)) * ∑ s ∈ Finset.range T, frobInner (Gt s) (M s) =
        (fxVal B (fxPgdState v G T).2 - ∑ s ∈ Finset.range T, frobInner (Gt s) (M s)) /
          (T : ℝ) := by field_simp [hTR_pos.ne']
    rw [hid, abs_div, abs_of_pos hTR_pos]
    calc |fxVal B (fxPgdState v G T).2 -
            ∑ s ∈ Finset.range T, frobInner (Gt s) (M s)| / (T : ℝ)
        ≤ ((T : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B)) / (T : ℝ) :=
          div_le_div_of_nonneg_right haccT_err hTR_pos.le
      _ = (v : ℝ) ^ 2 / (2 : ℝ) ^ B := by field_simp [hTR_pos.ne']
  have hround_small :
      1 / (2 : ℝ) ^ B + (v : ℝ) ^ 2 / (2 : ℝ) ^ B ≤ 1 / (16 * (v : ℝ) ^ 2) := by
    have hv12R : (1 : ℝ) ≤ (v : ℝ) ^ 12 := one_le_pow₀ (by linarith)
    have hv2_ge1 : (1 : ℝ) ≤ (v : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have h1 : 1 + (v : ℝ) ^ 2 ≤ 2 * (v : ℝ) ^ 2 := by linarith
    calc 1 / (2 : ℝ) ^ B + (v : ℝ) ^ 2 / (2 : ℝ) ^ B
        = (1 + (v : ℝ) ^ 2) * (1 / (2 : ℝ) ^ B) := by ring
      _ ≤ (2 * (v : ℝ) ^ 2) * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) :=
          mul_le_mul h1 h1_2B (by positivity) (by positivity)
      _ ≤ 1 / (16 * (v : ℝ) ^ 2) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 2 * (v : ℝ) ^ 2 * (16 * (v : ℝ) ^ 2) = 32 * (v : ℝ) ^ 4 * 1 := by ring
            _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 4 * (v : ℝ) ^ 12 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hv12R
                  zero_le_one (by positivity)
            _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
  have htri1 := abs_sub_le (fxVal B (fxPgdAvg v G))
    (fxVal B (fxPgdState v G T).2 / (T : ℝ))
    ((1 / (T : ℝ)) * ∑ s ∈ Finset.range T, frobInner (Gt s) (M s))
  have htri2 := abs_sub_le (fxVal B (fxPgdAvg v G))
    ((1 / (T : ℝ)) * ∑ s ∈ Finset.range T, frobInner (Gt s) (M s)) (psi (by omega) G)
  have hsum : 1 / (16 * (v : ℝ) ^ 2) + 1 / (8 * (v : ℝ) ^ 2) = 3 / (16 * (v : ℝ) ^ 2) := by
    field_simp [hvpos.ne']; ring
  linarith

end PgdAccuracy

/-! ### Part 2: Exact Threshold, Monotonicity, Separation, and Poly-Size DeMorgan Circuit -/

section TardosProperties

/-- Number of edges in `G : BitString (edgeCount v)`. -/
@[expose] def graphEdgeCard {v : ℕ} (G : BitString (edgeCount v)) : ℕ :=
  (Finset.univ.filter fun e : Fin (edgeCount v) => G e = true).card

private theorem one_le_psi {v : ℕ} (hv : 1 ≤ v) (G : BitString (edgeCount v)) :
    1 ≤ psi hv G := by
  have hclq : clique v 1 G = true :=
    clique_eq_true_iff.mpr ⟨{⟨0, hv⟩}, by simp [SimpleGraph.isNClique_iff]⟩
  simpa using le_psi_of_clique hv (k := 1) le_rfl hclq

private theorem psi_le_v {v : ℕ} (hv : 1 ≤ v) (G : BitString (edgeCount v)) :
    psi hv G ≤ (v : ℝ) := by
  have hcol : (graph G).Colorable v :=
    ⟨SimpleGraph.Coloring.mk id fun {i j} hij h => hij.ne h⟩
  exact psi_le_of_colorable hv hv le_rfl hcol

/-- Exact real-valued characterization of `tardosFunc v k G = true`. -/
theorem tardosFunc_eq_true_iff {v k : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k ≤ v)
    (G : BitString (edgeCount v)) :
    tardosFunc v k G = true ↔
      (k : ℝ) - 1 / 2 ≤
        fxVal (tardosFracBits v) (fxPgdAvg v G) +
          (graphEdgeCard G : ℝ) / (2 * (v : ℝ) ^ 2) := by
  let W := tardosWidth v
  let B := tardosFracBits v
  have hv1 : 1 ≤ v := by omega
  have hW : 1 ≤ W := one_le_tardosWidth v
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hhr := two_pow_width_sub_one_ge hv
  have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
  have hv12 : 1 ≤ v ^ 12 := Nat.one_le_pow 12 v hv1
  have havg_err := fxPgdAvg_approx hv G
  have hpsi_lo : (1 : ℝ) ≤ psi hv1 G := one_le_psi hv1 G
  have hpsi_hi : psi hv1 G ≤ (v : ℝ) := psi_le_v hv1 G
  have herr_le1 : 3 / (16 * (v : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc (3 : ℝ) ≤ 16 * 1 := by norm_num
      _ ≤ 16 * (v : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by norm_num)
  have havg_abs : |fxVal B (fxPgdAvg v G)| ≤ ((2 * v : ℕ) : ℝ) := by
    have h1 := abs_le.mp havg_err
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have havg_b := toInt_lt_of_fxVal_abs_le hv (M := 2 * v) (by
    have : v ≤ v ^ 9 := by
      calc v = v ^ 1 := (pow_one v).symm
        _ ≤ v ^ 9 := Nat.pow_le_pow_right hv1 (by norm_num)
    have : 2 * v ^ 9 ≤ v * v ^ 9 := Nat.mul_le_mul_right _ hv
    have : v * v ^ 9 = v ^ 10 := by ring
    omega) havg_abs
  have hcoeff_lt : 2 * v ^ 2 < 2 ^ (W - 1) := by
    have hv2 : v ^ 2 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
    calc 2 * v ^ 2 = 1 * v ^ 2 * 2 := by ring
      _ ≤ 2 ^ B * v ^ 12 * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul h2B1 hv2)
      _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
          Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
      _ ≤ 2 ^ (W - 1) := hhr
  have hcoeff_ltZ : ((2 * v ^ 2 : ℕ) : ℤ) < (2 ^ (W - 1) : ℤ) := by
    have h := Int.ofNat_lt.mpr hcoeff_lt; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hcoeff_toInt :
      (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)).toInt = ((2 * v ^ 2 : ℕ) : ℤ) :=
    toInt_ofInt_of_bounds hW
      (le_trans (neg_nonpos.mpr (pow_nonneg (by decide : (0 : ℤ) ≤ 2) _))
        (Int.natCast_nonneg _))
      hcoeff_ltZ
  have hterm1_lt : (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)).toInt.natAbs *
      (fxPgdAvg v G).toInt.natAbs < 2 ^ (W - 1) := by
    have hv3 : v ^ 3 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
    rw [hcoeff_toInt, Int.natAbs_natCast]
    calc (2 * v ^ 2) * (fxPgdAvg v G).toInt.natAbs
        ≤ (2 * v ^ 2) * (2 * v * 2 ^ B) := Nat.mul_le_mul_left _ havg_b.1
      _ = 2 ^ B * v ^ 3 * 4 := by ring
      _ ≤ 2 ^ B * v ^ 12 * 4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left _ hv3)
      _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
          Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
      _ ≤ 2 ^ (W - 1) := hhr
  have hterm1_toInt :
      (fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt =
        ((2 * v ^ 2 : ℕ) : ℤ) * (fxPgdAvg v G).toInt := by
    have hcl : -(2 ^ (W - 1) : ℤ) < (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)).toInt := by
      rw [hcoeff_toInt]
      have hpos : (0 : ℤ) < (2 ^ (W - 1) : ℤ) := pow_pos (by decide) _
      linarith [Int.natCast_nonneg (2 * v ^ 2)]
    rw [fxMul_zero_toInt hW hcl havg_b.2 hterm1_lt, hcoeff_toInt]
  have hedge_le : graphEdgeCard G ≤ v ^ 2 := by
    have h1 : graphEdgeCard G ≤ edgeCount v := by
      simpa [graphEdgeCard] using
        Finset.card_filter_le (Finset.univ : Finset (Fin (edgeCount v))) _
    have h2 : edgeCount v ≤ v ^ 2 := by
      rw [edgeCount_eq_choose, Nat.choose_two_right]
      calc v * (v - 1) / 2 ≤ v * (v - 1) := Nat.div_le_self _ _
        _ ≤ v * v := Nat.mul_le_mul_left v (Nat.sub_le v 1)
        _ = v ^ 2 := by ring
    exact h1.trans h2
  have hterm2_lt : graphEdgeCard G * 2 ^ B < 2 ^ (W - 1) := by
    have hv2 : v ^ 2 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
    calc graphEdgeCard G * 2 ^ B ≤ v ^ 2 * 2 ^ B := Nat.mul_le_mul_right _ hedge_le
      _ = 2 ^ B * v ^ 2 * 1 := by ring
      _ ≤ 2 ^ B * v ^ 12 * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ hv2)
      _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
          Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
      _ ≤ 2 ^ (W - 1) := hhr
  have hterm2_toInt :
      (fxShl B (fxEdgeCount v G)).toInt = (graphEdgeCard G : ℤ) * (2 ^ B : ℕ) := by
    have he := fxEdgeCount_toInt hv G
    change (fxEdgeCount v G).toInt = (graphEdgeCard G : ℤ) at he
    have hshl_lo : -(2 ^ (W - 1) : ℤ) ≤ (fxEdgeCount v G).toInt * (2 ^ B : ℕ) := by
      rw [he]
      exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide : (0 : ℤ) ≤ 2) _))
        (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    have hshl_hi : (fxEdgeCount v G).toInt * (2 ^ B : ℕ) < (2 ^ (W - 1) : ℤ) := by
      rw [he]
      exact int_nat_mul_two_pow_lt hterm2_lt
    rw [fxShl_toInt hW B hshl_lo hshl_hi, he]
  have hlhs_toInt : (fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G) +
      fxShl B (fxEdgeCount v G)).toInt =
      ((2 * v ^ 2 : ℕ) : ℤ) * (fxPgdAvg v G).toInt +
        (graphEdgeCard G : ℤ) * (2 ^ B : ℕ) := by
    have hv3 : v ^ 3 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
    have hsum_lt :
        (fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt.natAbs +
        (fxShl B (fxEdgeCount v G)).toInt.natAbs < 2 ^ (W - 1) := by
      have ha1 :
          (fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt.natAbs ≤
          4 * v ^ 3 * 2 ^ B := by
        rw [hterm1_toInt, Int.natAbs_mul, Int.natAbs_natCast]
        calc (2 * v ^ 2) * (fxPgdAvg v G).toInt.natAbs
            ≤ (2 * v ^ 2) * (2 * v * 2 ^ B) := Nat.mul_le_mul_left _ havg_b.1
          _ = 4 * v ^ 3 * 2 ^ B := by ring
      have ha2 : (fxShl B (fxEdgeCount v G)).toInt.natAbs ≤ v ^ 3 * 2 ^ B := by
        rw [hterm2_toInt, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        have : v ^ 2 ≤ v ^ 3 := Nat.pow_le_pow_right hv1 (by norm_num)
        exact Nat.mul_le_mul_right _ (hedge_le.trans this)
      calc _ ≤ 4 * v ^ 3 * 2 ^ B + v ^ 3 * 2 ^ B := Nat.add_le_add ha1 ha2
        _ = 2 ^ B * v ^ 3 * 5 := by ring
        _ ≤ 2 ^ B * v ^ 12 * 5 := Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left _ hv3)
        _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
            Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
        _ ≤ 2 ^ (W - 1) := hhr
    have hsum_ltZ :
        (((fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt.natAbs +
          (fxShl B (fxEdgeCount v G)).toInt.natAbs : ℕ) : ℤ) < (2 ^ (W - 1) : ℤ) := by
      have h := Int.ofNat_lt.mpr hsum_lt; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have hlhs_bounds : -(2 ^ (W - 1) : ℤ) <
        (fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt +
          (fxShl B (fxEdgeCount v G)).toInt ∧
        (fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt +
          (fxShl B (fxEdgeCount v G)).toInt < (2 ^ (W - 1) : ℤ) := by
      apply abs_lt.mp
      calc |(fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt +
              (fxShl B (fxEdgeCount v G)).toInt|
          ≤ |(fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt| +
              |(fxShl B (fxEdgeCount v G)).toInt| := abs_add_le _ _
        _ = (((fxMul 0 (BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G)).toInt.natAbs +
              (fxShl B (fxEdgeCount v G)).toInt.natAbs : ℕ) : ℤ) := by
            rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_add]
        _ < (2 ^ (W - 1) : ℤ) := hsum_ltZ
    rw [toInt_add_of_bounds hW hlhs_bounds.1.le hlhs_bounds.2, hterm1_toInt, hterm2_toInt]
  have hrhs_toInt : (BitVec.ofInt W (((2 * k - 1 : ℤ) * (v ^ 2 : ℕ)) * (2 ^ B : ℕ))).toInt =
      ((2 * k - 1 : ℤ) * (v ^ 2 : ℕ)) * (2 ^ B : ℕ) := by
    have hnn : 0 ≤ (2 * k - 1 : ℤ) * (v ^ 2 : ℕ) := by
      have : (1 : ℤ) ≤ 2 * (k : ℤ) := by omega
      exact mul_nonneg (by omega) (Int.natCast_nonneg _)
    have hnat_lt : ((2 * k - 1 : ℤ) * (v ^ 2 : ℕ)).natAbs * 2 ^ B < 2 ^ (W - 1) := by
      have h1 : ((2 * k - 1 : ℤ) * (v ^ 2 : ℕ)).natAbs ≤ 2 * v ^ 3 := by
        have h2k : (2 * k - 1 : ℤ).natAbs ≤ 2 * v := by omega
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc (2 * k - 1 : ℤ).natAbs * v ^ 2 ≤ (2 * v) * v ^ 2 := Nat.mul_le_mul_right _ h2k
          _ = 2 * v ^ 3 := by ring
      have hv3 : v ^ 3 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
      calc _ ≤ 2 * v ^ 3 * 2 ^ B := Nat.mul_le_mul_right _ h1
        _ = 2 ^ B * v ^ 3 * 2 := by ring
        _ ≤ 2 ^ B * v ^ 12 * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ hv3)
        _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
            Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
        _ ≤ 2 ^ (W - 1) := hhr
    exact toInt_fxInt_of_natAbs_lt hW hnat_lt
  rw [tardosFunc_eq]
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, fxSlt_iff hW, not_lt, hlhs_toInt, hrhs_toInt]
  have hcast_lhs : ((((2 * k - 1 : ℤ) * (v ^ 2 : ℕ)) * (2 ^ B : ℕ) : ℤ) : ℝ) =
      ((k : ℝ) - 1 / 2) * (2 * (v : ℝ) ^ 2 * (2 : ℝ) ^ B) := by
    push_cast; ring
  have hcast_rhs : ((((2 * v ^ 2 : ℕ) : ℤ) * (fxPgdAvg v G).toInt +
        (graphEdgeCard G : ℤ) * (2 ^ B : ℕ) : ℤ) : ℝ) =
      (fxVal B (fxPgdAvg v G) + (graphEdgeCard G : ℝ) / (2 * (v : ℝ) ^ 2)) *
        (2 * (v : ℝ) ^ 2 * (2 : ℝ) ^ B) := by
    rw [fxVal_eq]; push_cast; field_simp [hvpos.ne', h2B.ne']
  rw [← Int.cast_le (R := ℝ), hcast_lhs, hcast_rhs]
  exact mul_le_mul_iff_left₀ (by positivity)

/-- Tardos's function `tardosFunc v k` is monotone for all `2 ≤ v` and `1 ≤ k ≤ v`. -/
theorem tardosFunc_monotone {v k : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k ≤ v) :
    Monotone (tardosFunc v k) := by
  intro G₁ G₂ hle
  by_cases heq : G₁ = G₂
  · subst heq; exact le_rfl
  rw [Bool.le_iff_imp]
  intro h1
  rw [tardosFunc_eq_true_iff hv hk1 hkv G₁] at h1
  rw [tardosFunc_eq_true_iff hv hk1 hkv G₂]
  have hv1 : 1 ≤ v := by omega
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hpsi_le : psi hv1 G₁ ≤ psi hv1 G₂ := psi_mono hv1 hle
  have herr1 := (abs_le.mp (fxPgdAvg_approx hv G₁)).2
  have herr2 := (abs_le.mp (fxPgdAvg_approx hv G₂)).1
  have hcard_lt : graphEdgeCard G₁ < graphEdgeCard G₂ := by
    dsimp only [graphEdgeCard]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact Bool.eq_true_of_true_le (he ▸ hle e)
    · intro hfeq
      apply heq
      funext e
      have hiff : G₁ e = true ↔ G₂ e = true := by
        have hmem := Finset.ext_iff.mp hfeq e
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
      cases hG1 : G₁ e <;> cases hG2 : G₂ e <;> simp_all
  have hcardR : (graphEdgeCard G₁ : ℝ) + 1 ≤ (graphEdgeCard G₂ : ℝ) := by
    exact_mod_cast hcard_lt
  have hdiv_step : (graphEdgeCard G₁ : ℝ) / (2 * (v : ℝ) ^ 2) + 1 / (2 * (v : ℝ) ^ 2) ≤
      (graphEdgeCard G₂ : ℝ) / (2 * (v : ℝ) ^ 2) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcardR (by positivity)
  have hgap : 3 / (16 * (v : ℝ) ^ 2) + 3 / (16 * (v : ℝ) ^ 2) ≤ 1 / (2 * (v : ℝ) ^ 2) := by
    have : 1 / (2 * (v : ℝ) ^ 2) - (3 / (16 * (v : ℝ) ^ 2) + 3 / (16 * (v : ℝ) ^ 2)) =
        1 / (8 * (v : ℝ) ^ 2) := by field_simp [hvpos.ne']; ring
    linarith [show (0 : ℝ) ≤ 1 / (8 * (v : ℝ) ^ 2) by positivity]
  linarith

/-- Tardos's function `tardosFunc v k` separates graphs with a `k`-clique from `(k - 1)`-colorable
graphs on `v` vertices for all `2 ≤ v` and `2 ≤ k ≤ v`. -/
theorem tardosFunc_separates {v k : ℕ} (hv : 2 ≤ v) (hk2 : 2 ≤ k) (hkv : k ≤ v) :
    Separates k (k - 1) (tardosFunc v k) := by
  have hv1 : 1 ≤ v := by omega
  have hk1 : 1 ≤ k := by omega
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have hv2_ge : (4 : ℝ) ≤ (v : ℝ) ^ 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (v : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hvR 2
  have herr_64 : 3 / (16 * (v : ℝ) ^ 2) ≤ 3 / 64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨?_, ?_⟩
  · intro G hclq
    rw [tardosFunc_eq_true_iff hv hk1 hkv G]
    have hpsi : (k : ℝ) ≤ psi hv1 G := le_psi_of_clique hv1 hk1 hclq
    have herr := (abs_le.mp (fxPgdAvg_approx hv G)).1
    have hcard_nn : (0 : ℝ) ≤ (graphEdgeCard G : ℝ) / (2 * (v : ℝ) ^ 2) := by positivity
    linarith
  · intro G hcol
    rw [Bool.eq_false_iff, ne_eq, tardosFunc_eq_true_iff hv hk1 hkv G, not_le]
    have hpsi : psi hv1 G ≤ ((k - 1 : ℕ) : ℝ) :=
      psi_le_of_colorable hv1 (by omega) (by omega) hcol
    have hpsi' : psi hv1 G ≤ (k : ℝ) - 1 := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      rwa [this] at hpsi
    have herr := (abs_le.mp (fxPgdAvg_approx hv G)).2
    have hcard_lt : (graphEdgeCard G : ℝ) / (2 * (v : ℝ) ^ 2) < 1 / 4 := by
      have h1 : graphEdgeCard G ≤ edgeCount v := by
        simpa [graphEdgeCard] using
          Finset.card_filter_le (Finset.univ : Finset (Fin (edgeCount v))) _
      have h2 : 2 * edgeCount v < v ^ 2 := by
        rw [edgeCount_eq_choose, Nat.choose_two_right]
        have : 2 * (v * (v - 1) / 2) ≤ v * (v - 1) := Nat.mul_div_le _ 2
        have : v * (v - 1) + v = v * v := by
          conv_lhs => rw [← Nat.mul_add_one, Nat.sub_add_cancel hv1]
        have : v * v = v ^ 2 := by ring
        omega
      have h3 : (graphEdgeCard G : ℝ) < (v : ℝ) ^ 2 / 2 := by
        have h2R : (2 : ℝ) * (edgeCount v : ℝ) < (v : ℝ) ^ 2 := by exact_mod_cast h2
        have h1R : (graphEdgeCard G : ℝ) ≤ (edgeCount v : ℝ) := by exact_mod_cast h1
        linarith
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith

/-- Polynomial-size DeMorgan circuit upper bound for `tardosFunc v k`. -/
theorem exists_demorgan_circuit_tardosFunc {v k : ℕ} (hv : 2 ≤ v) :
    ∃ C : DeMorganCircuit (edgeCount v) 1,
      C.ComputesBool (tardosFunc v k) ∧ C.size ≤ 2 * (10 ^ 20 * v ^ 17) + 3 := by
  obtain ⟨C, hcomp, hsize⟩ := exists_boolean_circuit_tardosFunc hv k
  refine ⟨booleanToDeMorgan C, fun x => ?_, ?_⟩
  · rw [DeMorganCircuit.evalBool_eq, eval_booleanToDeMorgan, congrFun (hcomp x) 0]; rfl
  · rw [size_booleanToDeMorgan]; omega

end TardosProperties

/-! ### Part 3: Corollary 6.5 (Tardos's Function) and Example A.2 -/

section Corollary65AndExampleA2

/-- Any monotone function on `edgeCount v` variables that separates `k`-cliques from
`(k - 1)`-colorable graphs (`2 ≤ k`, `k + 1 ≤ v`) has at least two prime implicants. -/
private theorem two_le_card_primeImplicants_of_separates {v k : ℕ} (hk2 : 2 ≤ k)
    (hkv : k + 1 ≤ v) {f : BooleanFunction (edgeCount v)} (hf : Monotone f)
    (hsep : Separates k (k - 1) f) : 2 ≤ (primeImplicants f).card := by
  classical
  let s₁ : Finset (Fin v) := Finset.univ.filter fun i => i.1 < k
  let s₂ : Finset (Fin v) := (Finset.univ.filter fun i => i.1 < k - 1) ∪ {⟨k, by omega⟩}
  have hs₁ : s₁.card = k := by
    have hbij : s₁ =
        Finset.image (fun j : Fin k => (⟨j.1, by omega⟩ : Fin v)) Finset.univ := by
      ext i; simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using hab)),
      Finset.card_univ, Fintype.card_fin]
  have hs₂ : s₂.card = k := by
    let s0 : Finset (Fin v) := Finset.univ.filter fun i => i.1 < k - 1
    have hs0 : s0.card = k - 1 := by
      have hbij : s0 = Finset.image (fun j : Fin (k - 1) => (⟨j.1, by omega⟩ : Fin v))
          Finset.univ := by
        ext i; simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.2
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using hab)),
        Finset.card_univ, Fintype.card_fin]
    have hnotmem : (⟨k, by omega⟩ : Fin v) ∉ s0 := by simp [s0]
    change (s0 ∪ {⟨k, by omega⟩}).card = k
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem),
      Finset.card_singleton, hs0]
    omega
  obtain ⟨p₁, hp₁_pi, hp₁_eval⟩ :=
    exists_primeImplicant_eval_eq_true (hsep.ofFinset_eq_true hs₁)
  obtain ⟨p₂, hp₂_pi, hp₂_eval⟩ :=
    exists_primeImplicant_eval_eq_true (hsep.ofFinset_eq_true hs₂)
  rw [Term.eval_ofPos, decide_eq_true_eq] at hp₁_eval hp₂_eval
  have hne : p₁ ≠ p₂ := by
    intro heq
    subst heq
    -- Define a (k - 1)-coloring separating every pair in s₁ ∩ s₂
    let col : Fin v → Fin (k - 1) := fun i =>
      if hi : i.1 < k - 1 then ⟨i.1, hi⟩ else ⟨0, by omega⟩
    have hp₁_le_col : Term.indicator p₁ ≤ ofColoring col := by
      intro e
      by_cases he : e ∈ p₁
      · have h1 := hp₁_eval e he
        have h2 := hp₂_eval e he
        simp only [Term.indicator_apply, he, decide_true, Bool.le_iff_imp, forall_const]
        obtain ⟨⟨z, hz⟩, heq_e⟩ := (edgeEquiv v).surjective e
        induction z using Sym2.ind with | h u w => ?_
        have huw : u ≠ w := by simpa using hz
        subst heq_e
        rw [ofFinset_edgeEquiv, decide_eq_true_eq] at h1 h2
        have hu1 : u.1 < k := by
          have := h1 (by simp : u ∈ (s(u, w) : Sym2 (Fin v)).toFinset)
          simpa [s₁] using this
        have hw1 : w.1 < k := by
          have := h1 (by simp : w ∈ (s(u, w) : Sym2 (Fin v)).toFinset)
          simpa [s₁] using this
        have hu2 : u.1 < k - 1 ∨ u.1 = k := by
          have := h2 (by simp : u ∈ (s(u, w) : Sym2 (Fin v)).toFinset)
          simp only [s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton, Fin.ext_iff] at this
          exact this
        have hw2 : w.1 < k - 1 ∨ w.1 = k := by
          have := h2 (by simp : w ∈ (s(u, w) : Sym2 (Fin v)).toFinset)
          simp only [s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton, Fin.ext_iff] at this
          exact this
        have hu_lt : u.1 < k - 1 := by omega
        have hw_lt : w.1 < k - 1 := by omega
        simp only [ofColoring, Equiv.symm_apply_apply, decide_eq_true_eq]
        intro a ha b hb hcol
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exfalso; apply huw
          simp only [col, hu_lt, hw_lt, ↓reduceDIte, Fin.ext_iff] at hcol
          exact Fin.ext hcol
        · exfalso; apply huw
          simp only [col, hu_lt, hw_lt, ↓reduceDIte, Fin.ext_iff] at hcol
          exact Fin.ext hcol.symm
        · rfl
      · simp [Term.indicator_apply, he]
    have htrue : f (Term.indicator p₁) = true := (mem_primeImplicants.mp hp₁_pi).1
    have hfalse : f (ofColoring col) = false := hsep.ofColoring_eq_false col
    have hmono := hf hp₁_le_col
    rw [htrue, hfalse] at hmono
    exact absurd (Bool.eq_true_of_true_le hmono) Bool.false_ne_true
  have hsub : ({p₁, p₂} : Finset (Finset (Fin (edgeCount v)))) ⊆ primeImplicants f := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  calc 2 = ({p₁, p₂} : Finset (Finset (Fin (edgeCount v)))).card :=
        (Finset.card_pair hne).symm
    _ ≤ (primeImplicants f).card := Finset.card_le_card hsub

/-- Elementary exponential growth: `32 * (b + 3) ≤ 2 ^ (b / 10)` for all `b ≥ 140`. -/
private theorem thirtyTwo_mul_le_two_pow_div_ten :
    ∀ b : ℕ, 140 ≤ b → 32 * (b + 3) ≤ 2 ^ (b / 10) := by
  intro b hb
  have hcore : ∀ q : ℕ, 14 ≤ q → 320 * (q + 2) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih =>
      rw [pow_succ]; omega
  have h1 := hcore (b / 10) (by omega)
  have h2 : b + 3 ≤ 10 * (b / 10 + 2) := by omega
  omega

/-- Elementary exponent separation for Corollary 6.5: for `b ≥ 1400`, letting `e := 3 * b / 10`,
`3 + (2 ^ ((2 * b + 2) / 7 + 1) + 1) * (2 * b + 2) + 2 ^ ((2 * b + 2) / 7 + 1) ≤ 2 ^ e`. -/
private theorem cor65_exponent_gap {b : ℕ} (hb : 1400 ≤ b) :
    let e := 3 * b / 10
    3 + (2 ^ ((2 * b + 2) / 7 + 1) + 1) * (2 * b + 2) + 2 ^ ((2 * b + 2) / 7 + 1) ≤ 2 ^ e := by
  intro e
  set d := (2 * b + 2) / 7 + 1
  have hd_gap : 18 ≤ e - d := by omega
  have hb_le : 2 * b + 2 ≤ 2 ^ (e - d - 2) := by
    have hcore : ∀ m : ℕ, 16 ≤ m → 140 * (m + 3) + 280 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; omega
    have hm16 : 16 ≤ e - d - 2 := by omega
    have h1 := hcore (e - d - 2) hm16
    have h2 : 2 * b + 2 ≤ 140 * (e - d - 2 + 3) + 280 := by omega
    exact h2.trans h1
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hpow : 2 ^ e = 4 * 2 ^ d * 2 ^ (e - d - 2) := by
    calc 2 ^ e = 2 ^ (d + ((e - d - 2) + 2)) := by congr 1; omega
      _ = 2 ^ d * (2 ^ (e - d - 2) * 2 ^ 2) := by rw [pow_add 2 d, pow_add 2 (e - d - 2)]
      _ = 4 * 2 ^ d * 2 ^ (e - d - 2) := by ring
  have h2m : 4 ≤ 2 ^ (e - d - 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e - d - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : (2 ^ d + 1) * (2 * b + 2) ≤ (2 ^ d + 2 ^ d) * 2 ^ (e - d - 2) :=
    Nat.mul_le_mul (by omega) hb_le
  have hmul2 : 3 + 2 ^ d ≤ 2 * 2 ^ d * 2 ^ (e - d - 2) := by
    calc 3 + 2 ^ d ≤ 4 * 2 ^ d := by omega
      _ = 2 ^ d * 4 := by ring
      _ ≤ 2 ^ d * 2 ^ (e - d - 2) := Nat.mul_le_mul_left _ h2m
      _ ≤ 2 * 2 ^ d * 2 ^ (e - d - 2) := by nlinarith
  nlinarith

/-- Parameter bounds at `l = 2 ^ (3 * Nat.log 2 v / 10)` whenever `2 ^ 140 ≤ v`. -/
private theorem tardos_alonBoppana_param_le {v : ℕ} (hv : 2 ^ 140 ≤ v) :
    let b := Nat.log 2 v
    let l := 2 ^ (3 * b / 10)
    140 ≤ b ∧ 2 ≤ v ∧ 2 ≤ l ∧ 8 * l * (b + 3) * (2 * l ^ 2 + 1) ≤ v := by
  intro b l
  have hb140 : 140 ≤ b := Nat.le_log_of_pow_le (x := 140) (by decide) hv
  have hv2 : 2 ≤ v :=
    ((by norm_num : 2 = 2 ^ 1).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 1 ≤ 140))).trans hv
  have hl2 : 2 ≤ l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (3 * b / 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk_le : 2 * l ^ 2 + 1 ≤ 4 * l ^ 2 := by
    have : 1 ≤ l ^ 2 := Nat.one_le_pow 2 l (by omega); omega
  have h32 := thirtyTwo_mul_le_two_pow_div_ten b hb140
  have hl3 : l ^ 3 = 2 ^ (3 * (3 * b / 10)) := by
    dsimp only [l]; rw [← pow_mul, mul_comm]
  have hexp : b / 10 + 3 * (3 * b / 10) ≤ b := by omega
  refine ⟨hb140, hv2, hl2, ?_⟩
  calc 8 * l * (b + 3) * (2 * l ^ 2 + 1)
      ≤ 8 * l * (b + 3) * (4 * l ^ 2) := Nat.mul_le_mul_left _ hk_le
    _ = 32 * (b + 3) * l ^ 3 := by ring
    _ ≤ 2 ^ (b / 10) * 2 ^ (3 * (3 * b / 10)) := by rw [hl3]; exact Nat.mul_le_mul_right _ h32
    _ = 2 ^ (b / 10 + 3 * (3 * b / 10)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hexp
    _ ≤ v := Nat.pow_log_le_self 2 (by omega)

/-- Monotone circuit lower bound `2 ^ l < C'.size` for `tardosFunc v (2 * l ^ 2 + 1)` at
`l = 2 ^ (3 * Nat.log 2 v / 10)` whenever `2 ^ 140 ≤ v`. -/
theorem tardosFunc_monotone_lower_bound {v : ℕ} (hv : 2 ^ 140 ≤ v) :
    let l := 2 ^ (3 * Nat.log 2 v / 10)
    let k := 2 * l ^ 2 + 1
    ∀ C' : MonotoneCircuit (edgeCount v) 1,
      (∀ x, C'.eval Monotone.interpretation x 0 = tardosFunc v k x) →
      2 ^ l < C'.size := by
  intro l k C' hC'
  set b := Nat.log 2 v
  obtain ⟨hb140, hv2, hl2, h8⟩ := tardos_alonBoppana_param_le hv
  have hl2' : 2 ≤ l := hl2
  have h8' : 8 * l * (b + 3) * k ≤ v := h8
  have hkv : k ≤ v := by
    have h1 : 0 < 8 * l * (b + 3) := by positivity
    exact (Nat.le_mul_of_pos_left k h1).trans h8'
  have hsep : Separates k (k - 1) (fun x => C'.eval Monotone.interpretation x 0) := by
    have heq : (fun x => C'.eval Monotone.interpretation x 0) = tardosFunc v k := funext hC'
    rw [heq]
    exact tardosFunc_separates hv2 (by have : 4 ≤ l ^ 2 := Nat.pow_le_pow_left hl2' 2; omega) hkv
  exact Cslib.Circuits.Monotone.two_pow_lt_size_of_separates hl2' (by omega) (by omega) h8' hsep

/-- **Corollary 6.5 (Tardos's function, Section 6)**: For every `v ≥ 2 ^ 1400`, letting
`n = edgeCount v`, `l = 2 ^ (3 * Nat.log 2 v / 10)`, `k = 2 * l ^ 2 + 1`, and `T = tardosFunc v k`:
1. `T` is a monotone Boolean function on `n` variables.
2. `T` is computable by a DeMorgan circuit of polynomial size `≤ 2 * 10 ^ 20 * (4 * n) ^ 9 + 3`.
3. For every negation width `2 ≤ w` with `w ^ 7 ≤ n`, every DeMorgan circuit `C` computing `T`
   with negation width at most `w` has size `(C.size : ℝ) + 1 ≥ 2 ^ (n ^ (1 / 7))`. -/
theorem corollary_6_5 {v : ℕ} (hv : 2 ^ 1400 ≤ v) :
    let n := edgeCount v
    let l := 2 ^ (3 * Nat.log 2 v / 10)
    let k := 2 * l ^ 2 + 1
    let T := tardosFunc v k
    Monotone T ∧
    (∃ C : DeMorganCircuit n 1, C.ComputesBool T ∧ C.size ≤ 2 * 10 ^ 20 * (4 * n) ^ 9 + 3) ∧
    (∀ w : ℕ, 2 ≤ w → w ^ 7 ≤ n →
      ∀ C : DeMorganCircuit n 1, C.ComputesBool T → C.HasNegWidth T w →
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 7)) ≤ (C.size : ℝ) + 1) := by
  intro n l k T
  set b := Nat.log 2 v
  have hb1400 : 1400 ≤ b :=
    (fun (m : ℕ) (hm : 2 ^ m ≤ v) => Nat.le_log_of_pow_le (by decide) hm) 1400 hv
  have hv140 : 2 ^ 140 ≤ v :=
    (Nat.pow_le_pow_right (by decide) (by omega : 140 ≤ b)).trans
      (Nat.pow_log_le_self 2 fun h0 => by subst h0; simp [b] at hb1400)
  have hv4 : 4 ≤ v :=
    ((by norm_num : 4 = 2 ^ 2).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 2 ≤ 140))).trans hv140
  obtain ⟨_, hv2, hl2, h8⟩ := tardos_alonBoppana_param_le hv140
  have hl2' : 2 ≤ l := hl2
  have h8' : 8 * l * (b + 3) * k ≤ v := h8
  have hk2 : 2 ≤ k := by have : 4 ≤ l ^ 2 := Nat.pow_le_pow_left hl2' 2; omega
  have hkv1 : k + 1 ≤ v := by
    have h2 : 2 ≤ 8 * l * (b + 3) := by
      calc 2 ≤ 8 * 2 * 1 := by norm_num
        _ ≤ 8 * l * (b + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hl2') (by omega)
    have : 2 * k ≤ 8 * l * (b + 3) * k := Nat.mul_le_mul_right k h2
    omega
  have hT_mono : Monotone T := tardosFunc_monotone hv2 (by omega) (by omega)
  have hn_ge_v2 : v ^ 2 ≤ 4 * n := by
    dsimp only [n]
    rw [edgeCount_eq_choose, Nat.choose_two_right]
    have h1 : v * (v - 1) ≤ 2 * (v * (v - 1) / 2) + 1 := by omega
    have h2 : v * (v - 1) = v ^ 2 - v := by rw [Nat.mul_sub_left_distrib, sq, mul_one]
    have h3 : 4 * v ≤ v ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right v hv4
    omega
  have hn_lt_v2 : n < v ^ 2 := by
    dsimp only [n]
    rw [edgeCount_eq_choose, Nat.choose_two_right]
    have h1 : v * (v - 1) / 2 ≤ v * (v - 1) := Nat.div_le_self _ _
    have h2 : v * (v - 1) < v * v := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [sq]; omega
  refine ⟨hT_mono, ?_, ?_⟩
  · obtain ⟨C, hcomp, hsize⟩ := exists_demorgan_circuit_tardosFunc (k := k) hv2
    refine ⟨C, hcomp, hsize.trans ?_⟩
    have hv17 : v ^ 17 ≤ (4 * n) ^ 9 := by
      calc v ^ 17 ≤ v ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = (v ^ 2) ^ 9 := by ring
        _ ≤ (4 * n) ^ 9 := Nat.pow_le_pow_left hn_ge_v2 9
    have : 2 * (10 ^ 20 * v ^ 17) ≤ 2 * 10 ^ 20 * (4 * n) ^ 9 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv17)
    omega
  · intro w hw2 hw7 C hC hCw
    have hn2 : 2 ≤ n := by
      have : 16 ≤ v ^ 2 := Nat.pow_le_pow_left hv4 2; omega
    have hsep : Separates k (k - 1) T := tardosFunc_separates hv2 hk2 (by omega)
    have hM2 := two_le_card_primeImplicants_of_separates hk2 hkv1 hT_mono hsep
    have hplen : ∀ p ∈ primeImplicants T, p.card ≤ n := fun p _ =>
      (Finset.card_le_univ p).trans_eq (Fintype.card_fin n)
    obtain ⟨C', hC'_eval, hC'_sz, _⟩ :=
      theorem_1_6_circuit hT_mono hC hCw hn2 hw2 hplen hM2
    have hlb : (2 : ℝ) ^ l < (C'.size : ℝ) := by
      exact_mod_cast tardosFunc_monotone_lower_bound hv140 C' hC'_eval
    set K : ℝ := 8 * (min (n ^ w) (w ^ n) : ℕ) * Real.logb 2 ((primeImplicants T).card : ℝ)
    -- Upper bound on n: n < 2 ^ (2 * b + 2)
    have hn_lt_2 : n < 2 ^ (2 * b + 2) := by
      have hv_lt : v < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
      calc n < v ^ 2 := hn_lt_v2
        _ ≤ (2 ^ (b + 1)) ^ 2 := Nat.pow_le_pow_left hv_lt.le 2
        _ = 2 ^ (2 * b + 2) := by rw [← pow_mul]; congr 1; ring
    -- Upper bound on w and n^(1/7): both ≤ 2 ^ ((2*b + 2) / 7 + 1)
    set d := (2 * b + 2) / 7 + 1
    have hn17_le : (n : ℝ) ^ ((1 : ℝ) / 7) ≤ (2 : ℝ) ^ d := by
      have hnR : (n : ℝ) ≤ (2 : ℝ) ^ (2 * b + 2) := by exact_mod_cast hn_lt_2.le
      have h7d : (2 * b + 2 : ℝ) ≤ 7 * (d : ℝ) := by
        have : 2 * b + 2 ≤ 7 * d := by dsimp only [d]; omega
        exact_mod_cast this
      calc (n : ℝ) ^ ((1 : ℝ) / 7)
          ≤ ((2 : ℝ) ^ (2 * b + 2)) ^ ((1 : ℝ) / 7) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hnR (by norm_num)
        _ = (2 : ℝ) ^ ((2 * b + 2 : ℝ) / 7) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
        _ ≤ (2 : ℝ) ^ (d : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ d := Real.rpow_natCast 2 d
    have hw_le : w ≤ 2 ^ d := by
      have hwR : (w : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 7) := by
        have h7 : (w : ℝ) ^ (7 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hw7
        have := Real.rpow_le_rpow (by positivity) h7 (by norm_num : (0 : ℝ) ≤ 1 / 7)
        rw [← Real.rpow_natCast (w : ℝ) 7, ← Real.rpow_mul (Nat.cast_nonneg w)] at this
        norm_num at this
        exact this
      have hleR : (w : ℝ) ≤ (2 : ℝ) ^ d := hwR.trans hn17_le
      have hleR' : (w : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hleR
      exact Nat.cast_le.mp hleR'
    -- Upper bound on K: K ≤ 2 ^ (3 + (2^d + 1) * (2*b + 2))
    have hpi_le : (primeImplicants T).card ≤ 2 ^ n := by
      calc (primeImplicants T).card
          ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
        _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hlog_pi : Real.logb 2 ((primeImplicants T).card : ℝ) ≤ (n : ℝ) := by
      have h1 : ((primeImplicants T).card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hpi_le
      calc Real.logb 2 ((primeImplicants T).card : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
            Real.logb_le_logb_of_le (by norm_num)
              (by exact_mod_cast (by omega : 0 < (primeImplicants T).card)) h1
        _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hK_le : K ≤ (2 : ℝ) ^ (3 + (2 ^ d + 1) * (2 * b + 2)) := by
      have hmin_le : ((min (n ^ w) (w ^ n) : ℕ) : ℝ) ≤ (n : ℝ) ^ w := by
        exact_mod_cast Nat.min_le_left (n ^ w) (w ^ n)
      have hnw : (n : ℝ) ^ w * (n : ℝ) ≤ ((2 : ℝ) ^ (2 * b + 2)) ^ (2 ^ d + 1) := by
        have hnR : (n : ℝ) ≤ (2 : ℝ) ^ (2 * b + 2) := by exact_mod_cast hn_lt_2.le
        calc (n : ℝ) ^ w * (n : ℝ) = (n : ℝ) ^ (w + 1) := by rw [pow_succ]
          _ ≤ ((2 : ℝ) ^ (2 * b + 2)) ^ (w + 1) := pow_le_pow_left₀ (Nat.cast_nonneg n) hnR _
          _ ≤ ((2 : ℝ) ^ (2 * b + 2)) ^ (2 ^ d + 1) :=
              pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
      have hlog_nn : 0 ≤ Real.logb 2 ((primeImplicants T).card : ℝ) :=
        Real.logb_nonneg (by norm_num)
          (by exact_mod_cast (by omega : 1 ≤ (primeImplicants T).card))
      calc K = 8 * ((min (n ^ w) (w ^ n) : ℕ) : ℝ) *
            Real.logb 2 ((primeImplicants T).card : ℝ) := rfl
        _ ≤ 8 * (n : ℝ) ^ w * (n : ℝ) := by
            gcongr
        _ = 8 * ((n : ℝ) ^ w * (n : ℝ)) := by ring
        _ ≤ 8 * ((2 : ℝ) ^ (2 * b + 2)) ^ (2 ^ d + 1) :=
            mul_le_mul_of_nonneg_left hnw (by norm_num)
        _ = (2 : ℝ) ^ (3 + (2 ^ d + 1) * (2 * b + 2)) := by
            rw [← pow_mul, mul_comm (2 * b + 2), pow_add (2 : ℝ) 3,
              show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
    -- Combine: 2 ^ l < (C.size + 1) * K ≤ (C.size + 1) * 2 ^ (3 + (2^d + 1)*(2*b + 2))
    have hgap : 3 + (2 ^ d + 1) * (2 * b + 2) + 2 ^ d ≤ l := cor65_exponent_gap hb1400
    have hgap' : 2 ^ d + (3 + (2 ^ d + 1) * (2 * b + 2)) ≤ l := by
      have : 2 ^ d + (3 + (2 ^ d + 1) * (2 * b + 2)) =
          3 + (2 ^ d + 1) * (2 * b + 2) + 2 ^ d := by ring
      exact this.le.trans hgap
    have hprod : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 7)) * K ≤ (2 : ℝ) ^ l := by
      calc (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 7)) * K
          ≤ (2 : ℝ) ^ ((2 : ℝ) ^ d) * (2 : ℝ) ^ (3 + (2 ^ d + 1) * (2 * b + 2)) := by
            have hK_nn : 0 ≤ K := by
              have hlog_nn : 0 ≤ Real.logb 2 ((primeImplicants T).card : ℝ) :=
                Real.logb_nonneg (by norm_num)
                  (by exact_mod_cast (by omega : 1 ≤ (primeImplicants T).card))
              dsimp only [K]; positivity
            exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn17_le)
              hK_le hK_nn (by positivity)
        _ = (2 : ℝ) ^ (2 ^ d + (3 + (2 ^ d + 1) * (2 * b + 2))) := by
            rw [show ((2 : ℝ) ^ d) = ((2 ^ d : ℕ) : ℝ) by push_cast; rfl,
              Real.rpow_natCast, ← pow_add]
        _ ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hgap'
    have hK_pos : 0 < K := by
      have hmin_pos : 0 < min (n ^ w) (w ^ n) :=
        lt_min (pow_pos (by omega) w) (pow_pos (by omega) n)
      have hlog_pos : 0 < Real.logb 2 ((primeImplicants T).card : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < (primeImplicants T).card))
      dsimp only [K]; positivity
    have hmul_lt : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 7)) * K < ((C.size : ℝ) + 1) * K :=
      lt_of_le_of_lt hprod (lt_of_lt_of_le hlb hC'_sz)
    exact (le_of_lt (lt_of_mul_lt_mul_right hmul_lt hK_pos.le))

/-- The OR of `r` disjoint copies of Tardos's function `tardosFunc v k` on `r * edgeCount v`
variables (Example A.2). -/
@[expose] noncomputable def orTardos (r v k : ℕ) : BooleanFunction (r * edgeCount v) :=
  fun x => decide (∃ b : Fin r,
    tardosFunc v k (fun e => x (finProdFinEquiv (b, e))) = true)

theorem monotone_orTardos {r v k : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k ≤ v) :
    Monotone (orTardos r v k) := by
  intro x y hxy
  simp only [orTardos, Bool.le_iff_imp, decide_eq_true_eq]
  rintro ⟨b, hb⟩
  refine ⟨b, Bool.eq_true_of_true_le ?_⟩
  rw [← hb]
  exact tardosFunc_monotone hv hk1 hkv fun e => hxy (finProdFinEquiv (b, e))

/-- **Example A.2 (Appendix A.1)**: For any `r ≥ 1` and `v ≥ 2 ^ 140`, with `m = edgeCount v`,
`l = 2 ^ (3 * Nat.log 2 v / 10)`, `k = 2 * l ^ 2 + 1`, and `f = orTardos r v k` on `r * m`
variables:
1. `f` is monotone.
2. Every monotone circuit computing `f` has size at least `2 ^ l` (exponential in `m ^ (1 / 6)`).
3. `f` is computed by a DeMorgan circuit of negation width at most `m` and polynomial size
   `≤ r * (2 * 10 ^ 20 * v ^ 17 + 6) + 1`. -/
theorem example_a_2 {r v : ℕ} (hr : 1 ≤ r) (hv : 2 ^ 140 ≤ v) :
    let m := edgeCount v
    let l := 2 ^ (3 * Nat.log 2 v / 10)
    let k := 2 * l ^ 2 + 1
    Monotone (orTardos r v k) ∧
    (∀ M : MonotoneCircuit (r * m) 1,
      M.Computes Monotone.interpretation (single (orTardos r v k)) →
      2 ^ l ≤ M.size) ∧
    (∃ C : DeMorganCircuit (r * m) 1,
      C.size ≤ r * (2 * 10 ^ 20 * v ^ 17 + 6) + 1 ∧
      C.ComputesBool (orTardos r v k) ∧
      C.HasNegWidth (orTardos r v k) m) := by
  intro m l k
  set b := Nat.log 2 v
  obtain ⟨_, hv2, hl2, h8⟩ := tardos_alonBoppana_param_le hv
  have hk2 : 2 ≤ k := by have : 4 ≤ l ^ 2 := Nat.pow_le_pow_left hl2 2; omega
  have hkv : k ≤ v :=
    (Nat.le_mul_of_pos_left k (by positivity)).trans h8
  have hfalse : tardosFunc v k (fun _ => false) = false := by
    have hsep := tardosFunc_separates hv2 hk2 hkv
    have hcol := hsep.ofColoring_eq_false (fun _ : Fin v => (⟨0, by omega⟩ : Fin (k - 1)))
    have hle : (fun _ : Fin m => false) ≤
        ofColoring (fun _ : Fin v => (⟨0, by omega⟩ : Fin (k - 1))) :=
      fun _ => Bool.false_le _
    have hmono := tardosFunc_monotone hv2 (by omega) hkv hle
    rw [hcol] at hmono
    exact Bool.eq_false_of_le_false hmono
  refine ⟨monotone_orTardos hv2 (by omega) hkv, ?_, ?_⟩
  · intro M hM
    let restrictAdapter : Circuit Monotone.signature m (r * m) :=
      (Circuit.wiring Monotone.signature fun idx : Fin (r * m) =>
        let p := finProdFinEquiv.symm idx
        if p.1.1 = 0 then Fin.castAdd 1 p.2 else Fin.natAdd m 0).comp
        ((Circuit.id Monotone.signature m).append
          (Circuit.oneGate (Monotone.Op.const false) Fin.elim0))
    let M' : MonotoneCircuit m 1 := M.comp restrictAdapter
    have hM'_size : M'.size = M.size + 1 := by
      simp only [M', restrictAdapter, Circuit.size_comp, Circuit.size_wiring,
        Circuit.size_append, Circuit.size_oneGate]
      omega
    have hM'_eval : ∀ y, M'.eval Monotone.interpretation y 0 = tardosFunc v k y := by
      intro y
      have hM_ev := congrFun (hM (restrictAdapter.eval Monotone.interpretation y)) 0
      dsimp only [M']
      rw [Circuit.eval_comp, hM_ev, Cslib.Circuits.single_apply]
      dsimp only [orTardos]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      have hrad : ∀ (b : Fin r) (e : Fin m),
          restrictAdapter.eval Monotone.interpretation y (finProdFinEquiv (b, e)) =
            if b.1 = 0 then y e else false := by
        intro b e
        simp only [restrictAdapter, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
          Function.comp_apply, Function.comp_id, Equiv.symm_apply_apply]
        split_ifs
        · simp [Fin.append_left]
        · simp [Fin.append_right, Circuit.eval_oneGate, Monotone.interpretation]
      constructor
      · rintro ⟨b, hb⟩
        by_cases hb0 : b.1 = 0
        · have heq : (fun e => restrictAdapter.eval Monotone.interpretation y
              (finProdFinEquiv (b, e))) = y := funext fun e => by simp [hrad, hb0]
          rwa [heq] at hb
        · have heq : (fun e => restrictAdapter.eval Monotone.interpretation y
              (finProdFinEquiv (b, e))) = fun _ => false :=
            funext fun e => by simp [hrad, hb0]
          rw [heq, hfalse] at hb
          cases hb
      · intro hy
        refine ⟨⟨0, hr⟩, ?_⟩
        have heq : (fun e => restrictAdapter.eval Monotone.interpretation y
            (finProdFinEquiv (⟨0, hr⟩, e))) = y := funext fun e => by rw [hrad]; simp
        rwa [heq]
    have hlb : 2 ^ l < M'.size := tardosFunc_monotone_lower_bound hv M' hM'_eval
    omega
  · obtain ⟨C0, hC0_comp, hC0_sz⟩ := exists_demorgan_circuit_tardosFunc (k := k) hv2
    let emb (b : Fin r) : DeMorganCircuit (r * m) 1 :=
      embedDeMorgan (fun e : Fin m => some (finProdFinEquiv (b, e))) C0
    let L : List (DeMorganCircuit (r * m) 1) := (List.finRange r).map emb
    have hcomp : (orListDeMorgan L).ComputesBool (orTardos r v k) := by
      intro x
      rw [DeMorganCircuit.evalBool_eq, eval_orListDeMorgan, orTardos, Bool.eq_iff_iff,
        List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨c, hc, hce⟩
        rw [List.mem_map] at hc
        obtain ⟨b, _, rfl⟩ := hc
        refine ⟨b, ?_⟩
        rw [eval_embedDeMorgan] at hce
        exact (hC0_comp _).symm.trans hce
      · rintro ⟨b, hb⟩
        refine ⟨emb b, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩, ?_⟩
        rw [eval_embedDeMorgan]
        exact (hC0_comp _).trans hb
    refine ⟨orListDeMorgan L, ?_, hcomp, ?_⟩
    · have hsz := size_orListDeMorgan_le L
      have hlist_le : ∀ (xs : List ℕ) (M : ℕ),
          (∀ a ∈ xs, a ≤ M) → xs.sum ≤ xs.length * M := by
        intro xs M hM
        induction xs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          have ha := hM a (by simp)
          have htl := ih fun c hc => hM c (List.mem_cons_of_mem a hc)
          omega
      have hlen : L.length = r := by simp [L]
      have hsum : (L.map Circuit.size).sum ≤ r * (2 * 10 ^ 20 * v ^ 17 + 5) := by
        have h1 := hlist_le (L.map Circuit.size) (2 * 10 ^ 20 * v ^ 17 + 5) (by
          intro s hs
          rw [List.mem_map] at hs
          obtain ⟨c, hc, rfl⟩ := hs
          rw [List.mem_map] at hc
          obtain ⟨b, _, rfl⟩ := hc
          rw [size_embedDeMorgan]
          omega)
        simpa [List.length_map, hlen] using h1
      calc (orListDeMorgan L).size ≤ (L.map Circuit.size).sum + L.length * 1 + 1 := hsz
        _ ≤ r * (2 * 10 ^ 20 * v ^ 17 + 5) + r * 1 + 1 := by rw [hlen]; omega
        _ = r * (2 * 10 ^ 20 * v ^ 17 + 6) + 1 := by ring
    · have hmulti := hasNegWidthMulti_of_forall_negCount_le (orListDeMorgan L)
        (fun _ => orTardos r v k)
        (fun j x => by fin_cases j; exact hcomp x)
        (fun j t ht => by
          obtain ⟨c, hc, hct⟩ := mem_producedTermsAt_orListDeMorgan L j ht
          rw [List.mem_map] at hc
          obtain ⟨b, _, rfl⟩ := hc
          exact negCount_le_of_mem_producedTermsAt_embedDeMorgan _ C0 j hct)
      exact hmulti 0

end Corollary65AndExampleA2

end Papers.lipics_stacs_2019_41
