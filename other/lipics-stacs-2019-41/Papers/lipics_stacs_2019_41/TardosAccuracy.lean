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

public import Papers.lipics_stacs_2019_41.TardosBitVec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgradient Numerical Accuracy for Tardos's Fixed-Point Circuit

This module analyzes the numerical accuracy of the renormalized matrix squaring loop
(`fxSquaringLoop`), Newton reciprocal (`fxNewtonInv`), and quantized power-method subgradient
(`fxSubgradQuant`), proving `frobNormSq (Gt - subgradExact v (2^R) M) ≤ (1 / (512 * v^4))^2`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.Circuits.Clique Cslib.BitString.Graph Matrix Finset

/-! ### Part 3: Renormalized Matrix Squaring, Newton Reciprocal, and Subgradient Error -/

section SubgradientAccuracy

private theorem int_mul_two_pow_lt {a b c : ℕ} (h : a * 2 ^ b < 2 ^ c) :
    (a : ℤ) * (2 ^ b : ℕ) < (2 ^ c : ℤ) := by
  have h' := Int.ofNat_lt.mpr h
  rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'

private theorem toInt_ofInt_nonneg_mul_two_pow {W b : ℕ} (hW : 1 ≤ W) {z : ℤ}
    (hz0 : 0 ≤ z) (hlt : z.natAbs * 2 ^ b < 2 ^ (W - 1)) :
    (BitVec.ofInt W (z * (2 ^ b : ℕ))).toInt = z * (2 ^ b : ℕ) := by
  refine toInt_ofInt_of_bounds hW
    (le_trans (neg_nonpos.mpr (pow_nonneg (by decide : (0 : ℤ) ≤ 2) _))
      (mul_nonneg hz0 (Int.natCast_nonneg _))) ?_
  have hz : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz0
  rw [← hz]
  exact int_mul_two_pow_lt hlt

/-- Error budget at squaring step `r`: `ε(r) = (64 * v) ^ (r + 1) * v ^ 3 / 2 ^ B`. -/
private noncomputable def sqErr (v r : ℕ) : ℝ :=
  (64 * (v : ℝ)) ^ (r + 1) * (v : ℝ) ^ 3 / (2 : ℝ) ^ tardosFracBits v

private theorem sqErr_pos {v : ℕ} (hv : 2 ≤ v) (r : ℕ) : 0 < sqErr v r := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  dsimp only [sqErr]; positivity

private theorem sqErr_le {v r : ℕ} (hv : 2 ≤ v) (hr : r ≤ tardosPExp v) :
    sqErr v r ≤ 1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) := by
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have hB : ((64 * (v : ℝ)) ^ tardosPExp v * (v : ℝ) ^ 16 * (2 : ℝ) ^ 64) ≤
      (2 : ℝ) ^ tardosFracBits v := by exact_mod_cast two_pow_fracBits_ge hv
  have hpow : (64 * (v : ℝ)) ^ (r + 1) ≤ (64 * (v : ℝ)) ^ (tardosPExp v + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right hr 1)
  dsimp only [sqErr]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (64 * (v : ℝ)) ^ (r + 1) * (v : ℝ) ^ 3 * ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12)
      ≤ (64 * (v : ℝ)) ^ (tardosPExp v + 1) * (v : ℝ) ^ 3 * ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = 1 * ((64 * (v : ℝ)) ^ tardosPExp v * (v : ℝ) ^ 16 * (2 : ℝ) ^ 64) := by
        rw [pow_succ]; ring
    _ ≤ 1 * (2 : ℝ) ^ tardosFracBits v := mul_le_mul_of_nonneg_left hB zero_le_one

private theorem sixteen_mul_two_pow_fracBits_lt {v : ℕ} (hv : 2 ≤ v) :
    16 * 2 ^ tardosFracBits v < 2 ^ (tardosWidth v - 1) := by
  have hhr := two_pow_width_sub_one_ge hv
  have hv12 : 1 ≤ v ^ 12 := Nat.one_le_pow 12 v (by omega)
  have h2B1 : 1 ≤ 2 ^ tardosFracBits v := Nat.one_le_pow _ 2 (by norm_num)
  calc 16 * 2 ^ tardosFracBits v = 2 ^ tardosFracBits v * 1 * 16 := by ring
    _ ≤ 2 ^ tardosFracBits v * v ^ 12 * 16 :=
        Nat.mul_le_mul_right 16 (Nat.mul_le_mul_left _ hv12)
    _ < 2 ^ tardosFracBits v * v ^ 12 * 2 ^ 63 :=
        Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
    _ ≤ 2 ^ (tardosWidth v - 1) := hhr

private theorem fxRenormLoop_spec {v : ℕ} (hv : 2 ≤ v) (A : Fin v → Fin v → BitVec (tardosWidth v))
    (htr_lo : 1 / (2 * (v : ℝ)) ≤ fxVal (tardosFracBits v) (fxTrace A))
    (htr_hi : fxVal (tardosFracBits v) (fxTrace A) ≤ 6) :
    ∃ j : ℕ, j < tardosRenormMax v + 3 ∧
      fxRenormLoop (tardosFracBits v) A (tardosRenormMax v + 3) = fxMatShiftIdx j A ∧
      7 / 8 - 1 / (2 : ℝ) ^ tardosFracBits v ≤
        (2 : ℝ) ^ ((j : ℤ) - 3) * fxVal (tardosFracBits v) (fxTrace A) ∧
      (2 : ℝ) ^ ((j : ℤ) - 3) * fxVal (tardosFracBits v) (fxTrace A) ≤
        15 / 8 + 1 / (2 : ℝ) ^ tardosFracBits v := by
  let W := tardosWidth v; let B := tardosFracBits v; let L := tardosRenormMax v
  have hW : 1 ≤ W := one_le_tardosWidth v
  have hB3 : 3 ≤ B := by simp only [B, tardosFracBits_eq]; omega
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hL_ge : 4 * v ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) (4 * v)
  have hL_le : 2 ^ L ≤ 8 * v := by
    have hlt : 2 ^ (L - 1) < 4 * v := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 4 * v)
    have hLpos : 1 ≤ L := by
      rcases Nat.eq_zero_or_pos L with h0 | hp
      · rw [h0, pow_zero] at hL_ge; omega
      · exact hp
    have : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have htr_abs : |fxVal B (fxTrace A)| ≤ 6 := by
    rw [abs_of_nonneg (le_trans (by positivity) htr_lo)]; exact htr_hi
  have htr_b := toInt_lt_of_fxVal_abs_le hv (M := 6)
    (by have := Nat.pow_le_pow_left hv 10; omega) (by simpa using htr_abs)
  have hthresh_val : fxVal B (fxThresh15_8 W B) = 15 / 8 := by
    have h15_lt : 15 * 2 ^ (B - 3) < 2 ^ (W - 1) := by
      have hhr := two_pow_width_sub_one_ge hv
      have hv12 : 1 ≤ v ^ 12 := Nat.one_le_pow 12 v (by omega)
      have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
      calc 15 * 2 ^ (B - 3) ≤ 15 * 2 ^ B :=
            Nat.mul_le_mul_left 15 (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ B * 1 * 15 := by ring
        _ < 2 ^ B * v ^ 12 * 2 ^ 63 := lt_of_le_of_lt
            (Nat.mul_le_mul_right 15 (Nat.mul_le_mul_left _ hv12))
            (Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12))
        _ ≤ 2 ^ (W - 1) := hhr
    rw [fxVal_eq, fxThresh15_8_eq]
    rw [toInt_ofInt_nonneg_mul_two_pow hW (z := 15) (by decide) h15_lt]
    have hpow : (2 : ℝ) ^ B = (2 : ℝ) ^ (B - 3) * 8 := by
      conv_lhs => rw [show B = (B - 3) + 3 by omega, pow_add]; norm_num
    push_cast; rw [hpow]; field_simp
  have hshift_val : ∀ j ≤ L + 3,
      |fxVal B (fxShiftIdx j (fxTrace A)) -
        (2 : ℝ) ^ ((j : ℤ) - 3) * fxVal B (fxTrace A)| ≤ 1 / (2 : ℝ) ^ B := by
    intro j hj
    rw [fxShiftIdx_eq]
    split_ifs with hj3
    · have hexp : (2 : ℝ) ^ ((j : ℤ) - 3) = 1 / (2 : ℝ) ^ (3 - j) := by
        rw [show (j : ℤ) - 3 = -((3 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast,
          one_div]
      rw [hexp, one_div_mul_eq_div]
      exact fxVal_fxShr_err hW B (3 - j) htr_b.2
    · have hexp : (2 : ℝ) ^ ((j : ℤ) - 3) = ((2 ^ (j - 3) : ℕ) : ℝ) := by
        rw [show (j : ℤ) - 3 = ((j - 3 : ℕ) : ℤ) by omega, zpow_natCast]; norm_cast
      have hsh_lt : (fxTrace A).toInt.natAbs * 2 ^ (j - 3) < 2 ^ (W - 1) := by
        have h1 : 2 ^ (j - 3) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hhr := two_pow_width_sub_one_ge hv
        have hv12 : v ≤ v ^ 12 := by
          calc v = v ^ 1 := (pow_one v).symm
            _ ≤ v ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
        calc (fxTrace A).toInt.natAbs * 2 ^ (j - 3)
            ≤ (6 * 2 ^ B) * (8 * v) := Nat.mul_le_mul htr_b.1 (h1.trans hL_le)
          _ = 2 ^ B * v * 48 := by ring
          _ ≤ 2 ^ B * v ^ 12 * 48 := Nat.mul_le_mul_right 48 (Nat.mul_le_mul_left _ hv12)
          _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
              Nat.mul_lt_mul_of_pos_left (by norm_num)
                (Nat.mul_pos h2B1 (Nat.one_le_pow 12 v (by omega)))
          _ ≤ 2 ^ (W - 1) := hhr
      have hsh_ltZ : (((fxTrace A).toInt.natAbs * 2 ^ (j - 3) : ℕ) : ℤ) < (2 ^ (W - 1) : ℤ) := by
        have h := Int.ofNat_lt.mpr hsh_lt
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h
      have habs_mul : |(fxTrace A).toInt * (2 ^ (j - 3) : ℕ)| =
          (((fxTrace A).toInt.natAbs * 2 ^ (j - 3) : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul, Int.abs_eq_natAbs]
      have hbd := abs_lt.mp (habs_mul.symm ▸ hsh_ltZ)
      have hsh_toInt := fxShl_toInt hW (j - 3) (a := fxTrace A) hbd.1.le hbd.2
      simp only [fxVal_eq]
      rw [hsh_toInt, hexp]
      have hzero : ((fxTrace A).toInt * (2 ^ (j - 3) : ℕ) : ℤ) / (2 : ℝ) ^ B -
          ((2 ^ (j - 3) : ℕ) : ℝ) * ((fxTrace A).toInt / (2 : ℝ) ^ B) = 0 := by
        push_cast; ring
      rw [hzero, abs_zero]
      positivity
  -- Induction on steps: fxRenormLoop B A m selects the largest j ≤ m with flag true (or 0)
  have hloop : ∀ m : ℕ, ∃ j ≤ m,
      fxRenormLoop B A m = fxMatShiftIdx j A ∧
      (j = 0 ∨ fxSlt (fxShiftIdx j (fxTrace A)) (fxThresh15_8 W B) = true) ∧
      (∀ k, j < k → k ≤ m → fxSlt (fxShiftIdx k (fxTrace A)) (fxThresh15_8 W B) = false) := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl, fun k hk1 hk2 => by omega⟩
    | succ m ih =>
      obtain ⟨j, hjm, hEq, hjok, hgt⟩ := ih
      by_cases hfl : fxSlt (fxShiftIdx (m + 1) (fxTrace A)) (fxThresh15_8 W B) = true
      · refine ⟨m + 1, le_rfl, ?_, Or.inr hfl, fun k hk1 hk2 => by omega⟩
        funext i₁ i₂
        rw [fxRenormLoop_succ]
        exact ite_eq_left hfl
      · have hflf : fxSlt (fxShiftIdx (m + 1) (fxTrace A)) (fxThresh15_8 W B) = false := by
          cases h : fxSlt (fxShiftIdx (m + 1) (fxTrace A)) (fxThresh15_8 W B)
          · rfl
          · exact (hfl h).elim
        refine ⟨j, by omega, ?_, hjok, fun k hk1 hk2 => ?_⟩
        · funext i₁ i₂
          rw [fxRenormLoop_succ, ite_eq_right hfl, hEq]
        · by_cases hkm : k = m + 1
          · subst hkm; exact hflf
          · exact hgt k hk1 (by omega)
  obtain ⟨j, hjle, hEq, hjok, hgt⟩ := hloop (L + 3)
  -- Show j < L + 3 because at k = L + 3, 2^L * tr(A) ≥ 4v * 1/(2v) = 2 > 15/8
  have htop_ge : 2 ≤ fxVal B (fxShiftIdx (L + 3) (fxTrace A)) := by
    have hL_geR : 4 * (v : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hL_ge
    have hprod : 2 ≤ ((2 ^ L : ℕ) : ℝ) * fxVal B (fxTrace A) := by
      calc (2 : ℝ) = (4 * (v : ℝ)) * (1 / (2 * (v : ℝ))) := by field_simp [hvpos.ne']; ring
        _ ≤ ((2 ^ L : ℕ) : ℝ) * fxVal B (fxTrace A) :=
            mul_le_mul hL_geR htr_lo (by positivity) (by positivity)
    -- At L + 3, fxShiftIdx is a left shift so the error is literally 0!
    have hzero_err : fxVal B (fxShiftIdx (L + 3) (fxTrace A)) =
        ((2 ^ L : ℕ) : ℝ) * fxVal B (fxTrace A) := by
      rw [fxShiftIdx_eq]
      have hnot : ¬(L + 3 < 3) := by omega
      simp only [hnot, ↓reduceIte, show L + 3 - 3 = L by omega]
      have hsh_lt : (fxTrace A).toInt.natAbs * 2 ^ L < 2 ^ (W - 1) := by
        have hhr := two_pow_width_sub_one_ge hv
        have hv12 : v ≤ v ^ 12 := by
          calc v = v ^ 1 := (pow_one v).symm
            _ ≤ v ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
        calc (fxTrace A).toInt.natAbs * 2 ^ L
            ≤ (6 * 2 ^ B) * (8 * v) := Nat.mul_le_mul htr_b.1 hL_le
          _ = 2 ^ B * v * 48 := by ring
          _ ≤ 2 ^ B * v ^ 12 * 48 := Nat.mul_le_mul_right 48 (Nat.mul_le_mul_left _ hv12)
          _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
              Nat.mul_lt_mul_of_pos_left (by norm_num)
                (Nat.mul_pos h2B1 (Nat.one_le_pow 12 v (by omega)))
          _ ≤ 2 ^ (W - 1) := hhr
      have hsh_ltZ : (((fxTrace A).toInt.natAbs * 2 ^ L : ℕ) : ℤ) < (2 ^ (W - 1) : ℤ) := by
        have h := Int.ofNat_lt.mpr hsh_lt
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h
      have habs_mul : |(fxTrace A).toInt * (2 ^ L : ℕ)| =
          (((fxTrace A).toInt.natAbs * 2 ^ L : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul, Int.abs_eq_natAbs]
      have hbd := abs_lt.mp (habs_mul.symm ▸ hsh_ltZ)
      simp only [fxVal_eq]
      rw [fxShl_toInt hW L hbd.1.le hbd.2]
      push_cast; ring
    linarith
  have hj_lt : j < L + 3 := by
    by_contra hge
    have hj_eq : j = L + 3 := by omega
    subst hj_eq
    rcases hjok with h0 | hfl
    · omega
    · have hlt := (fxSlt_iff hW _ _).mp hfl
      have hltR : fxVal B (fxShiftIdx (L + 3) (fxTrace A)) < fxVal B (fxThresh15_8 W B) := by
        simp only [fxVal_eq]; exact div_lt_div_of_pos_right (by exact_mod_cast hlt) h2B
      linarith
  have hhi_bound : (2 : ℝ) ^ ((j : ℤ) - 3) * fxVal B (fxTrace A) ≤ 15 / 8 + 1 / (2 : ℝ) ^ B := by
    rcases hjok with rfl | hfl
    · have h0 : (2 : ℝ) ^ (((0 : ℕ) : ℤ) - 3) = 1 / 8 := by norm_num
      rw [h0]; linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ B by positivity]
    · have hlt := (fxSlt_iff hW _ _).mp hfl
      have hltR : fxVal B (fxShiftIdx j (fxTrace A)) < 15 / 8 := by
        rw [← hthresh_val]; simp only [fxVal_eq]
        exact div_lt_div_of_pos_right (by exact_mod_cast hlt) h2B
      have herr := (abs_le.mp (hshift_val j hjle)).1
      linarith
  have hlo_bound : 7 / 8 - 1 / (2 : ℝ) ^ B ≤ (2 : ℝ) ^ ((j : ℤ) - 3) * fxVal B (fxTrace A) := by
    have hflf := hgt (j + 1) (by omega) (by omega)
    have hge : (fxThresh15_8 W B).toInt ≤ (fxShiftIdx (j + 1) (fxTrace A)).toInt := by
      by_contra hlt
      push Not at hlt
      have := (fxSlt_iff hW _ _).mpr hlt
      rw [hflf] at this; cases this
    have hgeR : 15 / 8 ≤ fxVal B (fxShiftIdx (j + 1) (fxTrace A)) := by
      rw [← hthresh_val]; simp only [fxVal_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hge) h2B.le
    have herr := (abs_le.mp (hshift_val (j + 1) (by omega))).2
    have hdouble : (2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 3) = 2 * (2 : ℝ) ^ ((j : ℤ) - 3) := by
      rw [show ((j + 1 : ℕ) : ℤ) - 3 = ((j : ℤ) - 3) + 1 by omega, zpow_add_one₀ (by norm_num),
        mul_comm]
    rw [hdouble, mul_assoc] at herr
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ B by positivity]
  exact ⟨j, hj_lt, hEq, hlo_bound, hhi_bound⟩

/-- Main induction for the `R`-step renormalized matrix squaring loop. -/
private theorem fxSquaringLoop_approx {v : ℕ} (hv : 2 ≤ v) {G : BitString (edgeCount v)}
    (M : Fin v → Fin v → BitVec (tardosWidth v))
    (hMsym : ∀ i j, M i j = M j i)
    (hMbox : fxMatVal (tardosFracBits v) M ∈ BoxDomain G) :
    let W := tardosWidth v
    let B := tardosFracBits v
    let s0 := Nat.log 2 (v * (v ^ 2 + 2))
    let shiftC : BitVec W := fxInt W B ((v ^ 2 + 1 : ℕ) : ℤ)
    let B0 : Fin v → Fin v → BitVec W := fun i j =>
      fxShr s0 (if i = j then M i j + shiftC else M i j)
    let A0 := fxMatVal B M + spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ)
    ∀ r ≤ tardosPExp v,
      let Br := fxSquaringLoop B (tardosRenormMax v) B0 r
      (∀ i j, Br i j = Br j i) ∧
      (∀ i j, |fxVal B (Br i j)| ≤ 4) ∧
      ∃ c : ℝ, 0 < c ∧
        let Er := c • (A0 ^ (2 ^ r))
        27 / 32 ≤ Er.trace ∧ Er.trace ≤ 2 ∧ (1 ≤ r → Er.trace ≤ 31 / 16) ∧
        frobNormSq (fxMatVal B Br - Er) ≤ (sqErr v r) ^ 2 := by
  intro W B s0 shiftC B0 A0
  have hv1 : 1 ≤ v := by omega
  have hW : 1 ≤ W := one_le_tardosWidth v
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2B_ge : ((64 * (v : ℝ)) ^ tardosPExp v * (v : ℝ) ^ 16 * (2 : ℝ) ^ 64) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast two_pow_fracBits_ge hv
  have h1_2B : 1 / (2 : ℝ) ^ B ≤ 1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h64 : (1 : ℝ) ≤ (64 * (v : ℝ)) ^ tardosPExp v := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hvpos 16]
  have hM_herm : (fxMatVal B M).IsHermitian := hMbox.1
  intro r hr
  induction r with
  | zero =>
    have hs0_le : 2 ^ s0 ≤ v * (v ^ 2 + 2) :=
      Nat.pow_log_le_self 2 (by positivity : v * (v ^ 2 + 2) ≠ 0)
    have hs0_lt : v * (v ^ 2 + 2) < 2 ^ (s0 + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (v * (v ^ 2 + 2))
    let c0 : ℝ := 1 / (2 : ℝ) ^ s0
    have hc0 : 0 < c0 := by dsimp only [c0]; positivity
    have hE0_eq : c0 • (A0 ^ (2 ^ 0)) = c0 • A0 := by simp
    have hA0_tr : A0.trace = (v : ℝ) * ((v : ℝ) ^ 2 + 2) := by
      simp only [A0, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, spectralShift_eq]
      have hdiag : ∀ i : Fin v, fxMatVal B M i i = 1 := hMbox.2.1
      simp_rw [hdiag]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hE0_tr_lo : 1 ≤ (c0 • A0).trace := by
      rw [Matrix.trace_smul, smul_eq_mul, hA0_tr, one_div_mul_eq_div,
        one_le_div (by positivity)]
      exact_mod_cast hs0_le
    have hE0_tr_hi : (c0 • A0).trace ≤ 2 := by
      rw [Matrix.trace_smul, smul_eq_mul, hA0_tr, one_div_mul_eq_div,
        div_le_iff₀ (by positivity)]
      have hltR : (v : ℝ) * ((v : ℝ) ^ 2 + 2) < 2 * (2 : ℝ) ^ s0 := by
        have : (v * (v ^ 2 + 2) : ℝ) < (2 : ℝ) ^ (s0 + 1) := by exact_mod_cast hs0_lt
        rw [pow_succ 2 s0, mul_comm ((2 : ℝ) ^ s0) 2] at this; linarith
      linarith
    have hshift_toInt : shiftC.toInt = ((v ^ 2 + 1 : ℕ) : ℤ) * (2 ^ B : ℕ) := by
      dsimp only [shiftC]; rw [fxInt_eq]
      have hlt : (v ^ 2 + 1) * 2 ^ B < 2 ^ (W - 1) := by
        have hhr := two_pow_width_sub_one_ge hv
        have hv2 : v ^ 2 + 1 ≤ v ^ 12 := by
          have : v ^ 2 ≤ v ^ 11 := Nat.pow_le_pow_right hv1 (by norm_num)
          have : v ^ 11 * 2 ≤ v ^ 11 * v := Nat.mul_le_mul_left _ hv
          have : v ^ 11 * v = v ^ 12 := by ring
          have : 1 ≤ v ^ 11 := Nat.one_le_pow 11 v hv1
          omega
        calc (v ^ 2 + 1) * 2 ^ B ≤ v ^ 12 * 2 ^ B := Nat.mul_le_mul_right _ hv2
          _ = 2 ^ B * v ^ 12 * 1 := by ring
          _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
              Nat.mul_lt_mul_of_pos_left (by norm_num)
                (Nat.mul_pos (Nat.one_le_pow B 2 (by norm_num)) (Nat.one_le_pow 12 v hv1))
          _ ≤ 2 ^ (W - 1) := hhr
      exact toInt_ofInt_nonneg_mul_two_pow hW (z := ((v ^ 2 + 1 : ℕ) : ℤ))
        (Int.natCast_nonneg _) (by simpa only [Int.natAbs_natCast] using hlt)
    have hB0_err : ∀ i j : Fin v, |fxVal B (B0 i j) - (c0 • A0) i j| ≤ 1 / (2 : ℝ) ^ B := by
      intro i j
      have hMij := hMbox.2.2.2 i j
      have hMij_abs : |fxVal B (M i j)| ≤ (v : ℝ) := abs_le.mpr hMij
      have hMb := toInt_lt_of_fxVal_abs_le hv (M := v)
        (by calc v = v ^ 1 := (pow_one v).symm
              _ ≤ v ^ 10 := Nat.pow_le_pow_right hv1 (by norm_num)) hMij_abs
      dsimp only [B0, c0]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hadd_lt : (M i i).toInt.natAbs + shiftC.toInt.natAbs < 2 ^ (W - 1) := by
          have hhr := two_pow_width_sub_one_ge hv
          have hsh_abs : shiftC.toInt.natAbs = (v ^ 2 + 1) * 2 ^ B := by
            rw [hshift_toInt, ← Nat.cast_mul, Int.natAbs_natCast]
          have hsum_v : v + (v ^ 2 + 1) ≤ v ^ 12 := by
            have : v ≤ v ^ 2 := by rw [sq]; exact Nat.le_mul_self v
            have : v ^ 2 ≤ v ^ 10 := Nat.pow_le_pow_right hv1 (by norm_num)
            have : 4 ≤ v ^ 2 := Nat.pow_le_pow_left hv 2
            have : v ^ 10 * 4 ≤ v ^ 10 * v ^ 2 := Nat.mul_le_mul_left _ this
            have : v ^ 10 * v ^ 2 = v ^ 12 := by ring
            have : 1 ≤ v ^ 10 := Nat.one_le_pow 10 v hv1
            omega
          calc (M i i).toInt.natAbs + shiftC.toInt.natAbs
              ≤ v * 2 ^ B + (v ^ 2 + 1) * 2 ^ B := Nat.add_le_add hMb.1 hsh_abs.le
            _ = (v + (v ^ 2 + 1)) * 2 ^ B := by ring
            _ ≤ v ^ 12 * 2 ^ B := Nat.mul_le_mul_right _ hsum_v
            _ = 2 ^ B * v ^ 12 * 1 := by ring
            _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
                Nat.mul_lt_mul_of_pos_left (by norm_num)
                  (Nat.mul_pos (Nat.one_le_pow B 2 (by norm_num)) (Nat.one_le_pow 12 v hv1))
            _ ≤ 2 ^ (W - 1) := hhr
        have hadd_abs_lt : |(M i i).toInt + shiftC.toInt| < (2 ^ (W - 1) : ℤ) := by
          have hltZ : (((M i i).toInt.natAbs + shiftC.toInt.natAbs : ℕ) : ℤ) <
              (2 ^ (W - 1) : ℤ) := by
            have h := Int.ofNat_lt.mpr hadd_lt; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
          refine lt_of_le_of_lt (abs_add_le _ _) ?_
          rwa [Int.abs_eq_natAbs, Int.abs_eq_natAbs, ← Nat.cast_add]
        have hbd := abs_lt.mp hadd_abs_lt
        have hadd_toInt := toInt_add_of_bounds hW (a := M i i) (b := shiftC) hbd.1.le hbd.2
        have hadd_val : fxVal B (M i i + shiftC) = A0 i i := by
          simp only [fxVal_eq, A0, fxMatVal_apply, spectralShift_eq, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          rw [hadd_toInt, hshift_toInt]
          simp only [Int.cast_add, Int.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
          push_cast; field_simp [h2B.ne']
        have hadd_lo : -(2 ^ (W - 1) : ℤ) < (M i i + shiftC).toInt := by
          rw [hadd_toInt]; exact hbd.1
        have herr := fxVal_fxShr_err hW B s0 hadd_lo
        rw [hadd_val] at herr
        rw [Matrix.smul_apply, smul_eq_mul, one_div_mul_eq_div]; exact herr
      · simp only [hij, ↓reduceIte]
        have herr := fxVal_fxShr_err hW B s0 hMb.2
        have hAij : A0 i j = fxVal B (M i j) := by
          simp only [A0, Matrix.add_apply, fxMatVal_apply, Matrix.smul_apply,
            Matrix.one_apply_ne hij, smul_zero, add_zero]
        rw [Matrix.smul_apply, hAij, smul_eq_mul, one_div_mul_eq_div]; exact herr
    have hfrob : frobNormSq (fxMatVal B B0 - c0 • (A0 ^ (2 ^ 0))) ≤ (sqErr v 0) ^ 2 := by
      rw [hE0_eq]
      have h1 := frobNormSq_le_of_entry_bound (A := fxMatVal B B0 - c0 • A0)
        (ε := 1 / (2 : ℝ) ^ B) (by positivity) (fun i j => by
          simpa [fxMatVal_apply, Matrix.sub_apply] using hB0_err i j)
      refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      dsimp only [sqErr]
      rw [pow_one, mul_one_div, div_le_div_iff_of_pos_right h2B]
      have hv3 : (1 : ℝ) ≤ (v : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      calc (v : ℝ) = (v : ℝ) * 1 := (mul_one _).symm
        _ ≤ (v : ℝ) * (64 * (v : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith) hvpos.le
        _ = 64 * (v : ℝ) * (v : ℝ) ^ 3 := by ring
    have hE0_frob : frobNormSq (c0 • A0) ≤ 2 ^ 2 := by
      have hpsd := trace_sq_bounds_of_psd_pow hv1 hMbox hM_herm c0 hc0 1
      simp only [pow_one] at hpsd
      have hle : frobNormSq (c0 • A0) ≤ ((c0 • A0).trace) ^ 2 := by
        rw [hpsd.2.1]; exact hpsd.2.2.2
      exact hle.trans (pow_le_pow_left₀ (by linarith) hE0_tr_hi 2)
    refine ⟨fun i j => ?_, fun i j => ?_, c0, hc0, by rw [hE0_eq]; linarith,
      by rw [hE0_eq]; linarith, fun h => absurd h (by omega), hfrob⟩
    · rw [fxSquaringLoop_zero]; dsimp only [B0]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij, hMsym i j]
    · have he := abs_entry_le_of_frobNormSq (by norm_num : (0 : ℝ) ≤ 2) hE0_frob i j
      have hd := hB0_err i j
      have hsmall : 1 / (2 : ℝ) ^ B ≤ 1 := by
        refine h1_2B.trans ?_
        rw [div_le_one (by positivity)]
        have hv16 : (1 : ℝ) ≤ (v : ℝ) ^ 16 := one_le_pow₀ (by linarith)
        calc (1 : ℝ) ≤ (2 : ℝ) ^ 64 * 1 := by norm_num
          _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 16 := mul_le_mul_of_nonneg_left hv16 (by positivity)
      have := abs_sub_abs_le_abs_sub (fxVal B (B0 i j)) ((c0 • A0) i j)
      rw [fxSquaringLoop_zero]
      linarith
  | succ r ih =>
    obtain ⟨hBr_sym, hBr_entry, cr, hcr, hEr_lo, hEr_hi, _, hBr_err⟩ := ih (by omega)
    set Br := fxSquaringLoop B (tardosRenormMax v) B0 r
    set Er := cr • (A0 ^ (2 ^ r))
    set Cr := fxMatMul B Br Br
    -- Symmetry of Cr
    have hCr_sym : ∀ i j, Cr i j = Cr j i := fun i j => by
      dsimp only [Cr]; rw [fxMatMul_apply, fxMatMul_apply]
      congr 1; apply List.map_congr_left; intro k _
      rw [hBr_sym i k, hBr_sym k j, fxMul_comm]
    -- Error between Cr and Br * Br
    have hCr_mul_err : ∀ i j : Fin v,
        |fxVal B (Cr i j) - (fxMatVal B Br * fxMatVal B Br) i j| ≤ (v : ℝ) / (2 : ℝ) ^ B := by
      intro i j
      have hprod_ok : ∀ k : Fin v,
          (fxMul B (Br i k) (Br k j)).toInt.natAbs ≤ 16 * 2 ^ B ∧
          |fxVal B (fxMul B (Br i k) (Br k j)) - fxVal B (Br i k) * fxVal B (Br k j)| ≤
            1 / (2 : ℝ) ^ B := by
        intro k
        have ha := toInt_lt_of_fxVal_abs_le hv (M := 4)
          (by have : 2 ^ 10 ≤ v ^ 10 := Nat.pow_le_pow_left hv 10; omega) (hBr_entry i k)
        have hb := toInt_lt_of_fxVal_abs_le hv (M := 4)
          (by have : 2 ^ 10 ≤ v ^ 10 := Nat.pow_le_pow_left hv 10; omega) (hBr_entry k j)
        have hdiv : (Br i k).toInt.natAbs * (Br k j).toInt.natAbs / 2 ^ B ≤ 16 * 2 ^ B := by
          have hmul : (Br i k).toInt.natAbs * (Br k j).toInt.natAbs ≤
              (4 * 2 ^ B) * (4 * 2 ^ B) := Nat.mul_le_mul ha.1 hb.1
          have heq : (4 * 2 ^ B) * (4 * 2 ^ B) = (16 * 2 ^ B) * 2 ^ B := by ring
          exact (Nat.div_le_div_right (hmul.trans_eq heq)).trans_eq
            (Nat.mul_div_cancel _ (by positivity))
        have hlt : (Br i k).toInt.natAbs * (Br k j).toInt.natAbs / 2 ^ B < 2 ^ (W - 1) :=
          lt_of_le_of_lt hdiv (sixteen_mul_two_pow_fracBits_lt hv)
        have hmul_spec := fxMul_toInt_and_err hW B ha.2 hb.2 hlt
        exact ⟨hmul_spec.1 ▸ hdiv, fxVal_fxMul_err hW B ha.2 hb.2 hlt⟩
      have hsum_lt : ∑ k : Fin v, (fxMul B (Br i k) (Br k j)).toInt.natAbs < 2 ^ (W - 1) := by
        have hhr := two_pow_width_sub_one_ge hv
        have hv12 : v ≤ v ^ 12 := by
          calc v = v ^ 1 := (pow_one v).symm
            _ ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
        have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
        calc ∑ k : Fin v, (fxMul B (Br i k) (Br k j)).toInt.natAbs
            ≤ ∑ _k : Fin v, 16 * 2 ^ B := Finset.sum_le_sum fun k _ => (hprod_ok k).1
          _ = 2 ^ B * v * 16 := by simp; ring
          _ ≤ 2 ^ B * v ^ 12 * 16 := Nat.mul_le_mul_right 16 (Nat.mul_le_mul_left _ hv12)
          _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
              Nat.mul_lt_mul_of_pos_left (by norm_num)
                (Nat.mul_pos h2B1 (Nat.one_le_pow 12 v hv1))
          _ ≤ 2 ^ (W - 1) := hhr
      have hCr_toInt : (Cr i j).toInt = ∑ k : Fin v, (fxMul B (Br i k) (Br k j)).toInt :=
        fxSumList_finRange_toInt hW (fun k => fxMul B (Br i k) (Br k j)) hsum_lt
      have hCr_val : fxVal B (Cr i j) = ∑ k : Fin v, fxVal B (fxMul B (Br i k) (Br k j)) := by
        simp only [fxVal_eq]
        rw [hCr_toInt, Int.cast_sum, Finset.sum_div]
      rw [hCr_val, Matrix.mul_apply]
      simp only [fxMatVal_apply, ← Finset.sum_sub_distrib]
      calc |∑ k : Fin v, (fxVal B (fxMul B (Br i k) (Br k j)) -
              fxVal B (Br i k) * fxVal B (Br k j))|
          ≤ ∑ k : Fin v, |fxVal B (fxMul B (Br i k) (Br k j)) -
              fxVal B (Br i k) * fxVal B (Br k j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin v, 1 / (2 : ℝ) ^ B := Finset.sum_le_sum fun k _ => (hprod_ok k).2
        _ = (v : ℝ) / (2 : ℝ) ^ B := by simp [div_eq_mul_inv]
    have hCr_entry : ∀ i j : Fin v, |fxVal B (Cr i j)| ≤ 32 * (v : ℝ) := fun i j => by
      have herr := hCr_mul_err i j
      have hprod_le : |(fxMatVal B Br * fxMatVal B Br) i j| ≤ 16 * (v : ℝ) := by
        rw [Matrix.mul_apply]
        calc |∑ k : Fin v, fxMatVal B Br i k * fxMatVal B Br k j|
            ≤ ∑ k : Fin v, |fxMatVal B Br i k * fxMatVal B Br k j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin v, (16 : ℝ) := Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              have h1 := hBr_entry i k; have h2 := hBr_entry k j
              simp only [fxMatVal_apply]
              calc |fxVal B (Br i k)| * |fxVal B (Br k j)| ≤ 4 * 4 :=
                    mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
                _ = 16 := by norm_num
          _ = 16 * (v : ℝ) := by simp; ring
      have hsmall : (v : ℝ) / (2 : ℝ) ^ B ≤ (v : ℝ) := by
        rw [div_le_iff₀ h2B]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
        linarith [mul_le_mul_of_nonneg_left h1 hvpos.le]
      have := abs_sub_abs_le_abs_sub (fxVal B (Cr i j)) ((fxMatVal B Br * fxMatVal B Br) i j)
      linarith
    have hEr_psd := trace_sq_bounds_of_psd_pow hv1 hMbox hM_herm cr hcr (2 ^ r)
    have hEr_frob : frobNormSq Er ≤ 3 ^ 2 := by
      have h1 : frobNormSq Er ≤ (Er.trace) ^ 2 := by
        dsimp only [Er]; rw [hEr_psd.2.1]; exact hEr_psd.2.2.2
      exact h1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hεr_pos : 0 < sqErr v r := sqErr_pos hv r
    have hεr_le : sqErr v r ≤ 1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) := sqErr_le hv (by omega)
    have hεr_le1 : sqErr v r ≤ 1 := by
      refine hεr_le.trans ?_
      rw [div_le_one (by positivity)]
      have hv12 : (1 : ℝ) ≤ (v : ℝ) ^ 12 := one_le_pow₀ (by linarith)
      calc (1 : ℝ) ≤ (2 : ℝ) ^ 58 * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ 58 * (v : ℝ) ^ 12 := mul_le_mul_of_nonneg_left hv12 (by positivity)
    have hCr_Er2 : frobNormSq (fxMatVal B Cr - Er * Er) ≤
        ((v : ℝ) ^ 2 / (2 : ℝ) ^ B + 7 * sqErr v r) ^ 2 := by
      set D := fxMatVal B Br - Er
      have hdecomp : fxMatVal B Cr - Er * Er =
          (fxMatVal B Cr - fxMatVal B Br * fxMatVal B Br) +
          ((D * Er + Er * D) + D * D) := by
        have hBr_eq : fxMatVal B Br = Er + D := by simp [D]
        rw [hBr_eq]; noncomm_ring
      rw [hdecomp]
      have hf1 : frobNormSq (fxMatVal B Cr - fxMatVal B Br * fxMatVal B Br) ≤
          ((v : ℝ) ^ 2 / (2 : ℝ) ^ B) ^ 2 := by
        have h := frobNormSq_le_of_entry_bound
          (A := fxMatVal B Cr - fxMatVal B Br * fxMatVal B Br)
          (ε := (v : ℝ) / (2 : ℝ) ^ B) (by positivity)
          (fun i j => by simpa [fxMatVal_apply, Matrix.sub_apply] using hCr_mul_err i j)
        convert h using 2; ring
      have hf2 : frobNormSq (D * Er) ≤ (3 * sqErr v r) ^ 2 := by
        calc frobNormSq (D * Er) ≤ frobNormSq D * frobNormSq Er := frobNormSq_mul_le D Er
          _ ≤ (sqErr v r) ^ 2 * 3 ^ 2 :=
              mul_le_mul hBr_err hEr_frob (frobNormSq_nonneg Er) (sq_nonneg _)
          _ = (3 * sqErr v r) ^ 2 := by ring
      have hf3 : frobNormSq (Er * D) ≤ (3 * sqErr v r) ^ 2 := by
        calc frobNormSq (Er * D) ≤ frobNormSq Er * frobNormSq D := frobNormSq_mul_le Er D
          _ ≤ 3 ^ 2 * (sqErr v r) ^ 2 :=
              mul_le_mul hEr_frob hBr_err (frobNormSq_nonneg D) (sq_nonneg _)
          _ = (3 * sqErr v r) ^ 2 := by ring
      have hf4 : frobNormSq (D * D) ≤ (sqErr v r) ^ 2 := by
        calc frobNormSq (D * D) ≤ frobNormSq D * frobNormSq D := frobNormSq_mul_le D D
          _ ≤ (sqErr v r) ^ 2 * (sqErr v r) ^ 2 :=
              mul_le_mul hBr_err hBr_err (frobNormSq_nonneg D) (sq_nonneg _)
          _ ≤ (sqErr v r) ^ 2 * 1 := mul_le_mul_of_nonneg_left
              (by simpa using pow_le_pow_left₀ hεr_pos.le hεr_le1 2) (sq_nonneg _)
          _ = (sqErr v r) ^ 2 := mul_one _
      have hf23 := frobNormSq_add_le (by positivity) (by positivity) hf2 hf3
      have hf234 : frobNormSq ((D * Er + Er * D) + D * D) ≤ (7 * sqErr v r) ^ 2 := by
        have h := frobNormSq_add_le (by positivity) (by positivity) hf23 hf4
        convert h using 2; ring
      exact frobNormSq_add_le (by positivity) (by positivity) hf1 hf234
    have htr_Cr_val : fxVal B (fxTrace Cr) = (fxMatVal B Cr).trace := by
      have hsum_lt : ∑ i : Fin v, (Cr i i).toInt.natAbs < 2 ^ (W - 1) := by
        have hhr := two_pow_width_sub_one_ge hv
        have hci : ∀ i : Fin v, (Cr i i).toInt.natAbs ≤ 32 * v * 2 ^ B := fun i =>
          (toInt_lt_of_fxVal_abs_le hv (M := 32 * v) (by
            have : 2 ^ 9 ≤ v ^ 9 := Nat.pow_le_pow_left hv 9
            calc 32 * v ≤ v ^ 9 * v := Nat.mul_le_mul_right v (by omega)
              _ = v ^ 10 := by ring) (by simpa [Nat.cast_mul] using hCr_entry i i)).1
        have hv12 : v ^ 2 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
        have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
        calc ∑ i : Fin v, (Cr i i).toInt.natAbs
            ≤ ∑ _i : Fin v, 32 * v * 2 ^ B := Finset.sum_le_sum fun i _ => hci i
          _ = 2 ^ B * v ^ 2 * 32 := by simp; ring
          _ ≤ 2 ^ B * v ^ 12 * 32 := Nat.mul_le_mul_right 32 (Nat.mul_le_mul_left _ hv12)
          _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
              Nat.mul_lt_mul_of_pos_left (by norm_num)
                (Nat.mul_pos h2B1 (Nat.one_le_pow 12 v hv1))
          _ ≤ 2 ^ (W - 1) := hhr
      simp only [fxVal_eq, fxTrace_eq, Matrix.trace, Matrix.diag, fxMatVal_apply]
      rw [fxSumList_finRange_toInt hW _ hsum_lt, Int.cast_sum, Finset.sum_div]
    have htr_err : |fxVal B (fxTrace Cr) - (Er * Er).trace| ≤ 1 / (16 * (v : ℝ)) := by
      rw [htr_Cr_val, ← Matrix.trace_sub]
      have h1 := abs_trace_le_of_frobNormSq (A := fxMatVal B Cr - Er * Er)
        (r := (v : ℝ) ^ 2 / (2 : ℝ) ^ B + 7 * sqErr v r) (by positivity) hCr_Er2
      refine h1.trans ?_
      have hv10 : (1 : ℝ) ≤ (v : ℝ) ^ 10 := one_le_pow₀ (by linarith)
      have hv12 : (1 : ℝ) ≤ (v : ℝ) ^ 12 := one_le_pow₀ (by linarith)
      have ha : (v : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B) ≤ 1 / (32 * (v : ℝ)) := by
        calc (v : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B)
            = (v : ℝ) ^ 3 * (1 / (2 : ℝ) ^ B) := by ring
          _ ≤ (v : ℝ) ^ 3 * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) :=
              mul_le_mul_of_nonneg_left h1_2B (by positivity)
          _ = 1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 13) := by field_simp [hvpos.ne']
          _ ≤ 1 / (32 * (v : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc 1 * (32 * (v : ℝ)) = 32 * (v : ℝ) * 1 := by ring
                _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) * (v : ℝ) ^ 12 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hvpos.le) hv12
                      zero_le_one (by positivity)
                _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 13) := by ring
      have hb : (v : ℝ) * (7 * sqErr v r) ≤ 1 / (32 * (v : ℝ)) := by
        calc (v : ℝ) * (7 * sqErr v r)
            ≤ (v : ℝ) * (7 * (1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεr_le (by norm_num))
                hvpos.le
          _ = 7 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) := by field_simp [hvpos.ne']
          _ ≤ 1 / (32 * (v : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc 7 * (32 * (v : ℝ)) = 224 * (v : ℝ) * 1 := by ring
                _ ≤ (2 : ℝ) ^ 58 * (v : ℝ) * (v : ℝ) ^ 10 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hvpos.le) hv10
                      zero_le_one (by positivity)
                _ = 1 * ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) := by ring
      have hsum32 : 1 / (32 * (v : ℝ)) + 1 / (32 * (v : ℝ)) = 1 / (16 * (v : ℝ)) := by
        field_simp [hvpos.ne']; ring
      linarith
    have hEr2_lo : 9 / (16 * (v : ℝ)) ≤ (Er * Er).trace := by
      have hcs : (Er.trace) ^ 2 ≤ (v : ℝ) * (Er * Er).trace := hEr_psd.2.2.1
      rw [div_le_iff₀ (by positivity)]
      have hsq : (9 / 16 : ℝ) ≤ (Er.trace) ^ 2 := by
        calc (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
          _ ≤ (Er.trace) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith
    have hEr2_hi : (Er * Er).trace ≤ 81 / 16 := by
      have hle : (Er * Er).trace ≤ (Er.trace) ^ 2 := hEr_psd.2.2.2
      exact hle.trans (by
        calc (Er.trace) ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hEr_hi 2
          _ ≤ 81 / 16 := by norm_num)
    have hCr_tr_lo : 1 / (2 * (v : ℝ)) ≤ fxVal B (fxTrace Cr) := by
      have h1 := (abs_le.mp htr_err).1
      have : 9 / (16 * (v : ℝ)) - 1 / (16 * (v : ℝ)) = 1 / (2 * (v : ℝ)) := by
        field_simp [hvpos.ne']; ring
      linarith
    have hCr_tr_hi : fxVal B (fxTrace Cr) ≤ 6 := by
      have h1 := (abs_le.mp htr_err).2
      have : 1 / (16 * (v : ℝ)) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    obtain ⟨j, hj_lt, hren_eq, hsc_lo, hsc_hi⟩ := fxRenormLoop_spec hv Cr hCr_tr_lo hCr_tr_hi
    let sc : ℝ := (2 : ℝ) ^ ((j : ℤ) - 3)
    have hsc_pos : 0 < sc := by dsimp only [sc]; positivity
    have hL_le : 2 ^ tardosRenormMax v ≤ 8 * v := by
      have hL_ge : 4 * v ≤ 2 ^ tardosRenormMax v := Nat.le_pow_clog (by norm_num) (4 * v)
      have hlt : 2 ^ (tardosRenormMax v - 1) < 4 * v :=
        Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 4 * v)
      have hLpos : 1 ≤ tardosRenormMax v := by
        rcases Nat.eq_zero_or_pos (tardosRenormMax v) with h0 | hp
        · rw [h0, pow_zero] at hL_ge; omega
        · exact hp
      have : 2 ^ tardosRenormMax v = 2 * 2 ^ (tardosRenormMax v - 1) := by
        conv_lhs =>
          rw [show tardosRenormMax v = (tardosRenormMax v - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have hsc_le : sc ≤ 8 * (v : ℝ) := by
      dsimp only [sc]
      have h1 : (2 : ℝ) ^ ((j : ℤ) - 3) ≤ (2 : ℝ) ^ (tardosRenormMax v : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_natCast] at h1; exact h1.trans (by exact_mod_cast hL_le)
    let c_next : ℝ := sc * cr ^ 2
    have hc_next : 0 < c_next := mul_pos hsc_pos (sq_pos_of_pos hcr)
    have hEnext_eq : c_next • (A0 ^ (2 ^ (r + 1))) = sc • (Er * Er) := by
      dsimp only [c_next, Er]
      rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ]; ring, pow_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1; ring
    have hsh_entry : ∀ i₁ i₂ : Fin v,
        |fxVal B (fxMatShiftIdx j Cr i₁ i₂) - sc * fxVal B (Cr i₁ i₂)| ≤ 1 / (2 : ℝ) ^ B := by
      intro i₁ i₂
      have hCij_b := toInt_lt_of_fxVal_abs_le hv (M := 32 * v) (by
        have : 2 ^ 9 ≤ v ^ 9 := Nat.pow_le_pow_left hv 9
        calc 32 * v ≤ v ^ 9 * v := Nat.mul_le_mul_right v (by omega)
          _ = v ^ 10 := by ring) (by simpa [Nat.cast_mul] using hCr_entry i₁ i₂)
      rw [fxMatShiftIdx_apply, fxShiftIdx_eq]; dsimp only [sc]
      split_ifs with hj3
      · have hexp : (2 : ℝ) ^ ((j : ℤ) - 3) = 1 / (2 : ℝ) ^ (3 - j) := by
          rw [show (j : ℤ) - 3 = -((3 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast,
            one_div]
        rw [hexp, one_div_mul_eq_div]
        exact fxVal_fxShr_err hW B (3 - j) hCij_b.2
      · have hexp : (2 : ℝ) ^ ((j : ℤ) - 3) = ((2 ^ (j - 3) : ℕ) : ℝ) := by
          rw [show (j : ℤ) - 3 = ((j - 3 : ℕ) : ℤ) by omega, zpow_natCast]; norm_cast
        have hsh_lt : (Cr i₁ i₂).toInt.natAbs * 2 ^ (j - 3) < 2 ^ (W - 1) := by
          have h1 : 2 ^ (j - 3) ≤ 2 ^ tardosRenormMax v :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hhr := two_pow_width_sub_one_ge hv
          have hv12 : v ^ 2 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
          have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
          calc (Cr i₁ i₂).toInt.natAbs * 2 ^ (j - 3)
              ≤ (32 * v * 2 ^ B) * (8 * v) := Nat.mul_le_mul hCij_b.1 (h1.trans hL_le)
            _ = 2 ^ B * v ^ 2 * 256 := by ring
            _ ≤ 2 ^ B * v ^ 12 * 256 := Nat.mul_le_mul_right 256 (Nat.mul_le_mul_left _ hv12)
            _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
                Nat.mul_lt_mul_of_pos_left (by norm_num)
                  (Nat.mul_pos h2B1 (Nat.one_le_pow 12 v hv1))
            _ ≤ 2 ^ (W - 1) := hhr
        have hsh_ltZ : (((Cr i₁ i₂).toInt.natAbs * 2 ^ (j - 3) : ℕ) : ℤ) < (2 ^ (W - 1) : ℤ) := by
          have h := Int.ofNat_lt.mpr hsh_lt; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
        have habs_mul : |(Cr i₁ i₂).toInt * (2 ^ (j - 3) : ℕ)| =
            (((Cr i₁ i₂).toInt.natAbs * 2 ^ (j - 3) : ℕ) : ℤ) := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul, Int.abs_eq_natAbs]
        have hbd := abs_lt.mp (habs_mul.symm ▸ hsh_ltZ)
        simp only [fxVal_eq]
        rw [fxShl_toInt hW (j - 3) hbd.1.le hbd.2, hexp]
        have hzero : ((Cr i₁ i₂).toInt * (2 ^ (j - 3) : ℕ) : ℤ) / (2 : ℝ) ^ B -
            ((2 ^ (j - 3) : ℕ) : ℝ) * ((Cr i₁ i₂).toInt / (2 : ℝ) ^ B) = 0 := by
          push_cast; ring
        rw [hzero, abs_zero]; positivity
    have hnext_frob : frobNormSq (fxMatVal B (fxRenormLoop B Cr (tardosRenormMax v + 3)) -
        c_next • (A0 ^ (2 ^ (r + 1)))) ≤ (sqErr v (r + 1)) ^ 2 := by
      rw [hren_eq, hEnext_eq]
      have hdecomp : fxMatVal B (fxMatShiftIdx j Cr) - sc • (Er * Er) =
          (fxMatVal B (fxMatShiftIdx j Cr) - sc • fxMatVal B Cr) +
          sc • (fxMatVal B Cr - Er * Er) := by rw [smul_sub]; abel
      rw [hdecomp]
      have hf1 : frobNormSq (fxMatVal B (fxMatShiftIdx j Cr) - sc • fxMatVal B Cr) ≤
          ((v : ℝ) / (2 : ℝ) ^ B) ^ 2 := by
        have h := frobNormSq_le_of_entry_bound
          (A := fxMatVal B (fxMatShiftIdx j Cr) - sc • fxMatVal B Cr)
          (ε := 1 / (2 : ℝ) ^ B) (by positivity) (fun i₁ i₂ => by
            simpa [fxMatVal_apply, Matrix.sub_apply, Matrix.smul_apply] using hsh_entry i₁ i₂)
        convert h using 2; ring
      have hf2 : frobNormSq (sc • (fxMatVal B Cr - Er * Er)) ≤
          (8 * (v : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B + 7 * sqErr v r)) ^ 2 := by
        rw [frobNormSq_smul]
        calc sc ^ 2 * frobNormSq (fxMatVal B Cr - Er * Er)
            ≤ (8 * (v : ℝ)) ^ 2 * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B + 7 * sqErr v r) ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ hsc_pos.le hsc_le 2) hCr_Er2
                (frobNormSq_nonneg _) (sq_nonneg _)
          _ = (8 * (v : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B + 7 * sqErr v r)) ^ 2 := by ring
      have hsum := frobNormSq_add_le (by positivity) (by positivity) hf1 hf2
      refine hsum.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have hstep_eq : sqErr v (r + 1) = 64 * (v : ℝ) * sqErr v r := by
        dsimp only [sqErr]; rw [pow_succ]; ring
      rw [hstep_eq]
      have hε_ge : 64 * (v : ℝ) ^ 4 / (2 : ℝ) ^ B ≤ sqErr v r := by
        dsimp only [sqErr]
        rw [div_le_div_iff_of_pos_right h2B]
        have hpow_ge : 64 * (v : ℝ) ≤ (64 * (v : ℝ)) ^ (r + 1) := by
          calc 64 * (v : ℝ) = (64 * (v : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (64 * (v : ℝ)) ^ (r + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        calc 64 * (v : ℝ) ^ 4 = (64 * (v : ℝ)) * (v : ℝ) ^ 3 := by ring
          _ ≤ (64 * (v : ℝ)) ^ (r + 1) * (v : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      have hsmall_term : (v : ℝ) / (2 : ℝ) ^ B + 8 * (v : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B) ≤
          8 * (v : ℝ) * sqErr v r := by
        have h1 : (v : ℝ) + 8 * (v : ℝ) ^ 3 ≤ 512 * (v : ℝ) ^ 5 := by
          have hv2 : (1 : ℝ) ≤ (v : ℝ) ^ 2 := one_le_pow₀ (by linarith)
          have hv4 : (1 : ℝ) ≤ (v : ℝ) ^ 4 := one_le_pow₀ (by linarith)
          have ha : (v : ℝ) ≤ (v : ℝ) ^ 5 := by
            calc (v : ℝ) = (v : ℝ) * 1 := (mul_one _).symm
              _ ≤ (v : ℝ) * (v : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hv4 hvpos.le
              _ = (v : ℝ) ^ 5 := by ring
          have hb : (v : ℝ) ^ 3 ≤ (v : ℝ) ^ 5 := by
            calc (v : ℝ) ^ 3 = (v : ℝ) ^ 3 * 1 := (mul_one _).symm
              _ ≤ (v : ℝ) ^ 3 * (v : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hv2 (by positivity)
              _ = (v : ℝ) ^ 5 := by ring
          linarith
        calc (v : ℝ) / (2 : ℝ) ^ B + 8 * (v : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B)
            = ((v : ℝ) + 8 * (v : ℝ) ^ 3) / (2 : ℝ) ^ B := by ring
          _ ≤ (512 * (v : ℝ) ^ 5) / (2 : ℝ) ^ B := div_le_div_of_nonneg_right h1 h2B.le
          _ = 8 * (v : ℝ) * (64 * (v : ℝ) ^ 4 / (2 : ℝ) ^ B) := by ring
          _ ≤ 8 * (v : ℝ) * sqErr v r := mul_le_mul_of_nonneg_left hε_ge (by positivity)
      linarith
    have hEnext_tr_diff : |sc * fxVal B (fxTrace Cr) - (c_next • (A0 ^ (2 ^ (r + 1)))).trace| ≤
        1 / 64 := by
      rw [hEnext_eq, Matrix.trace_smul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hsc_pos]
      have h1 : |fxVal B (fxTrace Cr) - (Er * Er).trace| ≤
          (v : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B + 7 * sqErr v r) := by
        rw [htr_Cr_val, ← Matrix.trace_sub]
        exact abs_trace_le_of_frobNormSq (by positivity) hCr_Er2
      calc sc * |fxVal B (fxTrace Cr) - (Er * Er).trace|
          ≤ 8 * (v : ℝ) * ((v : ℝ) * ((v : ℝ) ^ 2 / (2 : ℝ) ^ B + 7 * sqErr v r)) :=
            mul_le_mul hsc_le h1 (abs_nonneg _) (by positivity)
        _ = 8 * (v : ℝ) ^ 4 * (1 / (2 : ℝ) ^ B) + 56 * (v : ℝ) ^ 2 * sqErr v r := by ring
        _ ≤ 8 * (v : ℝ) ^ 4 * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) +
            56 * (v : ℝ) ^ 2 * (1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1_2B (by positivity))
              (mul_le_mul_of_nonneg_left hεr_le (by positivity))
        _ ≤ 1 / 128 + 1 / 128 := by
            have hv12 : (1 : ℝ) ≤ (v : ℝ) ^ 12 := one_le_pow₀ (by linarith)
            have hv10 : (1 : ℝ) ≤ (v : ℝ) ^ 10 := one_le_pow₀ (by linarith)
            have ha : 8 * (v : ℝ) ^ 4 * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) ≤ 1 / 128 := by
              rw [show 8 * (v : ℝ) ^ 4 * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) =
                8 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 12) by field_simp [hvpos.ne'],
                div_le_div_iff₀ (by positivity) (by norm_num)]
              calc (8 : ℝ) * 128 ≤ (2 : ℝ) ^ 64 * 1 := by norm_num
                _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 12 := mul_le_mul_of_nonneg_left hv12 (by positivity)
                _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 12) := (one_mul _).symm
            have hb : 56 * (v : ℝ) ^ 2 * (1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12)) ≤ 1 / 128 := by
              rw [show 56 * (v : ℝ) ^ 2 * (1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12)) =
                56 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 10) by field_simp [hvpos.ne'],
                div_le_div_iff₀ (by positivity) (by norm_num)]
              calc (56 : ℝ) * 128 ≤ (2 : ℝ) ^ 58 * 1 := by norm_num
                _ ≤ (2 : ℝ) ^ 58 * (v : ℝ) ^ 10 := mul_le_mul_of_nonneg_left hv10 (by positivity)
                _ = 1 * ((2 : ℝ) ^ 58 * (v : ℝ) ^ 10) := (one_mul _).symm
            linarith
        _ = 1 / 64 := by norm_num
    have h1_2B_small : 1 / (2 : ℝ) ^ B ≤ 1 / 64 := by
      refine h1_2B.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hv16 : (1 : ℝ) ≤ (v : ℝ) ^ 16 := one_le_pow₀ (by linarith)
      calc (1 : ℝ) * 64 ≤ (2 : ℝ) ^ 64 * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 16 := mul_le_mul_of_nonneg_left hv16 (by positivity)
        _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := (one_mul _).symm
    have hEnext_lo : 27 / 32 ≤ (c_next • (A0 ^ (2 ^ (r + 1)))).trace := by
      have h1 := (abs_le.mp hEnext_tr_diff).2; dsimp only [sc] at h1; linarith
    have hEnext_hi : (c_next • (A0 ^ (2 ^ (r + 1)))).trace ≤ 31 / 16 := by
      have h1 := (abs_le.mp hEnext_tr_diff).1; dsimp only [sc] at h1; linarith
    have hEnext_psd := trace_sq_bounds_of_psd_pow hv1 hMbox hM_herm c_next hc_next (2 ^ (r + 1))
    have hEnext_frob : frobNormSq (c_next • (A0 ^ (2 ^ (r + 1)))) ≤ 3 ^ 2 := by
      have h1 : frobNormSq (c_next • (A0 ^ (2 ^ (r + 1)))) ≤
          ((c_next • (A0 ^ (2 ^ (r + 1)))).trace) ^ 2 := by
        rw [hEnext_psd.2.1]; exact hEnext_psd.2.2.2
      exact h1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hεnext_le1 : sqErr v (r + 1) ≤ 1 := by
      refine (sqErr_le hv hr).trans ?_
      rw [div_le_one (by positivity)]
      have hv12 : (1 : ℝ) ≤ (v : ℝ) ^ 12 := one_le_pow₀ (by linarith)
      calc (1 : ℝ) ≤ (2 : ℝ) ^ 58 * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ 58 * (v : ℝ) ^ 12 := mul_le_mul_of_nonneg_left hv12 (by positivity)
    refine ⟨fun i₁ i₂ => ?_, fun i₁ i₂ => ?_, c_next, hc_next, hEnext_lo, by linarith,
      fun _ => hEnext_hi, hnext_frob⟩
    · change fxRenormLoop B Cr (tardosRenormMax v + 3) i₁ i₂ =
        fxRenormLoop B Cr (tardosRenormMax v + 3) i₂ i₁
      rw [hren_eq, fxMatShiftIdx_apply, fxMatShiftIdx_apply, hCr_sym i₁ i₂]
    · have hdiff := abs_entry_le_of_frobNormSq (sqErr_pos hv (r + 1)).le hnext_frob i₁ i₂
      have he := abs_entry_le_of_frobNormSq (by norm_num : (0 : ℝ) ≤ 3) hEnext_frob i₁ i₂
      have := abs_sub_abs_le_abs_sub
        (fxVal B (fxRenormLoop B Cr (tardosRenormMax v + 3) i₁ i₂))
        ((c_next • (A0 ^ (2 ^ (r + 1)))) i₁ i₂)
      simp only [Matrix.sub_apply, fxMatVal_apply] at hdiff
      change |fxVal B (fxRenormLoop B Cr (tardosRenormMax v + 3) i₁ i₂)| ≤ 4
      linarith

/-- Linear-halving convergence of the fixed-point Newton reciprocal `fxNewtonInv B u K`. -/
private theorem fxNewtonInv_approx {v : ℕ} (hv : 2 ≤ v) {u : BitVec (tardosWidth v)}
    (hu_lo : 7 / 16 - 1 / 16 ≤ fxVal (tardosFracBits v) u)
    (hu_hi : fxVal (tardosFracBits v) u ≤ 1) :
    let B := tardosFracBits v
    let K := tardosNewtonSteps v
    |1 - fxVal B u * fxVal B (fxNewtonInv B u K)| ≤ 1 / (65536 * (v : ℝ) ^ 6) ∧
    0 ≤ fxVal B (fxNewtonInv B u K) ∧ fxVal B (fxNewtonInv B u K) ≤ 4 := by
  let W := tardosWidth v
  let B := tardosFracBits v
  let K := tardosNewtonSteps v
  have hW : 1 ≤ W := one_le_tardosWidth v
  have hB3 : 3 ≤ B := by simp only [B, tardosFracBits_eq]; omega
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h1_2B : 1 / (2 : ℝ) ^ B ≤ 1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by
    have hB_ge : ((64 * (v : ℝ)) ^ tardosPExp v * (v : ℝ) ^ 16 * (2 : ℝ) ^ 64) ≤ (2 : ℝ) ^ B := by
      exact_mod_cast two_pow_fracBits_ge hv
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h64 : (1 : ℝ) ≤ (64 * (v : ℝ)) ^ tardosPExp v := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hvpos 16]
  have hu_abs : |fxVal B u| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; exact hu_hi
  have hu_b := toInt_lt_of_fxVal_abs_le hv (M := 1) (Nat.one_le_pow 10 v (by omega))
    (by simpa using hu_abs)
  have hmul_B_lt : ∀ m ≤ 16, m * 2 ^ B < 2 ^ (W - 1) := fun m hm =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) (sixteen_mul_two_pow_fracBits_lt hv)
  have h2_toInt : (fxInt W B 2).toInt = 2 * (2 ^ B : ℕ) :=
    toInt_ofInt_nonneg_mul_two_pow hW (z := 2) (by decide) (hmul_B_lt 2 (by norm_num))
  have h2_val : fxVal B (fxInt W B 2) = 2 := by
    rw [fxVal_eq, h2_toInt]; push_cast; field_simp [h2B.ne']
  -- Joint invariant: |1 - u * y_k| ≤ (1/2)^(k+1) + 16 / 2^B AND |1 - u * y_k| ≤ 1/2
  have hind : ∀ k : ℕ,
      |1 - fxVal B u * fxVal B (fxNewtonInv B u k)| ≤
        (1 / 2 : ℝ) ^ (k + 1) + 16 / (2 : ℝ) ^ B ∧
      |1 - fxVal B u * fxVal B (fxNewtonInv B u k)| ≤ 1 / 2 ∧
      0 ≤ fxVal B (fxNewtonInv B u k) ∧ fxVal B (fxNewtonInv B u k) ≤ 4 := by
    intro k
    induction k with
    | zero =>
      have hy0_val : fxVal B (fxNewtonInv B u 0) = 3 / 2 := by
        rw [fxVal_eq, fxNewtonInv_zero]
        have hlt : 3 * 2 ^ (B - 1) < 2 ^ (W - 1) :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (hmul_B_lt 3 (by norm_num))
        rw [toInt_ofInt_nonneg_mul_two_pow hW (z := 3) (by decide) hlt]
        have hpow : (2 : ℝ) ^ B = (2 : ℝ) ^ (B - 1) * 2 := by
          conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ]
        push_cast; rw [hpow]; field_simp
      rw [hy0_val]
      have h1 : |1 - fxVal B u * (3 / 2)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      refine ⟨?_, h1, by norm_num, by norm_num⟩
      rw [pow_one]; linarith [show (0 : ℝ) ≤ 16 / (2 : ℝ) ^ B by positivity]
    | succ k ih =>
      obtain ⟨hdk, hd_half, hyk_lo, hyk_hi⟩ := ih
      set y := fxNewtonInv B u k
      have hy_abs : |fxVal B y| ≤ 4 := by rw [abs_of_nonneg hyk_lo]; exact hyk_hi
      have hy_b := toInt_lt_of_fxVal_abs_le hv (M := 4)
        (by have := Nat.pow_le_pow_left hv 10; omega) hy_abs
      have hdiv1 : u.toInt.natAbs * y.toInt.natAbs / 2 ^ B ≤ 4 * 2 ^ B := by
        have h1 : u.toInt.natAbs * y.toInt.natAbs ≤ (1 * 2 ^ B) * (4 * 2 ^ B) :=
          Nat.mul_le_mul hu_b.1 hy_b.1
        have heq : (1 * 2 ^ B) * (4 * 2 ^ B) = (4 * 2 ^ B) * 2 ^ B := by ring
        exact (Nat.div_le_div_right (h1.trans_eq heq)).trans_eq
          (Nat.mul_div_cancel _ (by positivity))
      have hmul1_lt : u.toInt.natAbs * y.toInt.natAbs / 2 ^ B < 2 ^ (W - 1) :=
        lt_of_le_of_lt hdiv1 (hmul_B_lt 4 (by norm_num))
      have hmul1_err := fxVal_fxMul_err hW B hu_b.2 hy_b.2 hmul1_lt
      have h16_small : 16 / (2 : ℝ) ^ B ≤ 1 / 16 := by
        have hv16 : (1 : ℝ) ≤ (v : ℝ) ^ 16 := one_le_pow₀ (by linarith)
        calc 16 / (2 : ℝ) ^ B = 16 * (1 / (2 : ℝ) ^ B) := by ring
          _ ≤ 16 * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) :=
              mul_le_mul_of_nonneg_left h1_2B (by norm_num)
          _ ≤ 1 / 16 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              calc (16 : ℝ) * 16 ≤ (2 : ℝ) ^ 64 * 1 := by norm_num
                _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 16 := mul_le_mul_of_nonneg_left hv16 (by positivity)
                _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := (one_mul _).symm
      have hdiff_abs : |fxVal B (fxInt W B 2 - fxMul B u y) - (2 - fxVal B u * fxVal B y)| ≤
          1 / (2 : ℝ) ^ B := by
        have hsub_toInt : (fxInt W B 2 - fxMul B u y).toInt =
            (fxInt W B 2).toInt - (fxMul B u y).toInt := by
          have hm_nat := (fxMul_toInt_and_err hW B hu_b.2 hy_b.2 hmul1_lt).1
          have h2a : (fxInt W B 2).toInt.natAbs = 2 * 2 ^ B := by
            rw [h2_toInt, Int.natAbs_mul, Int.natAbs_natCast]; norm_num
          have hsub_lt : (fxInt W B 2).toInt.natAbs + (fxMul B u y).toInt.natAbs <
              2 ^ (W - 1) := by
            have hle : (fxInt W B 2).toInt.natAbs + (fxMul B u y).toInt.natAbs ≤ 6 * 2 ^ B := by
              have : 2 * 2 ^ B + 4 * 2 ^ B = 6 * 2 ^ B := by ring
              omega
            exact lt_of_le_of_lt hle (hmul_B_lt 6 (by norm_num))
          have hsub_abs_lt : |(fxInt W B 2).toInt - (fxMul B u y).toInt| < (2 ^ (W - 1) : ℤ) := by
            have hltZ : (((fxInt W B 2).toInt.natAbs + (fxMul B u y).toInt.natAbs : ℕ) : ℤ) <
                (2 ^ (W - 1) : ℤ) := by
              have h := Int.ofNat_lt.mpr hsub_lt; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
            refine lt_of_le_of_lt (abs_sub _ _) ?_
            rwa [Int.abs_eq_natAbs, Int.abs_eq_natAbs, ← Nat.cast_add]
          have hbd := abs_lt.mp hsub_abs_lt; exact toInt_sub_of_bounds hW hbd.1.le hbd.2
        have hval_eq : fxVal B (fxInt W B 2 - fxMul B u y) = 2 - fxVal B (fxMul B u y) := by
          rw [← h2_val]; simp only [fxVal_eq]; rw [hsub_toInt, Int.cast_sub, sub_div]
        rw [hval_eq]
        simpa only [show 2 - fxVal B (fxMul B u y) - (2 - fxVal B u * fxVal B y) =
          -(fxVal B (fxMul B u y) - fxVal B u * fxVal B y) by ring, abs_neg] using hmul1_err
      set z := fxInt W B 2 - fxMul B u y
      have hz_abs : |fxVal B z| ≤ 4 := by
        have h1 := (abs_le.mp hdiff_abs).1; have h2 := (abs_le.mp hdiff_abs).2
        have h3 := abs_le.mp hd_half
        have h1_le : 1 / (2 : ℝ) ^ B ≤ 1 := by
          linarith [show 16 / (2 : ℝ) ^ B = 16 * (1 / (2 : ℝ) ^ B) by ring]
        rw [abs_le]; constructor <;> linarith
      have hz_b := toInt_lt_of_fxVal_abs_le hv (M := 4)
        (by have := Nat.pow_le_pow_left hv 10; omega) hz_abs
      have hmul2_lt : y.toInt.natAbs * z.toInt.natAbs / 2 ^ B < 2 ^ (W - 1) := by
        have hdiv : y.toInt.natAbs * z.toInt.natAbs / 2 ^ B ≤ 16 * 2 ^ B := by
          have h1 := Nat.mul_le_mul hy_b.1 hz_b.1
          have heq : (4 * 2 ^ B) * (4 * 2 ^ B) = (16 * 2 ^ B) * 2 ^ B := by ring
          exact (Nat.div_le_div_right (h1.trans_eq heq)).trans_eq
            (Nat.mul_div_cancel _ (by positivity))
        exact lt_of_le_of_lt hdiv (hmul_B_lt 16 le_rfl)
      have hmul2_err := fxVal_fxMul_err hW B hy_b.2 hz_b.2 hmul2_lt
      have hy_next_err : |fxVal B (fxNewtonInv B u (k + 1)) -
          fxVal B y * (2 - fxVal B u * fxVal B y)| ≤ 5 / (2 : ℝ) ^ B := by
        change |fxVal B (fxMul B y z) - fxVal B y * (2 - fxVal B u * fxVal B y)| ≤ _
        calc |fxVal B (fxMul B y z) - fxVal B y * (2 - fxVal B u * fxVal B y)|
            = |(fxVal B (fxMul B y z) - fxVal B y * fxVal B z) +
                fxVal B y * (fxVal B z - (2 - fxVal B u * fxVal B y))| := by ring_nf
          _ ≤ |fxVal B (fxMul B y z) - fxVal B y * fxVal B z| +
                |fxVal B y| * |fxVal B z - (2 - fxVal B u * fxVal B y)| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ 1 / (2 : ℝ) ^ B + 4 * (1 / (2 : ℝ) ^ B) :=
              add_le_add hmul2_err (mul_le_mul hy_abs hdiff_abs (abs_nonneg _) (by norm_num))
          _ = 5 / (2 : ℝ) ^ B := by ring
      have hres_next : |1 - fxVal B u * fxVal B (fxNewtonInv B u (k + 1))| ≤
          (1 / 2 : ℝ) ^ (k + 2) + 16 / (2 : ℝ) ^ B := by
        have hident : 1 - fxVal B u * (fxVal B y * (2 - fxVal B u * fxVal B y)) =
            (1 - fxVal B u * fxVal B y) ^ 2 := by ring
        calc |1 - fxVal B u * fxVal B (fxNewtonInv B u (k + 1))|
            = |(1 - fxVal B u * (fxVal B y * (2 - fxVal B u * fxVal B y))) -
                fxVal B u * (fxVal B (fxNewtonInv B u (k + 1)) -
                  fxVal B y * (2 - fxVal B u * fxVal B y))| := by ring_nf
          _ ≤ |(1 - fxVal B u * fxVal B y) ^ 2| +
                |fxVal B u| * |fxVal B (fxNewtonInv B u (k + 1)) -
                  fxVal B y * (2 - fxVal B u * fxVal B y)| := by
              rw [← hident, ← abs_mul]; exact abs_sub _ _
          _ ≤ (1 / 2 : ℝ) * |1 - fxVal B u * fxVal B y| + 1 * (5 / (2 : ℝ) ^ B) := by
              refine add_le_add ?_ (mul_le_mul hu_abs hy_next_err (abs_nonneg _) zero_le_one)
              rw [abs_pow, sq]; exact mul_le_mul_of_nonneg_right hd_half (abs_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) + 16 / (2 : ℝ) ^ B) + 5 / (2 : ℝ) ^ B := by
              linarith
          _ = (1 / 2 : ℝ) ^ (k + 2) + 13 / (2 : ℝ) ^ B := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
          _ ≤ (1 / 2 : ℝ) ^ (k + 2) + 16 / (2 : ℝ) ^ B :=
              add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num : (13 : ℝ) ≤ 16) h2B.le)
      have hres_half : |1 - fxVal B u * fxVal B (fxNewtonInv B u (k + 1))| ≤ 1 / 2 := by
        have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
          calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 4 := by norm_num
        linarith
      have hprod_bounds := abs_le.mp hres_half
      have hnext_nn : 0 ≤ fxVal B (fxNewtonInv B u (k + 1)) := by
        by_contra hneg; push Not at hneg
        have : fxVal B u * fxVal B (fxNewtonInv B u (k + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
        linarith
      refine ⟨hres_next, hres_half, hnext_nn, ?_⟩
      have hprod_ge : (3 / 8 : ℝ) * fxVal B (fxNewtonInv B u (k + 1)) ≤
          fxVal B u * fxVal B (fxNewtonInv B u (k + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hnext_nn
      linarith
  obtain ⟨hK_err, _, hK_lo, hK_hi⟩ := hind K
  refine ⟨?_, hK_lo, hK_hi⟩
  have h2K : (2 : ℝ) ^ (K + 1) ≥ 131072 * (v : ℝ) ^ 6 := by
    have hv6 : v ^ 6 ≤ 2 ^ (6 * Nat.clog 2 v) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) v) 6
    have hN : 131072 * v ^ 6 ≤ 2 ^ (K + 1) := by
      simp only [K, tardosNewtonSteps_eq]
      rw [show 16 + 6 * Nat.clog 2 v + 1 = 17 + 6 * Nat.clog 2 v by omega, pow_add]
      exact Nat.mul_le_mul (by norm_num) hv6
    exact_mod_cast hN
  have hterm1 : (1 / 2 : ℝ) ^ (K + 1) ≤ 1 / (131072 * (v : ℝ) ^ 6) := by
    rw [_root_.one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    exact h2K
  have hterm2 : 16 / (2 : ℝ) ^ B ≤ 1 / (131072 * (v : ℝ) ^ 6) := by
    have hv10 : (1 : ℝ) ≤ (v : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    calc 16 / (2 : ℝ) ^ B = 16 * (1 / (2 : ℝ) ^ B) := by ring
      _ ≤ 16 * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) :=
          mul_le_mul_of_nonneg_left h1_2B (by norm_num)
      _ ≤ 1 / (131072 * (v : ℝ) ^ 6) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 16 * (131072 * (v : ℝ) ^ 6) = (16 * 131072) * (v : ℝ) ^ 6 * 1 := by ring
            _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 6 * (v : ℝ) ^ 10 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hv10
                  zero_le_one (by positivity)
            _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
  have hsum : 1 / (131072 * (v : ℝ) ^ 6) + 1 / (131072 * (v : ℝ) ^ 6) =
      1 / (65536 * (v : ℝ) ^ 6) := by field_simp [hvpos.ne']; ring
  linarith

/-- Quantized subgradient `fxSubgradQuant v M` is symmetric, satisfies
`fxMatVal B (fxSubgradStep v M) = (1 / 2 ^ q) • fxMatVal B (fxSubgradQuant v M)` exactly, and lies
within Frobenius distance `1 / (512 * v ^ 4)` of `subgradExact v (2 ^ tardosPExp v) (fxMatVal B M)`.
-/
theorem fxSubgradQuant_approx {v : ℕ} (hv : 2 ≤ v) {G : BitString (edgeCount v)}
    (M : Fin v → Fin v → BitVec (tardosWidth v))
    (hMsym : ∀ i j, M i j = M j i)
    (hMbox : fxMatVal (tardosFracBits v) M ∈ BoxDomain G) :
    let B := tardosFracBits v
    let q := tardosQExp v
    (∀ i j, fxSubgradStep v M i j = fxSubgradStep v M j i) ∧
    (∀ i j, fxSubgradQuant v M i j = fxSubgradQuant v M j i) ∧
    (∀ i j, |fxVal B (fxSubgradStep v M i j)| ≤ 4) ∧
    (∀ i j, |fxVal B (fxSubgradQuant v M i j)| ≤ 4) ∧
    fxMatVal B (fxSubgradStep v M) = (1 / (2 : ℝ) ^ q) • fxMatVal B (fxSubgradQuant v M) ∧
    frobNormSq (fxMatVal B (fxSubgradQuant v M) -
      subgradExact v (2 ^ tardosPExp v) (fxMatVal B M)) ≤ (1 / (512 * (v : ℝ) ^ 4)) ^ 2 := by
  let W := tardosWidth v; let B := tardosFracBits v
  let q := tardosQExp v; let R := tardosPExp v
  let s0 := Nat.log 2 (v * (v ^ 2 + 2))
  let shiftC : BitVec W := fxInt W B ((v ^ 2 + 1 : ℕ) : ℤ)
  let B0 : Fin v → Fin v → BitVec W := fun i j =>
    fxShr s0 (if i = j then M i j + shiftC else M i j)
  let BR := fxSquaringLoop B (tardosRenormMax v) B0 R
  let u := fxShr 1 (fxTrace BR)
  let yK := fxNewtonInv B u (tardosNewtonSteps v)
  let invTr := fxShr 1 yK
  have hv1 : 1 ≤ v := by omega
  have hW : 1 ≤ W := one_le_tardosWidth v
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h1_2B : 1 / (2 : ℝ) ^ B ≤ 1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by
    have hB_ge : ((64 * (v : ℝ)) ^ R * (v : ℝ) ^ 16 * (2 : ℝ) ^ 64) ≤ (2 : ℝ) ^ B := by
      exact_mod_cast two_pow_fracBits_ge hv
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h64 : (1 : ℝ) ≤ (64 * (v : ℝ)) ^ R := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hvpos 16]
  obtain ⟨hBR_sym, hBR_entry, cR, hcR, hER_lo, _, hER_hi31_fn, hBR_err⟩ :=
    fxSquaringLoop_approx hv M hMsym hMbox R le_rfl
  have hR_pos : 1 ≤ R := by
    by_contra h0
    have hle : 2000 * v ^ 5 ≤ 2 ^ R := Nat.le_pow_clog (by norm_num) (2000 * v ^ 5)
    rw [show R = 0 by omega, pow_zero] at hle
    have := Nat.pow_le_pow_left hv 5; omega
  set A0 := fxMatVal B M + spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ)
  set ER := cR • (A0 ^ (2 ^ R))
  have hER_hi31 : ER.trace ≤ 31 / 16 := hER_hi31_fn hR_pos
  have hεR_le : sqErr v R ≤ 1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) := sqErr_le hv le_rfl
  -- Trace of BR
  have htr_BR_val : fxVal B (fxTrace BR) = (fxMatVal B BR).trace := by
    have hsum_lt : ∑ i : Fin v, (BR i i).toInt.natAbs < 2 ^ (W - 1) := by
      have hhr := two_pow_width_sub_one_ge hv
      have hbi : ∀ i : Fin v, (BR i i).toInt.natAbs ≤ 4 * 2 ^ B := fun i =>
        (toInt_lt_of_fxVal_abs_le hv (M := 4)
          (by have : 2 ^ 10 ≤ v ^ 10 := Nat.pow_le_pow_left hv 10; omega) (hBR_entry i i)).1
      have hv12 : v ≤ v ^ 12 := by
        calc v = v ^ 1 := (pow_one v).symm
          _ ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
      have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
      calc ∑ i : Fin v, (BR i i).toInt.natAbs
          ≤ ∑ _i : Fin v, 4 * 2 ^ B := Finset.sum_le_sum fun i _ => hbi i
        _ = 2 ^ B * v * 4 := by simp; ring
        _ ≤ 2 ^ B * v ^ 12 * 4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left _ hv12)
        _ < 2 ^ B * v ^ 12 * 2 ^ 63 :=
            Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 (Nat.one_le_pow 12 v hv1))
        _ ≤ 2 ^ (W - 1) := hhr
    simp only [fxVal_eq, fxTrace_eq, Matrix.trace, Matrix.diag, fxMatVal_apply]
    rw [fxSumList_finRange_toInt hW _ hsum_lt, Int.cast_sum, Finset.sum_div]
  have htr_diff : |fxVal B (fxTrace BR) - ER.trace| ≤ (v : ℝ) * sqErr v R := by
    rw [htr_BR_val, ← Matrix.trace_sub]
    exact abs_trace_le_of_frobNormSq (sqErr_pos hv R).le hBR_err
  have hvε_small : (v : ℝ) * sqErr v R ≤ 1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) := by
    calc (v : ℝ) * sqErr v R ≤ (v : ℝ) * (1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left hεR_le hvpos.le
      _ = 1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) := by field_simp [hvpos.ne']
  have hvε_64 : (v : ℝ) * sqErr v R ≤ 1 / 64 := by
    refine hvε_small.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hv11 : (1 : ℝ) ≤ (v : ℝ) ^ 11 := one_le_pow₀ (by linarith)
    calc (1 : ℝ) * 64 = 64 * 1 := by ring
      _ ≤ (2 : ℝ) ^ 58 * (v : ℝ) ^ 11 := mul_le_mul (by norm_num) hv11 zero_le_one (by positivity)
      _ = 1 * ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) := by ring
  have h1_2B_128 : 1 / (2 : ℝ) ^ B ≤ 1 / 128 := by
    refine h1_2B.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hv16 : (1 : ℝ) ≤ (v : ℝ) ^ 16 := one_le_pow₀ (by linarith)
    calc (1 : ℝ) * 128 = 128 * 1 := by ring
      _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 16 := mul_le_mul (by norm_num) hv16 zero_le_one (by positivity)
      _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
  have htr_BR_lo : 53 / 64 ≤ fxVal B (fxTrace BR) := by
    have h1 := (abs_le.mp htr_diff).1; linarith
  have htr_BR_hi : fxVal B (fxTrace BR) ≤ 125 / 64 := by
    have h1 := (abs_le.mp htr_diff).2; linarith
  have htr_BR_b := toInt_lt_of_fxVal_abs_le hv (M := 4)
    (by have : 2 ^ 10 ≤ v ^ 10 := Nat.pow_le_pow_left hv 10; omega)
    (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
  have hu_err : |fxVal B u - fxVal B (fxTrace BR) / 2| ≤ 1 / (2 : ℝ) ^ B := by
    simpa only [u, pow_one] using fxVal_fxShr_err hW B 1 htr_BR_b.2
  have hu_lo : 7 / 16 - 1 / 16 ≤ fxVal B u := by
    have h1 := (abs_le.mp hu_err).1; linarith
  have hu_hi : fxVal B u ≤ 1 := by
    have h1 := (abs_le.mp hu_err).2; linarith
  obtain ⟨hyK_err, hyK_lo, hyK_hi⟩ := fxNewtonInv_approx hv hu_lo hu_hi
  have hyK_b := toInt_lt_of_fxVal_abs_le hv (M := 4)
    (by have : 2 ^ 10 ≤ v ^ 10 := Nat.pow_le_pow_left hv 10; omega)
    (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
  have hinvTr_err : |fxVal B invTr - fxVal B yK / 2| ≤ 1 / (2 : ℝ) ^ B := by
    simpa only [invTr, pow_one] using fxVal_fxShr_err hW B 1 hyK_b.2
  have hinvTr_abs : |fxVal B invTr| ≤ 3 := by
    have h1 := abs_le.mp hinvTr_err
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinvTr_b := toInt_lt_of_fxVal_abs_le hv (M := 4)
    (by have : 2 ^ 10 ≤ v ^ 10 := Nat.pow_le_pow_left hv 10; omega)
    (by push_cast; linarith)
  -- Bound |fxVal B invTr - 1 / ER.trace| ≤ 1 / (16384 * v ^ 6)
  have hinv_approx : |fxVal B invTr - 1 / ER.trace| ≤ 1 / (16384 * (v : ℝ) ^ 6) := by
    have hER_pos : 0 < ER.trace := by linarith
    have hres : |1 - ER.trace * fxVal B invTr| ≤ 1 / (32768 * (v : ℝ) ^ 6) := by
      have hid : 1 - ER.trace * fxVal B invTr =
          (1 - fxVal B u * fxVal B yK) +
          (fxVal B u - fxVal B (fxTrace BR) / 2) * fxVal B yK +
          ((fxVal B (fxTrace BR) - ER.trace) / 2) * fxVal B yK +
          ER.trace * (fxVal B yK / 2 - fxVal B invTr) := by ring
      have ht2 : |(fxVal B u - fxVal B (fxTrace BR) / 2) * fxVal B yK| ≤
          4 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by
        rw [abs_mul, abs_of_nonneg hyK_lo]
        calc |fxVal B u - fxVal B (fxTrace BR) / 2| * fxVal B yK
            ≤ (1 / (2 : ℝ) ^ B) * 4 := mul_le_mul hu_err hyK_hi hyK_lo (by positivity)
          _ ≤ (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) * 4 :=
              mul_le_mul_of_nonneg_right h1_2B (by norm_num)
          _ = 4 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
      have ht3 : |((fxVal B (fxTrace BR) - ER.trace) / 2) * fxVal B yK| ≤
          2 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hyK_lo]
        calc |fxVal B (fxTrace BR) - ER.trace| / 2 * fxVal B yK
            ≤ ((v : ℝ) * sqErr v R) / 2 * 4 :=
              mul_le_mul (div_le_div_of_nonneg_right htr_diff (by norm_num)) hyK_hi hyK_lo
                (div_nonneg (mul_nonneg hvpos.le (sqErr_pos hv R).le) (by norm_num))
          _ = 2 * ((v : ℝ) * sqErr v R) := by ring
          _ ≤ 2 * (1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11)) :=
              mul_le_mul_of_nonneg_left hvε_small (by norm_num)
          _ = 2 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) := by ring
      have ht4 : |ER.trace * (fxVal B yK / 2 - fxVal B invTr)| ≤
          2 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by
        rw [abs_mul, abs_of_pos hER_pos, abs_sub_comm]
        calc ER.trace * |fxVal B invTr - fxVal B yK / 2|
            ≤ 2 * (1 / (2 : ℝ) ^ B) :=
              mul_le_mul (by linarith) hinvTr_err (abs_nonneg _) (by norm_num)
          _ ≤ 2 * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) :=
              mul_le_mul_of_nonneg_left h1_2B (by norm_num)
          _ = 2 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
      have hsmall_sum : 4 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) + 2 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) +
          2 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) ≤ 1 / (65536 * (v : ℝ) ^ 6) := by
        have hv10 : (1 : ℝ) ≤ (v : ℝ) ^ 10 := one_le_pow₀ (by linarith)
        have hv5 : (1 : ℝ) ≤ (v : ℝ) ^ 5 := one_le_pow₀ (by linarith)
        have ha : 6 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) ≤ 1 / (131072 * (v : ℝ) ^ 6) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 6 * (131072 * (v : ℝ) ^ 6) = (6 * 131072) * (v : ℝ) ^ 6 * 1 := by ring
            _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 6 * (v : ℝ) ^ 10 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hv10
                  zero_le_one (by positivity)
            _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
        have hb : 2 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) ≤ 1 / (131072 * (v : ℝ) ^ 6) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 2 * (131072 * (v : ℝ) ^ 6) = (2 * 131072) * (v : ℝ) ^ 6 * 1 := by ring
            _ ≤ (2 : ℝ) ^ 58 * (v : ℝ) ^ 6 * (v : ℝ) ^ 5 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hv5
                  zero_le_one (by positivity)
            _ = 1 * ((2 : ℝ) ^ 58 * (v : ℝ) ^ 11) := by ring
        have h1 : 4 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) + 2 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) =
            6 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
        have h2 : 1 / (131072 * (v : ℝ) ^ 6) + 1 / (131072 * (v : ℝ) ^ 6) =
            1 / (65536 * (v : ℝ) ^ 6) := by field_simp [hvpos.ne']; ring
        linarith
      have htri : |1 - ER.trace * fxVal B invTr| ≤
          |1 - fxVal B u * fxVal B yK| +
          |(fxVal B u - fxVal B (fxTrace BR) / 2) * fxVal B yK| +
          |((fxVal B (fxTrace BR) - ER.trace) / 2) * fxVal B yK| +
          |ER.trace * (fxVal B yK / 2 - fxVal B invTr)| := by
        rw [hid]
        have h1 := abs_add_le
          ((1 - fxVal B u * fxVal B yK) + (fxVal B u - fxVal B (fxTrace BR) / 2) * fxVal B yK +
            ((fxVal B (fxTrace BR) - ER.trace) / 2) * fxVal B yK)
          (ER.trace * (fxVal B yK / 2 - fxVal B invTr))
        have h2 := abs_add_le
          ((1 - fxVal B u * fxVal B yK) + (fxVal B u - fxVal B (fxTrace BR) / 2) * fxVal B yK)
          (((fxVal B (fxTrace BR) - ER.trace) / 2) * fxVal B yK)
        have h3 := abs_add_le (1 - fxVal B u * fxVal B yK)
          ((fxVal B u - fxVal B (fxTrace BR) / 2) * fxVal B yK)
        linarith
      have hdouble : 1 / (65536 * (v : ℝ) ^ 6) + 1 / (65536 * (v : ℝ) ^ 6) =
          1 / (32768 * (v : ℝ) ^ 6) := by field_simp [hvpos.ne']; ring
      linarith
    have heq : |fxVal B invTr - 1 / ER.trace| = |1 - ER.trace * fxVal B invTr| / ER.trace := by
      have h1 : fxVal B invTr - 1 / ER.trace = -(1 - ER.trace * fxVal B invTr) / ER.trace := by
        field_simp [hER_pos.ne']; ring
      rw [h1, abs_div, abs_neg, abs_of_pos hER_pos]
    rw [heq]
    calc |1 - ER.trace * fxVal B invTr| / ER.trace
        ≤ (1 / (32768 * (v : ℝ) ^ 6)) / (1 / 2) := by
          exact div_le_div₀ (by positivity) hres (by norm_num) (by linarith)
      _ = 1 / (16384 * (v : ℝ) ^ 6) := by field_simp [hvpos.ne']; ring
  have hsubgrad_eq : subgradExact v (2 ^ R) (fxMatVal B M) = (1 / ER.trace) • ER := by
    have hER_pos : 0 < ER.trace := by linarith
    have htr_eq : ER.trace = cR * (A0 ^ (2 ^ R)).trace := by
      dsimp only [ER]; rw [Matrix.trace_smul, smul_eq_mul]
    have hA_tr_ne : (A0 ^ (2 ^ R)).trace ≠ 0 := by
      intro h0; rw [h0, mul_zero] at htr_eq; linarith
    rw [subgradExact_eq]; dsimp only [ER]; rw [smul_smul, htr_eq]
    congr 1; dsimp only [A0]; field_simp [hcR.ne', hA_tr_ne]
  have hsubgrad_entry : ∀ i j : Fin v, |subgradExact v (2 ^ R) (fxMatVal B M) i j| ≤ 1 := by
    have hER_pos : 0 < ER.trace := by linarith
    have hpsd := trace_sq_bounds_of_psd_pow hv1 hMbox hMbox.1 cR hcR (2 ^ R)
    have hfrob_le : frobNormSq (subgradExact v (2 ^ R) (fxMatVal B M)) ≤ 1 ^ 2 := by
      rw [hsubgrad_eq, frobNormSq_smul]
      have h1 : frobNormSq ER ≤ (ER.trace) ^ 2 := by rw [hpsd.2.1]; exact hpsd.2.2.2
      calc (1 / ER.trace) ^ 2 * frobNormSq ER ≤ (1 / ER.trace) ^ 2 * (ER.trace) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 ^ 2 := by field_simp [hER_pos.ne']
    exact fun i j => abs_entry_le_of_frobNormSq zero_le_one hfrob_le i j
  have hraw_sym : ∀ i j, fxSubgradRaw v M i j = fxSubgradRaw v M j i := fun i j =>
    congrArg (fxMul B invTr) (hBR_sym i j)
  have hraw_err : ∀ i j : Fin v,
      |fxVal B (fxSubgradRaw v M i j) - subgradExact v (2 ^ R) (fxMatVal B M) i j| ≤
        1 / (2048 * (v : ℝ) ^ 6) := fun i j => by
    have hBR_b := toInt_lt_of_fxVal_abs_le hv (M := 4)
      (by have := Nat.pow_le_pow_left hv 10; omega) (by simpa using hBR_entry i j)
    have hprod_lt : invTr.toInt.natAbs * (BR i j).toInt.natAbs / 2 ^ B < 2 ^ (W - 1) := by
      have hdiv : invTr.toInt.natAbs * (BR i j).toInt.natAbs / 2 ^ B ≤ 16 * 2 ^ B := by
        have h1 := Nat.mul_le_mul hinvTr_b.1 hBR_b.1
        have heq : (4 * 2 ^ B) * (4 * 2 ^ B) = (16 * 2 ^ B) * 2 ^ B := by ring
        exact (Nat.div_le_div_right (h1.trans_eq heq)).trans_eq
          (Nat.mul_div_cancel _ (by positivity))
      exact lt_of_le_of_lt hdiv (sixteen_mul_two_pow_fracBits_lt hv)
    have hmul_err : |fxVal B (fxSubgradRaw v M i j) - fxVal B invTr * fxVal B (BR i j)| ≤
        1 / (2 : ℝ) ^ B := fxVal_fxMul_err hW B hinvTr_b.2 hBR_b.2 hprod_lt
    have hBR_ij_err : |fxVal B (BR i j) - ER i j| ≤ sqErr v R :=
      abs_entry_le_of_frobNormSq (sqErr_pos hv R).le hBR_err i j
    have hER_pos : 0 < ER.trace := by linarith
    have h1_ER_le : 1 / ER.trace ≤ 2 := by rw [div_le_iff₀ hER_pos]; linarith
    have hid : fxVal B (fxSubgradRaw v M i j) - subgradExact v (2 ^ R) (fxMatVal B M) i j =
        (fxVal B (fxSubgradRaw v M i j) - fxVal B invTr * fxVal B (BR i j)) +
        (fxVal B invTr - 1 / ER.trace) * fxVal B (BR i j) +
        (1 / ER.trace) * (fxVal B (BR i j) - ER i j) := by
      rw [hsubgrad_eq, Matrix.smul_apply, smul_eq_mul]; ring
    have ht2 : |(fxVal B invTr - 1 / ER.trace) * fxVal B (BR i j)| ≤
        1 / (4096 * (v : ℝ) ^ 6) := by
      rw [abs_mul]
      calc |fxVal B invTr - 1 / ER.trace| * |fxVal B (BR i j)|
          ≤ (1 / (16384 * (v : ℝ) ^ 6)) * 4 :=
            mul_le_mul hinv_approx (hBR_entry i j) (abs_nonneg _) (by positivity)
        _ = 1 / (4096 * (v : ℝ) ^ 6) := by field_simp [hvpos.ne']; ring
    have ht3 : |(1 / ER.trace) * (fxVal B (BR i j) - ER i j)| ≤
        2 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ER.trace)]
      calc (1 / ER.trace) * |fxVal B (BR i j) - ER i j|
          ≤ 2 * sqErr v R := mul_le_mul h1_ER_le hBR_ij_err (abs_nonneg _) (by norm_num)
        _ ≤ 2 * (1 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12)) :=
            mul_le_mul_of_nonneg_left hεR_le (by norm_num)
        _ = 2 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) := by ring
    have htri : |fxVal B (fxSubgradRaw v M i j) - subgradExact v (2 ^ R) (fxMatVal B M) i j| ≤
        1 / (2 : ℝ) ^ B + 1 / (4096 * (v : ℝ) ^ 6) + 2 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) := by
      rw [hid]
      have h1 := abs_add_le ((fxVal B (fxSubgradRaw v M i j) - fxVal B invTr * fxVal B (BR i j)) +
        (fxVal B invTr - 1 / ER.trace) * fxVal B (BR i j))
        ((1 / ER.trace) * (fxVal B (BR i j) - ER i j))
      have h2 := abs_add_le (fxVal B (fxSubgradRaw v M i j) - fxVal B invTr * fxVal B (BR i j))
        ((fxVal B invTr - 1 / ER.trace) * fxVal B (BR i j))
      linarith
    have hv10 : (1 : ℝ) ≤ (v : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have hv6 : (1 : ℝ) ≤ (v : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have ha : 1 / (2 : ℝ) ^ B ≤ 1 / (8192 * (v : ℝ) ^ 6) := by
      refine h1_2B.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * (8192 * (v : ℝ) ^ 6) = 8192 * (v : ℝ) ^ 6 * 1 := by ring
        _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 6 * (v : ℝ) ^ 10 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hv10
              zero_le_one (by positivity)
        _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
    have hb : 2 / ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) ≤ 1 / (8192 * (v : ℝ) ^ 6) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * (8192 * (v : ℝ) ^ 6) = (2 * 8192) * (v : ℝ) ^ 6 * 1 := by ring
        _ ≤ (2 : ℝ) ^ 58 * (v : ℝ) ^ 6 * (v : ℝ) ^ 6 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hv6
              zero_le_one (by positivity)
        _ = 1 * ((2 : ℝ) ^ 58 * (v : ℝ) ^ 12) := by ring
    have hsum : 1 / (8192 * (v : ℝ) ^ 6) + 1 / (4096 * (v : ℝ) ^ 6) +
        1 / (8192 * (v : ℝ) ^ 6) = 1 / (2048 * (v : ℝ) ^ 6) := by field_simp [hvpos.ne']; ring
    linarith
  have hraw_abs : ∀ i j : Fin v, |fxVal B (fxSubgradRaw v M i j)| ≤ 2 := fun i j => by
    have h1 := hraw_err i j; have h2 := hsubgrad_entry i j
    have hv6 : (1 : ℝ) ≤ (v : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have h3 : 1 / (2048 * (v : ℝ) ^ 6) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := abs_sub_abs_le_abs_sub (fxVal B (fxSubgradRaw v M i j))
      (subgradExact v (2 ^ R) (fxMatVal B M) i j)
    linarith
  have h2q_lt : (2 : ℝ) ^ q < 128 * (v : ℝ) ^ 2 := by
    have h1 : 1 < 64 * v ^ 2 := by have := Nat.pow_le_pow_left hv 2; omega
    have h2 : 2 ^ (q - 1) < 64 * v ^ 2 := by
      simpa only [q, tardosQExp_eq, Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 h1
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (64 * v ^ 2)
      rw [show Nat.clog 2 (64 * v ^ 2) = 0 by simp only [q, tardosQExp_eq] at h0; omega,
        pow_zero] at hle; omega
    have h3 : 2 ^ q < 128 * v ^ 2 := by
      have heq : 2 ^ q = 2 * 2 ^ (q - 1) := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_lt (α := ℝ).mpr h3
  have hquant_rel : ∀ i j : Fin v,
      |fxVal B (fxSubgradStep v M i j)| ≤ 2 ∧
      fxVal B (fxSubgradQuant v M i j) = (2 : ℝ) ^ q * fxVal B (fxSubgradStep v M i j) ∧
      |fxVal B (fxSubgradQuant v M i j) - fxVal B (fxSubgradRaw v M i j)| ≤
        (2 : ℝ) ^ q / (2 : ℝ) ^ B := fun i j => by
    have hraw_b := toInt_lt_of_fxVal_abs_le hv (M := 2)
      (by have := Nat.pow_le_pow_left hv 10; omega) (by simpa using hraw_abs i j)
    have hshr := fxShr_toInt_and_err hW q hraw_b.2
    have hshr_err := fxVal_fxShr_err hW B q hraw_b.2
    have hstep_abs : |fxVal B (fxSubgradStep v M i j)| ≤ 2 := by
      have h1R : |((fxSubgradStep v M i j).toInt : ℝ)| ≤ |((fxSubgradRaw v M i j).toInt : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs]; exact Int.cast_le.mpr hshr.2.1
      rw [fxVal_eq, abs_div, abs_of_pos h2B]
      calc |((fxSubgradStep v M i j).toInt : ℝ)| / (2 : ℝ) ^ B
          ≤ |((fxSubgradRaw v M i j).toInt : ℝ)| / (2 : ℝ) ^ B :=
            div_le_div_of_nonneg_right h1R h2B.le
        _ = |fxVal B (fxSubgradRaw v M i j)| := by rw [fxVal_eq, abs_div, abs_of_pos h2B]
        _ ≤ 2 := hraw_abs i j
    have hshl_toInt : (fxSubgradQuant v M i j).toInt =
        (fxSubgradStep v M i j).toInt * (2 ^ q : ℕ) := by
      have hprod_le : (fxSubgradStep v M i j).toInt.natAbs * 2 ^ q ≤
          (fxSubgradRaw v M i j).toInt.natAbs := by
        have hnat : (fxSubgradStep v M i j).toInt.natAbs =
            (fxSubgradRaw v M i j).toInt.natAbs / 2 ^ q := by
          change (fxShr q (fxSubgradRaw v M i j)).toInt.natAbs = _
          rw [hshr.1]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
        rw [hnat, mul_comm]; exact Nat.mul_div_le _ _
      have hraw_abs_lt : (((fxSubgradRaw v M i j).toInt.natAbs : ℕ) : ℤ) < (2 ^ (W - 1) : ℤ) := by
        rw [← Int.abs_eq_natAbs]; exact abs_lt.mpr ⟨hraw_b.2, BitVec.toInt_lt⟩
      have hprod_ltZ : (((fxSubgradStep v M i j).toInt.natAbs * 2 ^ q : ℕ) : ℤ) <
          (2 ^ (W - 1) : ℤ) := lt_of_le_of_lt (Int.ofNat_le.mpr hprod_le) hraw_abs_lt
      have habs_mul : |(fxSubgradStep v M i j).toInt * (2 ^ q : ℕ)| =
          (((fxSubgradStep v M i j).toInt.natAbs * 2 ^ q : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul, Int.abs_eq_natAbs]
      have hbounds := abs_lt.mp (habs_mul.symm ▸ hprod_ltZ)
      exact fxShl_toInt hW q hbounds.1.le hbounds.2
    have hval_quant : fxVal B (fxSubgradQuant v M i j) =
        (2 : ℝ) ^ q * fxVal B (fxSubgradStep v M i j) := by
      simp only [fxVal_eq]
      rw [hshl_toInt, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]; ring
    have hquant_err : |fxVal B (fxSubgradQuant v M i j) - fxVal B (fxSubgradRaw v M i j)| ≤
        (2 : ℝ) ^ q / (2 : ℝ) ^ B := by
      rw [hval_quant]
      have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      have hid : (2 : ℝ) ^ q * fxVal B (fxSubgradStep v M i j) - fxVal B (fxSubgradRaw v M i j) =
          (2 : ℝ) ^ q * (fxVal B (fxSubgradStep v M i j) -
            fxVal B (fxSubgradRaw v M i j) / (2 : ℝ) ^ q) := by field_simp [h2q_pos.ne']
      rw [hid, abs_mul, abs_of_pos h2q_pos]
      calc (2 : ℝ) ^ q * |fxVal B (fxSubgradStep v M i j) -
            fxVal B (fxSubgradRaw v M i j) / (2 : ℝ) ^ q|
          ≤ (2 : ℝ) ^ q * (1 / (2 : ℝ) ^ B) := mul_le_mul_of_nonneg_left hshr_err h2q_pos.le
        _ = (2 : ℝ) ^ q / (2 : ℝ) ^ B := by ring
    exact ⟨hstep_abs, hval_quant, hquant_err⟩
  have hquant_entry_err : ∀ i j : Fin v,
      |fxVal B (fxSubgradQuant v M i j) - subgradExact v (2 ^ R) (fxMatVal B M) i j| ≤
        1 / (1024 * (v : ℝ) ^ 6) := fun i j => by
    have h1 := (hquant_rel i j).2.2; have h2 := hraw_err i j
    have h3 : (2 : ℝ) ^ q / (2 : ℝ) ^ B ≤ 1 / (2048 * (v : ℝ) ^ 6) := by
      have hv8 : (1 : ℝ) ≤ (v : ℝ) ^ 8 := one_le_pow₀ (by linarith)
      calc (2 : ℝ) ^ q / (2 : ℝ) ^ B = (2 : ℝ) ^ q * (1 / (2 : ℝ) ^ B) := by ring
        _ ≤ (128 * (v : ℝ) ^ 2) * (1 / ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16)) :=
            mul_le_mul h2q_lt.le h1_2B (by positivity) (by positivity)
        _ ≤ 1 / (2048 * (v : ℝ) ^ 6) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            calc 128 * (v : ℝ) ^ 2 * (2048 * (v : ℝ) ^ 6) = (128 * 2048) * (v : ℝ) ^ 8 * 1 := by
                  ring
              _ ≤ (2 : ℝ) ^ 64 * (v : ℝ) ^ 8 * (v : ℝ) ^ 8 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hv8
                    zero_le_one (by positivity)
              _ = 1 * ((2 : ℝ) ^ 64 * (v : ℝ) ^ 16) := by ring
    have htri := abs_sub_le (fxVal B (fxSubgradQuant v M i j))
      (fxVal B (fxSubgradRaw v M i j)) (subgradExact v (2 ^ R) (fxMatVal B M) i j)
    have hsum : 1 / (2048 * (v : ℝ) ^ 6) + 1 / (2048 * (v : ℝ) ^ 6) =
        1 / (1024 * (v : ℝ) ^ 6) := by field_simp [hvpos.ne']; ring
    linarith
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ((hquant_rel i j).1).trans (by norm_num),
    fun i j => ?_, ?_, ?_⟩
  · change fxShr q (fxSubgradRaw v M i j) = fxShr q (fxSubgradRaw v M j i); rw [hraw_sym i j]
  · change fxShl q (fxShr q (fxSubgradRaw v M i j)) = fxShl q (fxShr q (fxSubgradRaw v M j i))
    rw [hraw_sym i j]
  · have h1 := hquant_entry_err i j; have h2 := hsubgrad_entry i j
    have hv6 : (1 : ℝ) ≤ (v : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have h3 : 1 / (1024 * (v : ℝ) ^ 6) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := abs_sub_abs_le_abs_sub (fxVal B (fxSubgradQuant v M i j))
      (subgradExact v (2 ^ R) (fxMatVal B M) i j)
    linarith
  · ext i j; simp only [fxMatVal_apply, Matrix.smul_apply, smul_eq_mul]
    have hrel : fxVal B (fxSubgradQuant v M i j) =
        (2 : ℝ) ^ q * fxVal B (fxSubgradStep v M i j) := (hquant_rel i j).2.1
    change fxVal B (fxSubgradStep v M i j) = (1 / (2 : ℝ) ^ q) * fxVal B (fxSubgradQuant v M i j)
    rw [hrel]
    have h2q : (2 : ℝ) ^ q ≠ 0 := by positivity
    field_simp [h2q]
  · have hfrob := frobNormSq_le_of_entry_bound
      (A := fxMatVal B (fxSubgradQuant v M) - subgradExact v (2 ^ R) (fxMatVal B M))
      (ε := 1 / (1024 * (v : ℝ) ^ 6)) (by positivity)
      (fun i j => by simpa [fxMatVal_apply] using hquant_entry_err i j)
    have hle : (v : ℝ) * (1 / (1024 * (v : ℝ) ^ 6)) ≤ 1 / (512 * (v : ℝ) ^ 4) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (v : ℝ) * (512 * (v : ℝ) ^ 4) = 512 * (v : ℝ) ^ 5 * 1 := by ring
        _ ≤ 1024 * (v : ℝ) ^ 5 * (v : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
              (by linarith) zero_le_one (by positivity)
        _ = 1 * (1024 * (v : ℝ) ^ 6) := by ring
    exact hfrob.trans (pow_le_pow_left₀ (by positivity) hle 2)

end SubgradientAccuracy

end Papers.lipics_stacs_2019_41
