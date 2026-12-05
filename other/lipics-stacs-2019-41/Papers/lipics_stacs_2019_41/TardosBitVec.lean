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

public import Papers.lipics_stacs_2019_41.TardosCircuit
public import Papers.lipics_stacs_2019_41.TardosSpectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Point BitVec Semantics and Frobenius Bounds for Tardos's Circuit

This module connects the `BitVec (tardosWidth v)` operations of `TardosCircuit.lean` to the exact
real spectral analysis of `TardosSpectral.lean`:

1. Real-valued semantics `fxVal B x = (x.toInt : ℝ) / 2 ^ B` of every two's-complement fixed-point
   primitive (`fxNeg`, `fxAbs`, `fxSlt`, `fxShr`, `fxShl`, `fxMul`, `fxClamp`, `fxSumList`,
   `fxEdgeCount`).
2. Frobenius submultiplicativity and PSD trace bounds.
3. Error analysis of renormalized matrix squaring (`fxSquaringLoop`), Newton reciprocal
   (`fxNewtonInv`), and the quantized power-method subgradient (`fxSubgradQuant`), proving
   `frobNormSq (Gt - subgradExact v (2^R) M) ≤ (1 / (512 * v^4))^2`.
4. Exact projection match `fxMatVal B (fxProjBox v G X) = projBox G (fxMatVal B X)` and PGD
   Cesàro average approximation `|fxVal B (fxPgdAvg v G) - psi hv G| ≤ 3 / (16 * v^2)`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.Circuits.Clique Cslib.BitString.Graph Matrix Finset

/-! ### Part 1: Real-Valued Semantics of Two's-Complement `BitVec` Primitives -/

section BitVecSemantics

/-- Real value represented by a two's-complement `BitVec W` at fractional scale `2 ^ B`. -/
@[expose] noncomputable def fxVal {W : ℕ} (B : ℕ) (a : BitVec W) : ℝ :=
  (a.toInt : ℝ) / (2 : ℝ) ^ B

theorem fxVal_eq {W : ℕ} (B : ℕ) (a : BitVec W) :
    fxVal B a = (a.toInt : ℝ) / (2 : ℝ) ^ B := rfl

/-- Entrywise real matrix represented by a `BitVec W` matrix at scale `2 ^ B`. -/
@[expose] noncomputable def fxMatVal {W v : ℕ} (B : ℕ) (A : Fin v → Fin v → BitVec W) :
    Matrix (Fin v) (Fin v) ℝ :=
  Matrix.of fun i j => fxVal B (A i j)

theorem fxMatVal_apply {W v : ℕ} (B : ℕ) (A : Fin v → Fin v → BitVec W) (i j : Fin v) :
    fxMatVal B A i j = fxVal B (A i j) := rfl

private theorem int_bmod_two_pow_eq {W : ℕ} (hW : 1 ≤ W) {z : ℤ}
    (hlo : -(2 ^ (W - 1) : ℤ) ≤ z) (hhi : z < (2 ^ (W - 1) : ℤ)) :
    z.bmod (2 ^ W) = z := by
  have hpow : (2 ^ W : ℕ) = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
  have hpowZ : ((2 ^ W : ℕ) : ℤ) = 2 * (2 ^ (W - 1) : ℤ) := by exact_mod_cast hpow
  rw [Int.bmod_def]
  have hhalf : (((2 ^ W : ℕ) : ℤ) + 1) / 2 = (2 ^ (W - 1) : ℤ) := by omega
  rw [hhalf]
  by_cases hz : 0 ≤ z
  · have hmod : z % (2 ^ W : ℕ) = z := Int.emod_eq_of_lt hz (by omega)
    rw [hmod]
    simp [hhi]
  · have hmod : z % (2 ^ W : ℕ) = z + (2 ^ W : ℕ) := by
      have h1 : (z + (2 ^ W : ℕ)) % (2 ^ W : ℕ) = z % (2 ^ W : ℕ) := by simp
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hge : ¬(z + ((2 ^ W : ℕ) : ℤ) < (2 ^ (W - 1) : ℤ)) := by omega
    simp only [hge, ↓reduceIte]
    omega

theorem toInt_ofInt_of_bounds {W : ℕ} (hW : 1 ≤ W) {z : ℤ}
    (hlo : -(2 ^ (W - 1) : ℤ) ≤ z) (hhi : z < (2 ^ (W - 1) : ℤ)) :
    (BitVec.ofInt W z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  exact int_bmod_two_pow_eq hW hlo hhi

theorem toInt_add_of_bounds {W : ℕ} (hW : 1 ≤ W) {a b : BitVec W}
    (hlo : -(2 ^ (W - 1) : ℤ) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < (2 ^ (W - 1) : ℤ)) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  exact int_bmod_two_pow_eq hW hlo hhi

theorem toInt_sub_of_bounds {W : ℕ} (hW : 1 ≤ W) {a b : BitVec W}
    (hlo : -(2 ^ (W - 1) : ℤ) ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt < (2 ^ (W - 1) : ℤ)) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact int_bmod_two_pow_eq hW hlo hhi

theorem fxNeg_toInt {W : ℕ} (hW : 1 ≤ W) {a : BitVec W}
    (ha : -(2 ^ (W - 1) : ℤ) < a.toInt) :
    (fxNeg a).toInt = -a.toInt := by
  have hhi : a.toInt < (2 ^ (W - 1) : ℤ) := BitVec.toInt_lt
  simpa [fxNeg_eq] using
    toInt_sub_of_bounds hW (a := 0) (b := a) (by simp; omega) (by simp; omega)

theorem msb_eq_true_iff_toInt_neg {W : ℕ} (hW : 1 ≤ W) (a : BitVec W) :
    a.msb = true ↔ a.toInt < 0 := by
  rw [BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
  have hlt := a.isLt
  split_ifs <;> omega

theorem fxAbs_toNat {W : ℕ} (hW : 1 ≤ W) {a : BitVec W}
    (ha : -(2 ^ (W - 1) : ℤ) < a.toInt) :
    (fxAbs a).toNat = a.toInt.natAbs := by
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
  have hpowZ : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 ^ (W - 1) : ℤ) := by push_cast; rfl
  rw [fxAbs_eq]
  cases hmsb : a.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnn : 0 ≤ a.toInt := by
      by_contra hlt
      push Not at hlt
      have := (msb_eq_true_iff_toInt_neg hW a).mpr hlt
      rw [hmsb] at this; cases this
    have hEq := BitVec.toInt_eq_toNat_cond a
    have hlt := a.isLt
    split_ifs at hEq <;> omega
  · simp only [↓reduceIte]
    have hneg : a.toInt < 0 := (msb_eq_true_iff_toInt_neg hW a).mp hmsb
    have hfn : (fxNeg a).toInt = -a.toInt := fxNeg_toInt hW ha
    have hEq := BitVec.toInt_eq_toNat_cond (fxNeg a)
    have hlt := (fxNeg a).isLt
    split_ifs at hEq <;> omega

/-- Flipping bit `W - 1` adds `2 ^ (W - 1)` modulo `2 ^ W`. -/
private theorem xor_msbMask_eq_add {W : ℕ} (hW : 1 ≤ W) (a : BitVec W) :
    a ^^^ ((1 : BitVec W) <<< (W - 1)) = a + ((1 : BitVec W) <<< (W - 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
  have hmask : ((1 : BitVec W) <<< (W - 1)).toNat = 2 ^ (W - 1) := by
    rw [BitVec.toNat_shiftLeft]
    have h2 : 1 ≤ 2 ^ (W - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (1 : BitVec W).toNat = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ W)]
    rw [h1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_xor, BitVec.toNat_add, hmask]
  have hlt := a.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < W
  · rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    by_cases htop : i = W - 1
    · subst htop
      rw [decide_eq_true rfl, Bool.xor_true]
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (a.toNat + 2 ^ (W - 1)) / 2 ^ (W - 1) = a.toNat / 2 ^ (W - 1) + 1 := by
        rw [Nat.add_div_right _ (by positivity)]
      rw [hdiv]
      cases hq : a.toNat / 2 ^ (W - 1) % 2 with
      | zero => simp [Nat.add_mod, hq]
      | succ n =>
        have : a.toNat / 2 ^ (W - 1) % 2 = 1 := by omega
        have hn : n = 0 := by omega
        subst hn
        simp [Nat.add_mod, this]
    · have hil : i < W - 1 := by omega
      rw [decide_eq_false (by omega), Bool.xor_false]
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ i ∣ 2 ^ (W - 1) := Nat.pow_dvd_pow 2 hil.le
      have h2dvd : 2 ∣ 2 ^ (W - 1) / 2 ^ i := by
        rw [Nat.pow_div hil.le (by norm_num)]
        exact dvd_pow_self 2 (by omega)
      rw [Nat.add_div_of_dvd_left hdvd]
      obtain ⟨q, hq⟩ := h2dvd
      rw [hq]; simp [Nat.add_mod]
  · have hge : W ≤ i := by omega
    rw [Nat.testBit_mod_two_pow]
    simp only [decide_eq_false hi, Bool.false_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hge)),
      decide_eq_false (by omega), Bool.false_xor]

theorem fxSlt_iff {W : ℕ} (hW : 1 ≤ W) (a b : BitVec W) :
    fxSlt a b = true ↔ a.toInt < b.toInt := by
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
  have hpowZ : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 ^ (W - 1) : ℤ) := by push_cast; rfl
  have hmask : ((1 : BitVec W) <<< (W - 1)).toNat = 2 ^ (W - 1) := by
    rw [BitVec.toNat_shiftLeft]
    have h2 : 1 ≤ 2 ^ (W - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (1 : BitVec W).toNat = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ W)]
    rw [h1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by omega)]
  have hshift : ∀ x : BitVec W,
      ((x ^^^ ((1 : BitVec W) <<< (W - 1))).toNat : ℤ) = x.toInt + (2 ^ (W - 1) : ℤ) := by
    intro x
    rw [xor_msbMask_eq_add hW, BitVec.toNat_add, hmask, BitVec.toInt_eq_toNat_cond]
    have hlt := x.isLt
    by_cases hx : 2 * x.toNat < 2 ^ W
    · simp only [hx, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      push_cast; omega
    · simp only [hx, ↓reduceIte]
      have hmod : (x.toNat + 2 ^ (W - 1)) % 2 ^ W = x.toNat - 2 ^ (W - 1) := by
        have h1 : x.toNat + 2 ^ (W - 1) = (x.toNat - 2 ^ (W - 1)) + 2 ^ W := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.cast_sub (by omega : 2 ^ (W - 1) ≤ x.toNat)]
      have hpowZ2 : ((2 ^ W : ℕ) : ℤ) = 2 * (2 ^ (W - 1) : ℤ) := by exact_mod_cast hpow
      omega
  rw [fxSlt_eq]
  rw [BitVec.ult_iff_toNat_lt]
  have ha := hshift a
  have hb := hshift b
  omega

theorem fxShl_toInt {W : ℕ} (hW : 1 ≤ W) (k : ℕ) {a : BitVec W}
    (hlo : -(2 ^ (W - 1) : ℤ) ≤ a.toInt * (2 ^ k : ℕ))
    (hhi : a.toInt * (2 ^ k : ℕ) < (2 ^ (W - 1) : ℤ)) :
    (fxShl k a).toInt = a.toInt * (2 ^ k : ℕ) := by
  have hEq : fxShl k a = BitVec.ofInt W (a.toInt * (2 ^ k : ℕ)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [fxShl_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
    have hmod : (a.toNat : ℤ) % (2 ^ W : ℕ) = a.toInt % (2 ^ W : ℕ) := by
      rw [BitVec.toInt_eq_toNat_cond]
      have hlt := a.isLt
      split_ifs
      · rfl
      · simp
    have hmul : ((a.toNat * 2 ^ k : ℕ) : ℤ) % (2 ^ W : ℕ) =
        (a.toInt * (2 ^ k : ℕ)) % (2 ^ W : ℕ) := by
      rw [Nat.cast_mul, Int.mul_emod, hmod, ← Int.mul_emod]
    have hnat : ((a.toNat * 2 ^ k % 2 ^ W : ℕ) : ℤ) =
        (a.toInt * (2 ^ k : ℕ)) % (2 ^ W : ℕ) := by
      rw [Int.natCast_emod]; exact hmul
    omega
  rw [hEq]
  exact toInt_ofInt_of_bounds hW hlo hhi

theorem fxShr_toInt_and_err {W : ℕ} (hW : 1 ≤ W) (k : ℕ) {a : BitVec W}
    (ha : -(2 ^ (W - 1) : ℤ) < a.toInt) :
    (fxShr k a).toInt =
      (if a.toInt < 0 then -((a.toInt.natAbs / 2 ^ k : ℕ) : ℤ)
       else ((a.toInt.natAbs / 2 ^ k : ℕ) : ℤ)) ∧
    |(fxShr k a).toInt| ≤ |a.toInt| ∧
    |((fxShr k a).toInt : ℝ) - (a.toInt : ℝ) / (2 : ℝ) ^ k| < 1 := by
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
  have hpowZ : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 ^ (W - 1) : ℤ) := by push_cast; rfl
  have hhi : a.toInt < (2 ^ (W - 1) : ℤ) := BitVec.toInt_lt
  have habs := fxAbs_toNat hW ha
  have hmag_toNat : (fxAbs a >>> k).toNat = a.toInt.natAbs / 2 ^ k := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, habs]
  have hmag_lt : (fxAbs a >>> k).toNat < 2 ^ (W - 1) := by
    rw [hmag_toNat]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hmag_toInt : (fxAbs a >>> k).toInt = ((a.toInt.natAbs / 2 ^ k : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_cond, hmag_toNat]
    simp only [show 2 * (a.toInt.natAbs / 2 ^ k) < 2 ^ W by omega, ↓reduceIte]
  have hsh : (fxShr k a).toInt =
      if a.toInt < 0 then -((a.toInt.natAbs / 2 ^ k : ℕ) : ℤ)
      else ((a.toInt.natAbs / 2 ^ k : ℕ) : ℤ) := by
    rw [fxShr_eq]
    by_cases hneg : a.toInt < 0
    · simp only [hneg, ↓reduceIte, (msb_eq_true_iff_toInt_neg hW a).mpr hneg]
      rw [fxNeg_toInt hW (by omega), hmag_toInt]
    · have hmsb : a.msb = false := by
        cases h : a.msb
        · rfl
        · exact (hneg ((msb_eq_true_iff_toInt_neg hW a).mp h)).elim
      simp only [hneg, hmsb, Bool.false_eq_true, ↓reduceIte, hmag_toInt]
  refine ⟨hsh, ?_, ?_⟩
  · have hdiv_le : a.toInt.natAbs / 2 ^ k ≤ a.toInt.natAbs := Nat.div_le_self _ _
    rw [hsh]
    split_ifs with hneg
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _), abs_of_neg hneg]; omega
    · rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (by omega)]; omega
  · have hrem : a.toInt.natAbs = 2 ^ k * (a.toInt.natAbs / 2 ^ k) + a.toInt.natAbs % 2 ^ k :=
      (Nat.div_add_mod _ _).symm
    have hmod_lt : a.toInt.natAbs % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hremR : (a.toInt.natAbs : ℝ) =
        (2 : ℝ) ^ k * ((a.toInt.natAbs / 2 ^ k : ℕ) : ℝ) + ((a.toInt.natAbs % 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hrem
    have hmodR_lt : ((a.toInt.natAbs % 2 ^ k : ℕ) : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hmod_lt
    have hmodR_nn : (0 : ℝ) ≤ ((a.toInt.natAbs % 2 ^ k : ℕ) : ℝ) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [hsh]
    split_ifs with hneg
    · have ha_eq : (a.toInt : ℝ) = -(a.toInt.natAbs : ℝ) := by
        have : a.toInt = -(a.toInt.natAbs : ℤ) := by omega
        exact_mod_cast this
      rw [Int.cast_neg, Int.cast_natCast, ha_eq, hremR]
      have hdiff : -((a.toInt.natAbs / 2 ^ k : ℕ) : ℝ) -
          -((2 : ℝ) ^ k * ((a.toInt.natAbs / 2 ^ k : ℕ) : ℝ) +
            ((a.toInt.natAbs % 2 ^ k : ℕ) : ℝ)) / (2 : ℝ) ^ k =
          ((a.toInt.natAbs % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k := by
        field_simp [h2pos.ne']; ring
      rw [hdiff, abs_of_nonneg (div_nonneg hmodR_nn h2pos.le), div_lt_one h2pos]
      exact hmodR_lt
    · have ha_eq : (a.toInt : ℝ) = (a.toInt.natAbs : ℝ) := by
        have h1 : a.toInt = (a.toInt.natAbs : ℤ) := by omega
        rw [h1]; simp
      rw [Int.cast_natCast, ha_eq, hremR]
      have hdiff : ((a.toInt.natAbs / 2 ^ k : ℕ) : ℝ) -
          ((2 : ℝ) ^ k * ((a.toInt.natAbs / 2 ^ k : ℕ) : ℝ) +
            ((a.toInt.natAbs % 2 ^ k : ℕ) : ℝ)) / (2 : ℝ) ^ k =
          -(((a.toInt.natAbs % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
        field_simp [h2pos.ne']; ring
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hmodR_nn h2pos.le), div_lt_one h2pos]
      exact hmodR_lt

theorem fxVal_fxShr_err {W : ℕ} (hW : 1 ≤ W) (B k : ℕ) {a : BitVec W}
    (ha : -(2 ^ (W - 1) : ℤ) < a.toInt) :
    |fxVal B (fxShr k a) - fxVal B a / (2 : ℝ) ^ k| ≤ 1 / (2 : ℝ) ^ B := by
  have herr := (fxShr_toInt_and_err hW k ha).2.2
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  dsimp only [fxVal]
  have heq : ((fxShr k a).toInt : ℝ) / (2 : ℝ) ^ B -
      ((a.toInt : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ k =
      (((fxShr k a).toInt : ℝ) - (a.toInt : ℝ) / (2 : ℝ) ^ k) / (2 : ℝ) ^ B := by
    field_simp [h2B.ne', h2k.ne']
  rw [heq, abs_div, abs_of_pos h2B, div_le_div_iff_of_pos_right h2B]
  exact herr.le

theorem fxMul_toInt_and_err {W : ℕ} (hW : 1 ≤ W) (B : ℕ) {a b : BitVec W}
    (ha : -(2 ^ (W - 1) : ℤ) < a.toInt) (hb : -(2 ^ (W - 1) : ℤ) < b.toInt)
    (hprod_lt : a.toInt.natAbs * b.toInt.natAbs / 2 ^ B < 2 ^ (W - 1)) :
    (fxMul B a b).toInt.natAbs = a.toInt.natAbs * b.toInt.natAbs / 2 ^ B ∧
    |((fxMul B a b).toInt : ℝ) - ((a.toInt : ℝ) * (b.toInt : ℝ)) / (2 : ℝ) ^ B| < 1 := by
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
  have hpowZ : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 ^ (W - 1) : ℤ) := by push_cast; rfl
  have habs_a := fxAbs_toNat hW ha
  have habs_b := fxAbs_toNat hW hb
  set ua := fxAbs a
  set ub := fxAbs b
  set prod : BitVec (W + W) := ua.setWidth (W + W) * ub.setWidth (W + W)
  set mag : BitVec W := (prod >>> B).setWidth W
  have hprod_toNat : prod.toNat = a.toInt.natAbs * b.toInt.natAbs := by
    have hua_lt : ua.toNat < 2 ^ W := ua.isLt
    have hub_lt : ub.toNat < 2 ^ W := ub.isLt
    have hmul_lt : ua.toNat * ub.toNat < 2 ^ (W + W) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hua_lt hub_lt
    simp only [prod, BitVec.toNat_mul, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hua_lt (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hub_lt (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.mod_eq_of_lt hmul_lt, habs_a, habs_b]
  have hmag_toNat : mag.toNat = a.toInt.natAbs * b.toInt.natAbs / 2 ^ B := by
    simp only [mag, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      hprod_toNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hmag_toInt : mag.toInt = ((a.toInt.natAbs * b.toInt.natAbs / 2 ^ B : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_cond, hmag_toNat]
    simp only [show 2 * (a.toInt.natAbs * b.toInt.natAbs / 2 ^ B) < 2 ^ W by omega, ↓reduceIte]
  have hres_toInt : (fxMul B a b).toInt =
      if (a.msb ^^ b.msb) then -((a.toInt.natAbs * b.toInt.natAbs / 2 ^ B : ℕ) : ℤ)
      else ((a.toInt.natAbs * b.toInt.natAbs / 2 ^ B : ℕ) : ℤ) := by
    change (if a.msb ^^ b.msb then fxNeg mag else mag).toInt = _
    cases hx : (a.msb ^^ b.msb)
    · simp [hmag_toInt]
    · simp only [↓reduceIte]
      rw [fxNeg_toInt hW (by omega), hmag_toInt]
  refine ⟨by rw [hres_toInt]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast], ?_⟩
  set P := a.toInt.natAbs * b.toInt.natAbs
  have hrem : (P : ℝ) = (2 : ℝ) ^ B * ((P / 2 ^ B : ℕ) : ℝ) + ((P % 2 ^ B : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod P (2 ^ B)).symm
  have hmod_lt : ((P % 2 ^ B : ℕ) : ℝ) < (2 : ℝ) ^ B := by
    exact_mod_cast Nat.mod_lt P (by positivity : 0 < 2 ^ B)
  have hmod_nn : (0 : ℝ) ≤ ((P % 2 ^ B : ℕ) : ℝ) := by positivity
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hsign : (a.toInt : ℝ) * (b.toInt : ℝ) =
      if (a.msb ^^ b.msb) then -(P : ℝ) else (P : ℝ) := by
    by_cases ha0 : a.toInt < 0 <;> by_cases hb0 : b.toInt < 0
    · rw [(msb_eq_true_iff_toInt_neg hW a).mpr ha0, (msb_eq_true_iff_toInt_neg hW b).mpr hb0]
      simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, P, Nat.cast_mul]
      have h1 : (a.toInt : ℝ) = -(a.toInt.natAbs : ℝ) := by
        exact_mod_cast (show a.toInt = -(a.toInt.natAbs : ℤ) by omega)
      have h2 : (b.toInt : ℝ) = -(b.toInt.natAbs : ℝ) := by
        exact_mod_cast (show b.toInt = -(b.toInt.natAbs : ℤ) by omega)
      rw [h1, h2]; ring
    · have hmb : b.msb = false := by
        cases h : b.msb
        · rfl
        · exact (hb0 ((msb_eq_true_iff_toInt_neg hW b).mp h)).elim
      rw [(msb_eq_true_iff_toInt_neg hW a).mpr ha0, hmb]
      simp only [Bool.xor_false, ↓reduceIte, P, Nat.cast_mul]
      have h1 : (a.toInt : ℝ) = -(a.toInt.natAbs : ℝ) := by
        exact_mod_cast (show a.toInt = -(a.toInt.natAbs : ℤ) by omega)
      have h2 : (b.toInt : ℝ) = (b.toInt.natAbs : ℝ) := by
        have h : b.toInt = (b.toInt.natAbs : ℤ) := by omega
        rw [h]; simp
      rw [h1, h2]; ring
    · have hma : a.msb = false := by
        cases h : a.msb
        · rfl
        · exact (ha0 ((msb_eq_true_iff_toInt_neg hW a).mp h)).elim
      rw [hma, (msb_eq_true_iff_toInt_neg hW b).mpr hb0]
      simp only [Bool.false_xor, ↓reduceIte, P, Nat.cast_mul]
      have h1 : (a.toInt : ℝ) = (a.toInt.natAbs : ℝ) := by
        have h : a.toInt = (a.toInt.natAbs : ℤ) := by omega
        rw [h]; simp
      have h2 : (b.toInt : ℝ) = -(b.toInt.natAbs : ℝ) := by
        exact_mod_cast (show b.toInt = -(b.toInt.natAbs : ℤ) by omega)
      rw [h1, h2]; ring
    · have hma : a.msb = false := by
        cases h : a.msb
        · rfl
        · exact (ha0 ((msb_eq_true_iff_toInt_neg hW a).mp h)).elim
      have hmb : b.msb = false := by
        cases h : b.msb
        · rfl
        · exact (hb0 ((msb_eq_true_iff_toInt_neg hW b).mp h)).elim
      rw [hma, hmb]
      simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, P, Nat.cast_mul]
      have h1 : (a.toInt : ℝ) = (a.toInt.natAbs : ℝ) := by
        have h : a.toInt = (a.toInt.natAbs : ℤ) := by omega
        rw [h]; simp
      have h2 : (b.toInt : ℝ) = (b.toInt.natAbs : ℝ) := by
        have h : b.toInt = (b.toInt.natAbs : ℤ) := by omega
        rw [h]; simp
      rw [h1, h2]
  rw [hres_toInt, hsign]
  cases hx : (a.msb ^^ b.msb)
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    rw [hrem]
    have hdiff : ((P / 2 ^ B : ℕ) : ℝ) -
        ((2 : ℝ) ^ B * ((P / 2 ^ B : ℕ) : ℝ) + ((P % 2 ^ B : ℕ) : ℝ)) / (2 : ℝ) ^ B =
        -(((P % 2 ^ B : ℕ) : ℝ) / (2 : ℝ) ^ B) := by field_simp [h2B.ne']; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hmod_nn h2B.le), div_lt_one h2B]
    exact hmod_lt
  · simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast]
    rw [hrem]
    have hdiff : -((P / 2 ^ B : ℕ) : ℝ) -
        -((2 : ℝ) ^ B * ((P / 2 ^ B : ℕ) : ℝ) + ((P % 2 ^ B : ℕ) : ℝ)) / (2 : ℝ) ^ B =
        ((P % 2 ^ B : ℕ) : ℝ) / (2 : ℝ) ^ B := by field_simp [h2B.ne']; ring
    rw [hdiff, abs_of_nonneg (div_nonneg hmod_nn h2B.le), div_lt_one h2B]
    exact hmod_lt

theorem fxVal_fxMul_err {W : ℕ} (hW : 1 ≤ W) (B : ℕ) {a b : BitVec W}
    (ha : -(2 ^ (W - 1) : ℤ) < a.toInt) (hb : -(2 ^ (W - 1) : ℤ) < b.toInt)
    (hprod_lt : a.toInt.natAbs * b.toInt.natAbs / 2 ^ B < 2 ^ (W - 1)) :
    |fxVal B (fxMul B a b) - fxVal B a * fxVal B b| ≤ 1 / (2 : ℝ) ^ B := by
  have herr := (fxMul_toInt_and_err hW B ha hb hprod_lt).2
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  dsimp only [fxVal]
  have heq : ((fxMul B a b).toInt : ℝ) / (2 : ℝ) ^ B -
      ((a.toInt : ℝ) / (2 : ℝ) ^ B) * ((b.toInt : ℝ) / (2 : ℝ) ^ B) =
      (((fxMul B a b).toInt : ℝ) - ((a.toInt : ℝ) * (b.toInt : ℝ)) / (2 : ℝ) ^ B) /
        (2 : ℝ) ^ B := by field_simp [h2B.ne']
  rw [heq, abs_div, abs_of_pos h2B, div_le_div_iff_of_pos_right h2B]
  exact herr.le

theorem fxMul_zero_toInt {W : ℕ} (hW : 1 ≤ W) {a b : BitVec W}
    (ha : -(2 ^ (W - 1) : ℤ) < a.toInt) (hb : -(2 ^ (W - 1) : ℤ) < b.toInt)
    (hprod_lt : a.toInt.natAbs * b.toInt.natAbs < 2 ^ (W - 1)) :
    (fxMul 0 a b).toInt = a.toInt * b.toInt := by
  have herr := (fxMul_toInt_and_err hW 0 ha hb (by simpa using hprod_lt)).2
  simp only [pow_zero, div_one] at herr
  have hR : |(((fxMul 0 a b).toInt - a.toInt * b.toInt : ℤ) : ℝ)| < 1 := by
    push_cast; exact herr
  have hZ : |(fxMul 0 a b).toInt - a.toInt * b.toInt| < 1 := by exact_mod_cast hR
  have h1 := abs_lt.mp hZ
  omega

theorem fxClamp_toInt {W : ℕ} (hW : 1 ≤ W) {lo hi a : BitVec W} (hle : lo.toInt ≤ hi.toInt) :
    (fxClamp lo hi a).toInt = max lo.toInt (min hi.toInt a.toInt) := by
  rw [fxClamp_eq]
  by_cases h1 : hi.toInt < a.toInt
  · have h1t : fxSlt hi a = true := (fxSlt_iff hW hi a).mpr h1
    have h2 : fxSlt hi lo = false := by
      cases h : fxSlt hi lo
      · rfl
      · have := (fxSlt_iff hW hi lo).mp h; omega
    simp only [h1t, ↓reduceIte, h2, Bool.false_eq_true, min_eq_left h1.le, max_eq_right hle]
  · have h1f : fxSlt hi a = false := by
      cases h : fxSlt hi a
      · rfl
      · exact (h1 ((fxSlt_iff hW hi a).mp h)).elim
    simp only [h1f, Bool.false_eq_true, ↓reduceIte, min_eq_right (not_lt.mp h1)]
    by_cases h2 : a.toInt < lo.toInt
    · simp only [(fxSlt_iff hW a lo).mpr h2, ↓reduceIte, max_eq_left h2.le]
    · have h2f : fxSlt a lo = false := by
        cases h : fxSlt a lo
        · rfl
        · exact (h2 ((fxSlt_iff hW a lo).mp h)).elim
      simp only [h2f, Bool.false_eq_true, ↓reduceIte, max_eq_right (not_lt.mp h2)]

theorem fxSumList_toInt {W : ℕ} (hW : 1 ≤ W) (l : List (BitVec W))
    (hbound : (l.map fun x => x.toInt.natAbs).sum < 2 ^ (W - 1)) :
    (fxSumList l).toInt = (l.map BitVec.toInt).sum := by
  have hpowZ : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 ^ (W - 1) : ℤ) := by push_cast; rfl
  induction l with
  | nil => simp [fxSumList_eq]
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons] at hbound ⊢
    have htl := ih (by omega)
    have htl_abs : (fxSumList tl).toInt.natAbs ≤ (tl.map fun x => x.toInt.natAbs).sum := by
      rw [htl]
      clear ih htl hbound
      induction tl with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.map_cons, List.sum_cons]
        have := Int.natAbs_add_le b.toInt (bs.map BitVec.toInt).sum
        omega
    change (a + fxSumList tl).toInt = a.toInt + (tl.map BitVec.toInt).sum
    rw [toInt_add_of_bounds hW (by omega) (by omega), htl]

theorem fxSumList_finRange_toInt {W m : ℕ} (hW : 1 ≤ W) (f : Fin m → BitVec W)
    (hbound : ∑ i : Fin m, (f i).toInt.natAbs < 2 ^ (W - 1)) :
    (fxSumList ((List.finRange m).map f)).toInt = ∑ i : Fin m, (f i).toInt := by
  have hsum_nat : (((List.finRange m).map f).map fun x => x.toInt.natAbs).sum =
      ∑ i : Fin m, (f i).toInt.natAbs := by
    rw [List.map_map, Fin.sum_univ_def]; rfl
  have hsum_int : (((List.finRange m).map f).map BitVec.toInt).sum =
      ∑ i : Fin m, (f i).toInt := by
    rw [List.map_map, Fin.sum_univ_def]; rfl
  rw [fxSumList_toInt hW _ (hsum_nat ▸ hbound), hsum_int]

theorem fxEdgeCount_toInt {v : ℕ} (_hv : 2 ≤ v) (G : BitString (edgeCount v)) :
    (fxEdgeCount v G).toInt =
      ((Finset.univ.filter fun e : Fin (edgeCount v) => G e = true).card : ℤ) := by
  let W := tardosWidth v
  have hW : 1 ≤ W := one_le_tardosWidth v
  have hW64 : 64 ≤ W := by simp only [W, tardosWidth_eq, tardosFracBits_eq]; omega
  have hE : edgeCount v < 2 ^ (W - 1) := by
    have h1 : edgeCount v ≤ v ^ 2 := by
      rw [edgeCount_eq_choose, Nat.choose_two_right]
      calc v * (v - 1) / 2 ≤ v * (v - 1) := Nat.div_le_self _ _
        _ ≤ v * v := Nat.mul_le_mul_left v (Nat.sub_le v 1)
        _ = v ^ 2 := by ring
    have hvlog : v ≤ 2 ^ Nat.clog 2 v := Nat.le_pow_clog (by norm_num) v
    have h2 : v ^ 2 ≤ 2 ^ (2 * Nat.clog 2 v) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hvlog 2
    have h3 : 2 * Nat.clog 2 v < W - 1 := by
      simp only [W, tardosWidth_eq, tardosFracBits_eq]; omega
    exact lt_of_le_of_lt (h1.trans h2) (Nat.pow_lt_pow_right (by norm_num) h3)
  have hentry : ∀ e : Fin (edgeCount v),
      ((BitVec.ofBool (G e)).setWidth W).toInt = if G e then 1 else 0 := by
    intro e
    have h2W : 2 ≤ 2 ^ (W - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
    cases h : G e
    · simp [BitVec.ofBool]
    · simp only [BitVec.ofBool, ↓reduceIte, Bool.cond_true]
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
      have h1 : (1 : BitVec 1).toNat = 1 := by decide
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      simp only [show 2 * 1 < 2 ^ W by omega, ↓reduceIte]
      rfl
  have hbound : ∑ e : Fin (edgeCount v), ((BitVec.ofBool (G e)).setWidth W).toInt.natAbs <
      2 ^ (W - 1) := by
    have hle : ∑ e : Fin (edgeCount v), ((BitVec.ofBool (G e)).setWidth W).toInt.natAbs ≤
        edgeCount v := by
      calc ∑ e : Fin (edgeCount v), ((BitVec.ofBool (G e)).setWidth W).toInt.natAbs
          ≤ ∑ _e : Fin (edgeCount v), 1 := Finset.sum_le_sum fun e _ => by
            rw [hentry e]; split_ifs <;> simp
        _ = edgeCount v := by simp
    omega
  rw [fxEdgeCount_eq]
  rw [fxSumList_finRange_toInt hW _ hbound]
  simp_rw [hentry]
  simp only [Finset.sum_boole]

end BitVecSemantics

/-! ### Part 2: Matrix Frobenius Bounds & Parameter Inequalities -/

section MatrixAndParamBounds

theorem frobNormSq_mul_le {v : ℕ} (A B : Matrix (Fin v) (Fin v) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  simp only [frobNormSq_eq, frobInner_eq, Matrix.mul_apply]
  have hentry : ∀ i j : Fin v,
      (∑ k : Fin v, A i k * B k j) * (∑ k : Fin v, A i k * B k j) ≤
        (∑ k : Fin v, (A i k) ^ 2) * (∑ k : Fin v, (B k j) ^ 2) := fun i j => by
    rw [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
  calc ∑ i : Fin v, ∑ j : Fin v, (∑ k : Fin v, A i k * B k j) * (∑ k : Fin v, A i k * B k j)
      ≤ ∑ i : Fin v, ∑ j : Fin v, (∑ k : Fin v, (A i k) ^ 2) * (∑ k : Fin v, (B k j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i : Fin v, ∑ k : Fin v, (A i k) ^ 2) * (∑ j : Fin v, ∑ k : Fin v, (B k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin v, ∑ k : Fin v, A i k * A i k) * (∑ k : Fin v, ∑ j : Fin v, B k j * B k j) := by
        simp only [sq]
        congr 1
        exact Finset.sum_comm

theorem frobNormSq_add_le {v : ℕ} {A B : Matrix (Fin v) (Fin v) ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : frobNormSq A ≤ a ^ 2) (hB : frobNormSq B ≤ b ^ 2) :
    frobNormSq (A + B) ≤ (a + b) ^ 2 := by
  have h1 : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    simp only [frobNormSq_eq, frobInner_add_left, frobInner_add_right, frobInner_comm B A]; ring
  have h2 := (abs_le.mp (abs_frobInner_le ha hb hA hB)).2
  nlinarith

theorem abs_entry_le_of_frobNormSq {v : ℕ} {A : Matrix (Fin v) (Fin v) ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hA : frobNormSq A ≤ r ^ 2) (i j : Fin v) : |A i j| ≤ r := by
  have h1 : (A i j) ^ 2 ≤ frobNormSq A := by
    calc (A i j) ^ 2 = A i j * A i j := sq _
      _ ≤ ∑ j' : Fin v, A i j' * A i j' :=
          Finset.single_le_sum (fun j' _ => mul_self_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin v, ∑ j' : Fin v, A i' j' * A i' j' :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (Finset.mem_univ i)
  nlinarith [sq_abs (A i j), abs_nonneg (A i j)]

theorem abs_trace_le_of_frobNormSq {v : ℕ} {A : Matrix (Fin v) (Fin v) ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hA : frobNormSq A ≤ r ^ 2) : |A.trace| ≤ (v : ℝ) * r := by
  have h1 : |A.trace| ≤ ∑ i : Fin v, |A i i| := by
    simpa [Matrix.trace, Matrix.diag] using Finset.abs_sum_le_sum_abs (fun i : Fin v => A i i)
      Finset.univ
  calc |A.trace| ≤ ∑ i : Fin v, |A i i| := h1
    _ ≤ ∑ _i : Fin v, r := Finset.sum_le_sum fun i _ => abs_entry_le_of_frobNormSq hr hA i i
    _ = (v : ℝ) * r := by simp

theorem frobNormSq_le_of_entry_bound {v : ℕ} {A : Matrix (Fin v) (Fin v) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i j : Fin v, |A i j| ≤ ε) :
    frobNormSq A ≤ ((v : ℝ) * ε) ^ 2 := by
  calc frobNormSq A = ∑ i : Fin v, ∑ j : Fin v, (A i j) ^ 2 := by
        simp only [frobNormSq_eq, frobInner_eq, sq]
    _ ≤ ∑ _i : Fin v, ∑ _j : Fin v, ε ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have := h i j
          nlinarith [sq_abs (A i j), abs_nonneg (A i j)]
    _ = ((v : ℝ) * ε) ^ 2 := by simp; ring

theorem trace_sq_bounds_of_psd_pow {v : ℕ} (_hv : 1 ≤ v) {G : BitString (edgeCount v)}
    {M : Matrix (Fin v) (Fin v) ℝ} (hM_box : M ∈ BoxDomain G) (hM : M.IsHermitian)
    (c : ℝ) (hc : 0 < c) (p : ℕ) :
    let E := c • (M + spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ)) ^ p
    E.IsHermitian ∧
    frobNormSq E = (E * E).trace ∧
    (E.trace) ^ 2 ≤ (v : ℝ) * (E * E).trace ∧
    (E * E).trace ≤ (E.trace) ^ 2 := by
  intro E
  let U : Matrix (Fin v) (Fin v) ℝ := hM.eigenvectorUnitary
  have hU_l : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU_r : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  let μ : Fin v → ℝ := fun i => hM.eigenvalues i + spectralShift v
  have hμ_ge1 : ∀ i, 1 ≤ μ i := fun i => by
    have h := (abs_le.mp (abs_eigenvalues_le_sq_of_mem_boxDomain hM_box hM i)).1
    dsimp only [μ]; rw [spectralShift_eq]; linarith
  have hpow : (M + spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ)) ^ p =
      U * diagonal (fun i => (μ i) ^ p) * Uᵀ := by
    -- Direct induction on p using spectral theorem
    have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hM.spectral_theorem
    have hA : M + spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ) = U * diagonal μ * Uᵀ := by
      have hd : diagonal (fun _ : Fin v => spectralShift v) =
          spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have h1 : spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ) =
          U * diagonal (fun _ => spectralShift v) * Uᵀ := by
        rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_r]
      conv_lhs => rw [hspec, h1]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, μ]
    rw [hA]
    induction p with
    | zero => simp [U, hU_r]
    | succ q ih =>
      rw [pow_succ, ih]
      calc U * diagonal (fun i => (μ i) ^ q) * Uᵀ * (U * diagonal μ * Uᵀ)
          = U * diagonal (fun i => (μ i) ^ q) * (Uᵀ * U) * diagonal μ * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => (μ i) ^ q) * diagonal μ) * Uᵀ := by
            rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => (μ i) ^ (q + 1)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp only [pow_succ]
  let lam : Fin v → ℝ := fun i => c * (μ i) ^ p
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => mul_nonneg hc.le (pow_nonneg (by linarith [hμ_ge1 i]) p)
  have hE_eq : E = U * diagonal lam * Uᵀ := by
    dsimp only [E]
    rw [hpow, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, lam]
  have hE_herm : E.IsHermitian := by
    rw [hE_eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hE_tr : E.trace = ∑ i : Fin v, lam i := by
    rw [hE_eq, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
  have hE2_eq : E * E = U * diagonal (fun i => (lam i) ^ 2) * Uᵀ := by
    rw [hE_eq]
    calc U * diagonal lam * Uᵀ * (U * diagonal lam * Uᵀ)
        = U * diagonal lam * (Uᵀ * U) * diagonal lam * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal lam * diagonal lam) * Uᵀ := by
          rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => (lam i) ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; simp [sq]
  have hE2_tr : (E * E).trace = ∑ i : Fin v, (lam i) ^ 2 := by
    rw [hE2_eq, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
  refine ⟨hE_herm, by rw [frobNormSq_eq, frobInner_eq_trace_mul hE_herm], ?_, ?_⟩
  · rw [hE_tr, hE2_tr]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin v))
      (fun _ => (1 : ℝ)) lam
    simpa [Finset.card_univ, Fintype.card_fin] using hcs
  · rw [hE_tr, hE2_tr]
    have hterm : ∀ i : Fin v, (lam i) ^ 2 ≤ lam i * ∑ j : Fin v, lam j := fun i => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hlam_nn j) (Finset.mem_univ i)) (hlam_nn i)
    calc ∑ i : Fin v, (lam i) ^ 2 ≤ ∑ i : Fin v, lam i * ∑ j : Fin v, lam j :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin v, lam i) ^ 2 := by rw [← Finset.sum_mul, sq]

theorem two_pow_fracBits_ge {v : ℕ} (_hv : 2 ≤ v) :
    ((64 * v) ^ tardosPExp v * v ^ 16 * 2 ^ 64 : ℕ) ≤ 2 ^ tardosFracBits v := by
  have h1 : 64 * v ≤ 2 ^ (Nat.clog 2 (64 * v) + 1) :=
    (Nat.le_pow_clog (by norm_num) (64 * v)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (64 * v) ^ tardosPExp v ≤ 2 ^ ((Nat.clog 2 (64 * v) + 1) * tardosPExp v) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h1 _
  have h3 : v ^ 16 ≤ 2 ^ (16 * Nat.clog 2 v) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) v) 16
  rw [tardosFracBits_eq]
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul h2 h3) le_rfl

theorem two_pow_headroom_ge {v : ℕ} (_hv : 2 ≤ v) :
    (2 ^ tardosFracBits v * v ^ 12 * 2 ^ 62 : ℕ) ≤ 2 ^ (tardosWidth v - 2) := by
  have h1 : v ^ 12 ≤ 2 ^ (12 * Nat.clog 2 v) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) v) 12
  have hsub : tardosWidth v - 2 = tardosFracBits v + 12 * Nat.clog 2 v + 62 := by
    simp only [tardosWidth_eq, tardosFracBits_eq]; omega
  rw [hsub, pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) le_rfl

theorem two_pow_width_sub_one_ge {v : ℕ} (hv : 2 ≤ v) :
    (2 ^ tardosFracBits v * v ^ 12 * 2 ^ 63 : ℕ) ≤ 2 ^ (tardosWidth v - 1) := by
  have h := two_pow_headroom_ge hv
  have hW : 2 ≤ tardosWidth v := by simp only [tardosWidth_eq, tardosFracBits_eq]; omega
  have heq : 2 ^ (tardosWidth v - 1) = 2 ^ (tardosWidth v - 2) * 2 := by
    rw [show tardosWidth v - 1 = (tardosWidth v - 2) + 1 by omega, pow_succ]
  rw [heq]
  calc 2 ^ tardosFracBits v * v ^ 12 * 2 ^ 63
      = 2 ^ tardosFracBits v * v ^ 12 * 2 ^ 62 * 2 := by ring
    _ ≤ 2 ^ (tardosWidth v - 2) * 2 := Nat.mul_le_mul_right 2 h

theorem toInt_lt_of_fxVal_abs_le {v : ℕ} (hv : 2 ≤ v) {a : BitVec (tardosWidth v)}
    {M : ℕ} (hM : M ≤ v ^ 10) (habs : |fxVal (tardosFracBits v) a| ≤ (M : ℝ)) :
    a.toInt.natAbs ≤ M * 2 ^ tardosFracBits v ∧
    -(2 ^ (tardosWidth v - 1) : ℤ) < a.toInt := by
  have h2B : (0 : ℝ) < (2 : ℝ) ^ tardosFracBits v := by positivity
  have h1 : |(a.toInt : ℝ)| ≤ (M : ℝ) * (2 : ℝ) ^ tardosFracBits v := by
    dsimp only [fxVal] at habs
    rw [abs_div, abs_of_pos h2B, div_le_iff₀ h2B] at habs
    exact habs
  have hnat : a.toInt.natAbs ≤ M * 2 ^ tardosFracBits v := by
    have habs_eq : (a.toInt.natAbs : ℝ) = |(a.toInt : ℝ)| := by
      by_cases h0 : 0 ≤ a.toInt
      · have h0R : (0 : ℝ) ≤ (a.toInt : ℝ) := by rw [← Int.cast_zero]; exact Int.cast_le.mpr h0
        rw [abs_of_nonneg h0R]
        have hz : (a.toInt.natAbs : ℤ) = a.toInt := Int.natAbs_of_nonneg h0
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hz
      · have h0R : (a.toInt : ℝ) < 0 := by
          rw [← Int.cast_zero]; exact Int.cast_lt.mpr (not_le.mp h0)
        rw [abs_of_neg h0R]
        have hz : (a.toInt.natAbs : ℤ) = -a.toInt := by omega
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℝ) hz
    have hR : (a.toInt.natAbs : ℝ) ≤ ((M * 2 ^ tardosFracBits v : ℕ) : ℝ) := by
      rw [habs_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact h1
    exact Nat.cast_le.mp hR
  have hhr := two_pow_width_sub_one_ge hv
  have hv1 : 1 ≤ v := by omega
  have hlt : M * 2 ^ tardosFracBits v < 2 ^ (tardosWidth v - 1) := by
    have hv10 : v ^ 10 ≤ v ^ 12 := Nat.pow_le_pow_right hv1 (by norm_num)
    have h2B1 : 1 ≤ 2 ^ tardosFracBits v := Nat.one_le_pow _ _ (by norm_num)
    have hv12 : 1 ≤ v ^ 12 := Nat.one_le_pow _ _ hv1
    calc M * 2 ^ tardosFracBits v ≤ v ^ 12 * 2 ^ tardosFracBits v :=
          Nat.mul_le_mul_right _ (hM.trans hv10)
      _ = 2 ^ tardosFracBits v * v ^ 12 * 1 := by ring
      _ < 2 ^ tardosFracBits v * v ^ 12 * 2 ^ 63 :=
          Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.mul_pos h2B1 hv12)
      _ ≤ 2 ^ (tardosWidth v - 1) := hhr
  have hltZ : ((M * 2 ^ tardosFracBits v : ℕ) : ℤ) < (2 ^ (tardosWidth v - 1) : ℤ) := by
    have h := Int.ofNat_lt.mpr hlt
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  exact ⟨hnat, by omega⟩

end MatrixAndParamBounds


end Papers.lipics_stacs_2019_41
