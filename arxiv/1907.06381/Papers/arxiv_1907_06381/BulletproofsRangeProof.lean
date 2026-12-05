module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Morais, Tommy Koens, Cees van Wijk,
   Aleksei Koren, "A Survey on Zero Knowledge Range Proofs and Applications", arXiv:1907.06381,
   https://arxiv.org/abs/1907.06381. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_06381.BulletproofsIPA
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bulletproofs Range Proof Argument (Section 4.3.3)

This module formalizes the Bulletproofs range-proof argument (Section 4.3.3, `main.tex:795-910`),
covering Equations (2)–(6) (`compl1`, `compl2`, `eq1`, `eqt1`, `eqt2`) and Algorithms 25–26
(`prpalg`, `vrpalg`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* **Bit decomposition & range encoding (`main.tex:797-831`)**: `bitVec`, `bitComplement`,
  `bpDelta`.
* **Blinded vector polynomials (`main.tex:832-855`)**: `bpPolyL`, `bpPolyR`, `bpT0`, `bpT1`,
  `bpT2`.
* **Algorithms 25–26 (`prpalg`, `vrpalg`, `main.tex:856-909`)**: `scaledH`, `RPHashes`, `RPCoins`,
  `RPProof`, `proveRP`, `verifyRP`.

## Main results

* `innerProd_bitVec_powersTwo`, `hadamard_bitVec_complement`: exact bit-vector representation for
  every `v < 2^n`.
* `range_innerProd_eq`: Equation (4) (`\label{eq1}`, `main.tex:826`).
* `bit_conditions_of_range_innerProd`: converse / polynomial-identity soundness — if Equation (4)
  holds over all `y, z ∈ ZMod p` (`3 ≤ p`, `n ≤ p`), then `a_L ∈ {0, 1}^n`, `a_R = a_L - 1^n`,
  `⟨a_L, 2^n⟩ = v`, and `∃ vNat < 2^n, (vNat : ZMod p) = v`.
* `bpPolyT_eval_eq`, `bpT0_eq_of_bit_conditions`: exact polynomial identity for `t(X)`.
* `verifyRP_out1_proveRP`, `verifyRP_out2_proveRP`, `verifyRP_proveRP`: end-to-end completeness of
  Bulletproofs `Prove_RP` / `Verify_RP` for all `n = 2^k` and `v ∈ [0, 2^n)`.
* `compl2_bitflip_fails_eq1`, `eqt1_literal_missing_z2_fails`, `verifyRP_literal_unscaled_H_fails`:
  concrete witnesses for the compiled-source discrepancies at `main.tex:804, 847, 880`.
* `rp_nonvacuity_zmod17`: unconditional intended-domain witness on `ZMod 17`, `n = 4`, `v = 11`.
-/

public section

namespace Papers.arxiv_1907_06381

open Polynomial

/-! ### Bit Decomposition and Equations (2)–(4) (`main.tex:797-831`) -/

section BitEncoding

variable {p : ℕ} [Fact p.Prime]

/-- Bit-decomposition vector `a_L ∈ {0, 1}^n ⊂ (ZMod p)^n` of a natural number `v`
(`main.tex:800`). -/
def bitVec (n v : ℕ) : Fin n → ZMod p :=
  fun i => if Nat.testBit v i.val then 1 else 0

/-- Field complement vector `a_R = a_L - 1^n ∈ (ZMod p)^n` (`main.tex:820, 863`). -/
def bitComplement {n : ℕ} (aL : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => aL i - 1

/-- Every entry of `bitVec n v` is `0` or `1`. -/
theorem bitVec_mem_zero_one (n v : ℕ) (i : Fin n) :
    bitVec (p := p) n v i = 0 ∨ bitVec (p := p) n v i = 1 := by
  unfold bitVec
  cases Nat.testBit v i.val <;> simp

/-- Equation (2) (`\label{compl1}`, `main.tex:808`): `a_L ∘ a_R = 0^n` for `a_R = a_L - 1^n`. -/
theorem hadamard_bitVec_complement (n v : ℕ) :
    hadamard (bitVec (p := p) n v) (bitComplement (bitVec (p := p) n v)) = 0 := by
  funext i
  rcases bitVec_mem_zero_one (p := p) n v i with h | h <;>
    simp [hadamard_apply, bitComplement, h]

/-- Exact binary reconstruction (`main.tex:802`): for `v < 2^n`, `⟨a_L, 2^n⟩ = v` in `ZMod p`. -/
theorem innerProd_bitVec_powersTwo :
    ∀ (n v : ℕ), v < 2 ^ n →
      innerProd (bitVec (p := p) n v) (powersVec (2 : ZMod p) n) = (v : ZMod p) := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp only [pow_zero] at hv
    have hv0 : v = 0 := by omega
    subst hv0
    simp [innerProd_eq_sum]
  | succ k ih =>
    intro v hv
    rw [innerProd_eq_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, powersVec_apply, pow_succ']
    have hdiv : v / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    have hbit0 : bitVec (p := p) (k + 1) v 0 = ((v % 2 : ℕ) : ZMod p) := by
      simp only [bitVec, Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
    have htail : ∑ i : Fin k, bitVec (p := p) (k + 1) v i.succ * (2 * (2 : ZMod p) ^ i.val) =
        2 * innerProd (bitVec (p := p) k (v / 2)) (powersVec (2 : ZMod p) k) := by
      rw [innerProd_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb : bitVec (p := p) (k + 1) v i.succ = bitVec (p := p) k (v / 2) i := by
        simp only [bitVec, Fin.val_succ, Nat.testBit_succ]
      rw [hb, powersVec_apply]
      ring
    rw [hbit0, htail, ih (v / 2) hdiv]
    have hnat : v % 2 + 2 * (v / 2) = v := Nat.mod_add_div v 2
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast

/-- Bulletproofs offset scalar `δ(y, z) = (z - z^2) ⟨1^n, y^n⟩ - z^3 ⟨1^n, 2^n⟩`
(`main.tex:829`). -/
def bpDelta (y z : ZMod p) (n : ℕ) : ZMod p :=
  (z - z ^ 2) * innerProd (onesVec n) (powersVec y n) -
    z ^ 3 * innerProd (onesVec n) (powersVec 2 n)

/-- Exact polynomial expansion of `⟨a_L - z·1^n, y^n ∘ (a_R + z·1^n) + z^2·2^n⟩ - (z^2 v + δ(y, z))`
as a quadratic in `z` (valid for arbitrary `a_L, a_R, v, y, z`). -/
theorem range_innerProd_sub_eq {n : ℕ} (aL aR : Fin n → ZMod p) (v y z : ZMod p) :
    innerProd (aL - z • onesVec n)
        (hadamard (powersVec y n) (aR + z • onesVec n) + z ^ 2 • powersVec 2 n) -
      (z ^ 2 * v + bpDelta y z n) =
      z ^ 2 * (innerProd aL (powersVec 2 n) - v) +
      z * innerProd (aL - aR - onesVec n) (powersVec y n) +
      innerProd (hadamard aL aR) (powersVec y n) := by
  simp only [bpDelta, innerProd_eq_sum, hadamard_apply, onesVec_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  have hsum :
      (∑ i : Fin n,
        ((aL i - z * 1) * (powersVec y n i * (aR i + z * 1) + z ^ 2 * powersVec 2 n i) -
          ((z - z ^ 2) * (1 * powersVec y n i) - z ^ 3 * (1 * powersVec 2 n i)) -
          (z ^ 2 * (aL i * powersVec 2 n i) + z * ((aL i - aR i - 1) * powersVec y n i) +
            aL i * aR i * powersVec y n i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => by ring
  have hsplit :
      (∑ i : Fin n,
          (aL i - z * 1) * (powersVec y n i * (aR i + z * 1) + z ^ 2 * powersVec 2 n i)) -
        ((∑ i : Fin n, (z - z ^ 2) * (1 * powersVec y n i)) -
          ∑ i : Fin n, z ^ 3 * (1 * powersVec 2 n i)) -
        ((∑ i : Fin n, z ^ 2 * (aL i * powersVec 2 n i)) +
          (∑ i : Fin n, z * ((aL i - aR i - 1) * powersVec y n i)) +
          ∑ i : Fin n, aL i * aR i * powersVec y n i) = 0 := by
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib] using hsum
  linear_combination hsplit

/-- **Equation (4) (`\label{eq1}`, `main.tex:826`)**: if `⟨a_L, 2^n⟩ = v`, `a_L ∘ a_R = 0^n`,
and `a_R = a_L - 1^n`, then for every `y, z ∈ ZMod p`,
`⟨a_L - z·1^n, y^n ∘ (a_R + z·1^n) + z^2·2^n⟩ = z^2 v + δ(y, z)`. -/
theorem range_innerProd_eq {n : ℕ} {aL aR : Fin n → ZMod p} {v : ZMod p}
    (hbit : innerProd aL (powersVec 2 n) = v) (hprod : hadamard aL aR = 0)
    (hcomp : aR = bitComplement aL) (y z : ZMod p) :
    innerProd (aL - z • onesVec n)
      (hadamard (powersVec y n) (aR + z • onesVec n) + z ^ 2 • powersVec 2 n) =
      z ^ 2 * v + bpDelta y z n := by
  have hsub := range_innerProd_sub_eq aL aR v y z
  have hdiff : aL - aR - onesVec n = 0 := by
    funext i
    simp [hcomp, bitComplement, onesVec_apply]
  rw [hbit, sub_self, hdiff, hprod] at hsub
  simp only [innerProd_zero_left, mul_zero, add_zero] at hsub
  exact sub_eq_zero.mp hsub

private theorem vec_eq_zero_of_innerProd_powersVec_eq_zero {n : ℕ} (hn : n ≤ p)
    {w : Fin n → ZMod p} (hw : ∀ y : ZMod p, innerProd w (powersVec y n) = 0) :
    w = 0 := by
  let P : (ZMod p)[X] := ∑ i : Fin n, C (w i) * X ^ i.val
  have heval : ∀ y : ZMod p, P.eval y = 0 := by
    intro y
    change Polynomial.evalRingHom y P = 0
    simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simpa only [innerProd_eq_sum, powersVec_apply] using hw y
  have hdeg : P.natDegree < Fintype.card (ZMod p) ∨ P = 0 := by
    by_cases hP : P = 0
    · right; exact hP
    · left
      have hle : P.natDegree < n := by
        cases n with
        | zero =>
          exfalso
          apply hP
          simp [P]
        | succ m =>
          have hbound : P.natDegree ≤ m := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
            refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (w i) i.val) ?_
            exact Nat.lt_succ_iff.mp i.isLt
          omega
      rw [ZMod.card p]
      exact lt_of_lt_of_le hle hn
  have hP0 : P = 0 := by
    rcases hdeg with hlt | h0
    · by_contra hne
      have hcard : (Finset.univ : Finset (ZMod p)).card ≤ P.roots.toFinset.card := by
        refine Finset.card_le_card fun y _ => ?_
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact heval y
      have hroots : P.roots.toFinset.card ≤ P.natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
      have hcard_univ : (Finset.univ : Finset (ZMod p)).card = Fintype.card (ZMod p) := rfl
      omega
    · exact h0
  funext i
  have hcoeff : (∑ j : Fin n, C (w j) * X ^ j.val).coeff i.val = 0 := by
    simpa only [P, Polynomial.coeff_zero] using congrArg (fun Q : (ZMod p)[X] => Q.coeff i.val) hP0
  have hsum : (∑ j : Fin n, C (w j) * X ^ j.val).coeff i.val =
      ∑ j : Fin n, (C (w j) * X ^ j.val).coeff i.val := by
    change (Polynomial.lcoeff (ZMod p) i.val) (∑ j : Fin n, C (w j) * X ^ j.val) = _
    rw [map_sum]
    rfl
  rw [hsum] at hcoeff
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji
    have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [Ne.symm hval]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem exists_nat_lt_two_pow_of_bits {n : ℕ} {aL : Fin n → ZMod p}
    (hbits : ∀ i : Fin n, aL i = 0 ∨ aL i = 1) :
    ∃ vNat : ℕ, vNat < 2 ^ n ∧ (vNat : ZMod p) = innerProd aL (powersVec 2 n) := by
  let b : Fin n → ℕ := fun i => if aL i = 1 then 1 else 0
  have hb_lt : ∀ i : Fin n, b i < 2 := fun i => by
    unfold b; split <;> decide
  have hb_cast : ∀ i : Fin n, (b i : ZMod p) = aL i := fun i => by
    rcases hbits i with h0 | h1
    · have hne : (0 : ZMod p) ≠ 1 := zero_ne_one
      simp [b, h0, hne]
    · simp [b, h1]
  refine ⟨∑ i : Fin n, b i * 2 ^ i.val, ?_, ?_⟩
  · have hlt : ∀ m (f : Fin m → ℕ), (∀ i, f i < 2) → (∑ i : Fin m, f i * 2 ^ i.val) < 2 ^ m := by
      intro m
      induction m with
      | zero => intro _ _; simp
      | succ k ih =>
        intro f hf
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
        have htail : ∑ i : Fin k, f i.succ * (2 * 2 ^ i.val) =
            2 * ∑ i : Fin k, f i.succ * 2 ^ i.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [htail]
        have h0 := hf 0
        have hk := ih (fun i => f i.succ) (fun i => hf i.succ)
        omega
    exact hlt n b hb_lt
  · simp only [innerProd_eq_sum, powersVec_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun i _ => by rw [hb_cast i]

/-- **Converse / polynomial-identity soundness of Equation (4)** (`main.tex:800-830`):
for any prime `p` with `3 ≤ p` and `n ≤ p`, if Equation (4) holds for all `y, z ∈ ZMod p`, then:
(1) `⟨a_L, 2^n⟩ = v`, (2) `a_R = a_L - 1^n`, (3) `a_L ∘ a_R = 0^n`,
(4) every entry of `a_L` lies in `{0, 1}`, and (5) `v` represents an integer in `[0, 2^n)`. -/
theorem bit_conditions_of_range_innerProd {n : ℕ} (hp3 : 3 ≤ p) (hn : n ≤ p)
    {aL aR : Fin n → ZMod p} {v : ZMod p}
    (heq : ∀ y z : ZMod p,
      innerProd (aL - z • onesVec n)
        (hadamard (powersVec y n) (aR + z • onesVec n) + z ^ 2 • powersVec 2 n) =
        z ^ 2 * v + bpDelta y z n) :
    innerProd aL (powersVec 2 n) = v ∧
      aR = bitComplement aL ∧
      hadamard aL aR = 0 ∧
      (∀ i : Fin n, aL i = 0 ∨ aL i = 1) ∧
      ∃ vNat : ℕ, vNat < 2 ^ n ∧ (vNat : ZMod p) = v := by
  have hz01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hz02 : (0 : ZMod p) ≠ 2 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h.symm)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hz12 : (1 : ZMod p) ≠ 2 := by
    intro h
    have h10 : (1 : ZMod p) = 0 := by linear_combination -h
    exact one_ne_zero h10
  have hquad_y : ∀ y : ZMod p,
      innerProd aL (powersVec 2 n) = v ∧
      innerProd (aL - aR - onesVec n) (powersVec y n) = 0 ∧
      innerProd (hadamard aL aR) (powersVec y n) = 0 := by
    intro y
    have evalZ : ∀ z : ZMod p,
        (innerProd aL (powersVec 2 n) - v) * z ^ 2 +
        innerProd (aL - aR - onesVec n) (powersVec y n) * z +
        innerProd (hadamard aL aR) (powersVec y n) = 0 := by
      intro z
      have hs := range_innerProd_sub_eq aL aR v y z
      rw [heq y z, sub_self] at hs
      linear_combination -hs
    have h0 := evalZ 0
    have h1 := evalZ 1
    have h2 := evalZ 2
    have d1 : (1 : ZMod p) - 0 ≠ 0 := sub_ne_zero.mpr hz01.symm
    have d2 : (2 : ZMod p) - 0 ≠ 0 := sub_ne_zero.mpr hz02.symm
    have d12 : (1 : ZMod p) - 2 ≠ 0 := sub_ne_zero.mpr hz12
    have hc0 : innerProd (hadamard aL aR) (powersVec y n) = 0 := by simpa using h0
    rw [hc0, add_zero] at h1 h2
    have hq1 : (innerProd aL (powersVec 2 n) - v) +
        innerProd (aL - aR - onesVec n) (powersVec y n) = 0 := by simpa using h1
    have hq2 : (innerProd aL (powersVec 2 n) - v) * 2 +
        innerProd (aL - aR - onesVec n) (powersVec y n) = 0 := by
      have h2' : 2 * ((innerProd aL (powersVec 2 n) - v) * 2 +
          innerProd (aL - aR - onesVec n) (powersVec y n)) = 0 := by
        linear_combination h2
      exact (mul_eq_zero.mp h2').resolve_left hz02.symm
    have hc2 : innerProd aL (powersVec 2 n) - v = 0 := by linear_combination hq2 - hq1
    have hc1 : innerProd (aL - aR - onesVec n) (powersVec y n) = 0 := by
      linear_combination hq1 - hc2
    exact ⟨sub_eq_zero.mp hc2, hc1, hc0⟩
  have hbit : innerProd aL (powersVec 2 n) = v := (hquad_y 0).1
  have hdiff0 : aL - aR - onesVec n = 0 :=
    vec_eq_zero_of_innerProd_powersVec_eq_zero hn (fun y => (hquad_y y).2.1)
  have hcomp : aR = bitComplement aL := by
    funext i
    have hi := congrFun hdiff0 i
    simp only [Pi.sub_apply, Pi.zero_apply, onesVec_apply] at hi
    unfold bitComplement
    linear_combination -hi
  have hprod : hadamard aL aR = 0 :=
    vec_eq_zero_of_innerProd_powersVec_eq_zero hn (fun y => (hquad_y y).2.2)
  have hbits : ∀ i : Fin n, aL i = 0 ∨ aL i = 1 := by
    intro i
    have hi := congrFun hprod i
    simp only [hadamard_apply, hcomp, bitComplement, Pi.zero_apply] at hi
    rcases mul_eq_zero.mp hi with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  obtain ⟨vNat, hvlt, hvcast⟩ := exists_nat_lt_two_pow_of_bits hbits
  exact ⟨hbit, hcomp, hprod, hbits, vNat, hvlt, hvcast.trans hbit⟩

/-- **Formalization-note counterexample (`main.tex:804`)**: interpreting `a_R` via the mod-2 bit
complement prose (`a_R[i] = 1` when `a_L[i] = 0`, i.e., `a_R = 1 - a_L`) rather than `a_L - 1`
in `ZMod p` violates Equation (4) over `ZMod 5`. -/
theorem compl2_bitflip_fails_eq1 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let aL : Fin 1 → ZMod 5 := ![0]
    let aR_bitflip : Fin 1 → ZMod 5 := ![1]
    innerProd (aL - (1 : ZMod 5) • onesVec 1)
        (hadamard (powersVec (1 : ZMod 5) 1) (aR_bitflip + (1 : ZMod 5) • onesVec 1) +
          (1 : ZMod 5) ^ 2 • powersVec 2 1) ≠
      (1 : ZMod 5) ^ 2 * 0 + bpDelta (1 : ZMod 5) (1 : ZMod 5) 1 := by
  have hne : (2 : ZMod 5) ≠ 4 := by decide
  have hL : ((0 : ZMod 5) - 1 * 1) * ((1 : ZMod 5) ^ 0 * (1 + 1 * 1) + 1 ^ 2 * 2 ^ 0) = 2 := by
    decide
  have hR : (1 : ZMod 5) ^ 2 * 0 +
      ((1 - 1 ^ 2) * (1 * 1 ^ 0) - 1 ^ 3 * (1 * 2 ^ 0)) = 4 := by
    decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only [bpDelta]
  simp only [innerProd_eq_sum, hadamard_apply, onesVec_apply, powersVec_apply, Fin.sum_univ_one,
    Fin.val_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  intro hEq
  exact hne (hL.symm.trans (hEq.trans hR))

/-! ### Blinded Polynomials `l(X), r(X), t(X)` (`main.tex:832-855`) -/

/-- Blinded left vector polynomial `l(X) = (a_L - z·1^n) + s_L·X` (`main.tex:834`). -/
def bpPolyL {n : ℕ} (aL sL : Fin n → ZMod p) (z : ZMod p) : VecPoly (ZMod p) n 1 :=
  ![aL - z • onesVec n, sL]

/-- Blinded right vector polynomial `r(X) = (y^n ∘ (a_R + z·1^n) + z^2·2^n) + (y^n ∘ s_R)·X`
(`main.tex:836`). -/
def bpPolyR {n : ℕ} (aR sR : Fin n → ZMod p) (y z : ZMod p) : VecPoly (ZMod p) n 1 :=
  ![hadamard (powersVec y n) (aR + z • onesVec n) + z ^ 2 • powersVec 2 n,
    hadamard (powersVec y n) sR]

/-- Constant term `t_0` of `t(X) = ⟨l(X), r(X)⟩` (`main.tex:838`). -/
def bpT0 {n : ℕ} (aL aR : Fin n → ZMod p) (y z : ZMod p) : ZMod p :=
  innerProd (aL - z • onesVec n)
    (hadamard (powersVec y n) (aR + z • onesVec n) + z ^ 2 • powersVec 2 n)

/-- Linear coefficient `t_1` of `t(X) = ⟨l(X), r(X)⟩` (`\label{eqt1}`, `main.tex:847`, repaired
to include the `z^2·2^n` term in the second inner product; see `eqt1_literal_missing_z2_fails`).
-/
def bpT1 {n : ℕ} (aL aR sL sR : Fin n → ZMod p) (y z : ZMod p) : ZMod p :=
  innerProd (aL - z • onesVec n) (hadamard (powersVec y n) sR) +
    innerProd sL (hadamard (powersVec y n) (aR + z • onesVec n) + z ^ 2 • powersVec 2 n)

/-- Quadratic coefficient `t_2 = ⟨s_L, y^n ∘ s_R⟩` of `t(X)` (`\label{eqt2}`, `main.tex:853`). -/
def bpT2 {n : ℕ} (sL sR : Fin n → ZMod p) (y : ZMod p) : ZMod p :=
  innerProd sL (hadamard (powersVec y n) sR)

/-- Exact evaluation of `l(x)` (`main.tex:875`): `l(x) = a_L - z·1^n + x·s_L`. -/
theorem bpPolyL_eval {n : ℕ} (aL sL : Fin n → ZMod p) (z x : ZMod p) :
    (bpPolyL aL sL z).eval x = aL - z • onesVec n + x • sL := by
  funext i
  rw [VecPoly.eval_eq_sum, Fin.sum_univ_two]
  simp only [bpPolyL, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact evaluation of `r(x)` (`main.tex:876`):
`r(x) = y^n ∘ (a_R + z·1^n + x·s_R) + z^2·2^n`. -/
theorem bpPolyR_eval {n : ℕ} (aR sR : Fin n → ZMod p) (y z x : ZMod p) :
    (bpPolyR aR sR y z).eval x =
      hadamard (powersVec y n) (aR + z • onesVec n + x • sR) + z ^ 2 • powersVec 2 n := by
  funext i
  rw [VecPoly.eval_eq_sum, Fin.sum_univ_two]
  simp only [bpPolyR, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hadamard_apply]
  ring

/-- **Polynomial identity for `t(x) = ⟨l(x), r(x)⟩ = t_0 + t_1 x + t_2 x^2`**
(`main.tex:838, 847, 853`). -/
theorem bpPolyT_eval_eq {n : ℕ} (aL aR sL sR : Fin n → ZMod p) (y z x : ZMod p) :
    innerProd ((bpPolyL aL sL z).eval x) ((bpPolyR aR sR y z).eval x) =
      bpT0 aL aR y z + bpT1 aL aR sL sR y z * x + bpT2 sL sR y * x ^ 2 := by
  rw [bpPolyL_eval, bpPolyR_eval]
  simp only [bpT0, bpT1, bpT2, innerProd_eq_sum, hadamard_apply, onesVec_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Under the bit-decomposition hypotheses, `bpT0 aL aR y z = z^2 v + δ(y, z)`. -/
theorem bpT0_eq_of_bit_conditions {n : ℕ} {aL aR : Fin n → ZMod p} {v : ZMod p}
    (hbit : innerProd aL (powersVec 2 n) = v) (hprod : hadamard aL aR = 0)
    (hcomp : aR = bitComplement aL) (y z : ZMod p) :
    bpT0 aL aR y z = z ^ 2 * v + bpDelta y z n :=
  range_innerProd_eq hbit hprod hcomp y z

/-- **Formalization-note counterexample (`main.tex:847`)**: the literal formula
printed in Equation (5) omits `+ z^2·2^n` from the second inner product, causing
`t_0 + t_1^{eq5} x + t_2 x^2 ≠ ⟨l(x), r(x)⟩` over `ZMod 5`. -/
theorem eqt1_literal_missing_z2_fails :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let aL : Fin 1 → ZMod 5 := ![1]
    let aR : Fin 1 → ZMod 5 := ![0]
    let sL : Fin 1 → ZMod 5 := ![1]
    let sR : Fin 1 → ZMod 5 := ![0]
    let y : ZMod 5 := 1
    let z : ZMod 5 := 1
    let x : ZMod 5 := 1
    let t1Literal : ZMod 5 :=
      innerProd (aL - z • onesVec 1) (hadamard (powersVec y 1) sR) +
        innerProd sL (hadamard (powersVec y 1) (aR + z • onesVec 1))
    bpT0 aL aR y z + t1Literal * x + bpT2 sL sR y * x ^ 2 ≠
      innerProd ((bpPolyL aL sL z).eval x) ((bpPolyR aR sR y z).eval x) := by
  have hne : (1 : ZMod 5) ≠ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  rw [bpPolyT_eval_eq]
  intro hEq
  have hdiff : (1 : ZMod 5) = 2 := by
    have hL : bpT0 (![1] : Fin 1 → ZMod 5) ![0] 1 1 +
        (innerProd ((![1] : Fin 1 → ZMod 5) - (1 : ZMod 5) • onesVec 1)
            (hadamard (powersVec (1 : ZMod 5) 1) ![0]) +
          innerProd (![1] : Fin 1 → ZMod 5)
            (hadamard (powersVec (1 : ZMod 5) 1) ((![0] : Fin 1 → ZMod 5) +
              (1 : ZMod 5) • onesVec 1))) * 1 +
        bpT2 (![1] : Fin 1 → ZMod 5) ![0] 1 * 1 ^ 2 = 1 := by
      simp only [bpT0, bpT2, innerProd_eq_sum, hadamard_apply, onesVec_apply, powersVec_apply,
        Fin.sum_univ_one, Fin.val_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      ring
    have hR : bpT0 (![1] : Fin 1 → ZMod 5) ![0] 1 1 +
        bpT1 (![1] : Fin 1 → ZMod 5) ![0] ![1] ![0] 1 1 * 1 +
        bpT2 (![1] : Fin 1 → ZMod 5) ![0] 1 * 1 ^ 2 = 2 := by
      simp only [bpT0, bpT1, bpT2, innerProd_eq_sum, hadamard_apply, onesVec_apply, powersVec_apply,
        Fin.sum_univ_one, Fin.val_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      ring
    exact hL.symm.trans (hEq.trans hR)
  exact hne hdiff

end BitEncoding

/-! ### Algorithms 25–26: Bulletproofs `Prove_RP` and `Verify_RP` (`main.tex:856-909`) -/

section RangeProof

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]

/-- Scaled right generator vector `h'_i = h_i^{y^{-i}}` (`main.tex:896`, 0-indexed). -/
def scaledH {n : ℕ} (hs : Fin n → G) (y : ZMod p) : Fin n → G :=
  fun i => (y⁻¹ ^ i.val) • hs i

/-- Scaling cancellation (`main.tex:896-898`): for `y ≠ 0`,
`(h⃗')^{y^n ∘ w} = h⃗^w`. -/
theorem multiExp_scaledH_hadamard {n : ℕ} (hs : Fin n → G) {y : ZMod p} (hy : y ≠ 0)
    (w : Fin n → ZMod p) :
    multiExp (scaledH hs y) (hadamard (powersVec y n) w) = multiExp hs w := by
  simp only [multiExp_eq_sum, scaledH, hadamard_apply, powersVec_apply, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcancel : y ^ i.val * w i * y⁻¹ ^ i.val = w i := by
    calc y ^ i.val * w i * y⁻¹ ^ i.val = w i * (y * y⁻¹) ^ i.val := by rw [mul_pow]; ring
      _ = w i := by rw [mul_inv_cancel₀ hy, one_pow, mul_one]
  rw [hcancel]

/-- Fiat–Shamir hash oracles for Algorithms 25–26 (`main.tex:869-874, 881, 893-895, 901`). -/
structure RPHashes (G : Type*) (p : ℕ) (k : ℕ) where
  /-- Challenge `y = Hash(A, S)`. -/
  Hy : G → G → ZMod p
  /-- Challenge `z = Hash(A, S, y)`. -/
  Hz : G → G → ZMod p → ZMod p
  /-- Challenge `x = Hash(T₁, T₂)`. -/
  Hx : G → G → ZMod p
  /-- Initial IPA challenge `x₀ = Hash(g⃗, h⃗', P, t̂)`. -/
  Hip₀ : (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G → ZMod p → ZMod p
  /-- Per-round IPA challenge `x_j = Hash(L_j, R_j)`. -/
  Hip : G × G → ZMod p

/-- Prover randomness `(γ, α, ρ, s_L, s_R, τ₁, τ₂)` for Algorithm 25 (`main.tex:860-871`). -/
@[ext]
structure RPCoins (p : ℕ) (k : ℕ) where
  /-- Commitment blinding `γ` for `V = g^v h^γ`. -/
  γ : ZMod p
  /-- Blinding `α` for `A = h^α g⃗^{a_L} h⃗^{a_R}`. -/
  α : ZMod p
  /-- Blinding `ρ` for `S = h^ρ g⃗^{s_L} h⃗^{s_R}`. -/
  ρ : ZMod p
  /-- Left blinding vector `s_L ∈ (ZMod p)^{2^k}`. -/
  sL : Fin (2 ^ k) → ZMod p
  /-- Right blinding vector `s_R ∈ (ZMod p)^{2^k}`. -/
  sR : Fin (2 ^ k) → ZMod p
  /-- Commitment blinding `τ₁` for `T₁ = g^{t₁} h^{τ₁}`. -/
  τ₁ : ZMod p
  /-- Commitment blinding `τ₂` for `T₂ = g^{t₂} h^{τ₂}`. -/
  τ₂ : ZMod p

/-- Proof transcript output by Algorithm 25 (`\label{prpalg}`, `main.tex:882`):
`(τ_x, μ, t̂, V, A, S, T₁, T₂, commit_IP, proof_IP)`. -/
@[ext]
structure RPProof (G : Type*) (p : ℕ) (k : ℕ) where
  /-- Combined polynomial blinding `τ_x = τ₂ x^2 + τ₁ x + z^2 γ`. -/
  τx : ZMod p
  /-- Combined vector commitment blinding `μ = α + ρ x`. -/
  μ : ZMod p
  /-- Evaluated inner product `t̂ = ⟨l(x), r(x)⟩`. -/
  tHat : ZMod p
  /-- Pedersen commitment `V = g^v h^γ`. -/
  V : G
  /-- Bit-vector commitment `A = h^α g⃗^{a_L} h⃗^{a_R}`. -/
  A : G
  /-- Blinding-vector commitment `S = h^ρ g⃗^{s_L} h⃗^{s_R}`. -/
  S : G
  /-- Linear coefficient commitment `T₁ = g^{t₁} h^{τ₁}`. -/
  T₁ : G
  /-- Quadratic coefficient commitment `T₂ = g^{t₂} h^{τ₂}`. -/
  T₂ : G
  /-- Inner-product commitment `P = g⃗^{l} (h⃗')^{r}`. -/
  commitIP : G
  /-- Embedded inner-product proof for `(g⃗, h⃗', P, t̂)`. -/
  ipProof : IPAProof G p k

/-- Algorithm 25 (`\label{prpalg}`, `main.tex:856-887`): Bulletproofs range proof prover
`Prove_RP`, using the scaled right generators `h⃗'` in `Commit_IP` and `Prove_IP` (repairing
`main.tex:880-881`; see `verifyRP_literal_unscaled_H_fails`). -/
def proveRP {k : ℕ} (H : RPHashes G p k) (params : RPParams G k) (v : ℕ)
    (coins : RPCoins p k) : RPProof G p k :=
  let ip := params.ip
  let n := 2 ^ k
  let V := (v : ZMod p) • ip.g + coins.γ • ip.h
  let aL : Fin n → ZMod p := bitVec n v
  let aR : Fin n → ZMod p := bitComplement aL
  let A := coins.α • ip.h + multiExp ip.gs aL + multiExp ip.hs aR
  let S := coins.ρ • ip.h + multiExp ip.gs coins.sL + multiExp ip.hs coins.sR
  let y := H.Hy A S
  let z := H.Hz A S y
  let t₁ := bpT1 aL aR coins.sL coins.sR y z
  let t₂ := bpT2 coins.sL coins.sR y
  let T₁ := t₁ • ip.g + coins.τ₁ • ip.h
  let T₂ := t₂ • ip.g + coins.τ₂ • ip.h
  let x := H.Hx T₁ T₂
  let l := (bpPolyL aL coins.sL z).eval x
  let r := (bpPolyR aR coins.sR y z).eval x
  let tHat := innerProd l r
  let τx := coins.τ₂ * x ^ 2 + coins.τ₁ * x + z ^ 2 * coins.γ
  let μ := coins.α + coins.ρ * x
  let hs' := scaledH ip.hs y
  let ipScaled : IPParams G k := ⟨ip.g, ip.h, ip.gs, hs', ip.u⟩
  let P := commitIP ip.gs hs' l r
  let ipProof := proveIP H.Hip₀ H.Hip ipScaled P tHat l r
  ⟨τx, μ, tHat, V, A, S, T₁, T₂, P, ipProof⟩

/-- Algorithm 26 (`\label{vrpalg}`, `main.tex:889-906`): Bulletproofs range proof verifier
`Verify_RP`, checking `out₁` (`P_l = P_r`), `out₂` (`g^{t̂} h^{τ_x} = V^{z^2} g^δ T₁^x T₂^{x^2}`),
and `out₃` (`Verify_IP`). -/
def verifyRP [DecidableEq G] {k : ℕ} (H : RPHashes G p k) (params : RPParams G k)
    (π : RPProof G p k) : Bool :=
  let ip := params.ip
  let n := 2 ^ k
  let y := H.Hy π.A π.S
  let z := H.Hz π.A π.S y
  let x := H.Hx π.T₁ π.T₂
  let hs' := scaledH ip.hs y
  let ipScaled : IPParams G k := ⟨ip.g, ip.h, ip.gs, hs', ip.u⟩
  let Pl := π.commitIP + π.μ • ip.h
  let Pr := π.A + x • π.S + multiExp ip.gs ((-z) • onesVec (R := ZMod p) n) +
    multiExp hs' (z • powersVec y n + z ^ 2 • powersVec 2 n)
  let out₁ := decide (Pl = Pr)
  let out₂ := decide (π.tHat • ip.g + π.τx • ip.h =
    (z ^ 2) • π.V + bpDelta y z n • ip.g + x • π.T₁ + (x ^ 2) • π.T₂)
  let out₃ := verifyIP H.Hip₀ H.Hip ipScaled π.commitIP π.tHat π.ipProof
  out₁ && out₂ && out₃

/-- **First verification equation `out₁` (`main.tex:897-899`)**: for `y ≠ 0`,
`P + μ • h = A + x • S + g⃗^{-z·1^n} + (h⃗')^{z·y^n + z^2·2^n}`. -/
theorem verifyRP_out1_proveRP {k : ℕ} (H : RPHashes G p k) (params : RPParams G k) (v : ℕ)
    (coins : RPCoins p k)
    (hy : H.Hy (coins.α • params.ip.h + multiExp params.ip.gs (bitVec (p := p) (2 ^ k) v) +
        multiExp params.ip.hs (bitComplement (bitVec (p := p) (2 ^ k) v)))
      (coins.ρ • params.ip.h + multiExp params.ip.gs coins.sL +
        multiExp params.ip.hs coins.sR) ≠ 0) :
    let π := proveRP H params v coins
    let y := H.Hy π.A π.S
    let z := H.Hz π.A π.S y
    let x := H.Hx π.T₁ π.T₂
    let hs' := scaledH params.ip.hs y
    π.commitIP + π.μ • params.ip.h =
      π.A + x • π.S + multiExp params.ip.gs ((-z) • onesVec (R := ZMod p) (2 ^ k)) +
        multiExp hs' (z • powersVec y (2 ^ k) + z ^ 2 • powersVec 2 (2 ^ k)) := by
  dsimp only [proveRP]
  set ip := params.ip
  set n := 2 ^ k
  set aL : Fin n → ZMod p := bitVec n v
  set aR : Fin n → ZMod p := bitComplement aL
  set A := coins.α • ip.h + multiExp ip.gs aL + multiExp ip.hs aR
  set S := coins.ρ • ip.h + multiExp ip.gs coins.sL + multiExp ip.hs coins.sR
  set y := H.Hy A S
  set z := H.Hz A S y
  set T₁ := bpT1 aL aR coins.sL coins.sR y z • ip.g + coins.τ₁ • ip.h
  set T₂ := bpT2 coins.sL coins.sR y • ip.g + coins.τ₂ • ip.h
  set x := H.Hx T₁ T₂
  set hs' := scaledH ip.hs y
  have hl : multiExp ip.gs ((bpPolyL aL coins.sL z).eval x) =
      multiExp ip.gs aL + x • multiExp ip.gs coins.sL +
        multiExp ip.gs ((-z) • onesVec (R := ZMod p) n) := by
    simp only [bpPolyL_eval, multiExp_add, multiExp_sub, multiExp_smul, neg_smul, multiExp_neg]
    abel
  have hr : multiExp hs' ((bpPolyR aR coins.sR y z).eval x) =
      multiExp ip.hs aR + x • multiExp ip.hs coins.sR +
        multiExp hs' (z • powersVec y n + z ^ 2 • powersVec 2 n) := by
    rw [bpPolyR_eval]
    have hsplit : hadamard (powersVec y n) (aR + z • onesVec n + x • coins.sR) +
        z ^ 2 • powersVec 2 n =
        hadamard (powersVec y n) aR + hadamard (powersVec y n) (x • coins.sR) +
        (z • powersVec y n + z ^ 2 • powersVec 2 n) := by
      funext i
      simp only [hadamard_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply]
      ring
    rw [hsplit, multiExp_add, multiExp_add, multiExp_scaledH_hadamard ip.hs hy aR,
      multiExp_scaledH_hadamard ip.hs hy (x • coins.sR), multiExp_smul]
  simp only [commitIP_eq, hl, hr, A, S, add_smul, smul_add, smul_smul, mul_comm coins.ρ x]
  abel

/-- **Second verification equation `out₂` (`main.tex:900`)**: for `v < 2^(2^k)`,
`g^{t̂} h^{τ_x} = V^{z^2} g^{δ(y, z)} T₁^x T₂^{x^2}`. -/
theorem verifyRP_out2_proveRP {k : ℕ} (H : RPHashes G p k) (params : RPParams G k)
    {v : ℕ} (hv : v < 2 ^ (2 ^ k)) (coins : RPCoins p k) :
    let π := proveRP H params v coins
    let y := H.Hy π.A π.S
    let z := H.Hz π.A π.S y
    let x := H.Hx π.T₁ π.T₂
    π.tHat • params.ip.g + π.τx • params.ip.h =
      (z ^ 2) • π.V + bpDelta y z (2 ^ k) • params.ip.g + x • π.T₁ + (x ^ 2) • π.T₂ := by
  dsimp only [proveRP]
  set ip := params.ip
  set n := 2 ^ k
  set aL : Fin n → ZMod p := bitVec n v
  set aR : Fin n → ZMod p := bitComplement aL
  set A := coins.α • ip.h + multiExp ip.gs aL + multiExp ip.hs aR
  set S := coins.ρ • ip.h + multiExp ip.gs coins.sL + multiExp ip.hs coins.sR
  set y := H.Hy A S
  set z := H.Hz A S y
  set t₁ := bpT1 aL aR coins.sL coins.sR y z
  set t₂ := bpT2 coins.sL coins.sR y
  set T₁ := t₁ • ip.g + coins.τ₁ • ip.h
  set T₂ := t₂ • ip.g + coins.τ₂ • ip.h
  set x := H.Hx T₁ T₂
  have htHat : innerProd ((bpPolyL aL coins.sL z).eval x) ((bpPolyR aR coins.sR y z).eval x) =
      z ^ 2 * (v : ZMod p) + bpDelta y z n + t₁ * x + t₂ * x ^ 2 := by
    rw [bpPolyT_eval_eq,
      bpT0_eq_of_bit_conditions (innerProd_bitVec_powersTwo n v hv)
        (hadamard_bitVec_complement n v) rfl y z]
  rw [htHat]
  simp only [T₁, T₂, add_smul, smul_add, smul_smul, mul_comm x t₁, mul_comm (x ^ 2) t₂,
    mul_comm x coins.τ₁, mul_comm (x ^ 2) coins.τ₂]
  abel

/-- **End-to-end completeness of Bulletproofs Range Proof** (Algorithms 25–26,
`main.tex:856-909`): for every `k : ℕ`, every secret `v ∈ [0, 2^(2^k))`, every blinding bundle
`coins`, and nonzero Fiat–Shamir challenges `y` and `H.Hip`, `verifyRP` accepts `proveRP`. -/
theorem verifyRP_proveRP [DecidableEq G] {k : ℕ} (H : RPHashes G p k) (params : RPParams G k)
    {v : ℕ} (hv : v < 2 ^ (2 ^ k)) (coins : RPCoins p k)
    (hy : H.Hy (coins.α • params.ip.h + multiExp params.ip.gs (bitVec (p := p) (2 ^ k) v) +
        multiExp params.ip.hs (bitComplement (bitVec (p := p) (2 ^ k) v)))
      (coins.ρ • params.ip.h + multiExp params.ip.gs coins.sL +
        multiExp params.ip.hs coins.sR) ≠ 0)
    (hHip : ∀ L R, H.Hip (L, R) ≠ 0) :
    verifyRP H params (proveRP H params v coins) = true := by
  have h1 := verifyRP_out1_proveRP H params v coins hy
  have h2 := verifyRP_out2_proveRP H params hv coins
  have h3 :
      let π := proveRP H params v coins
      let y := H.Hy π.A π.S
      let hs' := scaledH params.ip.hs y
      let ipScaled : IPParams G k := ⟨params.ip.g, params.ip.h, params.ip.gs, hs', params.ip.u⟩
      verifyIP H.Hip₀ H.Hip ipScaled π.commitIP π.tHat π.ipProof = true := by
    dsimp only [proveRP]
    exact verifyIP_proveIP H.Hip₀ H.Hip hHip _ _ _
  simp only [verifyRP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h1, h2⟩, h3⟩

/-- **Formalization-note counterexample (`main.tex:880`)**: calling `Commit_IP` in Algorithm 25
with the unscaled generators `h⃗` instead of `h⃗' = (h_i^{y^{-i}})` causes `Verify_RP`'s `out₁`
check (`P_l = P_r`) to fail over `ZMod 5` for `n = 2, y = 2`. -/
theorem verifyRP_literal_unscaled_H_fails :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ip : IPParams (ZMod 5) 1 := ⟨1, 2, ![1, 2], ![1, 3], 4⟩
    let params : RPParams (ZMod 5) 1 := ⟨ip⟩
    let H : RPHashes (ZMod 5) 5 1 :=
      ⟨fun _ _ => 2, fun _ _ _ => 1, fun _ _ => 1, fun _ _ _ _ => 1, fun _ => 1⟩
    let coins : RPCoins 5 1 := ⟨1, 1, 1, ![1, 0], ![0, 1], 1, 1⟩
    let π := proveRP H params 1 coins
    let y := H.Hy π.A π.S
    let z := H.Hz π.A π.S y
    let x := H.Hx π.T₁ π.T₂
    let l := (bpPolyL (bitVec (p := 5) 2 1) coins.sL z).eval x
    let r := (bpPolyR (bitComplement (bitVec (p := 5) 2 1)) coins.sR y z).eval x
    let P_unscaled := commitIP ip.gs ip.hs l r
    let hs' := scaledH ip.hs y
    P_unscaled + π.μ • ip.h ≠
      π.A + x • π.S + multiExp ip.gs ((-z) • onesVec (R := ZMod 5) 2) +
        multiExp hs' (z • powersVec y 2 + z ^ 2 • powersVec 2 2) := by
  have hmul : (2 : ZMod 5) * 3 = 1 := by decide
  have hy2 : (2 : ZMod 5) ≠ 0 := by decide
  have hne : (1 : ZMod 5) ≠ 0 := by decide
  have hm24 : (-24 : ZMod 5) = 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right hmul
  dsimp only
  intro hEq
  let ip : IPParams (ZMod 5) 1 := ⟨1, 2, ![1, 2], ![1, 3], 4⟩
  let params : RPParams (ZMod 5) 1 := ⟨ip⟩
  let H : RPHashes (ZMod 5) 5 1 :=
    ⟨fun _ _ => 2, fun _ _ _ => 1, fun _ _ => 1, fun _ _ _ _ => 1, fun _ => 1⟩
  let coins : RPCoins 5 1 := ⟨1, 1, 1, ![1, 0], ![0, 1], 1, 1⟩
  have hout1 := verifyRP_out1_proveRP (p := 5) (G := ZMod 5) (k := 1) H params 1 coins hy2
  have hdiff : commitIP (![1, 2] : Fin 2 → ZMod 5) ![1, 3]
        ((bpPolyL (bitVec (p := 5) 2 1) ![1, 0] 1).eval 1)
        ((bpPolyR (bitComplement (bitVec (p := 5) 2 1)) ![0, 1] 2 1).eval 1) =
      commitIP (![1, 2] : Fin 2 → ZMod 5) (scaledH ![1, 3] (2 : ZMod 5))
        ((bpPolyL (bitVec (p := 5) 2 1) ![1, 0] 1).eval 1)
        ((bpPolyR (bitComplement (bitVec (p := 5) 2 1)) ![0, 1] 2 1).eval 1) := by
    have he := hEq.trans hout1.symm
    exact add_right_cancel he
  have hL : commitIP (![1, 2] : Fin 2 → ZMod 5) ![1, 3]
        ((bpPolyL (bitVec (p := 5) 2 1) ![1, 0] 1).eval 1)
        ((bpPolyR (bitComplement (bitVec (p := 5) 2 1)) ![0, 1] 2 1).eval 1) -
      commitIP (![1, 2] : Fin 2 → ZMod 5) (scaledH ![1, 3] (2 : ZMod 5))
        ((bpPolyL (bitVec (p := 5) 2 1) ![1, 0] 1).eval 1)
        ((bpPolyR (bitComplement (bitVec (p := 5) 2 1)) ![0, 1] 2 1).eval 1) = 1 := by
    rw [bpPolyL_eval, bpPolyR_eval]
    simp only [commitIP_eq, scaledH, bitVec, bitComplement, multiExp_eq_sum, onesVec_apply,
      powersVec_apply, hadamard_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, hinv]
    have ht0 : Nat.testBit 1 0 = true := rfl
    have ht1 : Nat.testBit 1 1 = false := rfl
    simp only [ht0, ht1, Bool.false_eq_true, ↓reduceIte]
    calc _ = (-24 : ZMod 5) := by ring
      _ = 1 := hm24
  rw [hdiff, sub_self] at hL
  exact hne hL.symm

end RangeProof

/-! ### Unconditional Non-Degenerate Intended-Domain Witness for Bulletproofs Range Proof -/

/-- Unconditional intended-domain witness for end-to-end Bulletproofs `Prove_RP` / `Verify_RP`
on `ZMod 17`, `k = 2` (`n = 4`, range `[0, 16)`), secret `v = 11` (binary `1011`). -/
theorem rp_nonvacuity_zmod17 :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let ip : IPParams (ZMod 17) 2 := ⟨1, 2, ![3, 5, 7, 11], ![2, 6, 10, 13], 4⟩
    let params : RPParams (ZMod 17) 2 := ⟨ip⟩
    let H : RPHashes (ZMod 17) 17 2 :=
      ⟨fun _ _ => 3, fun _ _ _ => 5, fun _ _ => 7, fun _ _ _ _ => 2, fun _ => 3⟩
    let coins : RPCoins 17 2 := ⟨4, 2, 6, ![1, 3, 2, 5], ![2, 1, 4, 3], 7, 9⟩
    verifyRP H params (proveRP H params 11 coins) = true := by
  have h3ne : (3 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply verifyRP_proveRP (p := 17) (G := ZMod 17) (k := 2)
  · decide
  · exact h3ne
  · intro _ _; exact h3ne

end Papers.arxiv_1907_06381
