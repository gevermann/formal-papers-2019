/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Kanth Nagesh, K N Hemanth Rao,
   Anjan K Koundinya, "Secure Handshake Mechanism for Autonomous Flying Agents Using Robust
   Cryptosystem", arXiv:1906.08139, https://arxiv.org/abs/1906.08139, DOI:
   https://doi.org/10.1109/CSITSS.2017.8447729. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite Field Foundations (Section 3.1)

Formalization of Section 3.1 ("Finite Field Cryptography") of Nagesh, Rao, and Koundinya,
*Secure Handshake Mechanism for Autonomous Flying Agents Using Robust Cryptosystem*
(`arXiv:1906.08139`, Section 3.1), built on canonical Mathlib (`ZMod`, `GaloisField`,
`FiniteField`, `Nat.gcdA`) and `CslibFrontier` (`Turing.MultiTapeTM.BinaryGcd.modInv`) carriers.

## Main results

* `Papers.arxiv_1906_08139.finiteField_card_prime_pow`: every finite field has cardinality
  `p ^ m` for a prime `p` and positive integer `m` (Section 3.1, Theorem).
* `Papers.arxiv_1906_08139.exists_finiteField_iff_isPrimePow`: a finite field of cardinality `n`
  exists if and only if `n` is a prime power `p ^ m` with `p` prime and `0 < m` (Section 3.1).
* `Papers.arxiv_1906_08139.exists_finiteField_eleven`,
  `Papers.arxiv_1906_08139.exists_finiteField_256`,
  `Papers.arxiv_1906_08139.not_exists_finiteField_twelve`: the paper's three Galois field
  examples `GF(11)`, `GF(2^8)`, and the non-existence of a 12-element field (Section 3.1,
  Examples).
* `Papers.arxiv_1906_08139.primeField_card`, `Papers.arxiv_1906_08139.primeField_val_lt`,
  `Papers.arxiv_1906_08139.primeField_add_val`, `Papers.arxiv_1906_08139.primeField_sub_val`,
  `Papers.arxiv_1906_08139.primeField_mul_val`, `Papers.arxiv_1906_08139.primeField_mul_inv`:
  prime field `G(p) = ZMod p` arithmetic on `{0, ..., p - 1}` (Section 3.1, Prime Field).
* `Papers.arxiv_1906_08139.extendedEuclid_mul_eq_one`,
  `Papers.arxiv_1906_08139.primeField_inv_eq_gcdA`,
  `Papers.arxiv_1906_08139.binaryGcd_modInv_spec`,
  `Papers.arxiv_1906_08139.binaryGcd_modInv_eq_zmod_inv_val`,
  `Papers.arxiv_1906_08139.binaryGcd_modInv_computableInPolyTime`: computing modular inverses via
  the Extended Euclidean Algorithm (Section 3.1).
-/

namespace Papers.arxiv_1906_08139

open Turing.MultiTapeTM

/-! ### Existence and Cardinality of Finite Fields (Section 3.1) -/

/-- Section 3.1 Theorem: every finite field has cardinality `p ^ m` for a prime
`p` and a positive integer `m`. -/
theorem finiteField_card_prime_pow (K : Type*) [Field K] [Fintype K] :
    ∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ Fintype.card K = p ^ m := by
  obtain ⟨p, _, m, hp, hcard⟩ := FiniteField.card' K
  exact ⟨p, m.1, hp, m.2, hcard⟩

/-- Section 3.1 Theorem: a finite field of cardinality `n` exists if and only if
`n` is a prime power (`IsPrimePow n`). -/
theorem exists_finiteField_iff_isPrimePow (n : ℕ) :
    (∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = n) ↔ IsPrimePow n := by
  constructor
  · rintro ⟨K, hField, hFin, rfl⟩
    exact FiniteField.isPrimePow_card K
  · intro hn
    rw [isPrimePow_nat_iff] at hn
    obtain ⟨p, m, hp, hm, rfl⟩ := hn
    have : Fact p.Prime := ⟨hp⟩
    have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm.ne'
    have hfin : Finite (GaloisField p m) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hp.ne_zero)
    classical
    let hFintype : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    exact ⟨GaloisField p m, inferInstance, hFintype, by
      rw [← @Nat.card_eq_fintype_card (GaloisField p m) hFintype]
      exact hcard⟩

/-- Section 3.1 Theorem explicit form: a finite field of cardinality `n` exists
if and only if `n = p ^ m` for some prime `p` and positive integer `m`. -/
theorem exists_finiteField_iff_exists_prime_pow (n : ℕ) :
    (∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = n) ↔
      ∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ n = p ^ m := by
  rw [exists_finiteField_iff_isPrimePow, isPrimePow_nat_iff]
  constructor
  · rintro ⟨p, m, hp, hm, hpm⟩
    exact ⟨p, m, hp, hm, hpm.symm⟩
  · rintro ⟨p, m, hp, hm, hpm⟩
    exact ⟨p, m, hp, hm, hpm.symm⟩

/-- Section 3.1 Example: there exists a finite field `GF(11)` with `11` elements,
realized canonically by `ZMod 11`. -/
theorem exists_finiteField_eleven :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨ZMod 11, inferInstance, inferInstance, ZMod.card 11⟩

/-- Section 3.1 Example: there exists a finite field `GF(2^8)` with `256`
elements. -/
theorem exists_finiteField_256 :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = 256 := by
  rw [exists_finiteField_iff_exists_prime_pow]
  exact ⟨2, 8, Nat.prime_two, by decide, by decide⟩

/-- Section 3.1 Example: there is no finite field with `12 = 2^2 * 3` elements,
in any universe. -/
theorem not_exists_finiteField_twelve (K : Type*) [Field K] [Fintype K] :
    Fintype.card K ≠ 12 := by
  intro hcard
  obtain ⟨p, m, hp, hm, hpm⟩ := finiteField_card_prime_pow K
  have h12 : p ^ m = 12 := hpm.symm.trans hcard
  have h2dvd : 2 ∣ p ^ m := by omega
  have h3dvd : 3 ∣ p ^ m := by omega
  have hp2 : p = 2 := by
    have hd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2dvd
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (by decide) |>.symm
  have hp3 : p = 3 := by
    have hd : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h3dvd
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (by decide) |>.symm
  omega

/-! ### Prime Field `G(p) = ZMod p` Arithmetic (Section 3.1) -/

/-- The prime field `ZMod p` has `p` elements (Section 3.1). -/
theorem primeField_card (p : ℕ) [Fact p.Prime] : Fintype.card (ZMod p) = p :=
  ZMod.card p

/-- Every element of the prime field `ZMod p` has canonical residue in `{0, 1, ..., p - 1}`
(Section 3.1). -/
theorem primeField_val_lt (p : ℕ) [Fact p.Prime] (a : ZMod p) : a.val < p :=
  ZMod.val_lt a

/-- Prime field addition corresponds to addition modulo `p` (Section 3.1). -/
theorem primeField_add_val (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    (a + b).val = (a.val + b.val) % p :=
  ZMod.val_add a b

/-- Prime field subtraction corresponds to subtraction modulo `p` (Section 3.1). -/
theorem primeField_sub_val (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    (a - b).val = (a.val + p - b.val) % p := by
  have hb : b.val < p := ZMod.val_lt b
  have hcast : ((a.val + p - b.val : ℕ) : ZMod p) = a - b := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast]

/-- Prime field multiplication corresponds to multiplication modulo `p` (Section 3.1). -/
theorem primeField_mul_val (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    (a * b).val = a.val * b.val % p :=
  ZMod.val_mul a b

/-- Every nonzero element `a` of the prime field `ZMod p` satisfies `a * a⁻¹ = 1`
(Section 3.1). -/
theorem primeField_mul_inv (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a * a⁻¹ = 1 :=
  mul_inv_cancel₀ ha

/-! ### Extended Euclidean Algorithm for Modular Inverses (Section 3.1) -/

/-- Extended Euclidean Algorithm inverse modulo `n` (Section 3.1): for `Nat.Coprime a n`,
Bézout's coefficient `Nat.gcdA a n` satisfies `a * gcdA a n = 1` in `ZMod n`. -/
theorem extendedEuclid_mul_eq_one {a n : ℕ} (hcop : Nat.Coprime a n) :
    (a : ZMod n) * (Nat.gcdA a n : ZMod n) = 1 := by
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a n + (n : ℤ) * Nat.gcdB a n := by
    have h := Nat.gcd_eq_gcd_ab a n
    rw [hcop.gcd_eq_one] at h
    exact h
  have hcast := congrArg (Int.cast (R := ZMod n)) hbez
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero] at hcast
  exact hcast.symm

/-- In a prime field `ZMod p`, the multiplicative inverse of any nonzero element `a` is computed
directly by the Extended Euclidean coefficient `Nat.gcdA a.val p` (Section 3.1). -/
theorem primeField_inv_eq_gcdA (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a⁻¹ = (Nat.gcdA a.val p : ZMod p) := by
  have hcop : Nat.Coprime a.val p := by
    rw [Nat.coprime_comm]
    refine (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr ?_
    intro hdvd
    apply ha
    rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.natCast_eq_zero_iff a.val p).mpr hdvd
  have hmul : a * (Nat.gcdA a.val p : ZMod p) = 1 := by
    simpa only [ZMod.natCast_zmod_val] using extendedEuclid_mul_eq_one hcop
  exact ZMod.inv_eq_of_mul_eq_one p a (Nat.gcdA a.val p : ZMod p) hmul

/-- Unsigned Extended Euclidean modular inverse via `CslibFrontier`'s `BinaryGcd.modInv`
(Section 3.1): for `0 < n` and `Nat.Coprime a n`, `a * modInv a n ≡ 1 [MOD n]`. -/
theorem binaryGcd_modInv_spec {a n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime a n) :
    a * BinaryGcd.modInv a n ≡ 1 [MOD n] :=
  BinaryGcd.mul_modInv_modEq_one hn hcop

/-- `BinaryGcd.modInv a n` equals the canonical residue `((a : ZMod n)⁻¹).val` (Section 3.1). -/
theorem binaryGcd_modInv_eq_zmod_inv_val {a n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime a n) :
    BinaryGcd.modInv a n = ((a : ZMod n)⁻¹).val :=
  BinaryGcd.modInv_eq_zmod_inv_val hn hcop

/-- The unsigned Extended Euclidean modular inverse `BinaryGcd.modInv` is computable in polynomial
time (`CslibFrontier`). -/
theorem binaryGcd_modInv_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => BinaryGcd.modInv p.1 p.2)
      (encPair encNat encNat) encNat :=
  ComputableInPolyTime.binary_modInv

/-- Concrete non-vacuity witness for `GF(11)` arithmetic and Extended Euclidean inversion:
in `ZMod 11`, `3 * 4 = 1` and `BinaryGcd.modInv 3 11 = 4`. -/
theorem primeField_eleven_inv_witness :
    ((3 : ZMod 11) * (4 : ZMod 11) = 1) ∧ BinaryGcd.modInv 3 11 = 4 := by
  have hmul : (3 : ZMod 11) * (4 : ZMod 11) = 1 := by decide
  refine ⟨hmul, ?_⟩
  have hlt : BinaryGcd.modInv 3 11 < 11 := BinaryGcd.modInv_lt (by decide)
  have hmod : 3 * BinaryGcd.modInv 3 11 % 11 = 1 :=
    binaryGcd_modInv_spec (a := 3) (n := 11) (by decide) (by decide)
  omega

end Papers.arxiv_1906_08139
