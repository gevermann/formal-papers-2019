module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Choose.Sum

/-!
# Commutators and the Adjoint Binomial Identity in Noncommutative Rings

This module provides the ring commutator $[a, b] = ab - ba$ and the adjoint operator
$\mathrm{ad}_a : L \to L$, $b \mapsto [a, b]$ on an associative unital ring $L$, together with
the binomial expansion of commuting elements in a ring and the iterated adjoint identity
\[
  a^i b = \sum_{j=0}^{i} \binom{i}{j} \mathrm{ad}_a^{i-j}(b) \cdot a^j.
\]

## Main declarations

* `Papers.arxiv_1908_09179.ringCommutator`, `Papers.arxiv_1908_09179.ringCommutator_def`,
  `Papers.arxiv_1908_09179.ringCommutator_eq_lie`: the ring commutator `[a, b] = a * b - b * a` in
  an associative ring `L`.
* `Papers.arxiv_1908_09179.adOp`, `Papers.arxiv_1908_09179.adOp_def`,
  `Papers.arxiv_1908_09179.adOp_apply`, `Papers.arxiv_1908_09179.adOp_add`,
  `Papers.arxiv_1908_09179.adOp_neg`, `Papers.arxiv_1908_09179.adOp_sub`,
  `Papers.arxiv_1908_09179.adOp_zero`, `Papers.arxiv_1908_09179.adOp_zsmul`,
  `Papers.arxiv_1908_09179.adEnd`: the adjoint operator `ad_a : L → L`, `b ↦ a * b - b * a`, and
  its `ℤ`-linear endomorphism bundle.
* `Papers.arxiv_1908_09179.commute_add_pow`: the binomial formula
  `(x + y) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : A) * x ^ k * y ^ (n - k)` for
  commuting elements `x, y` of a noncommutative ring `A`.
* `Papers.arxiv_1908_09179.pow_mul_eq_sum_choose_adOp_iterate`: the iterated adjoint identity
  `a ^ i * b = ∑ j ∈ Finset.range (i + 1), (i.choose j : A) * (adOp a)^[i - j] b * a ^ j`.

## Source correspondence

Corresponds to Darij Grinberg, *Commutators, matrices and an identity of Copeland*
(`arXiv:1908.09179v1`):
* Subsection 2.1: `Papers.arxiv_1908_09179.ringCommutator`, `Papers.arxiv_1908_09179.adOp`.
* Proposition 3.4: `Papers.arxiv_1908_09179.commute_add_pow`.
* Lemma 3.3: `Papers.arxiv_1908_09179.pow_mul_eq_sum_choose_adOp_iterate`.
-/

public section

namespace Papers.arxiv_1908_09179

section Commutator

variable {L : Type*} [Ring L]

/-- The commutator `[a, b] = a * b - b * a` of two elements `a, b` of an associative ring `L`. -/
@[expose]
def ringCommutator (a b : L) : L := a * b - b * a

/-- Definitional unfolding lemma for `ringCommutator`. -/
theorem ringCommutator_def (a b : L) : ringCommutator a b = a * b - b * a := rfl

/-- `ringCommutator` agrees with the Mathlib associative-ring Lie bracket `⁅a, b⁆`. -/
theorem ringCommutator_eq_lie (a b : L) : ringCommutator a b = ⁅a, b⁆ := rfl

@[simp]
theorem ringCommutator_self (a : L) : ringCommutator a a = 0 := sub_self (a * a)

@[simp]
theorem ringCommutator_one_left (a : L) : ringCommutator 1 a = 0 := by
  rw [ringCommutator_def, one_mul, mul_one, sub_self]

@[simp]
theorem ringCommutator_one_right (a : L) : ringCommutator a 1 = 0 := by
  rw [ringCommutator_def, mul_one, one_mul, sub_self]

/-- The adjoint operator `ad_a : L → L`, `b ↦ [a, b] = a * b - b * a`. -/
@[expose]
def adOp (a : L) (b : L) : L := ringCommutator a b

/-- Definitional unfolding lemma for `adOp`. -/
theorem adOp_def (a b : L) : adOp a b = ringCommutator a b := rfl

/-- Evaluation of `adOp a` at `b` as `a * b - b * a`. -/
@[grind =]
theorem adOp_apply (a b : L) : adOp a b = a * b - b * a := rfl

@[simp]
theorem adOp_zero (a : L) : adOp a 0 = 0 := by
  simp [adOp_apply]

@[simp]
theorem adOp_add (a b c : L) : adOp a (b + c) = adOp a b + adOp a c := by
  simp only [adOp_apply, mul_add, add_mul]
  abel

@[simp]
theorem adOp_neg (a b : L) : adOp a (-b) = -adOp a b := by
  simp only [adOp_apply, mul_neg, neg_mul]
  abel

@[simp]
theorem adOp_sub (a b c : L) : adOp a (b - c) = adOp a b - adOp a c := by
  simp only [adOp_apply, mul_sub, sub_mul]
  abel

/-- `ℕ`-linearity of `adOp a`. -/
theorem adOp_nsmul (a : L) (n : ℕ) (b : L) : adOp a (n • b) = n • adOp a b := by
  simp only [adOp_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- `ℤ`-linearity of `adOp a`. -/
theorem adOp_zsmul (a : L) (n : ℤ) (b : L) : adOp a (n • b) = n • adOp a b := by
  simp only [adOp_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- `adOp a` bundled as a `ℤ`-linear endomorphism of `L`. -/
@[expose]
def adEnd (a : L) : Module.End ℤ L where
  toFun := adOp a
  map_add' := adOp_add a
  map_smul' := adOp_zsmul a

/-- Definitional unfolding lemma for `adEnd`. -/
theorem adEnd_def (a : L) : (adEnd a : L → L) = adOp a := rfl

@[simp, grind =]
theorem adEnd_apply (a b : L) : adEnd a b = adOp a b := rfl

/-- Iterating `adOp a` agrees with powers of `adEnd a` in `Module.End ℤ L`. -/
theorem adEnd_pow_apply (a b : L) (k : ℕ) : (adEnd a ^ k) b = (adOp a)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, adEnd_apply, Function.iterate_succ_apply', ih]

end Commutator

section BinomialAndAdjoint

variable {A : Type*} [Ring A]

/-- Binomial formula for two commuting elements `x` and `y` in an associative ring `A`
(Proposition 3.4). -/
theorem commute_add_pow {x y : A} (hxy : x * y = y * x) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : A) * x ^ k * y ^ (n - k) := by
  have hcomm : Commute x y := hxy
  rw [hcomm.add_pow' n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k p ↦ n.choose k • (x ^ k * y ^ p))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul, mul_assoc]

private def leftMulEnd (a : A) : Module.End ℤ A where
  toFun c := a * c
  map_add' c d := mul_add a c d
  map_smul' n c := mul_smul_comm n a c

private def rightMulEnd (a : A) : Module.End ℤ A where
  toFun c := c * a
  map_add' c d := add_mul c d a
  map_smul' n c := smul_mul_assoc n c a

private theorem leftMulEnd_pow_apply (a c : A) (k : ℕ) :
    (leftMulEnd a ^ k) c = a ^ k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change a * (a ^ k * c) = a ^ (k + 1) * c
    rw [← mul_assoc, ← pow_succ']

private theorem rightMulEnd_pow_apply (a c : A) (k : ℕ) :
    (rightMulEnd a ^ k) c = c * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change c * a ^ k * a = c * a ^ (k + 1)
    rw [mul_assoc, ← pow_succ]

/-- Iterated adjoint binomial identity in an associative ring `A` (Lemma 3.3):
`a ^ i * b = ∑ j ∈ Finset.range (i + 1), (i.choose j : A) * (adOp a)^[i - j] b * a ^ j`. -/
theorem pow_mul_eq_sum_choose_adOp_iterate (a b : A) (i : ℕ) :
    a ^ i * b =
      ∑ j ∈ Finset.range (i + 1), (i.choose j : A) * (adOp a)^[i - j] b * a ^ j := by
  have hadd : rightMulEnd a + adEnd a = leftMulEnd a := by
    ext c
    change c * a + (a * c - c * a) = a * c
    abel
  have hcomm : Commute (rightMulEnd a) (adEnd a) := by
    ext c
    change (a * c - c * a) * a = a * (c * a) - c * a * a
    rw [sub_mul, mul_assoc]
  have hpow := hcomm.add_pow' i
  rw [hadd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j p ↦ i.choose j • (rightMulEnd a ^ j * adEnd a ^ p))] at hpow
  have happ := congrArg (fun f : Module.End ℤ A ↦ f b) hpow
  rw [leftMulEnd_pow_apply, LinearMap.sum_apply] at happ
  rw [happ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, adEnd_pow_apply, rightMulEnd_pow_apply,
    nsmul_eq_mul, mul_assoc]

end BinomialAndAdjoint

end Papers.arxiv_1908_09179
