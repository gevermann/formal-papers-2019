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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bulletproofs Setup, Inner-Product Argument, and Multi-Exponentiation (Sections 4.3.1, 4.3.2,
  4.3.4)

This module formalizes the Bulletproofs notation, setup algorithms, inner-product argument (IPA),
and multi-exponentiation optimization from Section 4.3 (`\label{bpsec}`, `main.tex:610-794,
911-940`) of Morais, Koens, van Wijk, and Koren (`arXiv:1907.06381`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* **Section 4.3 (`main.tex:615-635`)**: `halfLeft`, `halfRight`, `powersVec`, `onesVec`,
  `hadamard`, `innerProd`, `multiExp`, `VecPoly`, `VecPoly.eval`, `vecPolyInnerProd`.
* **Algorithms 17–20 (`setupalg`, `compgenalg`, `setupipalg`, `setuprpalg`, `main.tex:637-711`)**:
  `secp256k1Curve`, `mapToGroup`, `IPParams`, `RPParams`, `computeGenerators`, `setupIP`, `setupRP`.
* **Algorithms 21–24 (`calg`, `bp1alg`, `bp2alg`, `vbp2alg`, `main.tex:713-794`)**: `commitIP`,
  `commitIPWithU`, `ipaStepCL`, `ipaStepCR`, `ipaStepL`, `ipaStepR`, `ipaFoldG`, `ipaFoldH`,
  `ipaFoldA`, `ipaFoldB`, `ipaFoldP`, `IPAProof`, `computeIPAProof`, `proveIP`, `verifyIP`.
* **Section 4.3.4 (`main.tex:916-935`)**: `bpBitSign`, `multiExpScalars`, `foldGeneratorsG`,
  `foldGeneratorsH`, `foldCommitmentP`, `verifyIPMultiExp`.
* **Soundness**: `HasNontrivialDLRelation`, `IPAForkTree`, `IPAForkTree.Valid`.

## Main results

* `eval_vecPolyInnerProd`, `ipdef_literal_triangular_ne`: evaluation identity for vector-polynomial
  inner products and counterexample for the triangular bound `j ≤ i` on `main.tex:633`.
* `mapToGroup_mem_curve`, `secp256k1Curve_nonsingular`: every point returned by `MapToGroup` lies
  on the nonsingular Koblitz curve `y^2 = x^3 + 7` over `ZMod p` (`p ∉ {2, 3, 7}`).
* `ipaStep_invariant`, `verifyIPACore_computeIPAProof`, `verifyIP_proveIP`: full completeness of the
  recursive Bulletproofs inner-product argument for all `n = 2^k`.
* `ipaStep_literal_gg_fails`: concrete counterexample for the `h' = g^x g^{x⁻¹}` typo on
  `main.tex:764, 784`.
* `foldGeneratorsG_eq_multiExp`, `foldGeneratorsH_eq_multiExp`, `verifyIPACore_eq_verifyIPMultiExp`:
  exact equivalence between iterative IPA verification and the single multi-exponentiation check
  (`main.tex:920-934`).
* `ipa_tree_extraction`: multi-round 4-fork extraction soundness — any valid depth-`k` 4-ary fork
  tree yields either an opening `(a, b)` with `P = g^a h^b u^{\langle a, b \rangle}` or a
  non-trivial discrete-logarithm relation among `(g, h, u)`.
-/

public section

namespace Papers.arxiv_1907_06381

open Polynomial

/-! ### Section 4.3 Vector, Multi-Exponentiation, and Vector-Polynomial Operations -/

/-- Left half `a_{[:2^k]}` of a length-`2^(k+1)` vector (`main.tex:617`). -/
def halfLeft {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩

/-- Right half `a_{[2^k:]}` of a length-`2^(k+1)` vector (`main.tex:619`). -/
def halfRight {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v ⟨2 ^ k + i.val, by have := i.isLt; rw [pow_succ]; omega⟩

/-- Concatenation of two length-`2^k` vectors into a length-`2^(k+1)` vector. -/
def halfAppend {α : Type*} {k : ℕ} (u v : Fin (2 ^ k) → α) : Fin (2 ^ (k + 1)) → α :=
  fun i => if h : i.val < 2 ^ k then u ⟨i.val, h⟩
    else v ⟨i.val - 2 ^ k, by
      have hi := i.isLt
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
      omega⟩

/-- Left half of `halfAppend u v` recovers `u`. -/
@[simp]
theorem halfLeft_halfAppend {α : Type*} {k : ℕ} (u v : Fin (2 ^ k) → α) :
    halfLeft (halfAppend u v) = u := by
  funext i
  simp [halfLeft, halfAppend, i.isLt]

/-- Right half of `halfAppend u v` recovers `v`. -/
@[simp]
theorem halfRight_halfAppend {α : Type*} {k : ℕ} (u v : Fin (2 ^ k) → α) :
    halfRight (halfAppend u v) = v := by
  funext i
  have hnot : ¬ (2 ^ k + i.val < 2 ^ k) := by omega
  simp [halfRight, halfAppend, hnot]

/-- Splitting a sum over `Fin (2 ^ (k + 1))` into left and right halves over `Fin (2 ^ k)`. -/
theorem sum_fin_pow_two_succ {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (2 ^ (k + 1)) → M) :
    ∑ i : Fin (2 ^ (k + 1)), f i =
      (∑ i : Fin (2 ^ k), halfLeft f i) + (∑ i : Fin (2 ^ k), halfRight f i) := by
  have hcast : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  let e : Fin (2 ^ k + 2 ^ k) ≃ Fin (2 ^ (k + 1)) := finCongr hcast.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  rfl

/-- Powers vector `k^n = [1, k, k^2, ..., k^{n-1}]` (`main.tex:623`). -/
def powersVec {R : Type*} [Semiring R] (x : R) (n : ℕ) : Fin n → R :=
  fun i => x ^ i.val

/-- Coordinate formula for `powersVec`. -/
theorem powersVec_apply {R : Type*} [Semiring R] (x : R) (n : ℕ) (i : Fin n) :
    powersVec x n i = x ^ i.val := by
  rfl

/-- All-ones vector `1^n = [1, ..., 1]` (`main.tex:820`). -/
def onesVec {R : Type*} [One R] (n : ℕ) : Fin n → R :=
  fun _ => 1

/-- Coordinate formula for `onesVec`. -/
theorem onesVec_apply {R : Type*} [One R] (n : ℕ) (i : Fin n) :
    onesVec (R := R) n i = 1 := by
  rfl

/-- Component-wise Hadamard product `a ∘ b` (`main.tex:629`). -/
def hadamard {R : Type*} [Mul R] {n : ℕ} (a b : Fin n → R) : Fin n → R :=
  fun i => a i * b i

/-- Coordinate formula for `hadamard`. -/
theorem hadamard_apply {R : Type*} [Mul R] {n : ℕ} (a b : Fin n → R) (i : Fin n) :
    hadamard a b i = a i * b i := by
  rfl

/-- Standard inner product `⟨a, b⟩ = ∑_i a_i b_i` (`main.tex:633`). -/
def innerProd {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n → R) : R :=
  ∑ i : Fin n, a i * b i

/-- Sum expansion for `innerProd`. -/
theorem innerProd_eq_sum {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n → R) :
    innerProd a b = ∑ i : Fin n, a i * b i := by
  rfl

/-- Multi-exponentiation `g^a = ∑_i a_i • g_i` written additively (`main.tex:627`). -/
def multiExp {R G : Type*} [AddCommMonoid G] [SMul R G] {n : ℕ}
    (g : Fin n → G) (a : Fin n → R) : G :=
  ∑ i : Fin n, a i • g i

/-- Sum expansion for `multiExp`. -/
theorem multiExp_eq_sum {R G : Type*} [AddCommMonoid G] [SMul R G] {n : ℕ}
    (g : Fin n → G) (a : Fin n → R) :
    multiExp g a = ∑ i : Fin n, a i • g i := by
  rfl

section VecAlgebra

variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]

/-- Symmetry of the inner product `⟨a, b⟩ = ⟨b, a⟩`. -/
theorem innerProd_comm {n : ℕ} (a b : Fin n → R) :
    innerProd a b = innerProd b a := by
  unfold innerProd
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Zero left argument annihilates the inner product. -/
@[simp]
theorem innerProd_zero_left {n : ℕ} (b : Fin n → R) :
    innerProd (0 : Fin n → R) b = 0 := by
  simp [innerProd]

/-- Zero right argument annihilates the inner product. -/
@[simp]
theorem innerProd_zero_right {n : ℕ} (a : Fin n → R) :
    innerProd a (0 : Fin n → R) = 0 := by
  simp [innerProd]

/-- Left additivity of the inner product. -/
theorem innerProd_add_left {n : ℕ} (a₁ a₂ b : Fin n → R) :
    innerProd (a₁ + a₂) b = innerProd a₁ b + innerProd a₂ b := by
  simp only [innerProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of the inner product. -/
theorem innerProd_add_right {n : ℕ} (a b₁ b₂ : Fin n → R) :
    innerProd a (b₁ + b₂) = innerProd a b₁ + innerProd a b₂ := by
  simp only [innerProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left subtractivity of the inner product. -/
theorem innerProd_sub_left {n : ℕ} (a₁ a₂ b : Fin n → R) :
    innerProd (a₁ - a₂) b = innerProd a₁ b - innerProd a₂ b := by
  simp only [innerProd, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Left scalar-multiplication linearity of the inner product. -/
theorem innerProd_smul_left {n : ℕ} (c : R) (a b : Fin n → R) :
    innerProd (c • a) b = c * innerProd a b := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Right scalar-multiplication linearity of the inner product. -/
theorem innerProd_smul_right {n : ℕ} (c : R) (a b : Fin n → R) :
    innerProd a (c • b) = c * innerProd a b := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Associativity between inner product and Hadamard product: `⟨a ∘ b, c⟩ = ⟨a, b ∘ c⟩`. -/
theorem innerProd_hadamard_assoc {n : ℕ} (a b c : Fin n → R) :
    innerProd (hadamard a b) c = innerProd a (hadamard b c) := by
  unfold innerProd hadamard
  refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

/-- Splitting an inner product of length `2^(k+1)` into left and right halves. -/
theorem innerProd_split {k : ℕ} (a b : Fin (2 ^ (k + 1)) → R) :
    innerProd a b = innerProd (halfLeft a) (halfLeft b) + innerProd (halfRight a) (halfRight b) :=
  sum_fin_pow_two_succ (fun i => a i * b i)

/-- Multi-exponentiation by the zero vector vanishes. -/
@[simp]
theorem multiExp_zero {n : ℕ} (g : Fin n → G) :
    multiExp g (0 : Fin n → R) = 0 := by
  simp [multiExp]

/-- Multi-exponentiation distributes over vector negation. -/
@[simp]
theorem multiExp_neg {n : ℕ} (g : Fin n → G) (a : Fin n → R) :
    multiExp g (-a) = -multiExp g a := by
  simp [multiExp]

/-- Multi-exponentiation distributes over vector addition. -/
theorem multiExp_add {n : ℕ} (g : Fin n → G) (a b : Fin n → R) :
    multiExp g (a + b) = multiExp g a + multiExp g b := by
  simp only [multiExp, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Multi-exponentiation distributes over vector subtraction. -/
theorem multiExp_sub {n : ℕ} (g : Fin n → G) (a b : Fin n → R) :
    multiExp g (a - b) = multiExp g a - multiExp g b := by
  simp only [multiExp, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Multi-exponentiation commutes with scalar multiplication. -/
theorem multiExp_smul {n : ℕ} (g : Fin n → G) (c : R) (a : Fin n → R) :
    multiExp g (c • a) = c • multiExp g a := by
  simp only [multiExp, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- Splitting a multi-exponentiation of length `2^(k+1)` into left and right halves. -/
theorem multiExp_split {k : ℕ} (g : Fin (2 ^ (k + 1)) → G) (a : Fin (2 ^ (k + 1)) → R) :
    multiExp g a = multiExp (halfLeft g) (halfLeft a) + multiExp (halfRight g) (halfRight a) :=
  sum_fin_pow_two_succ (fun i => a i • g i)

end VecAlgebra

/-- Vector polynomial `p(X) = ∑_{i=0}^d p_i X^i ∈ R^n[X]` (`main.tex:629`). -/
abbrev VecPoly (R : Type*) (n d : ℕ) := Fin (d + 1) → Fin n → R

/-- Evaluation of a vector polynomial at a scalar `x : R`. -/
def VecPoly.eval {R : Type*} [Semiring R] {n d : ℕ} (p : VecPoly R n d) (x : R) : Fin n → R :=
  fun k => ∑ i : Fin (d + 1), p i k * x ^ i.val

/-- Coordinate sum formula for `VecPoly.eval`. -/
theorem VecPoly.eval_eq_sum {R : Type*} [Semiring R] {n d : ℕ} (p : VecPoly R n d) (x : R)
    (k : Fin n) :
    p.eval x k = ∑ i : Fin (d + 1), p i k * x ^ i.val := by
  rfl

/-- Inner product of two degree-`d` vector polynomials (`\label{ipdef}`, `main.tex:633`, repaired
to the full square sum `∑_{i=0}^d ∑_{j=0}^d ⟨l_i, r_j⟩ X^{i+j}`). -/
noncomputable def vecPolyInnerProd {R : Type*} [CommRing R] {n d : ℕ}
    (l r : VecPoly R n d) : R[X] :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), C (innerProd (l i) (r j)) * X ^ (i.val + j.val)

/-- Evaluating `vecPolyInnerProd l r` at `x` equals `⟨l(x), r(x)⟩`. -/
theorem eval_vecPolyInnerProd {R : Type*} [CommRing R] {n d : ℕ}
    (l r : VecPoly R n d) (x : R) :
    (vecPolyInnerProd l r).eval x = innerProd (l.eval x) (r.eval x) := by
  have heval : (vecPolyInnerProd l r).eval x =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), innerProd (l i) (r j) * x ^ (i.val + j.val) := by
    unfold vecPolyInnerProd
    change Polynomial.evalRingHom x _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [heval]
  simp only [innerProd, VecPoly.eval]
  calc
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (∑ k : Fin n, l i k * r j k) * x ^ (i.val + j.val)
        = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin n,
            (l i k * x ^ i.val) * (r j k * x ^ j.val) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add]; ring
    _ = ∑ i : Fin (d + 1), ∑ k : Fin n, ∑ j : Fin (d + 1),
          (l i k * x ^ i.val) * (r j k * x ^ j.val) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin n, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (l i k * x ^ i.val) * (r j k * x ^ j.val) := Finset.sum_comm
    _ = ∑ k : Fin n, (∑ i : Fin (d + 1), l i k * x ^ i.val) *
          (∑ j : Fin (d + 1), r j k * x ^ j.val) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- **Formalization-note counterexample (`main.tex:633`)**: the triangular
upper limit `j ≤ i` printed in Equation (1) omits the cross term `(i = 0, j = 1)`, so it fails
to equal `⟨l(x), r(x)⟩` for degree-1 vector polynomials over `ZMod 5`. -/
theorem ipdef_literal_triangular_ne :
    let l : VecPoly (ZMod 5) 1 1 := fun i _ => if i.val = 0 then 1 else 0
    let r : VecPoly (ZMod 5) 1 1 := fun j _ => if j.val = 1 then 1 else 0
    let triangularEval : ZMod 5 :=
      ∑ i : Fin 2, ∑ j ∈ (Finset.univ.filter (fun j : Fin 2 => j.val ≤ i.val)),
        innerProd (l i) (r j) * (2 : ZMod 5) ^ (i.val + j.val)
    triangularEval ≠ innerProd (l.eval 2) (r.eval 2) := by
  decide

/-! ### Algorithms 17–20: Bulletproofs Setup and `MapToGroup` (`main.tex:637-711`) -/

/-- The Koblitz elliptic curve `secp256k1` (`y^2 = x^3 + 7`) over `ZMod p` (`main.tex:641, 650`).
-/
def secp256k1Curve (p : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, 0, 7⟩

/-- Discriminant of `secp256k1Curve p` is `-21168` in `ZMod p`. -/
theorem secp256k1Curve_discriminant (p : ℕ) :
    (secp256k1Curve p).Δ = (-21168 : ZMod p) := by
  simp [secp256k1Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- For any prime `p ∉ {2, 3, 7}`, `secp256k1Curve p` has nonzero discriminant, so every affine
solution of `y^2 = x^3 + 7` is nonsingular. -/
theorem secp256k1Curve_nonsingular {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hp7 : p ≠ 7) {x y : ZMod p} (heq : (secp256k1Curve p).toAffine.Equation x y) :
    (secp256k1Curve p).toAffine.Nonsingular x y := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero]
  · exact heq
  · rw [secp256k1Curve_discriminant]
    have hfac : (-21168 : ZMod p) = -((2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3 * (7 : ZMod p) ^ 2) := by
      norm_num
    rw [hfac, neg_ne_zero]
    have hp : p.Prime := Fact.out
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h; exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)))
    have h7 : (7 : ZMod p) ≠ 0 := by
      intro h; exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        ((ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using h)))
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3)) (pow_ne_zero 2 h7)

/-- Bounded try-and-increment loop for Algorithm 17 (`MapToGroup`, `main.tex:643-663`). -/
def mapToGroupLoop (p : ℕ) (H : String → ℕ → ZMod p) (sqrtOpt : ZMod p → Option (ZMod p))
    (m : String) : ℕ → ℕ → Option (ZMod p × ZMod p)
  | 0, _ => none
  | fuel + 1, i =>
    let x := H m i
    let rhs := x ^ 3 + 7
    match sqrtOpt rhs with
    | some y => some (x, y)
    | none => mapToGroupLoop p H sqrtOpt m fuel (i + 1)

/-- Algorithm 17 (`\label{setupalg}`, `main.tex:643-663`): Nothing-Up-My-Sleeve `MapToGroup`
trying counters `0 ≤ i < 256` to find an affine point `(x, y)` on `y^2 = x^3 + 7 (mod p)`. -/
def mapToGroup (p : ℕ) (H : String → ℕ → ZMod p) (sqrtOpt : ZMod p → Option (ZMod p))
    (m : String) : Option (ZMod p × ZMod p) :=
  mapToGroupLoop p H sqrtOpt m 256 0

private theorem mapToGroupLoop_mem_curve (p : ℕ) (H : String → ℕ → ZMod p)
    (sqrtOpt : ZMod p → Option (ZMod p))
    (hsqrt : ∀ r y, sqrtOpt r = some y → y ^ 2 = r) (m : String) :
    ∀ fuel i x y, mapToGroupLoop p H sqrtOpt m fuel i = some (x, y) →
      (secp256k1Curve p).toAffine.Equation x y := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ h
    simp [mapToGroupLoop] at h
  | succ f ih =>
    intro i x y h
    unfold mapToGroupLoop at h
    dsimp only at h
    cases hsq : sqrtOpt (H m i ^ 3 + 7) with
    | none =>
      rw [hsq] at h
      exact ih (i + 1) x y h
    | some y' =>
      rw [hsq] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [secp256k1Curve, WeierstrassCurve.toAffine, zero_mul, add_zero]
      exact hsqrt _ _ hsq

/-- **Correctness of `MapToGroup`** (Algorithm 17, `main.tex:643-663`): whenever `sqrtOpt` is
sound (`sqrtOpt r = some y → y^2 = r`) and `mapToGroup` succeeds with `(x, y)`, the point `(x, y)`
satisfies the `secp256k1` curve equation `y^2 = x^3 + 7 (mod p)`. -/
theorem mapToGroup_mem_curve (p : ℕ) (H : String → ℕ → ZMod p)
    (sqrtOpt : ZMod p → Option (ZMod p))
    (hsqrt : ∀ r y, sqrtOpt r = some y → y ^ 2 = r) (m : String) {x y : ZMod p}
    (h : mapToGroup p H sqrtOpt m = some (x, y)) :
    (secp256k1Curve p).toAffine.Equation x y :=
  mapToGroupLoop_mem_curve p H sqrtOpt hsqrt m 256 0 x y h

/-- Algorithm 19 (`\label{setupipalg}`, `main.tex:684-693`): Parameters
`params_IP = (g, h, g⃗, h⃗, u)` for an inner-product argument of dimension `n = 2^k`. -/
@[ext]
structure IPParams (G : Type*) (k : ℕ) where
  /-- Scalar commitment base `g ∈ G`. -/
  g : G
  /-- Scalar commitment blinding base `h ∈ G`. -/
  h : G
  /-- Left vector generators `g⃗ ∈ G^{2^k}`. -/
  gs : Fin (2 ^ k) → G
  /-- Right vector generators `h⃗ ∈ G^{2^k}`. -/
  hs : Fin (2 ^ k) → G
  /-- Inner-product commitment base `u ∈ G`. -/
  u : G

/-- Algorithm 20 (`\label{setuprpalg}`, `main.tex:695-711`): Parameters
`params_RP = (params_IP, n)` for Bulletproofs range proofs over `[0, 2^n)` with `n = 2^k`. -/
@[ext]
structure RPParams (G : Type*) (k : ℕ) where
  /-- Embedded inner-product parameters. -/
  ip : IPParams G k

/-- Algorithm 18 (`\label{compgenalg}`, `main.tex:665-682`): `ComputeGenerators` derives vector
generators `g⃗[i] = c_i • g` and `h⃗[i] = d_i • g` from scalars `c, d : Fin (2^k) → ZMod p`. -/
def computeGenerators {p : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod p) G] {k : ℕ}
    (g h : G) (cs ds : Fin (2 ^ k) → ZMod p) :
    G × G × (Fin (2 ^ k) → G) × (Fin (2 ^ k) → G) :=
  (g, h, fun i => cs i • g, fun i => ds i • g)

/-- Algorithm 19 (`\label{setupipalg}`, `main.tex:684-693`): `Setup_IP` packages
`(g, h, g⃗, h⃗, u)`. -/
def setupIP {G : Type*} {k : ℕ} (g h : G) (gs hs : Fin (2 ^ k) → G) (u : G) : IPParams G k :=
  ⟨g, h, gs, hs, u⟩

/-- Algorithm 20 (`\label{setuprpalg}`, `main.tex:695-711`): `Setup_RP` checks `b = 2^(2^k)` and
builds `RPParams G k`. -/
def setupRP {G : Type*} {k : ℕ} (b : ℕ) (ip : IPParams G k) : Option (RPParams G k) :=
  if b = 2 ^ (2 ^ k) then some ⟨ip⟩ else none

/-! ### Algorithms 21–24: Bulletproofs Inner-Product Argument (`main.tex:713-794`) -/

section IPA

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]

/-- Algorithm 21 (`\label{calg}`, `main.tex:719-728`): Vector commitment `P = g⃗^a h⃗^b`. -/
def commitIP {n : ℕ} (gs hs : Fin n → G) (a b : Fin n → ZMod p) : G :=
  multiExp gs a + multiExp hs b

/-- Expansion of `commitIP` into left and right multi-exponentiations. -/
theorem commitIP_eq {n : ℕ} (gs hs : Fin n → G) (a b : Fin n → ZMod p) :
    commitIP gs hs a b = multiExp gs a + multiExp hs b := by
  rfl

/-- Extended inner-product commitment `P' = g⃗^a h⃗^b u^c` (`main.tex:735, 788`). -/
def commitIPWithU {n : ℕ} (gs hs : Fin n → G) (u : G) (a b : Fin n → ZMod p) (c : ZMod p) : G :=
  multiExp gs a + multiExp hs b + c • u

/-- Cross inner product `c_L = ⟨a_{[:n']}, b_{[n':]}⟩` (`main.tex:757`). -/
def ipaStepCL {k : ℕ} (a b : Fin (2 ^ (k + 1)) → ZMod p) : ZMod p :=
  innerProd (halfLeft a) (halfRight b)

/-- Cross inner product `c_R = ⟨a_{[n':]}, b_{[:n']}⟩` (`main.tex:758`). -/
def ipaStepCR {k : ℕ} (a b : Fin (2 ^ (k + 1)) → ZMod p) : ZMod p :=
  innerProd (halfRight a) (halfLeft b)

/-- Left compression commitment `L = g⃗_{[n':]}^{a_{[:n']}} h⃗_{[:n']}^{b_{[n':]}} u^{c_L}`
(`main.tex:759`). -/
def ipaStepL {k : ℕ} (gs hs : Fin (2 ^ (k + 1)) → G) (u : G)
    (a b : Fin (2 ^ (k + 1)) → ZMod p) : G :=
  multiExp (halfRight gs) (halfLeft a) + multiExp (halfLeft hs) (halfRight b) +
    ipaStepCL a b • u

/-- Right compression commitment `R = g⃗_{[:n']}^{a_{[n':]}} h⃗_{[n':]}^{b_{[:n']}} u^{c_R}`
(`main.tex:760`). -/
def ipaStepR {k : ℕ} (gs hs : Fin (2 ^ (k + 1)) → G) (u : G)
    (a b : Fin (2 ^ (k + 1)) → ZMod p) : G :=
  multiExp (halfLeft gs) (halfRight a) + multiExp (halfRight hs) (halfLeft b) +
    ipaStepCR a b • u

/-- Folded left generator vector `g⃗' = g⃗_{[:n']}^{x⁻¹} ∘ g⃗_{[n':]}^x` (`main.tex:763, 783`). -/
def ipaFoldG {k : ℕ} (gs : Fin (2 ^ (k + 1)) → G) (x : ZMod p) : Fin (2 ^ k) → G :=
  fun i => x⁻¹ • halfLeft gs i + x • halfRight gs i

/-- Folded right generator vector `h⃗' = h⃗_{[:n']}^x ∘ h⃗_{[n':]}^{x⁻¹}` (repaired from the
`g⃗` typo in `main.tex:764, 784`; see `ipaStep_literal_gg_fails`). -/
def ipaFoldH {k : ℕ} (hs : Fin (2 ^ (k + 1)) → G) (x : ZMod p) : Fin (2 ^ k) → G :=
  fun i => x • halfLeft hs i + x⁻¹ • halfRight hs i

/-- Folded witness vector `a' = x a_{[:n']} + x⁻¹ a_{[n':]}` (`main.tex:766`). -/
def ipaFoldA {k : ℕ} (a : Fin (2 ^ (k + 1)) → ZMod p) (x : ZMod p) : Fin (2 ^ k) → ZMod p :=
  fun i => x * halfLeft a i + x⁻¹ * halfRight a i

/-- Folded witness vector `b' = x⁻¹ b_{[:n']} + x b_{[n':]}` (`main.tex:767`). -/
def ipaFoldB {k : ℕ} (b : Fin (2 ^ (k + 1)) → ZMod p) (x : ZMod p) : Fin (2 ^ k) → ZMod p :=
  fun i => x⁻¹ * halfLeft b i + x * halfRight b i

/-- Folded commitment `P' = L^{x^2} · P · R^{x^{-2}}` (`main.tex:765, 785`). -/
def ipaFoldP (P L R : G) (x : ZMod p) : G :=
  (x ^ 2) • L + P + (x⁻¹ ^ 2) • R

/-- **Core halving invariant for the Bulletproofs IPA** (Algorithms 23–24, `main.tex:756-768`):
for any nonzero challenge `x ∈ (ZMod p)ˣ`,
`(g⃗')^{a'} (h⃗')^{b'} u^{⟨a', b'⟩} = L^{x^2} P R^{x^{-2}}`. -/
theorem ipaStep_invariant {k : ℕ} (gs hs : Fin (2 ^ (k + 1)) → G) (u : G)
    (a b : Fin (2 ^ (k + 1)) → ZMod p) {x : ZMod p} (hx : x ≠ 0) :
    commitIPWithU (ipaFoldG gs x) (ipaFoldH hs x) u (ipaFoldA a x) (ipaFoldB b x)
        (innerProd (ipaFoldA a x) (ipaFoldB b x)) =
      ipaFoldP (commitIPWithU gs hs u a b (innerProd a b))
        (ipaStepL gs hs u a b) (ipaStepR gs hs u a b) x := by
  have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hmul' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  have hg : multiExp (ipaFoldG gs x) (ipaFoldA a x) =
      multiExp gs a + (x ^ 2) • multiExp (halfRight gs) (halfLeft a) +
        (x⁻¹ ^ 2) • multiExp (halfLeft gs) (halfRight a) := by
    rw [multiExp_split gs a]
    simp only [multiExp, ipaFoldG, ipaFoldA, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_add, add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have c1 : x * halfLeft a i * x⁻¹ = halfLeft a i := by
      calc x * halfLeft a i * x⁻¹ = halfLeft a i * (x * x⁻¹) := by ring
        _ = halfLeft a i := by rw [hmul, mul_one]
    have c2 : x⁻¹ * halfRight a i * x = halfRight a i := by
      calc x⁻¹ * halfRight a i * x = halfRight a i * (x⁻¹ * x) := by ring
        _ = halfRight a i := by rw [hmul', mul_one]
    have c3 : x * halfLeft a i * x = x ^ 2 * halfLeft a i := by ring
    have c4 : x⁻¹ * halfRight a i * x⁻¹ = x⁻¹ ^ 2 * halfRight a i := by ring
    rw [c1, c2, c3, c4]
    simp only [smul_smul]
    abel
  have hh : multiExp (ipaFoldH hs x) (ipaFoldB b x) =
      multiExp hs b + (x ^ 2) • multiExp (halfLeft hs) (halfRight b) +
        (x⁻¹ ^ 2) • multiExp (halfRight hs) (halfLeft b) := by
    rw [multiExp_split hs b]
    simp only [multiExp, ipaFoldH, ipaFoldB, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_add, add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have c1 : x⁻¹ * halfLeft b i * x = halfLeft b i := by
      calc x⁻¹ * halfLeft b i * x = halfLeft b i * (x⁻¹ * x) := by ring
        _ = halfLeft b i := by rw [hmul', mul_one]
    have c2 : x * halfRight b i * x⁻¹ = halfRight b i := by
      calc x * halfRight b i * x⁻¹ = halfRight b i * (x * x⁻¹) := by ring
        _ = halfRight b i := by rw [hmul, mul_one]
    have c3 : x * halfRight b i * x = x ^ 2 * halfRight b i := by ring
    have c4 : x⁻¹ * halfLeft b i * x⁻¹ = x⁻¹ ^ 2 * halfLeft b i := by ring
    rw [c1, c2, c3, c4]
    simp only [smul_smul]
    abel
  have hip : innerProd (ipaFoldA a x) (ipaFoldB b x) =
      innerProd a b + x ^ 2 * ipaStepCL a b + x⁻¹ ^ 2 * ipaStepCR a b := by
    rw [innerProd_split a b]
    simp only [innerProd, ipaFoldA, ipaFoldB, ipaStepCL, ipaStepCR, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have c : (x * halfLeft a i + x⁻¹ * halfRight a i) *
        (x⁻¹ * halfLeft b i + x * halfRight b i) =
        (x * x⁻¹) * (halfLeft a i * halfLeft b i) +
        (x⁻¹ * x) * (halfRight a i * halfRight b i) +
        x ^ 2 * (halfLeft a i * halfRight b i) +
        x⁻¹ ^ 2 * (halfRight a i * halfLeft b i) := by ring
    rw [c, hmul, hmul', one_mul, one_mul]
  simp only [commitIPWithU, ipaFoldP, ipaStepL, ipaStepR, hg, hh, hip, smul_add, add_smul,
    smul_smul]
  abel

/-- Proof transcript of the depth-`k` inner-product argument (`main.tex:738, 754, 793`):
`k = log₂ n` pairs `(L_j, R_j)` in `G` plus two final scalars `(a, b)` in `ZMod p`. -/
@[ext]
structure IPAProof (G : Type*) (p : ℕ) (k : ℕ) where
  /-- Left compression commitments `L_0, ..., L_{k-1}`. -/
  Ls : Fin k → G
  /-- Right compression commitments `R_0, ..., R_{k-1}`. -/
  Rs : Fin k → G
  /-- Final reduced scalar `a ∈ ZMod p`. -/
  a : ZMod p
  /-- Final reduced scalar `b ∈ ZMod p`. -/
  b : ZMod p

/-- Algorithm 23 (`\label{bp2alg}`, `main.tex:745-771`): Recursive inner-product prover
`ComputeProof` with explicit challenge oracle `H : G × G → ZMod p`. -/
def computeIPAProof (H : G × G → ZMod p) :
    ∀ {k : ℕ}, (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G →
      (Fin (2 ^ k) → ZMod p) → (Fin (2 ^ k) → ZMod p) → IPAProof G p k
  | 0, _, _, _, a, b => ⟨Fin.elim0, Fin.elim0, a 0, b 0⟩
  | _ + 1, gs, hs, u, a, b =>
    let L := ipaStepL gs hs u a b
    let R := ipaStepR gs hs u a b
    let x := H (L, R)
    let sub := computeIPAProof H (ipaFoldG gs x) (ipaFoldH hs x) u (ipaFoldA a x) (ipaFoldB b x)
    ⟨Fin.cons L sub.Ls, Fin.cons R sub.Rs, sub.a, sub.b⟩

/-- Algorithm 22 (`\label{bp1alg}`, `main.tex:730-743`): Top-level `Prove_IP` folds `u` by the
initial challenge `x₀ = H₀(g⃗, h⃗, P, c)` and invokes `computeIPAProof`. -/
def proveIP {k : ℕ} (H₀ : (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G → ZMod p → ZMod p)
    (H : G × G → ZMod p) (params : IPParams G k) (P : G) (c : ZMod p)
    (a b : Fin (2 ^ k) → ZMod p) : IPAProof G p k :=
  let x₀ := H₀ params.gs params.hs P c
  computeIPAProof H params.gs params.hs (x₀ • params.u) a b

/-- Iterative folding of left generators `g⃗` along challenges `xs : Fin k → ZMod p`
(`main.tex:783`). -/
def foldGeneratorsG : ∀ {k : ℕ}, (Fin (2 ^ k) → G) → (Fin k → ZMod p) → G
  | 0, gs, _ => gs 0
  | _ + 1, gs, xs => foldGeneratorsG (ipaFoldG gs (xs 0)) (fun j => xs j.succ)

/-- Iterative folding of right generators `h⃗` along challenges `xs : Fin k → ZMod p`
(`main.tex:784`, repaired). -/
def foldGeneratorsH : ∀ {k : ℕ}, (Fin (2 ^ k) → G) → (Fin k → ZMod p) → G
  | 0, hs, _ => hs 0
  | _ + 1, hs, xs => foldGeneratorsH (ipaFoldH hs (xs 0)) (fun j => xs j.succ)

/-- Iterative folding of commitment `P` along pairs `(Ls, Rs)` and challenges `xs`
(`main.tex:785`). -/
def foldCommitmentP : ∀ {k : ℕ}, G → (Fin k → G) → (Fin k → G) → (Fin k → ZMod p) → G
  | 0, P, _, _, _ => P
  | _ + 1, P, Ls, Rs, xs =>
    foldCommitmentP (ipaFoldP P (Ls 0) (Rs 0) (xs 0))
      (fun j => Ls j.succ) (fun j => Rs j.succ) (fun j => xs j.succ)

/-- Algorithm 24 (`\label{vbp2alg}`, `main.tex:773-790`): Core recursive verification of
`ComputeProof` given extended commitment `P'` and scaled generator `u'`. -/
def verifyIPACore [DecidableEq G] (H : G × G → ZMod p) {k : ℕ}
    (gs hs : Fin (2 ^ k) → G) (u P : G) (π : IPAProof G p k) : Bool :=
  let xs : Fin k → ZMod p := fun j => H (π.Ls j, π.Rs j)
  let gFinal := foldGeneratorsG gs xs
  let hFinal := foldGeneratorsH hs xs
  let PFinal := foldCommitmentP P π.Ls π.Rs xs
  decide (PFinal = π.a • gFinal + π.b • hFinal + (π.a * π.b) • u)

/-- Algorithm 24 (`\label{vbp2alg}`, `main.tex:773-790`): Full `Verify_IP` for commitment `P` and
claimed inner product `c`. -/
def verifyIP [DecidableEq G] {k : ℕ}
    (H₀ : (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G → ZMod p → ZMod p)
    (H : G × G → ZMod p) (params : IPParams G k) (P : G) (c : ZMod p)
    (π : IPAProof G p k) : Bool :=
  let x₀ := H₀ params.gs params.hs P c
  verifyIPACore H params.gs params.hs (x₀ • params.u) (P + (x₀ * c) • params.u) π

/-- **Completeness of `ComputeProof` / `verifyIPACore`** (Algorithms 23–24, `main.tex:745-790`):
for every dimension `2^k`, vectors `a, b`, and nonzero Fiat–Shamir challenges `H : G × G → ZMod p`,
`verifyIPACore` accepts `computeIPAProof`. -/
theorem verifyIPACore_computeIPAProof [DecidableEq G] (H : G × G → ZMod p)
    (hH : ∀ L R, H (L, R) ≠ 0) :
    ∀ {k : ℕ} (gs hs : Fin (2 ^ k) → G) (u : G) (a b : Fin (2 ^ k) → ZMod p),
      verifyIPACore H gs hs u (commitIPWithU gs hs u a b (innerProd a b))
        (computeIPAProof H gs hs u a b) = true := by
  intro k
  induction k with
  | zero =>
    intro gs hs u a b
    simp [verifyIPACore, computeIPAProof, foldGeneratorsG, foldGeneratorsH, foldCommitmentP,
      commitIPWithU, multiExp, innerProd]
  | succ k ih =>
    intro gs hs u a b
    simp only [verifyIPACore, computeIPAProof, foldGeneratorsG, foldGeneratorsH, foldCommitmentP,
      Fin.cons_zero, Fin.cons_succ]
    set x := H (ipaStepL gs hs u a b, ipaStepR gs hs u a b)
    rw [← ipaStep_invariant gs hs u a b (hH _ _)]
    exact ih (ipaFoldG gs x) (ipaFoldH hs x) u (ipaFoldA a x) (ipaFoldB b x)

/-- **Completeness of `Prove_IP` / `Verify_IP`** (Algorithms 21–24, `main.tex:719-790`):
if `P = commitIP params.gs params.hs a b` and `c = ⟨a, b⟩`, then `verifyIP` accepts `proveIP`. -/
theorem verifyIP_proveIP [DecidableEq G] {k : ℕ}
    (H₀ : (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G → ZMod p → ZMod p)
    (H : G × G → ZMod p) (hH : ∀ L R, H (L, R) ≠ 0)
    (params : IPParams G k) (a b : Fin (2 ^ k) → ZMod p) :
    let P := commitIP params.gs params.hs a b
    let c := innerProd a b
    verifyIP H₀ H params P c (proveIP H₀ H params P c a b) = true := by
  dsimp only [verifyIP, proveIP]
  have hP : commitIP params.gs params.hs a b +
      (H₀ params.gs params.hs (commitIP params.gs params.hs a b) (innerProd a b) *
        innerProd a b) • params.u =
      commitIPWithU params.gs params.hs
        (H₀ params.gs params.hs (commitIP params.gs params.hs a b) (innerProd a b) • params.u)
        a b (innerProd a b) := by
    simp only [commitIP, commitIPWithU, smul_smul, mul_comm]
  rw [hP]
  exact verifyIPACore_computeIPAProof H hH params.gs params.hs _ a b

/-- **Formalization-note counterexample (`main.tex:764, 784`)**: using the literal printed
formula `h' = g_{[:n']}^x g_{[n':]}^{x⁻¹}` (with `g` in place of `h`) breaks the IPA folding
invariant on `k = 1` (`n = 2`) over `ZMod 5`. -/
theorem ipaStep_literal_gg_fails :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let gs : Fin (2 ^ 1) → ZMod 5 := ![1, 2]
    let hs : Fin (2 ^ 1) → ZMod 5 := ![3, 2]
    let u : ZMod 5 := 1
    let a : Fin (2 ^ 1) → ZMod 5 := ![1, 0]
    let b : Fin (2 ^ 1) → ZMod 5 := ![0, 1]
    let x : ZMod 5 := 2
    let hLiteral : Fin (2 ^ 0) → ZMod 5 := fun i => x • halfLeft gs i + x⁻¹ • halfRight gs i
    commitIPWithU (ipaFoldG gs x) hLiteral u (ipaFoldA a x) (ipaFoldB b x)
        (innerProd (ipaFoldA a x) (ipaFoldB b x)) ≠
      ipaFoldP (commitIPWithU gs hs u a b (innerProd a b))
        (ipaStepL gs hs u a b) (ipaStepR gs hs u a b) x := by
  have hmul : (2 : ZMod 5) * 3 = 1 := by decide
  have hne : (4 : ZMod 5) ≠ 2 := by decide
  have hL : (2 * 1 + 3 * 0) * (3 * 1 + 2 * 2) + (3 * 0 + 2 * 1) * (2 * 1 + 3 * 2) +
      ((2 * 1 + 3 * 0) * (3 * 0 + 2 * 1)) * 1 = (4 : ZMod 5) := by decide
  have hR : 2 ^ 2 * (1 * 2 + 1 * 3 + 1 * 1 * 1) + (1 * 1 + 0 * 2 + (0 * 3 + 1 * 2) +
      (1 * 0 + 0 * 1) * 1) + 3 ^ 2 * (0 * 1 + 0 * 2 + 0 * 0 * 1) = (2 : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right hmul
  dsimp only [commitIPWithU, ipaFoldG, ipaFoldA, ipaFoldB, ipaFoldP, ipaStepL, ipaStepR,
    ipaStepCL, ipaStepCR, multiExp, innerProd, halfLeft, halfRight]
  simp only [hinv, smul_eq_mul]
  intro hEq
  exact hne (hL.symm.trans (hEq.trans hR))

/-! ### Section 4.3.4: Multi-Exponentiation Optimization (`main.tex:916-935`) -/

/-- Bit-sign function `b(i, j) ∈ {-1, +1}` (`main.tex:927-930`) in 0-indexed MSB-first order:
`+1` when bit `k - 1 - j` of `i` is `1`, and `-1` otherwise. -/
def bpBitSign (k : ℕ) (i : Fin (2 ^ k)) (j : Fin k) : ℤ :=
  if Nat.testBit i.val (k - 1 - j.val) then 1 else -1

/-- Multi-exponentiation scalar `s_i = ∏_{j=0}^{k-1} x_j^{b(i, j)}` (`main.tex:925`). -/
def multiExpScalars {k : ℕ} (xs : Fin k → ZMod p) (i : Fin (2 ^ k)) : ZMod p :=
  ∏ j : Fin k, (xs j) ^ (bpBitSign k i j)

private theorem testBit_add_two_pow_of_lt {k m r : ℕ} (hr : r < k) :
    Nat.testBit (2 ^ k + m) r = Nat.testBit m r := by
  have hk : k = r + (k - r) := by omega
  have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by rw [← pow_add, ← hk]
  have hdiv : (2 ^ k + m) / 2 ^ r = 2 ^ (k - r) + m / 2 ^ r := by
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos r)]
  have heven : 2 ^ (k - r) % 2 = 0 := by
    have hpos : 0 < k - r := by omega
    rw [show k - r = (k - r - 1) + 1 by omega, pow_succ]
    omega
  have hmod : (2 ^ (k - r) + m / 2 ^ r) % 2 = (m / 2 ^ r) % 2 := by omega
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1, Nat.and_one_is_mod, hmod]

private theorem multiExpScalars_left {k : ℕ} (xs : Fin (k + 1) → ZMod p) (i : Fin (2 ^ k)) :
    multiExpScalars xs ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩ =
      (xs 0)⁻¹ * multiExpScalars (fun j => xs j.succ) i := by
  unfold multiExpScalars
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [bpBitSign, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
      Nat.testBit_lt_two_pow i.isLt, Bool.false_eq_true, ↓reduceIte, zpow_neg_one]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [bpBitSign, Fin.val_succ]
    have hidx : k + 1 - 1 - (j.val + 1) = k - 1 - j.val := by omega
    simp only [hidx]

private theorem multiExpScalars_right {k : ℕ} (xs : Fin (k + 1) → ZMod p) (i : Fin (2 ^ k)) :
    multiExpScalars xs ⟨2 ^ k + i.val, by have := i.isLt; rw [pow_succ]; omega⟩ =
      xs 0 * multiExpScalars (fun j => xs j.succ) i := by
  unfold multiExpScalars
  rw [Fin.prod_univ_succ]
  congr 1
  · have hbit : Nat.testBit (2 ^ k + i.val) k = true := by
      have hdiv : (2 ^ k + i.val) / 2 ^ k = 1 := by
        rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt i.isLt, zero_add]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    simp only [bpBitSign, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hbit, ↓reduceIte,
      zpow_one]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [bpBitSign, Fin.val_succ]
    have hidx : k + 1 - 1 - (j.val + 1) = k - 1 - j.val := by omega
    have hlt : k - 1 - j.val < k := by have := j.isLt; omega
    simp only [hidx, testBit_add_two_pow_of_lt hlt]

/-- **Multi-exponentiation identity for `g`** (`main.tex:920`): iterative folding `foldGeneratorsG`
equals the single multi-exponentiation `∑_i s_i • g_i`. -/
theorem foldGeneratorsG_eq_multiExp :
    ∀ {k : ℕ} (gs : Fin (2 ^ k) → G) (xs : Fin k → ZMod p),
      foldGeneratorsG gs xs = multiExp gs (multiExpScalars xs) := by
  intro k
  induction k with
  | zero =>
    intro gs xs
    simp [foldGeneratorsG, multiExp, multiExpScalars]
  | succ k ih =>
    intro gs xs
    rw [foldGeneratorsG, ih (ipaFoldG gs (xs 0)) (fun j => xs j.succ)]
    rw [multiExp_split gs (multiExpScalars xs)]
    simp only [multiExp, ipaFoldG, smul_add, smul_smul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [halfLeft, multiExpScalars_left, mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [halfRight, multiExpScalars_right, mul_comm]

/-- **Multi-exponentiation identity for `h`** (`main.tex:922`): iterative folding `foldGeneratorsH`
equals the single multi-exponentiation `∑_i s_i⁻¹ • h_i`. -/
theorem foldGeneratorsH_eq_multiExp :
    ∀ {k : ℕ} (hs : Fin (2 ^ k) → G) (xs : Fin k → ZMod p),
      foldGeneratorsH hs xs = multiExp hs (fun i => (multiExpScalars xs i)⁻¹) := by
  intro k
  induction k with
  | zero =>
    intro hs xs
    simp [foldGeneratorsH, multiExp, multiExpScalars]
  | succ k ih =>
    intro hs xs
    rw [foldGeneratorsH, ih (ipaFoldH hs (xs 0)) (fun j => xs j.succ)]
    rw [multiExp_split hs (fun i => (multiExpScalars xs i)⁻¹)]
    simp only [multiExp, ipaFoldH, smul_add, smul_smul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [halfLeft, multiExpScalars_left, mul_inv, inv_inv, mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [halfRight, multiExpScalars_right, mul_inv, mul_comm]

/-- Closed form for iterative commitment folding (`main.tex:934`):
`foldCommitmentP P Ls Rs xs = P + ∑_j (x_j^2 • L_j + x_j^{-2} • R_j)`. -/
theorem foldCommitmentP_eq :
    ∀ {k : ℕ} (P : G) (Ls Rs : Fin k → G) (xs : Fin k → ZMod p),
      foldCommitmentP P Ls Rs xs =
        P + ∑ j : Fin k, ((xs j ^ 2) • Ls j + ((xs j)⁻¹ ^ 2) • Rs j) := by
  intro k
  induction k with
  | zero =>
    intro P Ls Rs xs
    simp [foldCommitmentP]
  | succ k ih =>
    intro P Ls Rs xs
    rw [foldCommitmentP, ih, Fin.sum_univ_succ]
    simp only [ipaFoldP]
    abel

/-- Single multi-exponentiation verifier (`main.tex:934`): checks
`g⃗^{a·s} h⃗^{b·s⁻¹} u^{a b} = P · ∏_j L_j^{x_j^2} R_j^{x_j^{-2}}`. -/
def verifyIPMultiExp [DecidableEq G] (H : G × G → ZMod p) {k : ℕ}
    (gs hs : Fin (2 ^ k) → G) (u P : G) (π : IPAProof G p k) : Bool :=
  let xs : Fin k → ZMod p := fun j => H (π.Ls j, π.Rs j)
  let s := multiExpScalars xs
  decide (multiExp gs (fun i => π.a * s i) + multiExp hs (fun i => π.b * (s i)⁻¹) +
      (π.a * π.b) • u =
    P + ∑ j : Fin k, ((xs j ^ 2) • π.Ls j + ((xs j)⁻¹ ^ 2) • π.Rs j))

/-- **Multi-exponentiation equivalence theorem** (`main.tex:916-935`): the recursive verifier
`verifyIPACore` (`vbp2alg`) returns `true` if and only if the single multi-exponentiation equation
`verifyIPMultiExp` returns `true`. -/
theorem verifyIPACore_eq_verifyIPMultiExp [DecidableEq G] (H : G × G → ZMod p) {k : ℕ}
    (gs hs : Fin (2 ^ k) → G) (u P : G) (π : IPAProof G p k) :
    verifyIPACore H gs hs u P π = verifyIPMultiExp H gs hs u P π := by
  simp only [verifyIPACore, verifyIPMultiExp, foldGeneratorsG_eq_multiExp,
    foldGeneratorsH_eq_multiExp, foldCommitmentP_eq]
  have ha : π.a • multiExp gs (multiExpScalars fun j => H (π.Ls j, π.Rs j)) =
      multiExp gs (fun i => π.a * multiExpScalars (fun j => H (π.Ls j, π.Rs j)) i) := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      (multiExp_smul gs π.a (multiExpScalars fun j => H (π.Ls j, π.Rs j))).symm
  have hb : π.b • multiExp hs (fun i => (multiExpScalars (fun j => H (π.Ls j, π.Rs j)) i)⁻¹) =
      multiExp hs (fun i => π.b * (multiExpScalars (fun j => H (π.Ls j, π.Rs j)) i)⁻¹) := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      (multiExp_smul hs π.b
        (fun i => (multiExpScalars (fun j => H (π.Ls j, π.Rs j)) i)⁻¹)).symm
  rw [ha, hb]
  simp only [eq_comm]

end IPA

/-! ### Multi-Round 4-Fork Witness Extraction Soundness of Bulletproofs IPA -/

/-- A non-trivial discrete-logarithm relation among the generators `(g⃗, h⃗, u)`:
scalars `(α, β, γ) ≠ (0, 0, 0)` with `g⃗^α + h⃗^β + γ • u = 0`. -/
def HasNontrivialDLRelation (p : ℕ) [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod p) G] {n : ℕ} (gs hs : Fin n → G) (u : G) : Prop :=
  ∃ (α β : Fin n → ZMod p) (γ : ZMod p),
    (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧ multiExp gs α + multiExp hs β + γ • u = 0

/-- Depth-`k` 4-ary transcript fork tree for Bulletproofs IPA witness extraction. -/
inductive IPAForkTree (G : Type*) (p : ℕ) : ℕ → Type _ where
  /-- Leaf transcript `(a, b)` at dimension `2^0 = 1`. -/
  | leaf (a b : ZMod p) : IPAForkTree G p 0
  /-- Internal node `(L, R)` branching on four challenges `xs : Fin 4 → ZMod p`. -/
  | node {k : ℕ} (L R : G) (xs : Fin 4 → ZMod p)
      (children : Fin 4 → IPAForkTree G p k) : IPAForkTree G p (k + 1)

section IPASoundness

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]

/-- Validity predicate for an `IPAForkTree`: every branch uses nonzero challenges with pairwise
distinct squares and accepts at every leaf. -/
def IPAForkTree.Valid : ∀ {k : ℕ}, (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G → G →
    IPAForkTree G p k → Prop
  | 0, gs, hs, u, P, .leaf a b =>
    P = a • gs 0 + b • hs 0 + (a * b) • u
  | _ + 1, gs, hs, u, P, .node L R xs children =>
    (∀ r : Fin 4, xs r ≠ 0) ∧
    (∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → xs r₁ ^ 2 ≠ xs r₂ ^ 2) ∧
    ∀ r : Fin 4, (children r).Valid (ipaFoldG gs (xs r)) (ipaFoldH hs (xs r)) u
      (ipaFoldP P L R (xs r))

private theorem quad_vanish_of_three_roots {F : Type*} [Field F] {c₂ c₁ c₀ y₀ y₁ y₂ : F}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (e0 : c₂ * y₀ ^ 2 + c₁ * y₀ + c₀ = 0)
    (e1 : c₂ * y₁ ^ 2 + c₁ * y₁ + c₀ = 0)
    (e2 : c₂ * y₂ ^ 2 + c₁ * y₂ + c₀ = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have d01 : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have d02 : y₂ - y₀ ≠ 0 := sub_ne_zero.mpr h02.symm
  have d12 : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr h12
  have s1 : (y₁ - y₀) * (c₂ * (y₁ + y₀) + c₁) = 0 := by
    calc (y₁ - y₀) * (c₂ * (y₁ + y₀) + c₁)
        = (c₂ * y₁ ^ 2 + c₁ * y₁ + c₀) - (c₂ * y₀ ^ 2 + c₁ * y₀ + c₀) := by ring
      _ = 0 := by rw [e1, e0, sub_self]
  have s2 : (y₂ - y₀) * (c₂ * (y₂ + y₀) + c₁) = 0 := by
    calc (y₂ - y₀) * (c₂ * (y₂ + y₀) + c₁)
        = (c₂ * y₂ ^ 2 + c₁ * y₂ + c₀) - (c₂ * y₀ ^ 2 + c₁ * y₀ + c₀) := by ring
      _ = 0 := by rw [e2, e0, sub_self]
  have q1 : c₂ * (y₁ + y₀) + c₁ = 0 := (mul_eq_zero.mp s1).resolve_left d01
  have q2 : c₂ * (y₂ + y₀) + c₁ = 0 := (mul_eq_zero.mp s2).resolve_left d02
  have s3 : c₂ * (y₁ - y₂) = 0 := by
    calc c₂ * (y₁ - y₂) = (c₂ * (y₁ + y₀) + c₁) - (c₂ * (y₂ + y₀) + c₁) := by ring
      _ = 0 := by rw [q1, q2, sub_self]
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp s3).resolve_right d12
  subst hc₂
  simp only [zero_mul, zero_add] at q1 e0
  exact ⟨rfl, q1, by simpa [q1] using e0⟩

private theorem cubic_vanish_of_four_roots {F : Type*} [Field F] {c₃ c₂ c₁ c₀ y₀ y₁ y₂ y₃ : F}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h03 : y₀ ≠ y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (e0 : c₃ * y₀ ^ 3 + c₂ * y₀ ^ 2 + c₁ * y₀ + c₀ = 0)
    (e1 : c₃ * y₁ ^ 3 + c₂ * y₁ ^ 2 + c₁ * y₁ + c₀ = 0)
    (e2 : c₃ * y₂ ^ 3 + c₂ * y₂ ^ 2 + c₁ * y₂ + c₀ = 0)
    (e3 : c₃ * y₃ ^ 3 + c₂ * y₃ ^ 2 + c₁ * y₃ + c₀ = 0) :
    c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have reduce : ∀ y, y₀ ≠ y → c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0 →
      c₃ * y ^ 2 + (c₃ * y₀ + c₂) * y + (c₃ * y₀ ^ 2 + c₂ * y₀ + c₁) = 0 := by
    intro y hne ey
    have hfac : (y - y₀) *
        (c₃ * y ^ 2 + (c₃ * y₀ + c₂) * y + (c₃ * y₀ ^ 2 + c₂ * y₀ + c₁)) = 0 := by
      calc (y - y₀) * (c₃ * y ^ 2 + (c₃ * y₀ + c₂) * y + (c₃ * y₀ ^ 2 + c₂ * y₀ + c₁))
          = (c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) -
              (c₃ * y₀ ^ 3 + c₂ * y₀ ^ 2 + c₁ * y₀ + c₀) := by ring
        _ = 0 := by rw [ey, e0, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne.symm)
  obtain ⟨hc₃, h2, h1⟩ := quad_vanish_of_three_roots h12 h13 h23
    (reduce y₁ h01 e1) (reduce y₂ h02 e2) (reduce y₃ h03 e3)
  subst hc₃
  simp only [zero_mul, zero_add] at h2 h1 e0
  subst h2
  simp only [zero_mul, zero_add] at h1 e0
  subst h1
  simp only [zero_mul, zero_add] at e0
  exact ⟨rfl, rfl, rfl, e0⟩

private theorem expand_folded_commit {k : ℕ} (gs hs : Fin (2 ^ (k + 1)) → G) (u : G)
    (x : ZMod p) (a' b' : Fin (2 ^ k) → ZMod p) (c' : ZMod p) :
    commitIPWithU (ipaFoldG gs x) (ipaFoldH hs x) u a' b' c' =
      commitIPWithU gs hs u
        (halfAppend (fun i => x⁻¹ * a' i) (fun i => x * a' i))
        (halfAppend (fun i => x * b' i) (fun i => x⁻¹ * b' i))
        c' := by
  simp only [commitIPWithU, multiExp_split gs, multiExp_split hs, halfLeft_halfAppend,
    halfRight_halfAppend]
  congr 1
  congr 1
  · simp only [multiExp, ipaFoldG, smul_add, smul_smul, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  · simp only [multiExp, ipaFoldH, smul_add, smul_smul, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]

private theorem dl_relation_of_two_openings {n : ℕ} {gs hs : Fin n → G} {u Q : G}
    {α₁ β₁ α₂ β₂ : Fin n → ZMod p} {γ₁ γ₂ : ZMod p}
    (h1 : Q = commitIPWithU gs hs u α₁ β₁ γ₁) (h2 : Q = commitIPWithU gs hs u α₂ β₂ γ₂)
    (hne : α₁ ≠ α₂ ∨ β₁ ≠ β₂ ∨ γ₁ ≠ γ₂) :
    HasNontrivialDLRelation p gs hs u := by
  refine ⟨α₁ - α₂, β₁ - β₂, γ₁ - γ₂, ?_, ?_⟩
  · rcases hne with h | h | h
    · left; exact sub_ne_zero.mpr h
    · right; left; exact sub_ne_zero.mpr h
    · right; right; exact sub_ne_zero.mpr h
  · rw [multiExp_sub, multiExp_sub, sub_smul]
    have heq : commitIPWithU gs hs u α₁ β₁ γ₁ - commitIPWithU gs hs u α₂ β₂ γ₂ = 0 := by
      rw [← h1, ← h2, sub_self]
    simpa only [commitIPWithU] using (by
      calc (multiExp gs α₁ - multiExp gs α₂) + (multiExp hs β₁ - multiExp hs β₂) +
            (γ₁ • u - γ₂ • u)
          = (multiExp gs α₁ + multiExp hs β₁ + γ₁ • u) -
              (multiExp gs α₂ + multiExp hs β₂ + γ₂ • u) := by abel
        _ = 0 := heq)

/-- **Multi-round 4-fork extraction soundness of Bulletproofs IPA** (`main.tex:713-794`):
from any valid depth-`k` 4-ary fork tree `tree` for `(g⃗, h⃗, u, P)`, either there exist vectors
`a, b ∈ (ZMod p)^{2^k}` with `P = g⃗^a h⃗^b u^{⟨a, b⟩}`, or `(g⃗, h⃗, u)` admits a non-trivial
discrete-logarithm relation. -/
theorem ipa_tree_extraction :
    ∀ {k : ℕ} {gs hs : Fin (2 ^ k) → G} {u P : G} (tree : IPAForkTree G p k),
      tree.Valid gs hs u P →
      (∃ a b : Fin (2 ^ k) → ZMod p, P = commitIPWithU gs hs u a b (innerProd a b)) ∨
        HasNontrivialDLRelation p gs hs u := by
  intro k
  induction k with
  | zero =>
    intro gs hs u P tree hval
    cases tree with
    | leaf a b =>
      left
      refine ⟨fun _ => a, fun _ => b, ?_⟩
      have hsumF : ∀ f : Fin (2 ^ 0) → ZMod p, ∑ i : Fin (2 ^ 0), f i = f 0 := fun f =>
        Finset.sum_eq_single 0 (fun j _ hj => absurd (Fin.ext (by omega)) hj) (by simp)
      have hsumG : ∀ f : Fin (2 ^ 0) → G, ∑ i : Fin (2 ^ 0), f i = f 0 := fun f =>
        Finset.sum_eq_single 0 (fun j _ hj => absurd (Fin.ext (by omega)) hj) (by simp)
      simpa only [IPAForkTree.Valid, commitIPWithU, multiExp, innerProd, hsumF, hsumG] using hval
  | succ k ih =>
    intro gs hs u P tree hval
    cases tree with
    | node L R xs children =>
      obtain ⟨hxs_ne, hxs_sq_ne, hchild⟩ := hval
      -- Step 1: Extract witness or DL relation from each of the 4 child subtrees.
      have hrec : ∀ r : Fin 4,
          (∃ a' b' : Fin (2 ^ k) → ZMod p,
            ipaFoldP P L R (xs r) =
              commitIPWithU (ipaFoldG gs (xs r)) (ipaFoldH hs (xs r)) u a' b' (innerProd a' b')) ∨
          HasNontrivialDLRelation p (ipaFoldG gs (xs r)) (ipaFoldH hs (xs r)) u :=
        fun r => ih (children r) (hchild r)
      -- If any child produces a DL relation in folded generators, lift it to `(gs, hs, u)`.
      by_cases hdl : ∃ r : Fin 4, HasNontrivialDLRelation p (ipaFoldG gs (xs r))
          (ipaFoldH hs (xs r)) u
      · right
        obtain ⟨r, α', β', γ', hne', hzero'⟩ := hdl
        have hlift : commitIPWithU gs hs u
            (halfAppend (fun i => (xs r)⁻¹ * α' i) (fun i => xs r * α' i))
            (halfAppend (fun i => xs r * β' i) (fun i => (xs r)⁻¹ * β' i)) γ' = 0 := by
          rw [← expand_folded_commit]
          exact hzero'
        refine ⟨halfAppend (fun i => (xs r)⁻¹ * α' i) (fun i => xs r * α' i),
          halfAppend (fun i => xs r * β' i) (fun i => (xs r)⁻¹ * β' i), γ', ?_, hlift⟩
        rcases hne' with hα | hβ | hγ
        · left
          intro h0
          apply hα
          funext i
          have hi := congrFun h0 ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩
          simp only [halfAppend, i.isLt, ↓reduceDIte, Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (hxs_ne r))
        · right; left
          intro h0
          apply hβ
          funext i
          have hi := congrFun h0 ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩
          simp only [halfAppend, i.isLt, ↓reduceDIte, Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left (hxs_ne r)
        · right; right; exact hγ
      · -- All 4 children yield valid openings `(a'_r, b'_r)` of `P'_r`.
        have hall : ∀ r : Fin 4, ∃ a' b' : Fin (2 ^ k) → ZMod p,
            ipaFoldP P L R (xs r) =
              commitIPWithU (ipaFoldG gs (xs r)) (ipaFoldH hs (xs r)) u a' b' (innerProd a' b') :=
          fun r => (hrec r).resolve_right (fun hr => hdl ⟨r, hr⟩)
        choose a' b' hopen using hall
        -- Expand each child opening to `(gs, hs, u)`.
        let aHat : Fin 4 → Fin (2 ^ (k + 1)) → ZMod p :=
          fun r => halfAppend (fun i => (xs r)⁻¹ * a' r i) (fun i => xs r * a' r i)
        let bHat : Fin 4 → Fin (2 ^ (k + 1)) → ZMod p :=
          fun r => halfAppend (fun i => xs r * b' r i) (fun i => (xs r)⁻¹ * b' r i)
        let cHat : Fin 4 → ZMod p := fun r => innerProd (a' r) (b' r)
        have hopenExp : ∀ r : Fin 4, ipaFoldP P L R (xs r) =
            commitIPWithU gs hs u (aHat r) (bHat r) (cHat r) := by
          intro r
          rw [hopen r, expand_folded_commit]
        -- Step 2: Invert the 3x3 Vandermonde system on `y_0, y_1, y_2` (`y_r = x_r^2`) to recover
        -- explicit openings of `L`, `P`, `R` in `(gs, hs, u)`.
        let y : Fin 4 → ZMod p := fun r => xs r ^ 2
        have hy_ne0 : ∀ r, y r ≠ 0 := fun r => pow_ne_zero 2 (hxs_ne r)
        have hy_inj : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → y r₁ ≠ y r₂ := hxs_sq_ne
        let d0 : ZMod p := (y 0 - y 1) * (y 0 - y 2)
        let d1 : ZMod p := (y 1 - y 0) * (y 1 - y 2)
        let d2 : ZMod p := (y 2 - y 0) * (y 2 - y 1)
        have hd0 : d0 ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr (hy_inj 0 1 (by decide)))
            (sub_ne_zero.mpr (hy_inj 0 2 (by decide)))
        have hd1 : d1 ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr (hy_inj 1 0 (by decide)))
            (sub_ne_zero.mpr (hy_inj 1 2 (by decide)))
        have hd2 : d2 ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr (hy_inj 2 0 (by decide)))
            (sub_ne_zero.mpr (hy_inj 2 1 (by decide)))
        let wL0 : ZMod p := y 0 / d0
        let wL1 : ZMod p := y 1 / d1
        let wL2 : ZMod p := y 2 / d2
        let wP0 : ZMod p := -(y 1 + y 2) * y 0 / d0
        let wP1 : ZMod p := -(y 0 + y 2) * y 1 / d1
        let wP2 : ZMod p := -(y 0 + y 1) * y 2 / d2
        let wR0 : ZMod p := y 1 * y 2 * y 0 / d0
        let wR1 : ZMod p := y 0 * y 2 * y 1 / d1
        let wR2 : ZMod p := y 0 * y 1 * y 2 / d2
        have hcomb : ∀ (w0 w1 w2 cL cP cR : ZMod p),
            (w0 * y 0 + w1 * y 1 + w2 * y 2 = cL) →
            (w0 + w1 + w2 = cP) →
            (w0 * (y 0)⁻¹ + w1 * (y 1)⁻¹ + w2 * (y 2)⁻¹ = cR) →
            cL • L + cP • P + cR • R =
              commitIPWithU gs hs u
                (w0 • aHat 0 + w1 • aHat 1 + w2 • aHat 2)
                (w0 • bHat 0 + w1 • bHat 1 + w2 • bHat 2)
                (w0 * cHat 0 + w1 * cHat 1 + w2 * cHat 2) := by
          intro w0 w1 w2 cL cP cR hL hP hR
          have hP' : ∀ r : Fin 4, ipaFoldP P L R (xs r) = y r • L + P + (y r)⁻¹ • R := by
            intro r
            simp only [ipaFoldP, y, inv_pow]
          have hsum : w0 • ipaFoldP P L R (xs 0) + w1 • ipaFoldP P L R (xs 1) +
              w2 • ipaFoldP P L R (xs 2) = cL • L + cP • P + cR • R := by
            rw [hP' 0, hP' 1, hP' 2, ← hL, ← hP, ← hR]
            simp only [smul_add, smul_smul, add_smul]
            abel
          rw [← hsum, hopenExp 0, hopenExp 1, hopenExp 2]
          simp only [commitIPWithU, multiExp_add, multiExp_smul, smul_add, add_smul, smul_smul]
          abel
        have hL_open : L = commitIPWithU gs hs u
            (wL0 • aHat 0 + wL1 • aHat 1 + wL2 • aHat 2)
            (wL0 • bHat 0 + wL1 • bHat 1 + wL2 • bHat 2)
            (wL0 * cHat 0 + wL1 * cHat 1 + wL2 * cHat 2) := by
          have h := hcomb wL0 wL1 wL2 1 0 0
            (by
              dsimp only [wL0, wL1, wL2]; field_simp [hd0, hd1, hd2]
              dsimp only [d0, d1, d2]; ring)
            (by
              dsimp only [wL0, wL1, wL2]; field_simp [hd0, hd1, hd2]
              dsimp only [d0, d1, d2]; ring)
            (by
              have hy0 := hy_ne0 0; have hy1 := hy_ne0 1; have hy2 := hy_ne0 2
              dsimp only [wL0, wL1, wL2]
              field_simp [hd0, hd1, hd2, hy0, hy1, hy2]
              dsimp only [d0, d1, d2]; ring)
          simpa only [one_smul, zero_smul, add_zero] using h
        have hP_open : P = commitIPWithU gs hs u
            (wP0 • aHat 0 + wP1 • aHat 1 + wP2 • aHat 2)
            (wP0 • bHat 0 + wP1 • bHat 1 + wP2 • bHat 2)
            (wP0 * cHat 0 + wP1 * cHat 1 + wP2 * cHat 2) := by
          have h := hcomb wP0 wP1 wP2 0 1 0
            (by
              dsimp only [wP0, wP1, wP2]; field_simp [hd0, hd1, hd2]
              dsimp only [d0, d1, d2]; ring)
            (by
              dsimp only [wP0, wP1, wP2]; field_simp [hd0, hd1, hd2]
              dsimp only [d0, d1, d2]; ring)
            (by
              have hy0 := hy_ne0 0; have hy1 := hy_ne0 1; have hy2 := hy_ne0 2
              dsimp only [wP0, wP1, wP2]
              field_simp [hd0, hd1, hd2, hy0, hy1, hy2]
              dsimp only [d0, d1, d2]; ring)
          simpa only [one_smul, zero_smul, zero_add, add_zero] using h
        have hR_open : R = commitIPWithU gs hs u
            (wR0 • aHat 0 + wR1 • aHat 1 + wR2 • aHat 2)
            (wR0 • bHat 0 + wR1 • bHat 1 + wR2 • bHat 2)
            (wR0 * cHat 0 + wR1 * cHat 1 + wR2 * cHat 2) := by
          have h := hcomb wR0 wR1 wR2 0 0 1
            (by
              dsimp only [wR0, wR1, wR2]; field_simp [hd0, hd1, hd2]
              dsimp only [d0, d1, d2]; ring)
            (by
              dsimp only [wR0, wR1, wR2]; field_simp [hd0, hd1, hd2]
              dsimp only [d0, d1, d2]; ring)
            (by
              have hy0 := hy_ne0 0; have hy1 := hy_ne0 1; have hy2 := hy_ne0 2
              dsimp only [wR0, wR1, wR2]
              field_simp [hd0, hd1, hd2, hy0, hy1, hy2]
              dsimp only [d0, d1, d2]; ring)
          simpa only [one_smul, zero_smul, zero_add] using h
        -- Name the openings of L, P, R.
        set aL := wL0 • aHat 0 + wL1 • aHat 1 + wL2 • aHat 2
        set bL := wL0 • bHat 0 + wL1 • bHat 1 + wL2 • bHat 2
        set cL := wL0 * cHat 0 + wL1 * cHat 1 + wL2 * cHat 2
        set aP := wP0 • aHat 0 + wP1 • aHat 1 + wP2 • aHat 2
        set bP := wP0 • bHat 0 + wP1 • bHat 1 + wP2 • bHat 2
        set cP := wP0 * cHat 0 + wP1 * cHat 1 + wP2 * cHat 2
        set aR := wR0 • aHat 0 + wR1 • aHat 1 + wR2 • aHat 2
        set bR := wR0 • bHat 0 + wR1 • bHat 1 + wR2 • bHat 2
        set cR := wR0 * cHat 0 + wR1 * cHat 1 + wR2 * cHat 2
        -- Step 3: Compare both openings of `P'_r` for all `r : Fin 4`.
        have hopenLin : ∀ r : Fin 4, ipaFoldP P L R (xs r) =
            commitIPWithU gs hs u
              (y r • aL + aP + (y r)⁻¹ • aR)
              (y r • bL + bP + (y r)⁻¹ • bR)
              (y r * cL + cP + (y r)⁻¹ * cR) := by
          intro r
          simp only [ipaFoldP, y, inv_pow, hL_open, hP_open, hR_open, commitIPWithU,
            multiExp_add, multiExp_smul, smul_add, add_smul, smul_smul]
          abel
        by_cases hmatch : ∀ r : Fin 4,
            aHat r = y r • aL + aP + (y r)⁻¹ • aR ∧
            bHat r = y r • bL + bP + (y r)⁻¹ • bR ∧
            cHat r = y r * cL + cP + (y r)⁻¹ * cR
        · -- Step 4: All 4 openings agree; 4-root cubic vanishing forces `cP = innerProd aP bP`.
          left
          refine ⟨aP, bP, ?_⟩
          have ha'_eq : ∀ (r : Fin 4) (i : Fin (2 ^ k)),
              a' r i = xs r * halfLeft aP i + (xs r)⁻¹ * halfRight aP i := by
            have hcoeff : ∀ i : Fin (2 ^ k),
                halfLeft aL i = 0 ∧ halfLeft aP i = halfRight aL i ∧
                halfLeft aR i = halfRight aP i ∧ halfRight aR i = 0 := by
              intro i
              have hcub : ∀ r : Fin 4,
                  halfLeft aL i * (y r) ^ 3 + (halfLeft aP i - halfRight aL i) * (y r) ^ 2 +
                  (halfLeft aR i - halfRight aP i) * (y r) + (-halfRight aR i) = 0 := by
                intro r
                have hL_i : (xs r)⁻¹ * a' r i =
                    y r * halfLeft aL i + halfLeft aP i + (y r)⁻¹ * halfLeft aR i := by
                  have h := congrFun (congrArg halfLeft (hmatch r).1) i
                  dsimp only [aHat] at h
                  rw [halfLeft_halfAppend] at h
                  simpa only [halfLeft, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
                have hR_i : xs r * a' r i =
                    y r * halfRight aL i + halfRight aP i + (y r)⁻¹ * halfRight aR i := by
                  have h := congrFun (congrArg halfRight (hmatch r).1) i
                  dsimp only [aHat] at h
                  rw [halfRight_halfAppend] at h
                  simpa only [halfRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
                have hx := hxs_ne r
                have hy := hy_ne0 r
                have hlink : y r * ((xs r)⁻¹ * a' r i) = xs r * a' r i := by
                  simp only [y]; field_simp
                rw [hL_i, hR_i] at hlink
                have hmul := congrArg (y r * ·) hlink
                have hsimp : y r * (y r * (y r * halfLeft aL i + halfLeft aP i +
                    (y r)⁻¹ * halfLeft aR i)) -
                    y r * (y r * halfRight aL i + halfRight aP i + (y r)⁻¹ * halfRight aR i) = 0 :=
                  sub_eq_zero.mpr hmul
                have halg : halfLeft aL i * (y r) ^ 3 +
                    (halfLeft aP i - halfRight aL i) * (y r) ^ 2 +
                    (halfLeft aR i - halfRight aP i) * (y r) + (-halfRight aR i) =
                    y r * (y r * (y r * halfLeft aL i + halfLeft aP i + (y r)⁻¹ * halfLeft aR i)) -
                    y r * (y r * halfRight aL i + halfRight aP i + (y r)⁻¹ * halfRight aR i) := by
                  field_simp; ring
                rw [halg, hsimp]
              obtain ⟨h1, h2, h3, h4⟩ := cubic_vanish_of_four_roots
                (hy_inj 0 1 (by decide)) (hy_inj 0 2 (by decide)) (hy_inj 0 3 (by decide))
                (hy_inj 1 2 (by decide)) (hy_inj 1 3 (by decide)) (hy_inj 2 3 (by decide))
                (hcub 0) (hcub 1) (hcub 2) (hcub 3)
              exact ⟨h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, neg_eq_zero.mp h4⟩
            intro r i
            have hL_i : (xs r)⁻¹ * a' r i =
                y r * halfLeft aL i + halfLeft aP i + (y r)⁻¹ * halfLeft aR i := by
              have h := congrFun (congrArg halfLeft (hmatch r).1) i
              dsimp only [aHat] at h
              rw [halfLeft_halfAppend] at h
              simpa only [halfLeft, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
            obtain ⟨h1, _, h3, _⟩ := hcoeff i
            rw [h1, h3] at hL_i
            have hx := hxs_ne r
            have h := congrArg (xs r * ·) hL_i
            simp only [y] at h
            calc a' r i = xs r * ((xs r)⁻¹ * a' r i) := by field_simp
              _ = xs r * (xs r ^ 2 * 0 + halfLeft aP i + (xs r ^ 2)⁻¹ * halfRight aP i) := h
              _ = xs r * halfLeft aP i + (xs r)⁻¹ * halfRight aP i := by field_simp; ring
          have hb'_eq : ∀ (r : Fin 4) (i : Fin (2 ^ k)),
              b' r i = (xs r)⁻¹ * halfLeft bP i + xs r * halfRight bP i := by
            have hcoeff : ∀ i : Fin (2 ^ k),
                halfRight bL i = 0 ∧ halfRight bP i = halfLeft bL i ∧
                halfRight bR i = halfLeft bP i ∧ halfLeft bR i = 0 := by
              intro i
              have hcub : ∀ r : Fin 4,
                  halfRight bL i * (y r) ^ 3 + (halfRight bP i - halfLeft bL i) * (y r) ^ 2 +
                  (halfRight bR i - halfLeft bP i) * (y r) + (-halfLeft bR i) = 0 := by
                intro r
                have hL_i : xs r * b' r i =
                    y r * halfLeft bL i + halfLeft bP i + (y r)⁻¹ * halfLeft bR i := by
                  have h := congrFun (congrArg halfLeft (hmatch r).2.1) i
                  dsimp only [bHat] at h
                  rw [halfLeft_halfAppend] at h
                  simpa only [halfLeft, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
                have hR_i : (xs r)⁻¹ * b' r i =
                    y r * halfRight bL i + halfRight bP i + (y r)⁻¹ * halfRight bR i := by
                  have h := congrFun (congrArg halfRight (hmatch r).2.1) i
                  dsimp only [bHat] at h
                  rw [halfRight_halfAppend] at h
                  simpa only [halfRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
                have hx := hxs_ne r
                have hy := hy_ne0 r
                have hlink : y r * ((xs r)⁻¹ * b' r i) = xs r * b' r i := by
                  simp only [y]; field_simp
                rw [hR_i, hL_i] at hlink
                have hmul := congrArg (y r * ·) hlink
                have hsimp : y r * (y r * (y r * halfRight bL i + halfRight bP i +
                    (y r)⁻¹ * halfRight bR i)) -
                    y r * (y r * halfLeft bL i + halfLeft bP i + (y r)⁻¹ * halfLeft bR i) = 0 :=
                  sub_eq_zero.mpr hmul
                have halg : halfRight bL i * (y r) ^ 3 +
                    (halfRight bP i - halfLeft bL i) * (y r) ^ 2 +
                    (halfRight bR i - halfLeft bP i) * (y r) + (-halfLeft bR i) =
                    y r * (y r * (y r * halfRight bL i + halfRight bP i +
                      (y r)⁻¹ * halfRight bR i)) -
                    y r * (y r * halfLeft bL i + halfLeft bP i + (y r)⁻¹ * halfLeft bR i) := by
                  field_simp; ring
                rw [halg, hsimp]
              obtain ⟨h1, h2, h3, h4⟩ := cubic_vanish_of_four_roots
                (hy_inj 0 1 (by decide)) (hy_inj 0 2 (by decide)) (hy_inj 0 3 (by decide))
                (hy_inj 1 2 (by decide)) (hy_inj 1 3 (by decide)) (hy_inj 2 3 (by decide))
                (hcub 0) (hcub 1) (hcub 2) (hcub 3)
              exact ⟨h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, neg_eq_zero.mp h4⟩
            intro r i
            have hL_i : xs r * b' r i =
                y r * halfLeft bL i + halfLeft bP i + (y r)⁻¹ * halfLeft bR i := by
              have h := congrFun (congrArg halfLeft (hmatch r).2.1) i
              dsimp only [bHat] at h
              rw [halfLeft_halfAppend] at h
              simpa only [halfLeft, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
            obtain ⟨_, h2, _, h4⟩ := hcoeff i
            rw [← h2, h4] at hL_i
            have hx := hxs_ne r
            have h := congrArg ((xs r)⁻¹ * ·) hL_i
            simp only [y] at h
            calc b' r i = (xs r)⁻¹ * (xs r * b' r i) := by field_simp
              _ = (xs r)⁻¹ * (xs r ^ 2 * halfRight bP i + halfLeft bP i + (xs r ^ 2)⁻¹ * 0) := h
              _ = (xs r)⁻¹ * halfLeft bP i + xs r * halfRight bP i := by field_simp; ring
          -- Match the `u`-exponent quadratic at 3 points `y 0, y 1, y 2` (`cP = ⟨aP, bP⟩`).
          have hquad : ∀ r : Fin 4,
              (cL - ipaStepCL aP bP) * (y r) ^ 2 + (cP - innerProd aP bP) * (y r) +
              (cR - ipaStepCR aP bP) = 0 := by
            intro r
            have hc_r := (hmatch r).2.2
            have ha_r : a' r = ipaFoldA aP (xs r) := funext (ha'_eq r)
            have hb_r : b' r = ipaFoldB bP (xs r) := funext (hb'_eq r)
            have hip : cHat r = innerProd aP bP + y r * ipaStepCL aP bP +
                (y r)⁻¹ * ipaStepCR aP bP := by
              simp only [cHat, ha_r, hb_r, y]
              rw [innerProd_split aP bP]
              simp only [innerProd, ipaFoldA, ipaFoldB, ipaStepCL, ipaStepCR, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hx := hxs_ne r
              field_simp; ring
            rw [hip] at hc_r
            have hy := hy_ne0 r
            have hmul := congrArg (y r * ·) hc_r
            have hsub := sub_eq_zero.mpr hmul.symm
            have halg : (cL - ipaStepCL aP bP) * (y r) ^ 2 + (cP - innerProd aP bP) * (y r) +
                (cR - ipaStepCR aP bP) =
                y r * (y r * cL + cP + (y r)⁻¹ * cR) -
                y r * (innerProd aP bP + y r * ipaStepCL aP bP + (y r)⁻¹ * ipaStepCR aP bP) := by
              field_simp; ring
            rw [halg, hsub]
          obtain ⟨_, hcP_sub, _⟩ := quad_vanish_of_three_roots
            (hy_inj 0 1 (by decide)) (hy_inj 0 2 (by decide)) (hy_inj 1 2 (by decide))
            (hquad 0) (hquad 1) (hquad 2)
          have hcP_eq : cP = innerProd aP bP := sub_eq_zero.mp hcP_sub
          rw [← hcP_eq]
          exact hP_open
        · -- Some branch `r` has differing openings for `P'_r`, giving a DL relation immediately.
          right
          push Not at hmatch
          obtain ⟨r, hr⟩ := hmatch
          have hne : aHat r ≠ y r • aL + aP + (y r)⁻¹ • aR ∨
              bHat r ≠ y r • bL + bP + (y r)⁻¹ • bR ∨
              cHat r ≠ y r * cL + cP + (y r)⁻¹ * cR := by
            by_cases h1 : aHat r = y r • aL + aP + (y r)⁻¹ • aR
            · by_cases h2 : bHat r = y r • bL + bP + (y r)⁻¹ • bR
              · right; right; exact hr h1 h2
              · right; left; exact h2
            · left; exact h1
          exact dl_relation_of_two_openings (hopenExp r) (hopenLin r) hne

end IPASoundness

/-! ### Unconditional Non-Degenerate Intended-Domain Witness for Bulletproofs IPA -/

/-- Unconditional intended-domain witness for Bulletproofs IPA and multi-exponentiation on
`ZMod 17` with `k = 2` (`n = 4`): verifies both iterative `verifyIP` and multi-exponentiation
`verifyIPMultiExp` on non-trivial vectors `a = [1, 2, 3, 4]`, `b = [4, 3, 2, 1]`. -/
theorem ipa_nonvacuity_zmod17 :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let params : IPParams (ZMod 17) 2 :=
      ⟨1, 2, ![3, 5, 7, 11], ![2, 6, 10, 13], 4⟩
    let H₀ : (Fin 4 → ZMod 17) → (Fin 4 → ZMod 17) → ZMod 17 → ZMod 17 → ZMod 17 :=
      fun _ _ _ _ => 3
    let H : ZMod 17 × ZMod 17 → ZMod 17 := fun _ => 2
    let a : Fin 4 → ZMod 17 := ![1, 2, 3, 4]
    let b : Fin 4 → ZMod 17 := ![4, 3, 2, 1]
    let P := commitIP params.gs params.hs a b
    let c := innerProd a b
    let π := proveIP H₀ H params P c a b
    verifyIP H₀ H params P c π = true ∧
      verifyIPMultiExp H params.gs params.hs ((3 : ZMod 17) • params.u)
        (P + (3 * c) • params.u) π = true := by
  have h2ne : (2 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let gs : Fin (2 ^ 2) → ZMod 17 := ![3, 5, 7, 11]
  let hs : Fin (2 ^ 2) → ZMod 17 := ![2, 6, 10, 13]
  let a : Fin (2 ^ 2) → ZMod 17 := ![1, 2, 3, 4]
  let b : Fin (2 ^ 2) → ZMod 17 := ![4, 3, 2, 1]
  let params : IPParams (ZMod 17) 2 := ⟨1, 2, gs, hs, 4⟩
  have h1 := verifyIP_proveIP (p := 17) (G := ZMod 17) (k := 2)
    (fun _ _ _ _ => 3) (fun _ => 2) (fun _ _ => h2ne) params a b
  have h2 := verifyIPACore_eq_verifyIPMultiExp (p := 17) (G := ZMod 17) (k := 2)
    (fun _ => 2) gs hs ((3 : ZMod 17) • (4 : ZMod 17))
    (commitIP gs hs a b + (3 * innerProd a b) • (4 : ZMod 17))
    (proveIP (fun _ _ _ _ => 3) (fun _ => 2) params (commitIP gs hs a b) (innerProd a b) a b)
  exact ⟨h1, h2.symm.trans h1⟩

end Papers.arxiv_1907_06381
