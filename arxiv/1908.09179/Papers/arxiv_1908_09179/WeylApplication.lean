module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_1908_09179.GeneralFormula

import TauCeti.Algebra.Ring.Commutator

/-!
# Weyl-Algebraic Application and Copeland's Identity

This module formalizes Section 4 of Darij Grinberg, *Commutators, matrices and an identity of
Copeland* (`arXiv:1908.09179v1`): given a commutative ring $K$, a $K$-algebra $L$, and elements
$a, h, x \in L$ satisfying the Heisenberg-type relations $[a, x] = h$, $[h, a] = 0$, $[h, x] = 0$,
we define the polynomial derivative matrix $V_g \in L^{m \times m}$ and prove:

1. $a x^i = x^i a + i x^{i-1} h$ for $i \ge 1$ and $a \cdot g(x) = g(x) \cdot a + g'(x) \cdot h$
   for all $g \in K[t]$ (Proposition 4.4).
2. $\mathrm{ad}_a(b h^i) = \mathrm{ad}_a(b) h^i$ (Proposition 4.5).
3. $\mathrm{ad}_a^p(g(x)) = g^{(p)}(x) h^p$ for all $p \in \mathbb{N}$ (Corollary 4.6).
4. $U_{g(x)} = V_g$ (Proposition 4.3).
5. $(g(x) \cdot a)^n = e_0^T (V_g S)^n H_1$ for all $n \in \mathbb{N}$ and
   $m \in \mathbb{N} \cup \{\infty\}$ with $n < m$ (Theorem 4.2).
6. Explicit instantiation on $L = \mathrm{End}_K(K[t])$ with $a = \frac{d}{dt}$,
   $x = (g \mapsto t g)$, and $h = \mathrm{id}_{K[t]}$, witnessing joint satisfiability of all
   hypotheses and noncommutativity ($a x \ne x a$ when $K$ is nontrivial) on a genuine
   differential operator algebra over any commutative ring $K$ (Example 4.1).

## Main declarations

* `Papers.arxiv_1908_09179.polyDerivMat`, `Papers.arxiv_1908_09179.polyDerivMatQlt`,
  `Papers.arxiv_1908_09179.polyDerivMatFin`: the matrix $V_g$, its `QuasiLowerTriangular` bundle,
  and its `Fin m × Fin m` counterpart.
* `Papers.arxiv_1908_09179.mul_pow_eq_pow_mul_add`,
  `Papers.arxiv_1908_09179.mul_aeval_eq_aeval_mul_add`: commutator formulas for $a x^i$ and
  $a \cdot g(x)$.
* `Papers.arxiv_1908_09179.adOp_mul_pow_right`: right $h^i$-linearity of $\mathrm{ad}_a$ when
  $[h, a] = 0$.
* `Papers.arxiv_1908_09179.adOp_iterate_aeval`: iterated adjoint formula
  $\mathrm{ad}_a^p(g(x)) = g^{(p)}(x) h^p$.
* `Papers.arxiv_1908_09179.commMat_aeval_eq_polyDerivMat`: equality $U_{g(x)} = V_g$.
* `Papers.arxiv_1908_09179.aeval_mul_pow_eq_stdRow_qltMul_pow_powVec`,
  `Papers.arxiv_1908_09179.aeval_mul_pow_eq_stdRow_mul_pow_powVec_fin`: Copeland's identity in
  full generality ($m \in \mathbb{N} \cup \{\infty\}$) and specialized to finite matrices.
* `Papers.arxiv_1908_09179.polyDerivEnd`, `Papers.arxiv_1908_09179.polyMulXEnd`,
  `Papers.arxiv_1908_09179.polyDerivEnd_commutator_polyMulXEnd`,
  `Papers.arxiv_1908_09179.polyDerivEnd_mul_polyMulXEnd_ne`,
  `Papers.arxiv_1908_09179.copeland_polyEnd_example`,
  `Papers.arxiv_1908_09179.copeland_polyEnd_example_fin`: differential operator realization on
  `Module.End K K[X]`.

## Source correspondence

Corresponds to Darij Grinberg, *Commutators, matrices and an identity of Copeland*
(`arXiv:1908.09179v1`), Section 4:
* Example 4.1: `Papers.arxiv_1908_09179.polyDerivEnd`, `Papers.arxiv_1908_09179.polyMulXEnd`,
  `Papers.arxiv_1908_09179.polyDerivEnd_commutator_polyMulXEnd`,
  `Papers.arxiv_1908_09179.id_commutator_polyDerivEnd`,
  `Papers.arxiv_1908_09179.id_commutator_polyMulXEnd`,
  `Papers.arxiv_1908_09179.polyDerivEnd_mul_polyMulXEnd_ne`,
  `Papers.arxiv_1908_09179.copeland_polyEnd_example`,
  `Papers.arxiv_1908_09179.copeland_polyEnd_example_fin`.
* Subsection 4.1: `Papers.arxiv_1908_09179.polyDerivMat`,
  `Papers.arxiv_1908_09179.polyDerivMatQlt`, `Papers.arxiv_1908_09179.polyDerivMatFin`.
* Theorem 4.2: `Papers.arxiv_1908_09179.aeval_mul_pow_eq_stdRow_qltMul_pow_powVec`,
  `Papers.arxiv_1908_09179.aeval_mul_pow_eq_stdRow_mul_pow_powVec_fin`.
* Proposition 4.3: `Papers.arxiv_1908_09179.commMat_aeval_eq_polyDerivMat`,
  `Papers.arxiv_1908_09179.commMatFin_aeval_eq_polyDerivMatFin`.
* Proposition 4.4: `Papers.arxiv_1908_09179.mul_pow_eq_pow_mul_add` (a) and
  `Papers.arxiv_1908_09179.mul_aeval_eq_aeval_mul_add` (b).
* Proposition 4.5: `Papers.arxiv_1908_09179.adOp_mul_pow_right`.
* Corollary 4.6: `Papers.arxiv_1908_09179.adOp_iterate_aeval`.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_1908_09179

section PolyDerivMat

variable {K L : Type*} [CommRing K] [Ring L] [Algebra K L]

/-- The $m \times m$ lower-triangular matrix $V_g$ with $(i, j)$-entry
$\binom{i}{j} g^{(i - j)}(x) \cdot h^{i - j}$ for $i \ge j$ and $0$ for $i < j$. -/
@[expose]
noncomputable def polyDerivMat (m : ℕ∞) (h x : L) (g : K[X]) :
    Matrix (MatrixDim m) (MatrixDim m) L :=
  Matrix.of fun i j ↦
    if j.val ≤ i.val then
      (i.val.choose j.val : L) * Polynomial.aeval x (Polynomial.derivative^[i.val - j.val] g) *
        h ^ (i.val - j.val)
    else 0

/-- Definitional unfolding lemma for `polyDerivMat`. -/
theorem polyDerivMat_def (m : ℕ∞) (h x : L) (g : K[X]) :
    polyDerivMat m h x g = Matrix.of fun i j ↦
      if j.val ≤ i.val then
        (i.val.choose j.val : L) * Polynomial.aeval x (Polynomial.derivative^[i.val - j.val] g) *
          h ^ (i.val - j.val)
      else 0 := rfl

@[simp, grind =]
theorem polyDerivMat_apply (m : ℕ∞) (h x : L) (g : K[X]) (i j : MatrixDim m) :
    polyDerivMat m h x g i j =
      if j.val ≤ i.val then
        (i.val.choose j.val : L) * Polynomial.aeval x (Polynomial.derivative^[i.val - j.val] g) *
          h ^ (i.val - j.val)
      else 0 := rfl

/-- The finite $m \times m$ lower-triangular matrix $V_g$ on `Fin m` over `L`. -/
@[expose]
noncomputable def polyDerivMatFin (m : ℕ) (h x : L) (g : K[X]) :
    Matrix (Fin m) (Fin m) L :=
  Matrix.of fun i j ↦
    if j.val ≤ i.val then
      (i.val.choose j.val : L) * Polynomial.aeval x (Polynomial.derivative^[i.val - j.val] g) *
        h ^ (i.val - j.val)
    else 0

/-- Definitional unfolding lemma for `polyDerivMatFin`. -/
theorem polyDerivMatFin_def (m : ℕ) (h x : L) (g : K[X]) :
    polyDerivMatFin m h x g = Matrix.of fun i j ↦
      if j.val ≤ i.val then
        (i.val.choose j.val : L) * Polynomial.aeval x (Polynomial.derivative^[i.val - j.val] g) *
          h ^ (i.val - j.val)
      else 0 := rfl

@[simp, grind =]
theorem polyDerivMatFin_apply (m : ℕ) (h x : L) (g : K[X]) (i j : Fin m) :
    polyDerivMatFin m h x g i j =
      if j.val ≤ i.val then
        (i.val.choose j.val : L) * Polynomial.aeval x (Polynomial.derivative^[i.val - j.val] g) *
          h ^ (i.val - j.val)
      else 0 := rfl

/-- The matrix `polyDerivMat m h x g` is `0`-lower-triangular. -/
theorem isKLowerTriangular_polyDerivMat (m : ℕ∞) (h x : L) (g : K[X]) :
    IsKLowerTriangular 0 (polyDerivMat m h x g) := by
  intro i j hij
  rw [polyDerivMat_apply, ite_eq_right_iff]
  omega

/-- The matrix `polyDerivMat m h x g` is quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_polyDerivMat (m : ℕ∞) (h x : L) (g : K[X]) :
    IsQuasiLowerTriangular (polyDerivMat m h x g) :=
  ⟨0, isKLowerTriangular_polyDerivMat m h x g⟩

/-- The matrix $V_g$ as an element of `QuasiLowerTriangular m L`. -/
@[expose]
noncomputable def polyDerivMatQlt (m : ℕ∞) (h x : L) (g : K[X]) : QuasiLowerTriangular m L :=
  QuasiLowerTriangular.ofMatrix (polyDerivMat m h x g) (isQuasiLowerTriangular_polyDerivMat m h x g)

@[simp, grind =]
theorem toMatrix_polyDerivMatQlt (m : ℕ∞) (h x : L) (g : K[X]) :
    (polyDerivMatQlt m h x g).toMatrix = polyDerivMat m h x g := rfl

end PolyDerivMat

/-! ### 1. Commutators and polynomial derivatives -/

section RingCommutators

variable {L : Type*} [Ring L]

/-- If $[a, x] = h$ and $[h, x] = 0$, then $a x^i = x^i a + i x^{i - 1} h$ for every positive
integer $i$ (Proposition 4.4(a)). -/
theorem mul_pow_eq_pow_mul_add {a h x : L}
    (hax : ringCommutator a x = h) (hhx : ringCommutator h x = 0)
    {i : ℕ} (hi : 0 < i) :
    a * x ^ i = x ^ i * a + (i : L) * x ^ (i - 1) * h := by
  have hax' : a * x = x * a + h := eq_add_of_sub_eq' hax
  have hxh : Commute x h := (sub_eq_zero.mp hhx).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hax' hxh (k + 1),
    Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]

/-- If $[h, a] = 0$, then $\mathrm{ad}_a(b h^i) = \mathrm{ad}_a(b) \cdot h^i$ for all $b \in L$
and $i \in \mathbb{N}$ (Proposition 4.5). -/
theorem adOp_mul_pow_right {a h : L} (hha : ringCommutator h a = 0) (b : L) (i : ℕ) :
    adOp a (b * h ^ i) = adOp a b * h ^ i := by
  have hha' : Commute h a := sub_eq_zero.mp hha
  have hhi : h ^ i * a = a * h ^ i := (hha'.pow_left i).eq
  rw [adOp_apply, adOp_apply, sub_mul, ← mul_assoc, mul_assoc b (h ^ i) a, hhi, ← mul_assoc]

end RingCommutators

section DerivCommutators

variable {K L : Type*} [CommRing K] [Ring L] [Algebra K L]

/-- If $[a, x] = h$ and $[h, x] = 0$, then $a \cdot g(x) = g(x) \cdot a + g'(x) \cdot h$ for every
polynomial $g \in K[t]$ (Proposition 4.4(b)). -/
theorem mul_aeval_eq_aeval_mul_add {a h x : L}
    (hax : ringCommutator a x = h) (hhx : ringCommutator h x = 0) (g : K[X]) :
    a * Polynomial.aeval x g =
      Polynomial.aeval x g * a + Polynomial.aeval x (Polynomial.derivative g) * h := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | monomial n c =>
    cases n with
    | zero =>
      rw [Polynomial.monomial_zero_left, Polynomial.aeval_C, Polynomial.derivative_C, map_zero,
        zero_mul, add_zero]
      exact (Algebra.commutes c a).symm
    | succ n =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc,
        mul_pow_eq_pow_mul_add hax hhx (Nat.succ_pos n), Nat.succ_eq_add_one, Nat.add_sub_cancel,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add]
      congr 1
      rw [mul_smul, Nat.cast_smul_eq_nsmul K (n + 1), ← Nat.cast_smul_eq_nsmul L (n + 1),
        smul_eq_mul, smul_mul_assoc]

/-- If $[a, x] = h$, $[h, a] = 0$, and $[h, x] = 0$, then
$\mathrm{ad}_a^p(g(x)) = g^{(p)}(x) \cdot h^p$ for every $g \in K[t]$ and $p \in \mathbb{N}$
(Corollary 4.6). -/
theorem adOp_iterate_aeval {a h x : L}
    (hax : ringCommutator a x = h) (hha : ringCommutator h a = 0) (hhx : ringCommutator h x = 0)
    (g : K[X]) (p : ℕ) :
    (adOp a)^[p] (Polynomial.aeval x g) =
      Polynomial.aeval x (Polynomial.derivative^[p] g) * h ^ p := by
  induction p with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, adOp_mul_pow_right hha]
    have hstep : adOp a (Polynomial.aeval x (Polynomial.derivative^[n] g)) =
        Polynomial.aeval x (Polynomial.derivative^[n + 1] g) * h := by
      rw [adOp_apply, mul_aeval_eq_aeval_mul_add hax hhx, add_sub_cancel_left,
        Function.iterate_succ_apply']
    rw [hstep, mul_assoc, ← pow_succ']

/-- If $[a, x] = h$, $[h, a] = 0$, and $[h, x] = 0$, then $U_{g(x)} = V_g$ for every $g \in K[t]$
and $m \in \mathbb{N} \cup \{\infty\}$ (Proposition 4.3). -/
theorem commMat_aeval_eq_polyDerivMat (m : ℕ∞) {a h x : L}
    (hax : ringCommutator a x = h) (hha : ringCommutator h a = 0) (hhx : ringCommutator h x = 0)
    (g : K[X]) :
    commMat m a (Polynomial.aeval x g) = polyDerivMat m h x g := by
  ext i j
  rw [commMat_apply, polyDerivMat_apply]
  by_cases hji : j.val ≤ i.val
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h,
      ite_eq_left_iff.mpr fun h ↦ absurd hji h,
      adOp_iterate_aeval hax hha hhx g (i.val - j.val), mul_assoc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, ite_eq_right_iff.mpr fun h ↦ absurd h hji]

/-- Finite-matrix counterpart of $U_{g(x)} = V_g$ (Proposition 4.3):
`commMatFin m a (aeval x g) = polyDerivMatFin m h x g`. -/
theorem commMatFin_aeval_eq_polyDerivMatFin (m : ℕ) {a h x : L}
    (hax : ringCommutator a x = h) (hha : ringCommutator h a = 0) (hhx : ringCommutator h x = 0)
    (g : K[X]) :
    commMatFin m a (Polynomial.aeval x g) = polyDerivMatFin m h x g := by
  ext i j
  rw [commMatFin_apply, polyDerivMatFin_apply]
  by_cases hji : j.val ≤ i.val
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h,
      ite_eq_left_iff.mpr fun h ↦ absurd hji h,
      adOp_iterate_aeval hax hha hhx g (i.val - j.val), mul_assoc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, ite_eq_right_iff.mpr fun h ↦ absurd h hji]

/-- Copeland's identity (Theorem 4.2, unified finite and infinite version): if $[a, x] = h$,
$[h, a] = 0$, and $[h, x] = 0$, then for any $m \in \mathbb{N} \cup \{\infty\}$, $n \in \mathbb{N}$
with $n < m$, and $g \in K[t]$,
\[
  (g(x) \cdot a)^n = \bigl(e_0^T (V_g S)^n H_1\bigr)_{0, 0}.
\] -/
theorem aeval_mul_pow_eq_stdRow_qltMul_pow_powVec {m : ℕ∞} {n : ℕ} (hnm : (n : ℕ∞) < m)
    {a h x : L} (hax : ringCommutator a x = h) (hha : ringCommutator h a = 0)
    (hhx : ringCommutator h x = 0) (g : K[X]) :
    (Polynomial.aeval x g * a) ^ n =
      qltMul
        (qltMul
          (stdRow m (MatrixDim.mk 0 (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.zero_le n)) hnm)))
          (((polyDerivMatQlt m h x g * shiftMatQlt m) ^ n).toMatrix))
        (powVec m a 1) MatrixDim.zeroOne MatrixDim.zeroOne := by
  have hUV : commMatQlt m a (Polynomial.aeval x g) = polyDerivMatQlt m h x g :=
    QuasiLowerTriangular.toMatrix_injective (commMat_aeval_eq_polyDerivMat m hax hha hhx g)
  rw [← hUV]
  exact pow_mul_eq_stdRow_qltMul_pow_powVec hnm a (Polynomial.aeval x g)

/-- Copeland's identity (Theorem 4.2) specialized to finite $m \in \mathbb{N}$ with standard
Mathlib matrix multiplication `*` and matrix powers on `Matrix (Fin m) (Fin m) L`. -/
theorem aeval_mul_pow_eq_stdRow_mul_pow_powVec_fin {m n : ℕ} (hnm : n < m)
    {a h x : L} (hax : ringCommutator a x = h) (hha : ringCommutator h a = 0)
    (hhx : ringCommutator h x = 0) (g : K[X]) :
    (Polynomial.aeval x g * a) ^ n =
      (stdRowFin (L := L) m ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le n) hnm⟩ *
        (polyDerivMatFin m h x g * TauCeti.superdiagonalShift (A := L) m) ^ n *
        powVecFin m a 1) (0 : Fin 1) (0 : Fin 1) := by
  rw [← commMatFin_aeval_eq_polyDerivMatFin m hax hha hhx g]
  exact pow_mul_eq_stdRow_mul_pow_powVec_fin hnm a (Polynomial.aeval x g)

end DerivCommutators

/-! ### 2. Differential operators on $K[t]$ -/

section WeylExample

variable (K : Type*) [CommRing K]

/-- The differentiation operator $D : K[t] \to K[t]$, $g \mapsto \frac{d}{dt} g$, as an element
of $\mathrm{End}_K(K[t])$ (Example 4.1). -/
@[expose]
noncomputable def polyDerivEnd : Module.End K K[X] :=
  Polynomial.derivative

/-- Definitional unfolding lemma for `polyDerivEnd`. -/
theorem polyDerivEnd_def : polyDerivEnd K = Polynomial.derivative := rfl

@[simp, grind =]
theorem polyDerivEnd_apply (g : K[X]) : polyDerivEnd K g = Polynomial.derivative g := rfl

/-- The multiplication-by-$t$ operator $T : K[t] \to K[t]$, $g \mapsto t g$, as an element of
$\mathrm{End}_K(K[t])$ (Example 4.1). -/
@[expose]
noncomputable def polyMulXEnd : Module.End K K[X] :=
  LinearMap.mulLeft K Polynomial.X

/-- Definitional unfolding lemma for `polyMulXEnd`. -/
theorem polyMulXEnd_def : polyMulXEnd K = LinearMap.mulLeft K Polynomial.X := rfl

@[simp, grind =]
theorem polyMulXEnd_apply (g : K[X]) : polyMulXEnd K g = Polynomial.X * g := rfl

/-- The commutation relation $[D, T] = \mathrm{id}_{K[t]}$ in $\mathrm{End}_K(K[t])$
(Example 4.1). -/
theorem polyDerivEnd_commutator_polyMulXEnd :
    ringCommutator (polyDerivEnd K) (polyMulXEnd K) = 1 := by
  apply LinearMap.ext
  intro g
  rw [ringCommutator_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    polyDerivEnd_apply, polyMulXEnd_apply, polyDerivEnd_apply, polyMulXEnd_apply,
    Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_sub_cancel_right,
    one_apply_eq_self]

/-- Centrality of $\mathrm{id}_{K[t]}$ with $D$: $[\mathrm{id}_{K[t]}, D] = 0$ in
$\mathrm{End}_K(K[t])$ (Example 4.1). -/
theorem id_commutator_polyDerivEnd :
    ringCommutator (1 : Module.End K K[X]) (polyDerivEnd K) = 0 :=
  ringCommutator_one_left (polyDerivEnd K)

/-- Centrality of $\mathrm{id}_{K[t]}$ with $T$: $[\mathrm{id}_{K[t]}, T] = 0$ in
$\mathrm{End}_K(K[t])$ (Example 4.1). -/
theorem id_commutator_polyMulXEnd :
    ringCommutator (1 : Module.End K K[X]) (polyMulXEnd K) = 0 :=
  ringCommutator_one_left (polyMulXEnd K)

/-- Noncommutativity witness for the Weyl realization: whenever `K` is nontrivial,
`polyDerivEnd K * polyMulXEnd K ≠ polyMulXEnd K * polyDerivEnd K` in `Module.End K K[X]`
(Example 4.1). -/
theorem polyDerivEnd_mul_polyMulXEnd_ne [Nontrivial K] :
    polyDerivEnd K * polyMulXEnd K ≠ polyMulXEnd K * polyDerivEnd K := by
  intro hmul
  have hcomm : ringCommutator (polyDerivEnd K) (polyMulXEnd K) = 0 := sub_eq_zero.mpr hmul
  rw [polyDerivEnd_commutator_polyMulXEnd] at hcomm
  have h1 := LinearMap.congr_fun hcomm (1 : K[X])
  simp at h1

/-- Intended-domain specialization of Copeland's identity on the noncommutative differential
operator algebra $\mathrm{End}_K(K[t])$ (Example 4.1): for every $g \in K[t]$,
$m \in \mathbb{N} \cup \{\infty\}$, and $n < m$, `(aeval (polyMulXEnd K) g * polyDerivEnd K) ^ n`
equals the `(0, 0)` entry of `e_0^T (V_g S)^n H_1`. -/
theorem copeland_polyEnd_example {m : ℕ∞} {n : ℕ} (hnm : (n : ℕ∞) < m) (g : K[X]) :
    (Polynomial.aeval (polyMulXEnd K) g * polyDerivEnd K) ^ n =
      qltMul
        (qltMul
          (stdRow m (MatrixDim.mk 0 (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.zero_le n)) hnm)))
          (((polyDerivMatQlt m (1 : Module.End K K[X]) (polyMulXEnd K) g * shiftMatQlt m) ^
            n).toMatrix))
        (powVec m (polyDerivEnd K) 1) MatrixDim.zeroOne MatrixDim.zeroOne :=
  aeval_mul_pow_eq_stdRow_qltMul_pow_powVec hnm
    (polyDerivEnd_commutator_polyMulXEnd K)
    (id_commutator_polyDerivEnd K)
    (id_commutator_polyMulXEnd K) g

/-- Finite-matrix specialization of Copeland's identity on $\mathrm{End}_K(K[t])$ (Example 4.1)
using standard finite matrix multiplication and `TauCeti.superdiagonalShift`. -/
theorem copeland_polyEnd_example_fin {m n : ℕ} (hnm : n < m) (g : K[X]) :
    (Polynomial.aeval (polyMulXEnd K) g * polyDerivEnd K) ^ n =
      (stdRowFin (L := Module.End K K[X]) m ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le n) hnm⟩ *
        (polyDerivMatFin m (1 : Module.End K K[X]) (polyMulXEnd K) g *
          TauCeti.superdiagonalShift (A := Module.End K K[X]) m) ^ n *
        powVecFin m (polyDerivEnd K) 1) (0 : Fin 1) (0 : Fin 1) :=
  aeval_mul_pow_eq_stdRow_mul_pow_powVec_fin hnm
    (polyDerivEnd_commutator_polyMulXEnd K)
    (id_commutator_polyDerivEnd K)
    (id_commutator_polyMulXEnd K) g

end WeylExample

end Papers.arxiv_1908_09179
