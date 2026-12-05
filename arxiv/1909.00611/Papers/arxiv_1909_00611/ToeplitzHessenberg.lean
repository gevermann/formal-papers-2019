module

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_1909_00611.Hessenberg

/-!
# Binomial Toeplitz--Hessenberg Matrices, Power Series Reciprocals, and Pascal Triangle Identities

This module formalizes Section 4 of Jishe Feng, Cunqin Shi, and Huani Zhao, *Two deformed Pascal's
triangles and its new properties* (`arXiv:1909.00611`, submitted 2019-09-02, revised 2020-09-26;
`main.tex`).

## Main declarations

- **Binomial Toeplitz--Hessenberg matrix and sequential principal minors**:
  - `Papers.arxiv_1909_00611.toeplitzHessenbergMatrix`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergDet`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergMinor`: the $m \times m$ lower-Hessenberg
    Toeplitz matrix $J_{n, m}$ over $\mathbb{Z}$ with $(r, c)$-entry (`0`-indexed) equal to
    $\binom{n}{r - c + 1}$ for $c \le r + 1$ and $0$ for $r + 1 < c$, its determinant $J_{n, m}$,
    and its $k$-th order sequential principal minors $M_{n, k}$ ($k \le m$).
  - `Papers.arxiv_1909_00611.toeplitzHessenbergMatrix_eq_of_sub_eq`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergMatrix_succ_succ`,
    `Papers.arxiv_1909_00611.submatrix_castLE_toeplitzHessenbergMatrix`,
    `Papers.arxiv_1909_00611.isNormalizedUpperHessenberg_transpose_toeplitzHessenbergMatrix`:
    Toeplitz diagonal constancy, shift invariance, leading-principal-submatrix stability, and the
    normalized upper Hessenberg bridge for $(J_{n, m})^{\mathsf{T}}$.
- **Power series $(1 + z)^n$ and $(1 + z)^{-n}$**:
  - `Papers.arxiv_1909_00611.oneAddPowSeries`, `Papers.arxiv_1909_00611.invOneAddPowSeries`:
    the formal power series $(1 + z)^n$ and $(1 + z)^{-n}$ over any commutative ring `R`, with
    explicit coefficient formulas (`Papers.arxiv_1909_00611.coeff_oneAddPowSeries`,
    `Papers.arxiv_1909_00611.coeff_invOneAddPowSeries_of_pos`,
    `Papers.arxiv_1909_00611.coeff_invOneAddPowSeries_eq_minor`) and multiplicative inverse
    laws (`Papers.arxiv_1909_00611.oneAddPowSeries_mul_invOneAddPowSeries`,
    `Papers.arxiv_1909_00611.invOneAddPowSeries_mul_oneAddPowSeries`).
- **Property (c), counterexample, and sharp repair**:
  - `Papers.arxiv_1909_00611.alternating_binom_conv_eq_ite`,
    `Papers.arxiv_1909_00611.alternating_binom_conv_eq_zero`: alternating binomial convolution
    identity from $(1 + z)^{-n} (1 + z)^n = 1$, vanishing for all $k \ge 1$ and equaling $1$ at
    $k = 0$.
  - `Papers.arxiv_1909_00611.erratum_property_c_zero_eq_one`,
    `Papers.arxiv_1909_00611.erratum_property_c_zero_ne_zero`,
    `Papers.arxiv_1909_00611.erratum_property_c_counterexample`: counterexamples at $k = 0$ for
    all $n \ge 1$ and concrete specialization at $n = 1, k = 0$.
- **Properties (a), (b), and (d)**:
  - `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_sum`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_choose`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergMinor_eq_choose`: Laplace expansion recurrence and
    closed-form evaluation $M_{n, k} = \binom{n + k - 1}{k}$ for $n \ge 1$.
  - `Papers.arxiv_1909_00611.symmetricPascalTable`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_symmetricPascalTable`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_pascalEntry`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eight_values`: identification of
    $\{M_{n, k}\}_{k = 0}^\infty$ with the $(n - 1)$-th (`0`-indexed) column and row of the
    symmetric Pascal table, together with the $n = 8$ values for $0 \le k \le 11$.
  - `Papers.arxiv_1909_00611.toeplitzHessenbergDet_recurrence`,
    `Papers.arxiv_1909_00611.toeplitzHessenbergDet_recurrence_and_choose`,
    `Papers.arxiv_1909_00611.alternating_binom_recurrence_choose`: order-$n$ determinant and
    binomial recurrences for $1 \le n \le m$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1909.00611`, revised 2020-09-26), Section 4:
- Eq. (5) and lines 245–262 (binomial Toeplitz--Hessenberg matrix $J_{n, m}$ and $J_{0, 0} = 1$):
  `Papers.arxiv_1909_00611.toeplitzHessenbergMatrix`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergMatrix_eq_of_sub_eq`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergDet`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergDet_zero`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergMinor`.
- Lines 262–274 (power series $f(z) = (1 + z)^n$ and $g(z) = (1 + z)^{-n}$):
  `Papers.arxiv_1909_00611.oneAddPowSeries`, `Papers.arxiv_1909_00611.oneAddPowSeries_eq_sum`,
  `Papers.arxiv_1909_00611.coeff_oneAddPowSeries`,
  `Papers.arxiv_1909_00611.invOneAddPowSeries`,
  `Papers.arxiv_1909_00611.oneAddPowSeries_mul_invOneAddPowSeries`,
  `Papers.arxiv_1909_00611.coeff_invOneAddPowSeries_of_pos`,
  `Papers.arxiv_1909_00611.coeff_invOneAddPowSeries_eq_minor`.
- Property (a), Eq. (6), lines 277–281 ($M_{n, k} = \binom{n + k - 1}{k}$):
  `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_choose`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergMinor_eq_choose`.
- Property (b), Eq. (7), lines 283–332 ($n$-th column/row of the symmetric Pascal table and
  $n = 8$ example): `Papers.arxiv_1909_00611.symmetricPascalTable`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_symmetricPascalTable`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_pascalEntry`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eight_values`.
- Property (c), Eq. (8), lines 334–337 (alternating binomial convolution):
  `Papers.arxiv_1909_00611.alternating_binom_conv_eq_ite`,
  `Papers.arxiv_1909_00611.alternating_binom_conv_eq_zero`,
  `Papers.arxiv_1909_00611.erratum_property_c_zero_eq_one`,
  `Papers.arxiv_1909_00611.erratum_property_c_zero_ne_zero`,
  `Papers.arxiv_1909_00611.erratum_property_c_counterexample`.
- Property (d), Eqs. (9)–(10), lines 339–347 (order-$n$ determinant and binomial recurrences for
  $m \ge n$):
  `Papers.arxiv_1909_00611.toeplitzHessenbergDet_recurrence`,
  `Papers.arxiv_1909_00611.toeplitzHessenbergDet_recurrence_and_choose`,
  `Papers.arxiv_1909_00611.alternating_binom_recurrence_choose`.

## Implementation notes

See `README.md` (`## Formalization Notes` §2) for the $k = 0$ boundary case in Section 4,
property (c), Eq. (8) (`main.tex`, lines 334–337): under $n \ge 1$, the $k = 0$ sum evaluates to
$1 \neq 0$ (the constant coefficient of $(1 + z)^{-n}(1 + z)^n = 1$). We prove the universal
$k = 0$ evaluation (`Papers.arxiv_1909_00611.erratum_property_c_zero_eq_one`,
`Papers.arxiv_1909_00611.erratum_property_c_zero_ne_zero`), the concrete specialization at
$n = 1, k = 0$ (`Papers.arxiv_1909_00611.erratum_property_c_counterexample`), and the repaired
identities for $k \ge 1$ (`Papers.arxiv_1909_00611.alternating_binom_conv_eq_zero`) and all
$k \ge 0$ (`Papers.arxiv_1909_00611.alternating_binom_conv_eq_ite`).
-/

@[expose] public section

namespace Papers.arxiv_1909_00611

open scoped Matrix

/-! ### 1. Binomial Toeplitz--Hessenberg matrix and sequential principal minors -/

section ToeplitzHessenbergMatrix

/-- The $m \times m$ binomial Toeplitz--Hessenberg matrix $J_{n, m}$ over `ℤ`, whose
(`0`-indexed) $(r, c)$-entry is $\binom{n}{r - c + 1}$ for $c \le r + 1$ (giving $1$ on the
superdiagonal $c = r + 1$, $\binom{n}{1} = n$ on the main diagonal, and $\binom{n}{r - c + 1}$
below the diagonal) and $0$ for $r + 1 < c$. -/
def toeplitzHessenbergMatrix (n m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun r c : Fin m ↦
    if (c : ℕ) ≤ (r : ℕ) + 1 then (Nat.choose n ((r : ℕ) + 1 - (c : ℕ)) : ℤ) else 0

/-- Definitional unfolding of `toeplitzHessenbergMatrix`. -/
theorem toeplitzHessenbergMatrix_def (n m : ℕ) :
    toeplitzHessenbergMatrix n m =
      Matrix.of fun r c : Fin m ↦
        if (c : ℕ) ≤ (r : ℕ) + 1 then (Nat.choose n ((r : ℕ) + 1 - (c : ℕ)) : ℤ) else 0 :=
  rfl

@[simp, grind =]
theorem toeplitzHessenbergMatrix_apply {n m : ℕ} (r c : Fin m) :
    toeplitzHessenbergMatrix n m r c =
      if (c : ℕ) ≤ (r : ℕ) + 1 then (Nat.choose n ((r : ℕ) + 1 - (c : ℕ)) : ℤ) else 0 :=
  rfl

/-- On and below the superdiagonal ($c \le r + 1$), the $(r, c)$-entry of
`toeplitzHessenbergMatrix n m` equals $\binom{n}{r + 1 - c}$. -/
theorem toeplitzHessenbergMatrix_of_le {n m : ℕ} {r c : Fin m}
    (h : (c : ℕ) ≤ (r : ℕ) + 1) :
    toeplitzHessenbergMatrix n m r c = (Nat.choose n ((r : ℕ) + 1 - (c : ℕ)) : ℤ) := by
  rw [toeplitzHessenbergMatrix_apply, ite_eq_left_iff]
  intro hnot
  exact absurd h hnot

/-- Main-diagonal entries of `toeplitzHessenbergMatrix n m` equal $\binom{n}{1} = n$. -/
theorem toeplitzHessenbergMatrix_diag {n m : ℕ} (r : Fin m) :
    toeplitzHessenbergMatrix n m r r = (n : ℤ) := by
  rw [toeplitzHessenbergMatrix_of_le (Nat.le_succ _), Nat.add_sub_cancel_left,
    Nat.choose_one_right]

/-- Superdiagonal entries $(r, r + 1)$ of `toeplitzHessenbergMatrix n m` equal
$\binom{n}{0} = 1$. -/
theorem toeplitzHessenbergMatrix_superdiag {n m : ℕ} (r : Fin m) (hr : (r : ℕ) + 1 < m) :
    toeplitzHessenbergMatrix n m r ⟨(r : ℕ) + 1, hr⟩ = 1 := by
  rw [toeplitzHessenbergMatrix_of_le le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]

/-- Strictly above the superdiagonal ($r + 1 < c$), entries of `toeplitzHessenbergMatrix n m`
vanish. -/
theorem toeplitzHessenbergMatrix_of_gt {n m : ℕ} {r c : Fin m}
    (h : (r : ℕ) + 1 < (c : ℕ)) :
    toeplitzHessenbergMatrix n m r c = 0 := by
  rw [toeplitzHessenbergMatrix_apply, ite_eq_right_iff]
  intro hle
  omega

/-- Toeplitz diagonal constancy: entries of `toeplitzHessenbergMatrix n m` depend only on the
diagonal offset `(c : ℤ) - (r : ℤ)`. -/
theorem toeplitzHessenbergMatrix_eq_of_sub_eq {n m : ℕ} {r₁ c₁ r₂ c₂ : Fin m}
    (h : (c₁ : ℤ) - (r₁ : ℤ) = (c₂ : ℤ) - (r₂ : ℤ)) :
    toeplitzHessenbergMatrix n m r₁ c₁ = toeplitzHessenbergMatrix n m r₂ c₂ := by
  simp only [toeplitzHessenbergMatrix_apply]
  split_ifs with h1 h2 h2
  · congr 2
    omega
  · omega
  · omega
  · rfl

/-- Toeplitz shift invariance: shifting both indices of `toeplitzHessenbergMatrix n (m + 1)` by
`Fin.succ` recovers `toeplitzHessenbergMatrix n m`. -/
theorem toeplitzHessenbergMatrix_succ_succ {n m : ℕ} (r c : Fin m) :
    toeplitzHessenbergMatrix n (m + 1) r.succ c.succ = toeplitzHessenbergMatrix n m r c := by
  simp only [toeplitzHessenbergMatrix_apply, Fin.val_succ]
  congr 1
  · exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · congr 2
    omega

/-- Leading $k \times k$ sequential principal submatrices of `toeplitzHessenbergMatrix n m`
coincide with `toeplitzHessenbergMatrix n k`. -/
@[simp, grind =]
theorem submatrix_castLE_toeplitzHessenbergMatrix {k m : ℕ} (n : ℕ) (h : k ≤ m) :
    (toeplitzHessenbergMatrix n m).submatrix (Fin.castLE h) (Fin.castLE h) =
      toeplitzHessenbergMatrix n k := by
  ext r c
  simp

/-- The transpose `(toeplitzHessenbergMatrix n m)ᵀ` is a normalized upper Hessenberg matrix. -/
theorem isNormalizedUpperHessenberg_transpose_toeplitzHessenbergMatrix (n m : ℕ) :
    IsNormalizedUpperHessenberg (toeplitzHessenbergMatrix n m)ᵀ := by
  rw [isNormalizedUpperHessenberg_def]
  refine ⟨Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Matrix.transpose_apply]
    exact toeplitzHessenbergMatrix_of_gt hij
  · rw [Matrix.transpose_apply]
    exact toeplitzHessenbergMatrix_superdiag j hj

/-- Determinant $J_{n, m} = \det J_{n, m}$ of `toeplitzHessenbergMatrix n m`. -/
def toeplitzHessenbergDet (n m : ℕ) : ℤ :=
  (toeplitzHessenbergMatrix n m).det

/-- Definitional unfolding of `toeplitzHessenbergDet`. -/
theorem toeplitzHessenbergDet_def (n m : ℕ) :
    toeplitzHessenbergDet n m = (toeplitzHessenbergMatrix n m).det :=
  rfl

/-- The $0 \times 0$ Toeplitz--Hessenberg determinant $J_{n, 0}$ equals $1$ (in particular
$J_{0, 0} = 1$). -/
@[simp]
theorem toeplitzHessenbergDet_zero (n : ℕ) : toeplitzHessenbergDet n 0 = 1 := by
  rw [toeplitzHessenbergDet_def, Matrix.det_isEmpty]

/-- The $k$-th order sequential principal minor $M_{n, k}$ of `toeplitzHessenbergMatrix n m`
for $k \le m$. -/
def toeplitzHessenbergMinor (n m k : ℕ) (hk : k ≤ m) : ℤ :=
  ((toeplitzHessenbergMatrix n m).submatrix (Fin.castLE hk) (Fin.castLE hk)).det

/-- Definitional unfolding of `toeplitzHessenbergMinor`. -/
theorem toeplitzHessenbergMinor_def (n m k : ℕ) (hk : k ≤ m) :
    toeplitzHessenbergMinor n m k hk =
      ((toeplitzHessenbergMatrix n m).submatrix (Fin.castLE hk) (Fin.castLE hk)).det :=
  rfl

/-- Every $k$-th order sequential principal minor $M_{n, k}$ of `toeplitzHessenbergMatrix n m`
equals `toeplitzHessenbergDet n k`. -/
@[simp, grind =]
theorem toeplitzHessenbergMinor_eq_det (n m k : ℕ) (hk : k ≤ m) :
    toeplitzHessenbergMinor n m k hk = toeplitzHessenbergDet n k := by
  rw [toeplitzHessenbergMinor_def, submatrix_castLE_toeplitzHessenbergMatrix,
    toeplitzHessenbergDet_def]

/-- Concrete matrix-determinant benchmark $J_{2, 3} = 4$. -/
theorem toeplitzHessenbergDet_two_three : toeplitzHessenbergDet 2 3 = 4 := by
  decide

/-- Concrete matrix-determinant benchmark $J_{8, 2} = 36$. -/
theorem toeplitzHessenbergDet_eight_two : toeplitzHessenbergDet 8 2 = 36 := by
  decide

end ToeplitzHessenbergMatrix

/-! ### 2. Formal power series $(1 + z)^n$ and $(1 + z)^{-n}$ -/

section PowerSeries

/-- The formal power series $(1 + z)^n$ over a commutative ring `R`. -/
noncomputable def oneAddPowSeries (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R :=
  (1 + PowerSeries.X) ^ n

/-- Definitional unfolding of `oneAddPowSeries`. -/
theorem oneAddPowSeries_def (R : Type*) [CommRing R] (n : ℕ) :
    oneAddPowSeries R n = (1 + PowerSeries.X) ^ n :=
  rfl

/-- Binomial expansion $(1 + z)^n = \sum_{i = 0}^n \binom{n}{i} z^i$ in `PowerSeries R`. -/
theorem oneAddPowSeries_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    oneAddPowSeries R n =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : R) • PowerSeries.X ^ i := by
  rw [oneAddPowSeries_def, add_comm 1 PowerSeries.X, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one, PowerSeries.smul_eq_C_mul, map_natCast, mul_comm]

/-- For every $i \in \mathbb{N}$, the $z^i$-coefficient of `oneAddPowSeries R n` equals
$\binom{n}{i}$. -/
@[simp]
theorem coeff_oneAddPowSeries (R : Type*) [CommRing R] (n i : ℕ) :
    PowerSeries.coeff i (oneAddPowSeries R n) = (Nat.choose n i : R) := by
  rw [oneAddPowSeries_eq_sum, map_sum]
  by_cases hi : i < n + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [PowerSeries.coeff_X_pow, Ne.symm hji]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · intro j hj
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      simp [PowerSeries.coeff_X_pow, show i ≠ j by omega]

/-- The reciprocal formal power series $(1 + z)^{-n}$ over a commutative ring `R`, defined by
rescaling `PowerSeries.invOneSubPow R n` by `-1`. -/
noncomputable def invOneAddPowSeries (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R :=
  PowerSeries.rescale (-1 : R) (PowerSeries.invOneSubPow R n).val

/-- Definitional unfolding of `invOneAddPowSeries`. -/
theorem invOneAddPowSeries_def (R : Type*) [CommRing R] (n : ℕ) :
    invOneAddPowSeries R n = PowerSeries.rescale (-1 : R) (PowerSeries.invOneSubPow R n).val :=
  rfl

/-- Right multiplicative inverse law $(1 + z)^n (1 + z)^{-n} = 1$ in `PowerSeries R`. -/
theorem oneAddPowSeries_mul_invOneAddPowSeries (R : Type*) [CommRing R] (n : ℕ) :
    oneAddPowSeries R n * invOneAddPowSeries R n = 1 := by
  have hres :
      PowerSeries.rescale (-1 : R) ((1 - PowerSeries.X : PowerSeries R) ^ n) =
        oneAddPowSeries R n := by
    rw [map_pow, map_sub, map_one, PowerSeries.rescale_neg_one_X, sub_neg_eq_add,
      oneAddPowSeries_def]
  have hinv :
      PowerSeries.rescale (-1 : R) (PowerSeries.invOneSubPow R n).inv *
          PowerSeries.rescale (-1 : R) (PowerSeries.invOneSubPow R n).val =
        1 := by
    rw [← map_mul, (PowerSeries.invOneSubPow R n).inv_val, map_one]
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, hres, ← invOneAddPowSeries_def] at hinv

/-- Left multiplicative inverse law $(1 + z)^{-n} (1 + z)^n = 1$ in `PowerSeries R`. -/
theorem invOneAddPowSeries_mul_oneAddPowSeries (R : Type*) [CommRing R] (n : ℕ) :
    invOneAddPowSeries R n * oneAddPowSeries R n = 1 := by
  rw [mul_comm, oneAddPowSeries_mul_invOneAddPowSeries]

/-- For $1 \le n$, the $z^j$-coefficient of $(1 + z)^{-n}$ in `PowerSeries R` equals
$(-1)^j \binom{n + j - 1}{j}$. -/
theorem coeff_invOneAddPowSeries_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) :
    PowerSeries.coeff j (invOneAddPowSeries R n) =
      (-1 : R) ^ j * (Nat.choose (n + j - 1) j : R) := by
  rw [invOneAddPowSeries_def, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R n hn,
    PowerSeries.coeff_mk]
  have hchoose : Nat.choose (n - 1 + j) (n - 1) = Nat.choose (n + j - 1) j := by
    rw [← Nat.choose_symm (Nat.le_add_right (n - 1) j), Nat.add_sub_cancel_left,
      show n - 1 + j = n + j - 1 by omega]
  rw [hchoose]

end PowerSeries

/-! ### 3. Property (c): alternating binomial convolution, counterexample, and repair -/

section PropertyC

/-- For every positive integer $n \ge 1$ and $k \in \mathbb{N}$, the Cauchy product coefficient
of $(1 + z)^{-n} (1 + z)^n = 1$ at $z^k$ equals $1$ when $k = 0$ and $0$ when $k \ge 1$. -/
theorem alternating_binom_conv_eq_ite {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ i * (Nat.choose (n + i - 1) i : ℤ) * (Nat.choose n (k - i) : ℤ)) =
      if k = 0 then 1 else 0 := by
  have hmul := congrArg (PowerSeries.coeff k) (invOneAddPowSeries_mul_oneAddPowSeries ℤ n)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_invOneAddPowSeries_of_pos ℤ hn i, coeff_oneAddPowSeries]

/-- Sharp repair of property (c): for every $n \ge 1$ and $k \ge 1$, the alternating binomial
convolution $\sum_{i = 0}^k (-1)^i \binom{n + i - 1}{i} \binom{n}{k - i}$ vanishes. -/
theorem alternating_binom_conv_eq_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ i * (Nat.choose (n + i - 1) i : ℤ) * (Nat.choose n (k - i) : ℤ) = 0 := by
  rw [alternating_binom_conv_eq_ite hn k, ite_eq_right_iff]
  intro hk0
  omega

/-- Universal refutation at $k = 0$: for every positive integer $n \ge 1$, the $k = 0$
alternating binomial convolution equals $1$. -/
theorem erratum_property_c_zero_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (0 + 1),
      (-1 : ℤ) ^ i * (Nat.choose (n + i - 1) i : ℤ) * (Nat.choose n (0 - i) : ℤ) = 1 := by
  rw [alternating_binom_conv_eq_ite hn 0, ite_eq_left_iff]
  intro h0
  exact absurd rfl h0

/-- For every positive integer $n \ge 1$, the $k = 0$ alternating binomial convolution does not
vanish. -/
theorem erratum_property_c_zero_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (0 + 1),
      (-1 : ℤ) ^ i * (Nat.choose (n + i - 1) i : ℤ) * (Nat.choose n (0 - i) : ℤ) ≠ 0 := by
  rw [erratum_property_c_zero_eq_one hn]
  norm_num

/-- Concrete counterexample at $n = 1, k = 0$: the alternating binomial convolution equals $1$,
hence is nonzero. -/
theorem erratum_property_c_counterexample :
    (∑ i ∈ Finset.range (0 + 1),
      (-1 : ℤ) ^ i * (Nat.choose (1 + i - 1) i : ℤ) * (Nat.choose 1 (0 - i) : ℤ)) = 1 ∧
      (∑ i ∈ Finset.range (0 + 1),
        (-1 : ℤ) ^ i * (Nat.choose (1 + i - 1) i : ℤ) * (Nat.choose 1 (0 - i) : ℤ)) ≠ 0 :=
  ⟨erratum_property_c_zero_eq_one (le_refl 1), erratum_property_c_zero_ne_zero (le_refl 1)⟩

end PropertyC

/-! ### 4. Laplace recurrence and Properties (a) and (b) -/

section PropertiesAB

/-- For every $n \in \mathbb{N}$ and $k \ge 1$, the binomial Toeplitz--Hessenberg determinant
satisfies the Laplace expansion recurrence
$J_{n, k} = \sum_{h = 1}^k (-1)^{h + 1} \binom{n}{h} J_{n, k - h}$. -/
theorem toeplitzHessenbergDet_eq_sum (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    toeplitzHessenbergDet n k =
      ∑ h ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (h + 1) * (Nat.choose n h : ℤ) * toeplitzHessenbergDet n (k - h) := by
  rw [toeplitzHessenbergDet_def, ← Matrix.det_transpose (toeplitzHessenbergMatrix n k),
    det_eq_sum_Icc_min_of_isNormalizedUpperHessenberg hk
      (isNormalizedUpperHessenberg_transpose_toeplitzHessenbergMatrix n k)]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  have hhk : h ≤ k := (Finset.mem_Icc.mp hh).2
  have hsign : (-1 : ℤ) ^ (h - 1) = (-1 : ℤ) ^ (h + 1) := by
    rw [show h + 1 = (h - 1) + 2 by omega, pow_add]
    norm_num
  have hentry :
      (toeplitzHessenbergMatrix n k)ᵀ ⟨min (k - h) (k - 1), by omega⟩ ⟨k - 1, by omega⟩ =
        (Nat.choose n h : ℤ) := by
    rw [Matrix.transpose_apply, toeplitzHessenbergMatrix_of_le (by dsimp; omega)]
    exact congrArg (fun t ↦ (Nat.choose n t : ℤ)) (by dsimp; omega)
  have hdet :
      ((toeplitzHessenbergMatrix n k)ᵀ.submatrix
          (Fin.castLE (by omega : k - h ≤ k)) (Fin.castLE (by omega))).det =
        toeplitzHessenbergDet n (k - h) := by
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose,
      submatrix_castLE_toeplitzHessenbergMatrix, toeplitzHessenbergDet_def]
  rw [hsign, hentry, hdet]

/-- For $n = 0$, `toeplitzHessenbergDet 0 j` equals $1$ at $j = 0$ and $0$ for $j \ge 1$. -/
theorem toeplitzHessenbergDet_zero_left (j : ℕ) :
    toeplitzHessenbergDet 0 j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp
  | succ k =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h k.succ_ne_zero),
      toeplitzHessenbergDet_eq_sum 0 (Nat.succ_pos k)]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hh1 : 0 < h := (Finset.mem_Icc.mp hh).1
    rw [Nat.choose_eq_zero_of_lt hh1, Nat.cast_zero, mul_zero, zero_mul]

/-- Property (a): for every positive integer $n \ge 1$ and $k \in \mathbb{N}$, the $k \times k$
binomial Toeplitz--Hessenberg determinant equals $\binom{n + k - 1}{k}$. -/
theorem toeplitzHessenbergDet_eq_choose {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    toeplitzHessenbergDet n k = (Nat.choose (n + k - 1) k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := hk
      rw [toeplitzHessenbergDet_eq_sum n hk1]
      have hsum_ih :
          (∑ h ∈ Finset.Icc 1 k,
            (-1 : ℤ) ^ (h + 1) * (Nat.choose n h : ℤ) * toeplitzHessenbergDet n (k - h)) =
            ∑ h ∈ Finset.Icc 1 k,
              (-1 : ℤ) ^ (h + 1) * (Nat.choose n h : ℤ) *
                (Nat.choose (n + (k - h) - 1) (k - h) : ℤ) := by
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
        rw [ih (k - h) (by omega)]
      rw [hsum_ih]
      have hconv := congrArg ((-1 : ℤ) ^ (k + 1) * ·) (alternating_binom_conv_eq_zero hn hk1)
      rw [Finset.sum_range_succ, mul_add, mul_zero, Finset.mul_sum] at hconv
      have hlast :
          (-1 : ℤ) ^ (k + 1) *
            ((-1 : ℤ) ^ k * (Nat.choose (n + k - 1) k : ℤ) * (Nat.choose n (k - k) : ℤ)) =
            -(Nat.choose (n + k - 1) k : ℤ) := by
        rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, ← mul_assoc, ← pow_add,
          show k + 1 + k = 2 * k + 1 by omega, pow_add, pow_mul]
        norm_num
      have hbody :
          (∑ i ∈ Finset.range k,
            (-1 : ℤ) ^ (k + 1) *
              ((-1 : ℤ) ^ i * (Nat.choose (n + i - 1) i : ℤ) * (Nat.choose n (k - i) : ℤ))) =
            ∑ h ∈ Finset.Icc 1 k,
              (-1 : ℤ) ^ (h + 1) * (Nat.choose n h : ℤ) *
                (Nat.choose (n + (k - h) - 1) (k - h) : ℤ) := by
        refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
        · intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 : i₁ < k := Finset.mem_range.mp hi₁
          have h2 : i₂ < k := Finset.mem_range.mp hi₂
          omega
        · intro h hh
          have hh1 := (Finset.mem_Icc.mp hh).1
          have hhk := (Finset.mem_Icc.mp hh).2
          exact ⟨k - h, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          have hsub : k - (k - i) = i := by omega
          have hsign : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ i = (-1 : ℤ) ^ (k - i + 1) := by
            rw [← pow_add]
            have heven : k + 1 + i = (k - i + 1) + 2 * i := by omega
            rw [heven, pow_add, pow_mul]
            norm_num
          rw [hsub, ← mul_assoc, ← mul_assoc, hsign]
          ring
      rw [hlast, hbody] at hconv
      exact add_neg_eq_zero.mp hconv

/-- For $1 \le n$ and $k \le m$, the $k$-th order sequential principal minor $M_{n, k}$ of
`toeplitzHessenbergMatrix n m` equals $\binom{n + k - 1}{k}$. -/
theorem toeplitzHessenbergMinor_eq_choose {n m k : ℕ} (hn : 1 ≤ n) (hk : k ≤ m) :
    toeplitzHessenbergMinor n m k hk = (Nat.choose (n + k - 1) k : ℤ) := by
  rw [toeplitzHessenbergMinor_eq_det, toeplitzHessenbergDet_eq_choose hn k]

/-- For all $n, j \in \mathbb{N}$, the $z^j$-coefficient of $(1 + z)^{-n}$ in `PowerSeries ℤ`
equals $(-1)^j M_{n, j}$, where $M_{n, j} = \det J_{n, j}$. -/
theorem coeff_invOneAddPowSeries_eq_minor (n j : ℕ) :
    PowerSeries.coeff j (invOneAddPowSeries ℤ n) =
      (-1 : ℤ) ^ j * toeplitzHessenbergDet n j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [invOneAddPowSeries_def, PowerSeries.invOneSubPow_zero, Units.val_one, map_one,
      PowerSeries.coeff_one, toeplitzHessenbergDet_zero_left]
    split_ifs with hj
    · subst hj
      simp
    · simp
  · rw [coeff_invOneAddPowSeries_of_pos ℤ hn j, toeplitzHessenbergDet_eq_choose hn j]

/-- Entry $(r, c)$ (`0`-indexed) of the symmetric Pascal table, given by $\binom{r + c}{r}$. -/
def symmetricPascalTable (r c : ℕ) : ℕ :=
  Nat.choose (r + c) r

/-- Definitional unfolding of `symmetricPascalTable`. -/
theorem symmetricPascalTable_def (r c : ℕ) :
    symmetricPascalTable r c = Nat.choose (r + c) r :=
  rfl

/-- Symmetry of the symmetric Pascal table: entry $(r, c)$ equals entry $(c, r)$. -/
theorem symmetricPascalTable_comm (r c : ℕ) :
    symmetricPascalTable r c = symmetricPascalTable c r := by
  rw [symmetricPascalTable_def, symmetricPascalTable_def, add_comm r c,
    ← Nat.choose_symm (Nat.le_add_left r c), Nat.add_sub_cancel]

/-- Entry $(r, c)$ of the symmetric Pascal table equals `pascalEntry (r + c) r`. -/
theorem symmetricPascalTable_eq_pascalEntry (r c : ℕ) :
    symmetricPascalTable r c = pascalEntry (r + c) r := by
  rw [symmetricPascalTable_def, pascalEntry_eq_choose]

/-- Entry $(r, c)$ of the symmetric Pascal table equals `pascalEntry (r + c) c`. -/
theorem symmetricPascalTable_eq_pascalEntry_right (r c : ℕ) :
    symmetricPascalTable r c = pascalEntry (r + c) c := by
  rw [symmetricPascalTable_comm, symmetricPascalTable_eq_pascalEntry, add_comm]

/-- Property (b): for $1 \le n$, the sequence $\{M_{n, k}\}_{k = 0}^\infty$ equals the
$(n - 1)$-th (`0`-indexed) column (and row) of the symmetric Pascal table. -/
theorem toeplitzHessenbergDet_eq_symmetricPascalTable {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    toeplitzHessenbergDet n k = (symmetricPascalTable k (n - 1) : ℤ) := by
  rw [toeplitzHessenbergDet_eq_choose hn k, symmetricPascalTable_def,
    show k + (n - 1) = n + k - 1 by omega]

/-- For $1 \le n$, `toeplitzHessenbergDet n k` equals `pascalEntry (n - 1 + k) k`. -/
theorem toeplitzHessenbergDet_eq_pascalEntry {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    toeplitzHessenbergDet n k = (pascalEntry (n - 1 + k) k : ℤ) := by
  rw [toeplitzHessenbergDet_eq_choose hn k, pascalEntry_eq_choose,
    show n - 1 + k = n + k - 1 by omega]

private lemma choose_seven_add_succ (k v w : ℕ) (hv : Nat.choose (7 + k) k = v)
    (hvw : (7 + k + 1) * v = w * (k + 1)) : Nat.choose (7 + (k + 1)) (k + 1) = w := by
  have hstep := Nat.add_one_mul_choose_eq (7 + k) k
  rw [hv, hvw] at hstep
  simpa [Nat.add_assoc] using Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hstep.symm

/-- Explicit evaluations of $M_{8, k}$ for $0 \le k \le 11$, matching the bolded $8$-th column
and row of the symmetric Pascal table. -/
theorem toeplitzHessenbergDet_eight_values :
    toeplitzHessenbergDet 8 0 = 1 ∧
      toeplitzHessenbergDet 8 1 = 8 ∧
      toeplitzHessenbergDet 8 2 = 36 ∧
      toeplitzHessenbergDet 8 3 = 120 ∧
      toeplitzHessenbergDet 8 4 = 330 ∧
      toeplitzHessenbergDet 8 5 = 792 ∧
      toeplitzHessenbergDet 8 6 = 1716 ∧
      toeplitzHessenbergDet 8 7 = 3432 ∧
      toeplitzHessenbergDet 8 8 = 6435 ∧
      toeplitzHessenbergDet 8 9 = 11440 ∧
      toeplitzHessenbergDet 8 10 = 19448 ∧
      toeplitzHessenbergDet 8 11 = 31824 := by
  have h0 : Nat.choose (7 + 0) 0 = 1 := Nat.choose_zero_right _
  have h1 : Nat.choose (7 + 1) 1 = 8 := choose_seven_add_succ 0 1 8 h0 (by norm_num)
  have h2 : Nat.choose (7 + 2) 2 = 36 := choose_seven_add_succ 1 8 36 h1 (by norm_num)
  have h3 : Nat.choose (7 + 3) 3 = 120 := choose_seven_add_succ 2 36 120 h2 (by norm_num)
  have h4 : Nat.choose (7 + 4) 4 = 330 := choose_seven_add_succ 3 120 330 h3 (by norm_num)
  have h5 : Nat.choose (7 + 5) 5 = 792 := choose_seven_add_succ 4 330 792 h4 (by norm_num)
  have h6 : Nat.choose (7 + 6) 6 = 1716 := choose_seven_add_succ 5 792 1716 h5 (by norm_num)
  have h7 : Nat.choose (7 + 7) 7 = 3432 := choose_seven_add_succ 6 1716 3432 h6 (by norm_num)
  have h8 : Nat.choose (7 + 8) 8 = 6435 := choose_seven_add_succ 7 3432 6435 h7 (by norm_num)
  have h9 : Nat.choose (7 + 9) 9 = 11440 := choose_seven_add_succ 8 6435 11440 h8 (by norm_num)
  have h10 : Nat.choose (7 + 10) 10 = 19448 :=
    choose_seven_add_succ 9 11440 19448 h9 (by norm_num)
  have h11 : Nat.choose (7 + 11) 11 = 31824 :=
    choose_seven_add_succ 10 19448 31824 h10 (by norm_num)
  simp only [toeplitzHessenbergDet_eq_choose (by decide : 1 ≤ 8)]
  norm_num [show 8 + 0 - 1 = 7 + 0 by omega, show 8 + 1 - 1 = 7 + 1 by omega,
    show 8 + 2 - 1 = 7 + 2 by omega, show 8 + 3 - 1 = 7 + 3 by omega,
    show 8 + 4 - 1 = 7 + 4 by omega, show 8 + 5 - 1 = 7 + 5 by omega,
    show 8 + 6 - 1 = 7 + 6 by omega, show 8 + 7 - 1 = 7 + 7 by omega,
    show 8 + 8 - 1 = 7 + 8 by omega, show 8 + 9 - 1 = 7 + 9 by omega,
    show 8 + 10 - 1 = 7 + 10 by omega, show 8 + 11 - 1 = 7 + 11 by omega,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

end PropertiesAB

/-! ### 5. Property (d): order-$n$ determinant and binomial recurrences for $m \ge n$ -/

section PropertyD

/-- Order-$n$ determinant recurrence for $1 \le n \le m$:
$J_{n, m} = \sum_{h = 1}^n (-1)^{h + 1} \binom{n}{h} J_{n, m - h}$. -/
theorem toeplitzHessenbergDet_recurrence {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    toeplitzHessenbergDet n m =
      ∑ h ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (h + 1) * (Nat.choose n h : ℤ) * toeplitzHessenbergDet n (m - h) := by
  rw [toeplitzHessenbergDet_eq_sum n (hn.trans hnm)]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hnm) fun h hh hnot ↦ ?_
  have hnh : n < h := by
    simp only [Finset.mem_Icc, not_and, not_le] at hh hnot
    exact hnot hh.1
  rw [Nat.choose_eq_zero_of_lt hnh, Nat.cast_zero, mul_zero, zero_mul]

/-- Two-part identity for $1 \le n \le m$: $J_{n, m}$ equals its order-$n$ recurrence sum, which
in turn equals $\binom{n + m - 1}{m}$. -/
theorem toeplitzHessenbergDet_recurrence_and_choose {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    toeplitzHessenbergDet n m =
        ∑ h ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ (h + 1) * (Nat.choose n h : ℤ) * toeplitzHessenbergDet n (m - h) ∧
      (∑ h ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (h + 1) * (Nat.choose n h : ℤ) * toeplitzHessenbergDet n (m - h)) =
        (Nat.choose (n + m - 1) m : ℤ) := by
  have hrec := toeplitzHessenbergDet_recurrence hn hnm
  exact ⟨hrec, hrec.symm.trans (toeplitzHessenbergDet_eq_choose hn m)⟩

/-- Alternating binomial recurrence for $1 \le n \le m$:
$\sum_{h = 1}^n (-1)^{h + 1} \binom{n}{h} \binom{n + m - h - 1}{m - h} = \binom{n + m - 1}{m}$. -/
theorem alternating_binom_recurrence_choose {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (∑ h ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (h + 1) * (Nat.choose n h : ℤ) *
        (Nat.choose (n + m - h - 1) (m - h) : ℤ)) =
      (Nat.choose (n + m - 1) m : ℤ) := by
  have hrec := (toeplitzHessenbergDet_recurrence_and_choose hn hnm).2
  rw [← hrec]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  have hhn : h ≤ n := (Finset.mem_Icc.mp hh).2
  rw [toeplitzHessenbergDet_eq_choose hn (m - h), show n + (m - h) - 1 = n + m - h - 1 by omega]

end PropertyD

end Papers.arxiv_1909_00611

end
