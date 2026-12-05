module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Arestov's theorems on
   Bernstein's inequality", arXiv:1904.11887v1, https://arxiv.org/abs/1904.11887. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.Algebra.Polynomial.Laurent.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Complex Trigonometric Polynomials, Punctured-Plane Evaluation, and Associated Polynomials

This module formalizes the algebraic and complex-analytic foundations for complex trigonometric
(Laurent) polynomials of degree at most $n$, following Section 1 of Tamás Erdélyi,
*Arestov's theorems on Bernstein's inequality* (`arXiv:1904.11887v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1904_11887.trigPolySubmodule`: the $\mathbb{C}$-submodule $\mathcal{T}_n^c$ of
  `LaurentPolynomial ℂ` consisting of Laurent polynomials $f$ whose coefficients vanish for
  $|j| > n$, so that $f = \sum_{j=-n}^n a_j T^j$.
- `Papers.arxiv_1904_11887.evalComplex`: pointwise evaluation $z \mapsto \sum_j a_j z^j$ of a
  complex Laurent polynomial on $\mathbb{C}$, agreeing with unit evaluation on
  $\mathbb{C} \setminus \{0\}$, analytic and differentiable on $\{0\}^c$, compatible with
  `LaurentPolynomial.derivative` and `LaurentPolynomial.invert`, and satisfying the identity
  principle on the unit circle `Metric.sphere (0 : ℂ) 1`.
- `Papers.arxiv_1904_11887.associatedPoly`: the associated algebraic polynomial
  $P_{2n}(z) = z^n f(z) \in \mathcal{P}_{2n}^c$ of degree at most $2n$ obtained by shifting
  exponents by $n$ and truncating negative powers, together with its two-sided inverse
  correspondence with $\mathcal{T}_n^c$, unit-circle norm preservation, and formal derivative
  identity $X P_{2n}' - n P_{2n} = (T_1 f')_{\mathrm{assoc}, n}$.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`lines 48–68`, together with
the associated-polynomial notation introduced in Section 2, `lines 117–118`):
- Trigonometric polynomials $\mathcal{T}_n^c$ (`lines 50–51`):
  `Papers.arxiv_1904_11887.trigPolySubmodule`,
  `Papers.arxiv_1904_11887.eq_sum_Icc_of_mem_trigPolySubmodule`
- Algebraic polynomials $\mathcal{P}_n^c$ (`lines 52–53`):
  `Polynomial.degreeLE`, `Papers.arxiv_1904_11887.toLaurent_mem_trigPolySubmodule`
- Punctured-plane evaluation $z \mapsto T_n(z)$ and complex derivative $T_n'(z)$ (`line 51`):
  `Papers.arxiv_1904_11887.evalComplex`, `Papers.arxiv_1904_11887.hasDerivAt_evalComplex`,
  `Papers.arxiv_1904_11887.deriv_evalComplex`
- Associated polynomial $P_{2n}(z) = z^n S_n(z) \in \mathcal{P}_{2n}^c$ (`lines 117–118`):
  `Papers.arxiv_1904_11887.associatedPoly`,
  `Papers.arxiv_1904_11887.associatedPoly_mem_degreeLE`,
  `Papers.arxiv_1904_11887.eval_associatedPoly`,
  `Papers.arxiv_1904_11887.derivative_associatedPoly`
-/

public section

namespace Papers.arxiv_1904_11887

open LaurentPolynomial
open scoped Polynomial LaurentPolynomial

/-! ### Submodule of complex trigonometric polynomials of degree at most `n` -/

/-- The $\mathbb{C}$-submodule $\mathcal{T}_n^c \subseteq \mathbb{C}[T; T^{-1}]$ of complex
trigonometric (Laurent) polynomials of degree at most $n$, consisting of all $f$ whose
coefficients $f_j$ vanish whenever $|j| > n$. -/
noncomputable def trigPolySubmodule (n : ℕ) : Submodule ℂ (LaurentPolynomial ℂ) where
  carrier := {f : LaurentPolynomial ℂ | ∀ j : ℤ, (n : ℤ) < |j| → f.coeff j = 0}
  add_mem' {f g} hf hg j hj := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf j hj, hg j hj, add_zero]
  zero_mem' j _ := by simp
  smul_mem' c {f} hf j hj := by
    rw [smul_eq_C_mul, coeff_C_mul, hf j hj, mul_zero]

/-- Definitional carrier of `trigPolySubmodule`. -/
theorem trigPolySubmodule_def (n : ℕ) :
    (trigPolySubmodule n : Set (LaurentPolynomial ℂ)) =
      {f : LaurentPolynomial ℂ | ∀ j : ℤ, (n : ℤ) < |j| → f.coeff j = 0} := by
  rfl

/-- A complex Laurent polynomial lies in `trigPolySubmodule n` iff all coefficients outside
$[-n, n]$ vanish. -/
@[simp, grind =]
theorem mem_trigPolySubmodule_iff {n : ℕ} {f : LaurentPolynomial ℂ} :
    f ∈ trigPolySubmodule n ↔ ∀ j : ℤ, (n : ℤ) < |j| → f.coeff j = 0 := by
  rfl

/-- Characterization of `trigPolySubmodule n` in terms of the two-sided inequality
$j < -n \lor n < j$. -/
theorem mem_trigPolySubmodule_iff_Icc {n : ℕ} {f : LaurentPolynomial ℂ} :
    f ∈ trigPolySubmodule n ↔ ∀ j : ℤ, j < -(n : ℤ) ∨ (n : ℤ) < j → f.coeff j = 0 := by
  rw [mem_trigPolySubmodule_iff]
  refine forall_congr' fun j ↦ imp_congr_left ?_
  rw [lt_abs, lt_neg, Or.comm]

/-- Coefficients below $-n$ vanish for every $f \in \mathcal{T}_n^c$. -/
theorem coeff_eq_zero_of_lt_neg {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) {j : ℤ} (hj : j < -(n : ℤ)) :
    f.coeff j = 0 :=
  (mem_trigPolySubmodule_iff_Icc.mp hf) j (Or.inl hj)

/-- Coefficients above $n$ vanish for every $f \in \mathcal{T}_n^c$. -/
theorem coeff_eq_zero_of_gt {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) {j : ℤ} (hj : (n : ℤ) < j) :
    f.coeff j = 0 :=
  (mem_trigPolySubmodule_iff_Icc.mp hf) j (Or.inr hj)

/-- The zero Laurent polynomial belongs to `trigPolySubmodule n`. -/
theorem zero_mem_trigPolySubmodule (n : ℕ) :
    (0 : LaurentPolynomial ℂ) ∈ trigPolySubmodule n :=
  (trigPolySubmodule n).zero_mem

/-- The constant Laurent polynomial `1` belongs to `trigPolySubmodule n`. -/
theorem one_mem_trigPolySubmodule (n : ℕ) :
    (1 : LaurentPolynomial ℂ) ∈ trigPolySubmodule n := by
  rw [mem_trigPolySubmodule_iff]
  intro j hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hj
    omega
  simp [hj0]

/-- Every constant Laurent polynomial `C c` belongs to `trigPolySubmodule n`. -/
theorem C_mem_trigPolySubmodule (n : ℕ) (c : ℂ) :
    C c ∈ trigPolySubmodule n := by
  rw [mem_trigPolySubmodule_iff]
  intro j hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hj
    omega
  simp [hj0]

/-- A Laurent monomial `T j` with $|j| \le n$ belongs to `trigPolySubmodule n`. -/
theorem T_mem_trigPolySubmodule {n : ℕ} {j : ℤ} (hj : |j| ≤ (n : ℤ)) :
    (T j : LaurentPolynomial ℂ) ∈ trigPolySubmodule n := by
  rw [mem_trigPolySubmodule_iff]
  intro k hk
  have hjk : j ≠ k := by
    rintro rfl
    exact hj.not_gt hk
  simp [hjk]

/-- A scaled Laurent monomial `C a * T j` with $|j| \le n$ belongs to `trigPolySubmodule n`. -/
theorem C_mul_T_mem_trigPolySubmodule {n : ℕ} {j : ℤ} (a : ℂ) (hj : |j| ≤ (n : ℤ)) :
    C a * T j ∈ trigPolySubmodule n := by
  rw [← smul_eq_C_mul]
  exact (trigPolySubmodule n).smul_mem a (T_mem_trigPolySubmodule hj)

/-- Degree filtration monotonicity: $\mathcal{T}_m^c \subseteq \mathcal{T}_n^c$ for $m \le n$. -/
@[gcongr]
theorem trigPolySubmodule_mono {m n : ℕ} (h : m ≤ n) :
    trigPolySubmodule m ≤ trigPolySubmodule n := by
  intro f hf
  rw [mem_trigPolySubmodule_iff] at hf ⊢
  exact fun j hj ↦ hf j (lt_of_le_of_lt (Int.ofNat_le.mpr h) hj)

/-- If $f \in \mathcal{T}_{n+1}^c$ has vanishing top and bottom coefficients $f_{n+1} = 0$ and
$f_{-(n+1)} = 0$, then $f \in \mathcal{T}_n^c$. -/
theorem mem_trigPolySubmodule_of_mem_succ_of_coeff_eq_zero {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule (n + 1)) (hpos : f.coeff ((n + 1 : ℕ) : ℤ) = 0)
    (hneg : f.coeff (-((n + 1 : ℕ) : ℤ)) = 0) :
    f ∈ trigPolySubmodule n := by
  rw [mem_trigPolySubmodule_iff_Icc]
  rintro j (hj | hj)
  · rcases eq_or_lt_of_le (show j ≤ -((n + 1 : ℕ) : ℤ) by omega) with rfl | hlt
    · exact hneg
    · exact coeff_eq_zero_of_lt_neg hf hlt
  · rcases eq_or_lt_of_le (show ((n + 1 : ℕ) : ℤ) ≤ j by omega) with rfl | hlt
    · exact hpos
    · exact coeff_eq_zero_of_gt hf hlt

/-- Inversion `LaurentPolynomial.invert` ($T \mapsto T^{-1}$) preserves `trigPolySubmodule n`. -/
theorem invert_mem_trigPolySubmodule {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    LaurentPolynomial.invert f ∈ trigPolySubmodule n := by
  rw [mem_trigPolySubmodule_iff]
  intro j hj
  rw [invert_apply]
  exact (mem_trigPolySubmodule_iff.mp hf) (-j) (by simpa [abs_neg] using hj)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentPolynomial ℂ) (k : ℤ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  simp [AddMonoidAlgebra.coeff_sum]

/-- Explicit symmetric sum representation $f = \sum_{j=-n}^n f_j T^j$ for
$f \in \mathcal{T}_n^c$. -/
theorem eq_sum_Icc_of_mem_trigPolySubmodule {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    f = ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), C (f.coeff j) * T j := by
  ext k
  rw [coeff_finset_sum]
  simp only [coeff_C_mul, T_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_Icc]
  split_ifs with hk
  · rfl
  · rw [← abs_le] at hk
    exact (mem_trigPolySubmodule_iff.mp hf) k (not_le.mp hk)

/-- Any linear combination $\sum_{j=-n}^n a_j T^j$ belongs to `trigPolySubmodule n`. -/
theorem sum_Icc_C_mul_T_mem_trigPolySubmodule (n : ℕ) (a : ℤ → ℂ) :
    (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), C (a j) * T j) ∈ trigPolySubmodule n :=
  Submodule.sum_mem _ fun j hj ↦
    C_mul_T_mem_trigPolySubmodule (a j) (abs_le.mpr (Finset.mem_Icc.mp hj))

/-- Multiplication maps $\mathcal{T}_m^c \times \mathcal{T}_n^c$ into $\mathcal{T}_{m+n}^c$. -/
theorem mul_mem_trigPolySubmodule {m n : ℕ} {f g : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule m) (hg : g ∈ trigPolySubmodule n) :
    f * g ∈ trigPolySubmodule (m + n) := by
  rw [eq_sum_Icc_of_mem_trigPolySubmodule hf, eq_sum_Icc_of_mem_trigPolySubmodule hg,
    Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hterm :
      C (f.coeff i) * T i * (C (g.coeff j) * T j) = C (f.coeff i * g.coeff j) * T (i + j) := by
    rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
      AddMonoidAlgebra.single_mul_single]
  rw [hterm]
  refine C_mul_T_mem_trigPolySubmodule _ ?_
  rw [Finset.mem_Icc] at hi hj
  rw [abs_le]
  omega

private lemma coeff_toLaurent_of_neg (p : Polynomial ℂ) {j : ℤ} (hj : j < 0) :
    p.toLaurent.coeff j = 0 :=
  TauCeti.exists_toLaurent_eq_iff.mp ⟨p, rfl⟩ j hj

private lemma coeff_toLaurent_natCast (p : Polynomial ℂ) (k : ℕ) :
    p.toLaurent.coeff (k : ℤ) = p.coeff k := by
  rw [coeff_toLaurent, ← Nat.castEmbedding_apply,
    Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective]

/-- An algebraic polynomial $p \in \mathbb{C}[X]$ of `natDegree` at most $n$ embeds via
`Polynomial.toLaurent` into `trigPolySubmodule n`. -/
theorem toLaurent_mem_trigPolySubmodule_of_natDegree_le {n : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ n) :
    p.toLaurent ∈ trigPolySubmodule n := by
  rw [mem_trigPolySubmodule_iff_Icc]
  rintro j (hj | hj)
  · exact coeff_toLaurent_of_neg p (by omega)
  · have hnn : 0 ≤ j := by omega
    rw [← Int.toNat_of_nonneg hnn, coeff_toLaurent_natCast]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- An algebraic polynomial $p \in \mathcal{P}_n^c = \mathrm{degreeLE}\,\mathbb{C}\,n$ embeds via
`Polynomial.toLaurent` into `trigPolySubmodule n`. -/
theorem toLaurent_mem_trigPolySubmodule {n : ℕ} {p : Polynomial ℂ}
    (hp : p ∈ Polynomial.degreeLE ℂ n) :
    p.toLaurent ∈ trigPolySubmodule n :=
  toLaurent_mem_trigPolySubmodule_of_natDegree_le
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))

/-! ### Punctured-plane evaluation of complex Laurent polynomials -/

/-- Pointwise evaluation $f(z) = \sum_{j \in \mathbb{Z}} a_j z^j$ of a complex Laurent polynomial
at $z \in \mathbb{C}$. On $\mathbb{C} \setminus \{0\}$ this coincides with unit evaluation. -/
noncomputable def evalComplex (f : LaurentPolynomial ℂ) (z : ℂ) : ℂ :=
  f.coeff.sum fun j a ↦ a * z ^ j

/-- Definitional unfolding of `evalComplex`. -/
theorem evalComplex_def (f : LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex f z = f.coeff.sum fun j a ↦ a * z ^ j := by
  rfl

/-- On $\mathbb{C} \setminus \{0\}$, `evalComplex` agrees with `LaurentPolynomial.smeval` at the
unit `Units.mk0 z hz`. -/
theorem evalComplex_eq_smeval {f : LaurentPolynomial ℂ} {z : ℂ} (hz : z ≠ 0) :
    evalComplex f z = f.smeval (Units.mk0 z hz) := by
  rw [evalComplex_def, smeval_eq_sum]
  refine Finsupp.sum_congr fun j _ ↦ ?_
  rw [smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]

private lemma evalComplex_eq_eval₂ {f : LaurentPolynomial ℂ} {z : ℂ} (hz : z ≠ 0) :
    evalComplex f z = eval₂ (RingHom.id ℂ) (Units.mk0 z hz) f := by
  rw [evalComplex_eq_smeval hz, ← eval₂_eq_smeval]
  rfl

/-- Evaluating the zero Laurent polynomial yields `0`. -/
@[simp, grind =]
theorem evalComplex_zero (z : ℂ) :
    evalComplex (0 : LaurentPolynomial ℂ) z = 0 := by
  simp [evalComplex_def]

/-- Evaluating the constant Laurent polynomial `1` at $z \neq 0$ yields `1`. -/
theorem evalComplex_one {z : ℂ} (hz : z ≠ 0) :
    evalComplex (1 : LaurentPolynomial ℂ) z = 1 := by
  rw [evalComplex_eq_smeval hz, smeval_one]

/-- Pointwise evaluation `evalComplex` is additive in the Laurent polynomial. -/
@[simp, grind =]
theorem evalComplex_add (f g : LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex (f + g) z = evalComplex f z + evalComplex g z := by
  rw [evalComplex_def, evalComplex_def, evalComplex_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Pointwise evaluation `evalComplex` commutes with negation of Laurent polynomials. -/
@[simp, grind =]
theorem evalComplex_neg (f : LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex (-f) z = -evalComplex f z :=
  eq_neg_of_add_eq_zero_left <| by rw [← evalComplex_add, neg_add_cancel, evalComplex_zero]

/-- Pointwise evaluation `evalComplex` commutes with subtraction of Laurent polynomials. -/
@[simp, grind =]
theorem evalComplex_sub (f g : LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex (f - g) z = evalComplex f z - evalComplex g z := by
  rw [sub_eq_add_neg, evalComplex_add, evalComplex_neg, sub_eq_add_neg]

/-- Pointwise evaluation `evalComplex` is $\mathbb{C}$-linear. -/
@[simp, grind =]
theorem evalComplex_smul (c : ℂ) (f : LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex (c • f) z = c * evalComplex f z := by
  rw [evalComplex_def, evalComplex_def, AddMonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ ↦ ?_
  rw [smul_eq_mul, mul_assoc]

/-- Evaluating `C c` at $z \neq 0$ yields `c`. -/
theorem evalComplex_C {c z : ℂ} (hz : z ≠ 0) :
    evalComplex (C c) z = c := by
  rw [evalComplex_eq_eval₂ hz, eval₂_C, RingHom.id_apply]

/-- Evaluating the Laurent monomial `T j` at $z \in \mathbb{C}$ yields $z^j$. -/
@[simp, grind =]
theorem evalComplex_T (j : ℤ) (z : ℂ) :
    evalComplex (T j : LaurentPolynomial ℂ) z = z ^ j := by
  rw [evalComplex_def, T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _), one_mul]

/-- Evaluating the scaled Laurent monomial `C a * T j` at $z \in \mathbb{C}$ yields $a z^j$. -/
@[simp high, grind =]
theorem evalComplex_C_mul_T (a : ℂ) (j : ℤ) (z : ℂ) :
    evalComplex (C a * T j) z = a * z ^ j := by
  rw [← single_eq_C_mul_T, evalComplex_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _)]

/-- Left multiplication by `C c` scales `evalComplex` by `c`. -/
@[simp, grind =]
theorem evalComplex_C_mul (c : ℂ) (f : LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex (C c * f) z = c * evalComplex f z := by
  rw [← smul_eq_C_mul, evalComplex_smul]

/-- Pointwise evaluation `evalComplex` commutes with finite sums of Laurent polynomials. -/
@[simp, grind =]
theorem evalComplex_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex (∑ i ∈ s, g i) z = ∑ i ∈ s, evalComplex (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalComplex_add, ih, Finset.sum_insert hi]

/-- On $\mathbb{C} \setminus \{0\}$, `evalComplex` is multiplicative. -/
theorem evalComplex_mul {f g : LaurentPolynomial ℂ} {z : ℂ} (hz : z ≠ 0) :
    evalComplex (f * g) z = evalComplex f z * evalComplex g z := by
  rw [evalComplex_eq_eval₂ hz, map_mul, ← evalComplex_eq_eval₂ hz, ← evalComplex_eq_eval₂ hz]

/-- On $\mathbb{C} \setminus \{0\}$, `evalComplex` commutes with natural powers. -/
theorem evalComplex_pow {f : LaurentPolynomial ℂ} (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    evalComplex (f ^ k) z = evalComplex f z ^ k := by
  rw [evalComplex_eq_eval₂ hz, map_pow, ← evalComplex_eq_eval₂ hz]

/-- On $\mathbb{C} \setminus \{0\}$, `evalComplex` commutes with finite products. -/
theorem evalComplex_prod {ι : Type*} (s : Finset ι) (g : ι → LaurentPolynomial ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    evalComplex (∏ i ∈ s, g i) z = ∏ i ∈ s, evalComplex (g i) z := by
  rw [evalComplex_eq_eval₂ hz, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← evalComplex_eq_eval₂ hz]

/-- On $\mathbb{C} \setminus \{0\}$, `evalComplex` on `p.toLaurent` agrees with
`Polynomial.eval`. -/
theorem evalComplex_toLaurent {p : Polynomial ℂ} {z : ℂ} (hz : z ≠ 0) :
    evalComplex p.toLaurent z = p.eval z := by
  rw [evalComplex_eq_eval₂ hz, eval₂_toLaurent, Units.val_mk0, Polynomial.eval₂_id]

/-- Explicit finite sum formula $f(z) = \sum_{j=-n}^n f_j z^j$ for $f \in \mathcal{T}_n^c$. -/
theorem evalComplex_eq_sum_Icc {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) (z : ℂ) :
    evalComplex f z = ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f.coeff j * z ^ j := by
  conv_lhs => rw [eq_sum_Icc_of_mem_trigPolySubmodule hf]
  simp

/-- Evaluating `LaurentPolynomial.invert f` at $z \in \mathbb{C}$ equals evaluating `f` at
$z^{-1}$. -/
theorem evalComplex_invert (f : LaurentPolynomial ℂ) (z : ℂ) :
    evalComplex (LaurentPolynomial.invert f) z = evalComplex f z⁻¹ := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T j a => simp [map_mul, zpow_neg]

/-- Algebraic derivative law for `LaurentPolynomial.invert`:
`(invert f)' = -(T (-2) * invert (f'))`. -/
theorem derivative_invert (f : LaurentPolynomial ℂ) :
    derivative (LaurentPolynomial.invert f) =
      -(T (-2) * LaurentPolynomial.invert (derivative f)) := by
  ext k
  simp only [coeff_derivative, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply,
    coeff_T_mul, invert_apply, sub_neg_eq_add]
  have hk1 : -((k + 2 : ℤ)) + 1 = -(k + 1) := by omega
  rw [hk1]
  push_cast
  ring

/-- On $\mathbb{C} \setminus \{0\}$, the derivative of `invert f` satisfies
`(invert f)'(z) = -z^{-2} f'(z^{-1})`. -/
theorem evalComplex_derivative_invert {f : LaurentPolynomial ℂ} {z : ℂ} (hz : z ≠ 0) :
    evalComplex (derivative (LaurentPolynomial.invert f)) z =
      -(z ^ (-2 : ℤ) * evalComplex (derivative f) z⁻¹) := by
  rw [derivative_invert, evalComplex_neg, evalComplex_mul hz, evalComplex_T,
    evalComplex_invert]

/-- Every complex Laurent polynomial defines a complex-analytic function on $\{0\}^c$. -/
theorem analyticOnNhd_evalComplex (f : LaurentPolynomial ℂ) :
    AnalyticOnNhd ℂ (evalComplex f) ({0}ᶜ : Set ℂ) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hfun : evalComplex (p + q) = fun z ↦ evalComplex p z + evalComplex q z :=
      funext (evalComplex_add p q)
    rw [hfun]
    exact hp.add hq
  | C_mul_T j a =>
    have hfun : evalComplex (C a * T j) = fun z ↦ a * z ^ j :=
      funext (evalComplex_C_mul_T a j)
    rw [hfun]
    exact analyticOnNhd_const.mul (analyticOnNhd_id.zpow fun _ hz ↦ hz)

/-- Pointwise evaluation `evalComplex` is continuous on the punctured complex plane $\{0\}^c$. -/
theorem continuousOn_evalComplex (f : LaurentPolynomial ℂ) :
    ContinuousOn (evalComplex f) ({0}ᶜ : Set ℂ) :=
  (analyticOnNhd_evalComplex f).continuousOn

/-- Pointwise evaluation `evalComplex` is continuous on the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem continuousOn_evalComplex_sphere (f : LaurentPolynomial ℂ) :
    ContinuousOn (evalComplex f) (Metric.sphere (0 : ℂ) 1) :=
  (continuousOn_evalComplex f).mono fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)

/-- Complex derivative of `evalComplex` at $z \neq 0$ matches evaluation of the formal Laurent
derivative `LaurentPolynomial.derivative`. -/
theorem hasDerivAt_evalComplex {f : LaurentPolynomial ℂ} {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (evalComplex f) (evalComplex (LaurentPolynomial.derivative f) z) z := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hfun : evalComplex (p + q) = fun w ↦ evalComplex p w + evalComplex q w :=
      funext (evalComplex_add p q)
    rw [hfun, map_add, evalComplex_add]
    exact hp.add hq
  | C_mul_T j a =>
    have hfun : evalComplex (C a * T j) = fun w ↦ a * w ^ j :=
      funext (evalComplex_C_mul_T a j)
    rw [hfun, derivative_C_mul_T, evalComplex_C_mul_T, mul_assoc]
    exact (hasDerivAt_zpow j z (Or.inl hz)).const_mul a

/-- Pointwise evaluation `evalComplex` is complex-differentiable at every $z \neq 0$. -/
theorem differentiableAt_evalComplex {f : LaurentPolynomial ℂ} {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (evalComplex f) z :=
  (hasDerivAt_evalComplex hz).differentiableAt

/-- At every $z \neq 0$, `deriv (evalComplex f) z` equals `evalComplex (derivative f) z`. -/
theorem deriv_evalComplex {f : LaurentPolynomial ℂ} {z : ℂ} (hz : z ≠ 0) :
    deriv (evalComplex f) z = evalComplex (LaurentPolynomial.derivative f) z :=
  (hasDerivAt_evalComplex hz).deriv

/-- Identity principle on the unit circle: a complex Laurent polynomial vanishing everywhere on
`Metric.sphere (0 : ℂ) 1` is identically zero. -/
theorem eq_zero_of_forall_mem_sphere_evalComplex_eq_zero {f : LaurentPolynomial ℂ}
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, evalComplex f z = 0) :
    f = 0 := by
  let w : ℕ → ℂ := fun k ↦ (k : ℂ) + Complex.I
  have hw_ne : ∀ k : ℕ, w k ≠ 0 := fun k hk ↦ by
    have him := congrArg Complex.im hk
    simp [w] at him
  have hstar_ne : ∀ k : ℕ, star (w k) ≠ 0 := fun k ↦ star_ne_zero.mpr (hw_ne k)
  let u : ℕ → ℂˣ := fun k ↦ Units.mk0 (w k / star (w k)) (div_ne_zero (hw_ne k) (hstar_ne k))
  have hu_mem : ∀ k : ℕ, (u k : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun k ↦ by
    simp only [u, Units.val_mk0, Metric.mem_sphere, dist_zero_right, norm_div, norm_star]
    exact div_self (norm_ne_zero_iff.mpr (hw_ne k))
  have hu_inj : Function.Injective u := fun a b hab ↦ by
    have hval : w a / star (w a) = w b / star (w b) := congrArg Units.val hab
    rw [div_eq_div_iff (hstar_ne a) (hstar_ne b)] at hval
    have him := congrArg Complex.im hval
    simp only [w, Complex.mul_im, Complex.add_re, Complex.natCast_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.natCast_im, Complex.I_im, zero_add, RCLike.star_def, map_add,
      Complex.conj_natCast, Complex.conj_I, Complex.neg_re, Complex.neg_im] at him
    have heq : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective heq
  refine eq_zero_of_infinite_smeval_eq_zero f
    (Set.infinite_of_injective_forall_mem hu_inj fun k ↦ ?_)
  rw [Set.mem_ofPred_eq]
  have hu0 : (u k : ℂ) ≠ 0 := (u k).ne_zero
  have hmk : Units.mk0 (u k : ℂ) hu0 = u k := Units.ext rfl
  rw [← hmk, ← evalComplex_eq_smeval hu0]
  exact h (u k : ℂ) (hu_mem k)

/-! ### Associated algebraic polynomial $P_{2n}(z) = z^n f(z)$ -/

/-- The algebraic polynomial $P_{2n} \in \mathbb{C}[X]$ associated with $f \in \mathbb{C}[T;T^{-1}]$
at degree bound $n$, defined by `trunc (T n * f)`. For $f \in \mathcal{T}_n^c$, this shifts
exponents from $[-n, n]$ into $[0, 2n]$ without loss of terms. -/
noncomputable def associatedPoly (n : ℕ) (f : LaurentPolynomial ℂ) : Polynomial ℂ :=
  LaurentPolynomial.trunc (T (n : ℤ) * f)

/-- Definitional unfolding of `associatedPoly`. -/
theorem associatedPoly_def (n : ℕ) (f : LaurentPolynomial ℂ) :
    associatedPoly n f = LaurentPolynomial.trunc (T (n : ℤ) * f) := by
  rfl

/-- The $k$-th coefficient of `associatedPoly n f` is the $(k - n)$-th Laurent coefficient of
`f`. -/
@[simp, grind =]
theorem coeff_associatedPoly (n : ℕ) (f : LaurentPolynomial ℂ) (k : ℕ) :
    (associatedPoly n f).coeff k = f.coeff ((k : ℤ) - (n : ℤ)) :=
  coeff_T_mul (n : ℤ) f (k : ℤ)

/-- The associated polynomial of `0` is `0`. -/
@[simp, grind =]
theorem associatedPoly_zero (n : ℕ) :
    associatedPoly n (0 : LaurentPolynomial ℂ) = 0 := by
  rw [associatedPoly_def, mul_zero, map_zero]

/-- Forming the associated polynomial is additive. -/
@[simp, grind =]
theorem associatedPoly_add (n : ℕ) (f g : LaurentPolynomial ℂ) :
    associatedPoly n (f + g) = associatedPoly n f + associatedPoly n g := by
  rw [associatedPoly_def, associatedPoly_def, associatedPoly_def, mul_add, map_add]

/-- Forming the associated polynomial commutes with negation. -/
@[simp, grind =]
theorem associatedPoly_neg (n : ℕ) (f : LaurentPolynomial ℂ) :
    associatedPoly n (-f) = -associatedPoly n f := by
  rw [associatedPoly_def, associatedPoly_def, mul_neg, map_neg]

/-- Forming the associated polynomial commutes with subtraction. -/
@[simp, grind =]
theorem associatedPoly_sub (n : ℕ) (f g : LaurentPolynomial ℂ) :
    associatedPoly n (f - g) = associatedPoly n f - associatedPoly n g := by
  rw [associatedPoly_def, associatedPoly_def, associatedPoly_def, mul_sub, map_sub]

/-- Forming the associated polynomial is $\mathbb{C}$-linear. -/
@[simp, grind =]
theorem associatedPoly_smul (n : ℕ) (c : ℂ) (f : LaurentPolynomial ℂ) :
    associatedPoly n (c • f) = c • associatedPoly n f := by
  ext k
  simp [coeff_associatedPoly, smul_eq_C_mul]

/-- Left multiplication by `C c` multiplies `associatedPoly n` by `Polynomial.C c`. -/
@[simp, grind =]
theorem associatedPoly_C_mul (n : ℕ) (c : ℂ) (f : LaurentPolynomial ℂ) :
    associatedPoly n (C c * f) = Polynomial.C c * associatedPoly n f := by
  rw [← smul_eq_C_mul, associatedPoly_smul, Polynomial.smul_eq_C_mul]

/-- For $f \in \mathcal{T}_n^c$, embedding `associatedPoly n f` into Laurent polynomials recovers
$T^n f$. -/
theorem toLaurent_associatedPoly {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    (associatedPoly n f).toLaurent = T (n : ℤ) * f := by
  have hneg : ∀ j : ℤ, j < 0 → (T (n : ℤ) * f).coeff j = 0 := fun j hj ↦ by
    rw [coeff_T_mul]
    exact coeff_eq_zero_of_lt_neg hf (by omega)
  obtain ⟨q, hq⟩ := TauCeti.exists_toLaurent_eq_iff.mpr hneg
  rw [associatedPoly_def, ← hq, Polynomial.trunc_toLaurent]

/-- Recovering $f \in \mathcal{T}_n^c$ from its associated polynomial via multiplication by
$T^{-n}$. -/
theorem associatedPoly_mul_T_neg {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    (associatedPoly n f).toLaurent * T (-(n : ℤ)) = f := by
  rw [toLaurent_associatedPoly hf, T_mul, mul_T_assoc, add_neg_cancel, T_zero, mul_one]

/-- Shifting any algebraic polynomial $p \in \mathbb{C}[X]$ by $T^{-n}$ and taking
`associatedPoly n` recovers $p$. -/
@[simp, grind =]
theorem associatedPoly_toLaurent_mul_T_neg (n : ℕ) (p : Polynomial ℂ) :
    associatedPoly n (p.toLaurent * T (-(n : ℤ))) = p := by
  rw [associatedPoly_def, T_mul, mul_T_assoc, neg_add_cancel, T_zero, mul_one,
    Polynomial.trunc_toLaurent]

/-- If $p \in \mathbb{C}[X]$ has `natDegree` at most $2n$, then $p(T) T^{-n}$ belongs to
`trigPolySubmodule n`. -/
theorem toLaurent_mul_T_neg_mem_trigPolySubmodule_of_natDegree_le {n : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 2 * n) :
    p.toLaurent * T (-(n : ℤ)) ∈ trigPolySubmodule n := by
  rw [← T_mul, mem_trigPolySubmodule_iff_Icc]
  rintro j (hj | hj)
  · rw [coeff_T_mul]
    exact coeff_toLaurent_of_neg p (by omega)
  · rw [coeff_T_mul]
    have hnn : 0 ≤ j - -(n : ℤ) := by omega
    rw [← Int.toNat_of_nonneg hnn, coeff_toLaurent_natCast]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- If $p \in \mathcal{P}_{2n}^c = \mathrm{degreeLE}\,\mathbb{C}\,(2n)$, then $p(T) T^{-n}$ belongs
to `trigPolySubmodule n`. -/
theorem toLaurent_mul_T_neg_mem_trigPolySubmodule {n : ℕ} {p : Polynomial ℂ}
    (hp : p ∈ Polynomial.degreeLE ℂ (2 * n)) :
    p.toLaurent * T (-(n : ℤ)) ∈ trigPolySubmodule n :=
  toLaurent_mul_T_neg_mem_trigPolySubmodule_of_natDegree_le
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))

/-- Coefficients of `associatedPoly n f` above degree $2n$ vanish for $f \in \mathcal{T}_n^c$. -/
theorem coeff_associatedPoly_eq_zero_of_gt {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) {k : ℕ} (hk : 2 * n < k) :
    (associatedPoly n f).coeff k = 0 := by
  rw [coeff_associatedPoly]
  exact coeff_eq_zero_of_gt hf (by omega)

/-- For $f \in \mathcal{T}_n^c$, `associatedPoly n f` belongs to
`Polynomial.degreeLE ℂ (2 * n)`. -/
theorem associatedPoly_mem_degreeLE {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    associatedPoly n f ∈ Polynomial.degreeLE ℂ (2 * n) := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  exact coeff_associatedPoly_eq_zero_of_gt hf (WithBot.coe_lt_coe.mp hk)

/-- For $f \in \mathcal{T}_n^c$, the `natDegree` of `associatedPoly n f` is at most $2n$. -/
theorem natDegree_associatedPoly_le {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    (associatedPoly n f).natDegree ≤ 2 * n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_associatedPoly_eq_zero_of_gt hf hk

/-- For $f \in \mathcal{T}_n^c$, `associatedPoly n f = 0` iff `f = 0`. -/
@[simp, grind =]
theorem associatedPoly_eq_zero_iff {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    associatedPoly n f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← associatedPoly_mul_T_neg hf, h, map_zero, zero_mul]
  · rintro rfl
    exact associatedPoly_zero n

/-- When $f \in \mathcal{T}_n^c$ has nonzero top Laurent coefficient $f_n \neq 0$, its associated
polynomial has exact degree $2n$. -/
theorem natDegree_associatedPoly_eq_two_mul {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) (hn : f.coeff (n : ℤ) ≠ 0) :
    (associatedPoly n f).natDegree = 2 * n := by
  refine le_antisymm (natDegree_associatedPoly_le hf) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_associatedPoly]
  convert hn using 2
  omega

/-- When $f \in \mathcal{T}_n^c$ has $f_n \neq 0$, the leading coefficient of `associatedPoly n f`
is $f_n$. -/
theorem leadingCoeff_associatedPoly_of_coeff_ne_zero {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) (hn : f.coeff (n : ℤ) ≠ 0) :
    (associatedPoly n f).leadingCoeff = f.coeff (n : ℤ) := by
  rw [Polynomial.leadingCoeff, natDegree_associatedPoly_eq_two_mul hf hn, coeff_associatedPoly]
  congr 1
  omega

/-- On $\mathbb{C} \setminus \{0\}$, evaluating `associatedPoly n f` for $f \in \mathcal{T}_n^c$
yields $z^n f(z)$. -/
theorem eval_associatedPoly {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) {z : ℂ} (hz : z ≠ 0) :
    (associatedPoly n f).eval z = z ^ n * evalComplex f z := by
  rw [← evalComplex_toLaurent hz, toLaurent_associatedPoly hf, evalComplex_mul hz,
    evalComplex_T, zpow_natCast]

/-- On the unit circle $\|z\| = 1$, `associatedPoly n f` and `f` have equal norms for every
$f \in \mathcal{T}_n^c$. -/
theorem norm_eval_associatedPoly_of_norm_eq_one {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(associatedPoly n f).eval z‖ = ‖evalComplex f z‖ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  rw [eval_associatedPoly hf hz0, norm_mul, norm_pow, hz, one_pow, one_mul]

/-- At any $z \neq 0$, `associatedPoly n f` vanishes at $z$ iff `f` vanishes at $z$, for
$f \in \mathcal{T}_n^c$. -/
theorem eval_associatedPoly_eq_zero_iff {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) {z : ℂ} (hz : z ≠ 0) :
    (associatedPoly n f).eval z = 0 ↔ evalComplex f z = 0 := by
  rw [eval_associatedPoly hf hz, mul_eq_zero_iff_left (pow_ne_zero n hz)]

/-! ### Formal derivative interaction with `trigPolySubmodule` and `associatedPoly` -/

/-- For $n = 0$, every $f \in \mathcal{T}_0^c$ is constant, so `derivative f = 0`. -/
theorem derivative_eq_zero_of_mem_zero {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule 0) :
    derivative f = 0 := by
  rw [eq_sum_Icc_of_mem_trigPolySubmodule hf]
  simp [derivative_C]

/-- Differentiating $f \in \mathcal{T}_n^c$ lands in $\mathcal{T}_{n+1}^c$. -/
theorem derivative_mem_trigPolySubmodule_succ {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    derivative f ∈ trigPolySubmodule (n + 1) := by
  rw [mem_trigPolySubmodule_iff_Icc]
  rintro j (hj | hj)
  · rw [coeff_derivative, coeff_eq_zero_of_lt_neg hf (by omega), zero_mul]
  · rw [coeff_derivative, coeff_eq_zero_of_gt hf (by omega), zero_mul]

/-- Multiplying the formal derivative of $f \in \mathcal{T}_n^c$ by `T 1` preserves membership in
`trigPolySubmodule n`. -/
theorem T_one_mul_derivative_mem_trigPolySubmodule {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    T 1 * derivative f ∈ trigPolySubmodule n := by
  rw [mem_trigPolySubmodule_iff]
  intro j hj
  rw [coeff_T_mul, coeff_derivative_sub_one, mem_trigPolySubmodule_iff.mp hf j hj, zero_mul]

/-- Shifting `derivative f` by $n + 1$ yields the same associated polynomial as shifting
`T 1 * derivative f` by $n$. -/
theorem associatedPoly_succ_derivative {n : ℕ} (f : LaurentPolynomial ℂ) :
    associatedPoly (n + 1) (derivative f) = associatedPoly n (T 1 * derivative f) := by
  rw [associatedPoly_def, associatedPoly_def, ← mul_assoc, ← T_add, Nat.cast_add, Nat.cast_one]

/-- Although `derivative f` lies in $\mathcal{T}_{n+1}^c$ for $f \in \mathcal{T}_n^c$, its
$(n + 1)$-shifted associated polynomial has degree at most $2n$. -/
theorem natDegree_associatedPoly_succ_derivative_le {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    (associatedPoly (n + 1) (derivative f)).natDegree ≤ 2 * n := by
  rw [associatedPoly_succ_derivative]
  exact natDegree_associatedPoly_le (T_one_mul_derivative_mem_trigPolySubmodule hf)

/-- The top degree-$n$ coefficient of `T 1 * derivative f` equals `n * f.coeff n`. -/
theorem coeff_T_one_mul_derivative_top (n : ℕ) (f : LaurentPolynomial ℂ) :
    (T 1 * derivative f).coeff (n : ℤ) = f.coeff (n : ℤ) * (n : ℂ) := by
  rw [coeff_T_mul, coeff_derivative_sub_one, Int.cast_natCast]

/-- When $0 < n$ and $f \in \mathcal{T}_n^c$ has $f_n \neq 0$, `derivative f` is nonzero. -/
theorem derivative_ne_zero_of_coeff_top_ne_zero {n : ℕ} (hn : 0 < n) {f : LaurentPolynomial ℂ}
    (hc : f.coeff (n : ℤ) ≠ 0) :
    derivative f ≠ 0 := by
  intro hd
  have htop := coeff_T_one_mul_derivative_top n f
  rw [hd, mul_zero] at htop
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at htop
  exact mul_ne_zero hc (Nat.cast_ne_zero.mpr hn.ne') htop.symm

/-- When $0 < n$ and $f \in \mathcal{T}_n^c$ has $f_n \neq 0$, the associated polynomial
`associatedPoly n (T 1 * derivative f)` has degree $2n$ and leading coefficient $n f_n$. -/
theorem natDegree_associatedPoly_T_one_mul_derivative {n : ℕ} (hn : 0 < n)
    {f : LaurentPolynomial ℂ} (hf : f ∈ trigPolySubmodule n) (hc : f.coeff (n : ℤ) ≠ 0) :
    (associatedPoly n (T 1 * derivative f)).natDegree = 2 * n := by
  refine natDegree_associatedPoly_eq_two_mul (T_one_mul_derivative_mem_trigPolySubmodule hf) ?_
  rw [coeff_T_one_mul_derivative_top]
  exact mul_ne_zero hc (Nat.cast_ne_zero.mpr hn.ne')

/-- Leading coefficient of `associatedPoly n (T 1 * derivative f)` when $0 < n$ and
$f_n \neq 0$. -/
theorem leadingCoeff_associatedPoly_T_one_mul_derivative {n : ℕ} (hn : 0 < n)
    {f : LaurentPolynomial ℂ} (hf : f ∈ trigPolySubmodule n) (hc : f.coeff (n : ℤ) ≠ 0) :
    (associatedPoly n (T 1 * derivative f)).leadingCoeff = f.coeff (n : ℤ) * (n : ℂ) := by
  rw [leadingCoeff_associatedPoly_of_coeff_ne_zero (T_one_mul_derivative_mem_trigPolySubmodule hf),
    coeff_T_one_mul_derivative_top]
  rw [coeff_T_one_mul_derivative_top]
  exact mul_ne_zero hc (Nat.cast_ne_zero.mpr hn.ne')

/-- Algebraic logarithmic-derivative identity for $P_{2n} = \mathrm{associatedPoly}\,n\,f$ when
$f \in \mathcal{T}_n^c$: $X P_{2n}' - n P_{2n} = \mathrm{associatedPoly}\,n\,(T_1 f')$. -/
theorem derivative_associatedPoly {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) :
    Polynomial.X * (associatedPoly n f).derivative - Polynomial.C (n : ℂ) * associatedPoly n f =
      associatedPoly n (T 1 * derivative f) := by
  apply Polynomial.toLaurent_injective
  rw [map_sub, map_mul, Polynomial.toLaurent_X, ← derivative_toLaurent,
    Polynomial.toLaurent_C_mul_eq, toLaurent_associatedPoly hf,
    toLaurent_associatedPoly (T_one_mul_derivative_mem_trigPolySubmodule hf),
    derivative_mul, derivative_T, mul_add]
  have hn :
      T 1 * ((((n : ℤ) : LaurentPolynomial ℂ) * T ((n : ℤ) - 1)) * f) =
        C (n : ℂ) * (T (n : ℤ) * f) := by
    have hcast : ((n : ℤ) : LaurentPolynomial ℂ) = C (n : ℂ) := by simp
    rw [hcast]
    calc
      T 1 * (C (n : ℂ) * T ((n : ℤ) - 1) * f)
        = C (n : ℂ) * (f * T ((n : ℤ) - 1) * T 1) := by ring
      _ = C (n : ℂ) * (f * T (n : ℤ)) := by rw [mul_T_assoc, sub_add_cancel]
      _ = C (n : ℂ) * (T (n : ℤ) * f) := by rw [T_mul]
  rw [hn, add_sub_cancel_left, ← mul_assoc, T_mul 1 (T (n : ℤ)), mul_assoc]

/-- Pointwise evaluation of `derivative_associatedPoly` at $z \neq 0$:
$z P_{2n}'(z) - n P_{2n}(z) = z^{n+1} f'(z)$ for $f \in \mathcal{T}_n^c$. -/
theorem eval_derivative_associatedPoly {n : ℕ} {f : LaurentPolynomial ℂ}
    (hf : f ∈ trigPolySubmodule n) {z : ℂ} (hz : z ≠ 0) :
    z * (associatedPoly n f).derivative.eval z - (n : ℂ) * (associatedPoly n f).eval z =
      z ^ (n + 1) * evalComplex (derivative f) z := by
  have h := congrArg (Polynomial.eval z) (derivative_associatedPoly hf)
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    eval_associatedPoly (T_one_mul_derivative_mem_trigPolySubmodule hf) hz, evalComplex_mul hz,
    evalComplex_T, zpow_one, ← mul_assoc, ← pow_succ] using h

end Papers.arxiv_1904_11887
