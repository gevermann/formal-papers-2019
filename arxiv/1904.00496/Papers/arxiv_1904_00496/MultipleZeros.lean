module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the Plane
   with Polynomial Interactions", arXiv:1904.00496 (arXiv:1904.00496v1),
   https://arxiv.org/abs/1904.00496v1, DOI: https://doi.org/10.1063/1.5082249. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# Time-Dependent Monic Polynomials with Multiple Zeros (`arXiv:1904.00496v1`)

Formalization of the monic polynomial carrier, descending coefficients, Vieta formulas, and
fundamental time-differentiation identity in Sections 1 and 2 of Francesco Calogero and Farrin
Payandeh, *Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the
Plane with Polynomial Interactions* (`arXiv:1904.00496v1`, DOI `10.1063/1.5082249`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.totalMultiplicity`, `Papers.arxiv_1904_00496.monicPolyWithZeros`,
  `Papers.arxiv_1904_00496.polyCoeff`: multiplicity sum, monic polynomial with prescribed root
  multiplicities, and descending coefficients $y_m$.
- `Papers.arxiv_1904_00496.monicPolyWithZeros_eq_sum`,
  `Papers.arxiv_1904_00496.monicPolyWithZeros_eval_eq_sum`,
  `Papers.arxiv_1904_00496.monicPolyWithZeros_simple_eval_eq_sum`: descending-power expansions.
- `Papers.arxiv_1904_00496.polyCoeff_one`,
  `Papers.arxiv_1904_00496.polyCoeff_totalMultiplicity`,
  `Papers.arxiv_1904_00496.polyCoeff_simple_eq_vieta`: explicit coefficient and Vieta identities.
- `Papers.arxiv_1904_00496.timeDerivPoly`,
  `Papers.arxiv_1904_00496.hasDerivAt_eval_monicPolyWithZeros_prod`,
  `Papers.arxiv_1904_00496.differentiableAt_polyCoeff`,
  `Papers.arxiv_1904_00496.timeDerivPoly_eq_neg_sum`: time-differentiation polynomial identity.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Sections 1 and 2):
- Eq. (1) (`1pNzt`, `main.tex:126`): `monicPolyWithZeros_simple_eval_eq_sum`
- Eq. (2) (`1ymxn`, `main.tex:141`): `polyCoeff_simple_eq_vieta` (with upper product limit $m$
  rather than $M$)
- Eqs. (5a)–(5b) (`2PMzta`, `2M`, `main.tex:274–285`): `monicPolyWithZeros`,
  `monicPolyWithZeros_eq_sum`, `monicPolyWithZeros_eval_eq_sum`
- Eq. (5b) (`2M`, `main.tex:282`): `totalMultiplicity`, `monicPolyWithZeros_natDegree`
- Unnumbered coefficient formulas, Eq. (6) (Section 2, `main.tex:290–294`): `polyCoeff_one`,
  `polyCoeff_totalMultiplicity`
- Eq. (7) (`2Pmtzt`, `main.tex:342`): `timeDerivPoly`, `timeDerivPoly_eq_neg_sum`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1904_00496

/-! ### Monic polynomials with multiple zeros and descending coefficients -/

/-- Total multiplicity $M = \sum_{n=1}^{N} \mu_n$ of a monic polynomial with $N$ zeros
having multiplicities $\mu_n$. -/
def totalMultiplicity {N : ℕ} (μ : Fin N → ℕ) : ℕ :=
  ∑ n, μ n

theorem totalMultiplicity_def {N : ℕ} (μ : Fin N → ℕ) :
    totalMultiplicity μ = ∑ n, μ n := by
  rfl

@[simp]
theorem totalMultiplicity_zero (μ : Fin 0 → ℕ) : totalMultiplicity μ = 0 := by
  simp [totalMultiplicity_def]

@[simp]
theorem totalMultiplicity_const {N : ℕ} (k : ℕ) :
    totalMultiplicity (fun _ : Fin N ↦ k) = N * k := by
  simp [totalMultiplicity_def]

/-- When all $N$ zeros are simple ($\mu_n = 1$), the total multiplicity equals $N$. -/
theorem totalMultiplicity_one {N : ℕ} :
    totalMultiplicity (fun _ : Fin N ↦ 1) = N := by
  simp

@[simp]
theorem totalMultiplicity_fin_two (μ : Fin 2 → ℕ) :
    totalMultiplicity μ = μ 0 + μ 1 := by
  simp [totalMultiplicity_def, Fin.sum_univ_two]

/-- Every individual zero multiplicity $\mu_n$ is bounded above by `totalMultiplicity μ`. -/
theorem le_totalMultiplicity {N : ℕ} (μ : Fin N → ℕ) (n : Fin N) :
    μ n ≤ totalMultiplicity μ :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ n)

/-- The monic complex polynomial $P_M(z) = \prod_{n=1}^{N} (z - x_n)^{\mu_n}$ with zeros
$x_n$ of multiplicities $\mu_n$. -/
noncomputable def monicPolyWithZeros {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) : Polynomial ℂ :=
  ∏ n, (Polynomial.X - Polynomial.C (x n)) ^ μ n

theorem monicPolyWithZeros_def {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) :
    monicPolyWithZeros μ x = ∏ n, (Polynomial.X - Polynomial.C (x n)) ^ μ n := by
  rfl

/-- The polynomial `monicPolyWithZeros μ x` is monic. -/
theorem monicPolyWithZeros_monic {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) :
    (monicPolyWithZeros μ x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun n _ ↦ (Polynomial.monic_X_sub_C (x n)).pow (μ n)

/-- Being monic, `monicPolyWithZeros μ x` is nonzero. -/
theorem monicPolyWithZeros_ne_zero {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) :
    monicPolyWithZeros μ x ≠ 0 :=
  (monicPolyWithZeros_monic μ x).ne_zero

/-- The degree of `monicPolyWithZeros μ x` equals `totalMultiplicity μ`. -/
@[simp]
theorem monicPolyWithZeros_natDegree {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) :
    (monicPolyWithZeros μ x).natDegree = totalMultiplicity μ := by
  rw [monicPolyWithZeros_def, totalMultiplicity_def,
    Polynomial.natDegree_prod_of_monic _ _ fun n _ ↦ (Polynomial.monic_X_sub_C (x n)).pow (μ n)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Evaluation of `monicPolyWithZeros μ x` at $z \in \mathbb{C}$ equals
$\prod_n (z - x_n)^{\mu_n}$. -/
@[simp]
theorem monicPolyWithZeros_eval {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) (z : ℂ) :
    (monicPolyWithZeros μ x).eval z = ∏ n, (z - x n) ^ μ n := by
  simp [monicPolyWithZeros_def, Polynomial.eval_prod]

/-- Specialization of `monicPolyWithZeros` to $N = 2$ zeros $(x_1, x_2)$ with multiplicities
$(\mu_1, \mu_2)$. -/
theorem monicPolyWithZeros_fin_two (μ₁ μ₂ : ℕ) (x₁ x₂ : ℂ) :
    monicPolyWithZeros ![μ₁, μ₂] ![x₁, x₂] =
      (Polynomial.X - Polynomial.C x₁) ^ μ₁ * (Polynomial.X - Polynomial.C x₂) ^ μ₂ := by
  simp [monicPolyWithZeros_def, Fin.prod_univ_two]

/-- The $m$-th descending coefficient $y_m$ in $P_M(z) = z^M + \sum_{m=1}^{M} y_m z^{M-m}$,
defined as the coefficient of $z^{M-m}$ in `monicPolyWithZeros μ x`. -/
noncomputable def polyCoeff {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) (m : ℕ) : ℂ :=
  (monicPolyWithZeros μ x).coeff (totalMultiplicity μ - m)

theorem polyCoeff_def {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) (m : ℕ) :
    polyCoeff μ x m = (monicPolyWithZeros μ x).coeff (totalMultiplicity μ - m) := by
  rfl

/-- The leading descending coefficient $y_0$ equals $1$. -/
@[simp]
theorem polyCoeff_zero {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) :
    polyCoeff μ x 0 = 1 := by
  rw [polyCoeff_def, Nat.sub_zero, ← monicPolyWithZeros_natDegree μ x]
  exact (monicPolyWithZeros_monic μ x).leadingCoeff

private noncomputable def rootMultiset {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) : Multiset ℂ :=
  ∑ n : Fin N, Multiset.replicate (μ n) (x n)

private lemma card_rootMultiset {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) :
    Multiset.card (rootMultiset μ x) = totalMultiplicity μ := by
  simp [rootMultiset, totalMultiplicity_def]

private lemma prod_finset_sum_replicate_map {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ)
    (s : Finset (Fin N)) :
    ((∑ n ∈ s, Multiset.replicate (μ n) (x n)).map fun r ↦ Polynomial.X - Polynomial.C r).prod =
      ∏ n ∈ s, (Polynomial.X - Polynomial.C (x n)) ^ μ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Multiset.map_replicate,
      Multiset.prod_replicate, Finset.prod_insert ha]

private lemma sum_finset_sum_replicate {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ)
    (s : Finset (Fin N)) :
    (∑ n ∈ s, Multiset.replicate (μ n) (x n)).sum = ∑ n ∈ s, (μ n : ℂ) * x n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Multiset.sum_add, ih, Multiset.sum_replicate, nsmul_eq_mul,
      Finset.sum_insert ha]

/-- When the total multiplicity is at least $1$, the first descending coefficient satisfies
$y_1 = -\sum_{n=1}^{N} \mu_n x_n$. -/
theorem polyCoeff_one {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ)
    (hM : 1 ≤ totalMultiplicity μ) :
    polyCoeff μ x 1 = - ∑ n, (μ n : ℂ) * x n := by
  rw [polyCoeff_def, monicPolyWithZeros_def, ← prod_finset_sum_replicate_map μ x Finset.univ]
  have hcard : Multiset.card (rootMultiset μ x) = totalMultiplicity μ := card_rootMultiset μ x
  rw [← hcard]
  have hpos : 0 < Multiset.card (rootMultiset μ x) := by
    rw [hcard]
    exact hM
  change (Multiset.map (fun r ↦ Polynomial.X - Polynomial.C r) (rootMultiset μ x)).prod.coeff
      ((rootMultiset μ x).card - 1) = - ∑ n, (μ n : ℂ) * x n
  rw [Polynomial.multiset_prod_X_sub_C_coeff_card_pred _ hpos, rootMultiset,
    sum_finset_sum_replicate]

/-- The constant descending coefficient satisfies
$y_M = (-1)^M \prod_{n=1}^{N} x_n^{\mu_n}$. -/
theorem polyCoeff_totalMultiplicity {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) :
    polyCoeff μ x (totalMultiplicity μ) = (-1) ^ totalMultiplicity μ * ∏ n, x n ^ μ n := by
  rw [polyCoeff_def, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, monicPolyWithZeros_eval,
    totalMultiplicity_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [zero_sub, neg_eq_neg_one_mul, mul_pow]

/-- Expansion of `monicPolyWithZeros μ x` in descending powers of $X$:
$P_M(X) = X^M + \sum_{m=1}^{M} y_m X^{M-m}$. -/
theorem monicPolyWithZeros_eq_sum {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) :
    monicPolyWithZeros μ x =
      Polynomial.X ^ totalMultiplicity μ +
        ∑ m ∈ Finset.Icc 1 (totalMultiplicity μ),
          Polynomial.C (polyCoeff μ x m) * Polynomial.X ^ (totalMultiplicity μ - m) := by
  set M := totalMultiplicity μ
  conv_lhs => rw [(monicPolyWithZeros μ x).as_sum_range_C_mul_X_pow]
  rw [monicPolyWithZeros_natDegree, Finset.sum_range_succ, add_comm]
  have hlead : Polynomial.C ((monicPolyWithZeros μ x).coeff M) * Polynomial.X ^ M =
      Polynomial.X ^ M := by
    have hcoeff : (monicPolyWithZeros μ x).coeff M = 1 := by
      simpa [polyCoeff_def, M] using polyCoeff_zero μ x
    rw [hcoeff, map_one, one_mul]
  rw [hlead]
  congr 1
  refine Finset.sum_nbij' (fun k ↦ M - k) (fun m ↦ M - m) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : M - (M - k) = k := by omega
    rw [polyCoeff_def, hsub]

/-- Evaluated descending-power expansion of `monicPolyWithZeros μ x`:
$P_M(z) = z^M + \sum_{m=1}^{M} y_m z^{M-m}$. -/
theorem monicPolyWithZeros_eval_eq_sum {N : ℕ} (μ : Fin N → ℕ) (x : Fin N → ℂ) (z : ℂ) :
    (monicPolyWithZeros μ x).eval z =
      z ^ totalMultiplicity μ +
        ∑ m ∈ Finset.Icc 1 (totalMultiplicity μ),
          polyCoeff μ x m * z ^ (totalMultiplicity μ - m) := by
  conv_lhs => rw [monicPolyWithZeros_eq_sum μ x]
  simp [Polynomial.eval_finsetSum]

/-- For simple zeros ($\mu_n = 1$), the polynomial $p_N(z) = \prod_{n=1}^{N} (z - x_n)$ expands
as $z^N + \sum_{m=1}^{N} y_m z^{N-m}$. -/
theorem monicPolyWithZeros_simple_eval_eq_sum {N : ℕ} (x : Fin N → ℂ) (z : ℂ) :
    (monicPolyWithZeros (fun _ : Fin N ↦ 1) x).eval z =
      z ^ N +
        ∑ m ∈ Finset.Icc 1 N, polyCoeff (fun _ : Fin N ↦ 1) x m * z ^ (N - m) := by
  simpa [totalMultiplicity_one] using
    monicPolyWithZeros_eval_eq_sum (fun _ : Fin N ↦ 1) x z

/-- Vieta's formula for the descending coefficients of a monic polynomial with simple zeros:
for $m \le N$, $y_m = (-1)^m \sum_{\lvert s \rvert = m} \prod_{i \in s} x_i$. -/
theorem polyCoeff_simple_eq_vieta {N : ℕ} (x : Fin N → ℂ) {m : ℕ} (hm : m ≤ N) :
    polyCoeff (fun _ : Fin N ↦ 1) x m =
      (-1) ^ m * ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∏ i ∈ s, x i := by
  rw [polyCoeff_def, totalMultiplicity_one, monicPolyWithZeros_def]
  have hprod :
      (∏ n : Fin N, (Polynomial.X - Polynomial.C (x n)) ^ 1) =
        ∏ n : Fin N, (Polynomial.X + Polynomial.C (-x n)) := by
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [pow_one, map_neg, sub_eq_add_neg]
  rw [hprod]
  have hle : N - m ≤ (Finset.univ : Finset (Fin N)).card := by
    simp
  rw [Finset.prod_X_add_C_coeff Finset.univ (fun i ↦ -x i) hle]
  have hsub : (Finset.univ : Finset (Fin N)).card - (N - m) = m := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_powersetCard] at hs
  rw [← hs.2, Finset.prod_neg]

/-! ### Time-differentiation identity -/

/-- The polynomial $P_{M,t}(z; t) = \sum_{m=1}^{M} \dot{y}_m z^{M-m}$ formed from the
time-derivatives $\dot{y}_m$ of the coefficients of a degree-$M$ monic polynomial. -/
noncomputable def timeDerivPoly (M : ℕ) (dy : ℕ → ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.Icc 1 M, Polynomial.C (dy m) * Polynomial.X ^ (M - m)

theorem timeDerivPoly_def (M : ℕ) (dy : ℕ → ℂ) :
    timeDerivPoly M dy = ∑ m ∈ Finset.Icc 1 M, Polynomial.C (dy m) * Polynomial.X ^ (M - m) := by
  rfl

@[simp]
theorem timeDerivPoly_eval (M : ℕ) (dy : ℕ → ℂ) (z : ℂ) :
    (timeDerivPoly M dy).eval z = ∑ m ∈ Finset.Icc 1 M, dy m * z ^ (M - m) := by
  simp [timeDerivPoly_def, Polynomial.eval_finsetSum]

@[simp]
theorem timeDerivPoly_zero (dy : ℕ → ℂ) : timeDerivPoly 0 dy = 0 := by
  simp [timeDerivPoly_def]

/-- Differentiating $t \mapsto P_M(z; t) = \prod_{n=1}^{N} (z - x_n(t))^{\mu_n}$ with respect
to time $t$ at fixed $z \in \mathbb{C}$. -/
theorem hasDerivAt_eval_monicPolyWithZeros_prod {N : ℕ} (μ : Fin N → ℕ)
    {x : Fin N → ℝ → ℂ} {dx : Fin N → ℂ} {t : ℝ} (z : ℂ)
    (hx : ∀ n, HasDerivAt (x n) (dx n) t) :
    HasDerivAt (fun s ↦ (monicPolyWithZeros μ (fun n ↦ x n s)).eval z)
      (- ∑ n : Fin N, (μ n : ℂ) * dx n * (z - x n t) ^ (μ n - 1) *
        ∏ l ∈ Finset.univ.erase n, (z - x l t) ^ μ l) t := by
  have hfun : (fun s ↦ (monicPolyWithZeros μ (fun n ↦ x n s)).eval z) =
      fun s ↦ ∏ n : Fin N, (z - x n s) ^ μ n := by
    ext s
    exact monicPolyWithZeros_eval μ (fun n ↦ x n s) z
  rw [hfun]
  have hfac : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun s ↦ (z - x n s) ^ μ n)
        (- ((μ n : ℂ) * dx n * (z - x n t) ^ (μ n - 1))) t := by
    intro n _
    have hpow := ((hx n).const_sub z).pow (μ n)
    convert hpow using 1
    ring
  have hprod := HasDerivAt.fun_finsetProd hfac
  convert hprod using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_eq_mul]
  ring

private lemma differentiableAt_coeff_mul {p q : ℝ → Polynomial ℂ} {t : ℝ}
    (hp : ∀ k, DifferentiableAt ℝ (fun s ↦ (p s).coeff k) t)
    (hq : ∀ k, DifferentiableAt ℝ (fun s ↦ (q s).coeff k) t) (k : ℕ) :
    DifferentiableAt ℝ (fun s ↦ (p s * q s).coeff k) t := by
  have hfun : (fun s ↦ (p s * q s).coeff k) =
      fun s ↦ ∑ ij ∈ Finset.antidiagonal k, (p s).coeff ij.1 * (q s).coeff ij.2 := by
    ext s
    exact Polynomial.coeff_mul (p s) (q s) k
  rw [hfun]
  exact DifferentiableAt.fun_sum fun ij _ ↦ (hp ij.1).mul (hq ij.2)

private lemma differentiableAt_coeff_X_sub_C {f : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (k : ℕ) :
    DifferentiableAt ℝ (fun s ↦ (Polynomial.X - Polynomial.C (f s)).coeff k) t := by
  have hfun : (fun s ↦ (Polynomial.X - Polynomial.C (f s)).coeff k) =
      fun s ↦ (Polynomial.X : Polynomial ℂ).coeff k - (Polynomial.C (f s)).coeff k := by
    ext s
    exact Polynomial.coeff_sub Polynomial.X (Polynomial.C (f s)) k
  rw [hfun]
  refine (differentiableAt_const _).sub ?_
  cases k with
  | zero =>
    simpa [Polynomial.coeff_C_zero] using hf
  | succ k =>
    have hzero : (fun s ↦ (Polynomial.C (f s)).coeff (k + 1)) = fun _ ↦ 0 := by
      ext s
      exact Polynomial.coeff_C_succ
    rw [hzero]
    exact differentiableAt_const 0

private lemma differentiableAt_coeff_pow {p : ℝ → Polynomial ℂ} {t : ℝ}
    (hp : ∀ k, DifferentiableAt ℝ (fun s ↦ (p s).coeff k) t) (r : ℕ) :
    ∀ k, DifferentiableAt ℝ (fun s ↦ (p s ^ r).coeff k) t := by
  induction r with
  | zero =>
    intro k
    simpa only [pow_zero] using differentiableAt_const ((1 : Polynomial ℂ).coeff k)
  | succ r ih =>
    intro k
    simpa only [pow_succ] using differentiableAt_coeff_mul ih hp k

private lemma differentiableAt_coeff_prod {N : ℕ} (μ : Fin N → ℕ)
    {x : Fin N → ℝ → ℂ} {t : ℝ} (hx : ∀ n, DifferentiableAt ℝ (x n) t)
    (u : Finset (Fin N)) :
    ∀ k, DifferentiableAt ℝ
      (fun s ↦ (∏ n ∈ u, (Polynomial.X - Polynomial.C (x n s)) ^ μ n).coeff k) t := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    intro k
    simpa only [Finset.prod_empty] using differentiableAt_const ((1 : Polynomial ℂ).coeff k)
  | insert a s ha ih =>
    intro k
    have hfun :
        (fun τ ↦ (∏ n ∈ insert a s, (Polynomial.X - Polynomial.C (x n τ)) ^ μ n).coeff k) =
          fun τ ↦ ((Polynomial.X - Polynomial.C (x a τ)) ^ μ a *
            ∏ n ∈ s, (Polynomial.X - Polynomial.C (x n τ)) ^ μ n).coeff k := by
      ext τ
      rw [Finset.prod_insert ha]
    rw [hfun]
    exact differentiableAt_coeff_mul
      (differentiableAt_coeff_pow (differentiableAt_coeff_X_sub_C (hx a)) (μ a)) ih k

/-- Each descending coefficient $s \mapsto y_m(s)$ is differentiable at $t$ whenever all zeros
$x_n$ have derivatives at $t$. -/
theorem differentiableAt_polyCoeff {N : ℕ} (μ : Fin N → ℕ)
    {x : Fin N → ℝ → ℂ} {dx : Fin N → ℂ} {t : ℝ}
    (hx : ∀ n, HasDerivAt (x n) (dx n) t) (m : ℕ) :
    DifferentiableAt ℝ (fun s ↦ polyCoeff μ (fun n ↦ x n s) m) t :=
  differentiableAt_coeff_prod μ (fun n ↦ (hx n).differentiableAt) Finset.univ
    (totalMultiplicity μ - m)

/-- Fundamental time-differentiation polynomial identity:
$P_{M,t}(X; t) = -\sum_{n=1}^{N} \mu_n \dot{x}_n(t) (X - x_n(t))^{\mu_n - 1}
  \prod_{\ell \neq n} (X - x_\ell(t))^{\mu_\ell}$. -/
theorem timeDerivPoly_eq_neg_sum {N : ℕ} (μ : Fin N → ℕ)
    {x : Fin N → ℝ → ℂ} {dx : Fin N → ℂ} {dy : ℕ → ℂ} {t : ℝ}
    (hx : ∀ n, HasDerivAt (x n) (dx n) t)
    (hdy : ∀ m ∈ Finset.Icc 1 (totalMultiplicity μ),
      HasDerivAt (fun s ↦ polyCoeff μ (fun n ↦ x n s) m) (dy m) t) :
    timeDerivPoly (totalMultiplicity μ) dy =
      - ∑ n : Fin N, Polynomial.C ((μ n : ℂ) * dx n) *
        (Polynomial.X - Polynomial.C (x n t)) ^ (μ n - 1) *
        ∏ l ∈ Finset.univ.erase n, (Polynomial.X - Polynomial.C (x l t)) ^ μ l := by
  refine Polynomial.funext fun z ↦ ?_
  have h_sum_deriv :
      HasDerivAt (fun s ↦ (monicPolyWithZeros μ (fun n ↦ x n s)).eval z)
        ((timeDerivPoly (totalMultiplicity μ) dy).eval z) t := by
    have hfun : (fun s ↦ (monicPolyWithZeros μ (fun n ↦ x n s)).eval z) =
        fun s ↦ z ^ totalMultiplicity μ +
          ∑ m ∈ Finset.Icc 1 (totalMultiplicity μ),
            polyCoeff μ (fun n ↦ x n s) m * z ^ (totalMultiplicity μ - m) := by
      ext s
      exact monicPolyWithZeros_eval_eq_sum μ (fun n ↦ x n s) z
    rw [hfun, timeDerivPoly_eval]
    have hterms : ∀ m ∈ Finset.Icc 1 (totalMultiplicity μ),
        HasDerivAt (fun s ↦ polyCoeff μ (fun n ↦ x n s) m * z ^ (totalMultiplicity μ - m))
          (dy m * z ^ (totalMultiplicity μ - m)) t :=
      fun m hm ↦ (hdy m hm).mul_const _
    simpa using (HasDerivAt.fun_sum hterms).const_add (z ^ totalMultiplicity μ)
  have h_prod_deriv := hasDerivAt_eval_monicPolyWithZeros_prod μ z hx
  rw [h_sum_deriv.unique h_prod_deriv]
  simp [Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_prod]

end Papers.arxiv_1904_00496

end

