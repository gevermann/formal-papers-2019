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

public import Papers.arxiv_1904_00496.MultipleZeros
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear Coefficient-Derivative Constraints and Root Velocities (`arXiv:1904.00496v1`)

Higher $z$-derivative evaluations of $P_{M,t}(z; t)$, the $M - N$ linear constraints among
$\dot{y}_m(t)$, explicit root-velocity identities for arbitrary multiplicities and for $N = 2$,
and a concrete non-degenerate $(3, 1)$ intended-domain witness from Sections 1, 2, and the opening
of Section 3 of `arXiv:1904.00496v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.eval_iterate_derivative_timeDerivPoly`: $k$-th formal $z$-derivative
  of `timeDerivPoly`.
- `Papers.arxiv_1904_00496.linear_constraint_of_hasDerivAt`: vanishing constraints for
  $0 \le k < \mu_n - 1$.
- `Papers.arxiv_1904_00496.deriv_zero_relation_of_hasDerivAt`,
  `Papers.arxiv_1904_00496.deriv_zero_eq_of_hasDerivAt`,
  `Papers.arxiv_1904_00496.deriv_zero_simple_eq_of_hasDerivAt`: general and simple-root velocity
  formulas.
- `Papers.arxiv_1904_00496.sum_multiplicity_sub_one`: constraint count
  $\sum_n (\mu_n - 1) = M - N$.
- `Papers.arxiv_1904_00496.deriv_zero_two_fst_of_hasDerivAt`,
  `Papers.arxiv_1904_00496.deriv_zero_two_snd_of_hasDerivAt`: $N = 2$ root-velocity formulas.
- `Papers.arxiv_1904_00496.multipleZeros_witness_three_one`: concrete non-degenerate witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Sections 1–3):
- Eq. (3) (`1xndot`, `main.tex:188`): `deriv_zero_simple_eq_of_hasDerivAt`
- Eq. (8a) (`2Eqydot0`, `main.tex:367`): `linear_constraint_of_hasDerivAt`
- Eq. (8b) (`2Eqxndot`, `main.tex:374`): `deriv_zero_relation_of_hasDerivAt`
- Eq. (9) (`2xxndot`, `main.tex:388`): `deriv_zero_eq_of_hasDerivAt`
- Constraint-count identity, Eq. (10) (Section 2, `main.tex:402–404`): `sum_multiplicity_sub_one`
  (with index $\mu_n - 1$ rather than $\mu_m - 1$)
- Eqs. (11a)–(11b) (`22x1dot`, `22x2dot`, `main.tex:449–459`): `deriv_zero_two_fst_of_hasDerivAt`,
  `deriv_zero_two_snd_of_hasDerivAt`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1904_00496

/-! ### Higher $z$-derivatives, linear constraints, and root velocity identities -/

/-- Evaluation of the $k$-th formal derivative of `timeDerivPoly M dy` at $z \in \mathbb{C}$. -/
theorem eval_iterate_derivative_timeDerivPoly (M k : ℕ) (dy : ℕ → ℂ) (z : ℂ) :
    ((Polynomial.derivative^[k]) (timeDerivPoly M dy)).eval z =
      ∑ m ∈ Finset.Icc 1 (M - k),
        dy m * ((Nat.factorial (M - m) : ℂ) / (Nat.factorial (M - m - k) : ℂ)) *
          z ^ (M - m - k) := by
  rw [timeDerivPoly_def, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  have hsub : Finset.Icc 1 (M - k) ⊆ Finset.Icc 1 M :=
    Finset.Icc_subset_Icc_right (Nat.sub_le M k)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hkm : k ≤ M - m := by omega
    have hfac : (Nat.descFactorial (M - m) k : ℂ) =
        (Nat.factorial (M - m) : ℂ) / (Nat.factorial (M - m - k) : ℂ) := by
      have hne : (Nat.factorial (M - m - k) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff hne]
      have hnat : (M - m).descFactorial k * (M - m - k).factorial = (M - m).factorial := by
        rw [mul_comm, Nat.factorial_mul_descFactorial hkm]
      exact_mod_cast hnat
    rw [hfac, mul_assoc]
  · intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    have hlt : M - m < k := by omega
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp

private lemma eval_iterate_derivative_eq_zero_of_pow_dvd {p : Polynomial ℂ} {c : ℂ} {r k : ℕ}
    (hkr : k < r) (hdvd : (Polynomial.X - Polynomial.C c) ^ r ∣ p) :
    ((Polynomial.derivative^[k]) p).eval c = 0 := by
  obtain ⟨q, hq⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k hdvd
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]

private lemma eval_iterate_derivative_X_sub_C_pow_mul (c : ℂ) (r : ℕ) (q : Polynomial ℂ) :
    ((Polynomial.derivative^[r]) ((Polynomial.X - Polynomial.C c) ^ r * q)).eval c =
      (Nat.factorial r : ℂ) * q.eval c := by
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos r))]
  · simp [Polynomial.iterate_derivative_X_sub_pow_self]
  · intro i hi hi0
    rw [Finset.mem_range] at hi
    rw [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.iterate_derivative_X_sub_pow,
      Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega)]
    simp

/-- Linear constraints among the time-derivatives $\dot{y}_m(t)$: for every zero $x_n$ and
every $0 \le k < \mu_n - 1$, the $k$-th $z$-derivative of $P_{M,t}(z; t)$ vanishes at
$z = x_n(t)$. -/
theorem linear_constraint_of_hasDerivAt {N : ℕ} (μ : Fin N → ℕ)
    {x : Fin N → ℝ → ℂ} {dx : Fin N → ℂ} {dy : ℕ → ℂ} {t : ℝ}
    (n : Fin N) {k : ℕ} (hk : k < μ n - 1)
    (hx : ∀ j, HasDerivAt (x j) (dx j) t)
    (hdy : ∀ m ∈ Finset.Icc 1 (totalMultiplicity μ),
      HasDerivAt (fun s ↦ polyCoeff μ (fun j ↦ x j s) m) (dy m) t) :
    ∑ m ∈ Finset.Icc 1 (totalMultiplicity μ - k),
      dy m * ((Nat.factorial (totalMultiplicity μ - m) : ℂ) /
        (Nat.factorial (totalMultiplicity μ - m - k) : ℂ)) *
        (x n t) ^ (totalMultiplicity μ - m - k) = 0 := by
  rw [← eval_iterate_derivative_timeDerivPoly, timeDerivPoly_eq_neg_sum μ hx hdy,
    Polynomial.iterate_derivative_neg, Polynomial.iterate_derivative_sum,
    Polynomial.eval_neg, Polynomial.eval_finsetSum, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjn : j = n
  · subst hjn
    refine eval_iterate_derivative_eq_zero_of_pow_dvd hk ?_
    exact ⟨Polynomial.C ((μ j : ℂ) * dx j) *
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l t)) ^ μ l, by ring⟩
  · have hmem : n ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjn, Finset.mem_univ n⟩
    have hdvd_prod : (Polynomial.X - Polynomial.C (x n t)) ^ μ n ∣
        ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l t)) ^ μ l :=
      Finset.dvd_prod_of_mem _ hmem
    refine eval_iterate_derivative_eq_zero_of_pow_dvd (r := μ n) (by omega) ?_
    exact dvd_mul_of_dvd_right hdvd_prod _

/-- Implicit relation for $\dot{x}_n(t)$ obtained by taking the $(\mu_n - 1)$-th $z$-derivative
of $P_{M,t}(z; t)$ at $z = x_n(t)$. -/
theorem deriv_zero_relation_of_hasDerivAt {N : ℕ} (μ : Fin N → ℕ)
    {x : Fin N → ℝ → ℂ} {dx : Fin N → ℂ} {dy : ℕ → ℂ} {t : ℝ}
    (n : Fin N) (hμn : 0 < μ n)
    (hx : ∀ j, HasDerivAt (x j) (dx j) t)
    (hdy : ∀ m ∈ Finset.Icc 1 (totalMultiplicity μ),
      HasDerivAt (fun s ↦ polyCoeff μ (fun j ↦ x j s) m) (dy m) t) :
    ∑ m ∈ Finset.Icc 1 (totalMultiplicity μ - μ n + 1),
      dy m * ((Nat.factorial (totalMultiplicity μ - m) : ℂ) /
        (Nat.factorial (totalMultiplicity μ - m - (μ n - 1)) : ℂ)) *
        (x n t) ^ (totalMultiplicity μ - m - (μ n - 1)) =
      - ((Nat.factorial (μ n) : ℂ) * dx n *
        ∏ l ∈ Finset.univ.erase n, (x n t - x l t) ^ μ l) := by
  have hle : μ n ≤ totalMultiplicity μ := le_totalMultiplicity μ n
  have hupper : totalMultiplicity μ - μ n + 1 = totalMultiplicity μ - (μ n - 1) := by omega
  rw [hupper, ← eval_iterate_derivative_timeDerivPoly, timeDerivPoly_eq_neg_sum μ hx hdy,
    Polynomial.iterate_derivative_neg, Polynomial.iterate_derivative_sum,
    Polynomial.eval_neg, Polynomial.eval_finsetSum]
  congr 1
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ n)]
  · rw [mul_assoc, Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      eval_iterate_derivative_X_sub_C_pow_mul]
    simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hfac : (μ n : ℂ) * (Nat.factorial (μ n - 1) : ℂ) = (Nat.factorial (μ n) : ℂ) := by
      exact_mod_cast Nat.mul_factorial_pred (Nat.ne_of_gt hμn)
    calc
      (μ n : ℂ) * dx n *
          ((Nat.factorial (μ n - 1) : ℂ) * ∏ l ∈ Finset.univ.erase n, (x n t - x l t) ^ μ l) =
        ((μ n : ℂ) * (Nat.factorial (μ n - 1) : ℂ)) * dx n *
          ∏ l ∈ Finset.univ.erase n, (x n t - x l t) ^ μ l := by ring
      _ = (Nat.factorial (μ n) : ℂ) * dx n *
          ∏ l ∈ Finset.univ.erase n, (x n t - x l t) ^ μ l := by rw [hfac]
  · intro j _ hjn
    have hmem : n ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjn, Finset.mem_univ n⟩
    have hdvd_prod : (Polynomial.X - Polynomial.C (x n t)) ^ μ n ∣
        ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l t)) ^ μ l :=
      Finset.dvd_prod_of_mem _ hmem
    refine eval_iterate_derivative_eq_zero_of_pow_dvd (r := μ n) (by omega) ?_
    exact dvd_mul_of_dvd_right hdvd_prod _

/-- Explicit expression for the time-derivative $\dot{x}_n(t)$ of a multiple zero in terms of
the coefficient derivatives $\dot{y}_m(t)$, assuming $x_n(t) \ne x_\ell(t)$ for all
$\ell \ne n$. -/
theorem deriv_zero_eq_of_hasDerivAt {N : ℕ} (μ : Fin N → ℕ)
    {x : Fin N → ℝ → ℂ} {dx : Fin N → ℂ} {dy : ℕ → ℂ} {t : ℝ}
    (n : Fin N) (hμn : 0 < μ n)
    (hx : ∀ j, HasDerivAt (x j) (dx j) t)
    (hdy : ∀ m ∈ Finset.Icc 1 (totalMultiplicity μ),
      HasDerivAt (fun s ↦ polyCoeff μ (fun j ↦ x j s) m) (dy m) t)
    (hsep : ∀ l, l ≠ n → x n t ≠ x l t) :
    dx n =
      - ((Nat.factorial (μ n) : ℂ) * ∏ l ∈ Finset.univ.erase n, (x n t - x l t) ^ μ l)⁻¹ *
        ∑ m ∈ Finset.Icc 1 (totalMultiplicity μ - μ n + 1),
          dy m * ((Nat.factorial (totalMultiplicity μ - m) : ℂ) /
            (Nat.factorial (totalMultiplicity μ - m - (μ n - 1)) : ℂ)) *
            (x n t) ^ (totalMultiplicity μ - m - (μ n - 1)) := by
  have hrel := deriv_zero_relation_of_hasDerivAt μ n hμn hx hdy
  have hfac_ne : (Nat.factorial (μ n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_ne : (∏ l ∈ Finset.univ.erase n, (x n t - x l t) ^ μ l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact pow_ne_zero _ (sub_ne_zero.mpr (hsep l (Finset.ne_of_mem_erase hl)))
  have hden_ne :
      (Nat.factorial (μ n) : ℂ) * ∏ l ∈ Finset.univ.erase n, (x n t - x l t) ^ μ l ≠ 0 :=
    mul_ne_zero hfac_ne hprod_ne
  rw [hrel]
  field_simp [hden_ne]

/-- Simple-zeros specialization ($\mu_n = 1$):
$\dot{x}_n = -[\prod_{\ell \ne n} (x_n - x_\ell)]^{-1} \sum_{m=1}^{N} \dot{y}_m x_n^{N-m}$. -/
theorem deriv_zero_simple_eq_of_hasDerivAt {N : ℕ}
    {x : Fin N → ℝ → ℂ} {dx : Fin N → ℂ} {dy : ℕ → ℂ} {t : ℝ} (n : Fin N)
    (hx : ∀ j, HasDerivAt (x j) (dx j) t)
    (hdy : ∀ m ∈ Finset.Icc 1 N,
      HasDerivAt (fun s ↦ polyCoeff (fun _ : Fin N ↦ 1) (fun j ↦ x j s) m) (dy m) t)
    (hsep : ∀ l, l ≠ n → x n t ≠ x l t) :
    dx n = - (∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ *
      ∑ m ∈ Finset.Icc 1 N, dy m * (x n t) ^ (N - m) := by
  have hdy' : ∀ m ∈ Finset.Icc 1 (totalMultiplicity (fun _ : Fin N ↦ 1)),
      HasDerivAt (fun s ↦ polyCoeff (fun _ : Fin N ↦ 1) (fun j ↦ x j s) m) (dy m) t := by
    simpa [totalMultiplicity_one] using hdy
  have h := deriv_zero_eq_of_hasDerivAt (fun _ : Fin N ↦ 1) n Nat.one_pos hx hdy' hsep
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos n).ne')
  rw [totalMultiplicity_one, hN] at h
  rw [h]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, Nat.sub_self, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfac_ne : (Nat.factorial (N - m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_self hfac_ne, mul_one]

/-- Total number of linear constraints among $\dot{y}_m(t)$:
$\sum_{n=1}^{N} (\mu_n - 1) = M - N$ whenever every multiplicity satisfies $\mu_n \ge 1$. -/
theorem sum_multiplicity_sub_one {N : ℕ} (μ : Fin N → ℕ) (hμ : ∀ n, 1 ≤ μ n) :
    ∑ n : Fin N, (μ n - 1) = totalMultiplicity μ - N := by
  have hadd : (∑ n : Fin N, (μ n - 1)) + N = totalMultiplicity μ := by
    calc
      (∑ n : Fin N, (μ n - 1)) + N = (∑ n : Fin N, (μ n - 1)) + ∑ _n : Fin N, 1 := by simp
      _ = ∑ n : Fin N, (μ n - 1 + 1) := by rw [← Finset.sum_add_distrib]
      _ = ∑ n : Fin N, μ n := Finset.sum_congr rfl fun n _ ↦ Nat.sub_add_cancel (hμ n)
      _ = totalMultiplicity μ := (totalMultiplicity_def μ).symm
  omega

/-! ### Specialization to $N = 2$ zeros of arbitrary multiplicities -/

private lemma erase_zero_fin_two : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
  ext i
  fin_cases i <;> simp

private lemma erase_one_fin_two : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by
  ext i
  fin_cases i <;> simp

private lemma fun_fin_two_vec {x₁ x₂ : ℝ → ℂ} (s : ℝ) :
    (fun j : Fin 2 ↦ ![x₁, x₂] j s) = ![x₁ s, x₂ s] := by
  ext j
  fin_cases j <;> rfl

/-- Specialization of the root-velocity formula to $N = 2$ for the first zero $x_1(t)$ of
multiplicity $\mu_1 \ge 1$ alongside a second zero $x_2(t)$ of multiplicity $\mu_2$. -/
theorem deriv_zero_two_fst_of_hasDerivAt {μ₁ μ₂ : ℕ} {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ}
    {dy : ℕ → ℂ} {t : ℝ} (hμ₁ : 0 < μ₁)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hdy : ∀ m ∈ Finset.Icc 1 (μ₁ + μ₂),
      HasDerivAt (fun s ↦ polyCoeff ![μ₁, μ₂] ![x₁ s, x₂ s] m) (dy m) t)
    (hne : x₁ t ≠ x₂ t) :
    dx₁ = - ((Nat.factorial μ₁ : ℂ) * (x₁ t - x₂ t) ^ μ₂)⁻¹ *
      ∑ m ∈ Finset.Icc 1 (1 + μ₂),
        dy m * ((Nat.factorial (μ₁ + μ₂ - m) : ℂ) / (Nat.factorial (μ₂ + 1 - m) : ℂ)) *
          (x₁ t) ^ (μ₂ + 1 - m) := by
  have hx : ∀ j : Fin 2, HasDerivAt (![x₁, x₂] j) (![dx₁, dx₂] j) t := by
    intro j
    fin_cases j
    · exact hx₁
    · exact hx₂
  have hdy' : ∀ m ∈ Finset.Icc 1 (totalMultiplicity ![μ₁, μ₂]),
      HasDerivAt (fun s ↦ polyCoeff ![μ₁, μ₂] (fun j ↦ ![x₁, x₂] j s) m) (dy m) t := by
    intro m hm
    rw [totalMultiplicity_fin_two] at hm
    simpa only [fun_fin_two_vec] using hdy m hm
  have hsep : ∀ l : Fin 2, l ≠ 0 → ![x₁, x₂] 0 t ≠ ![x₁, x₂] l t := by
    intro l hl
    fin_cases l
    · exact absurd rfl hl
    · exact hne
  have h := deriv_zero_eq_of_hasDerivAt ![μ₁, μ₂] (0 : Fin 2) hμ₁ hx hdy' hsep
  rw [totalMultiplicity_fin_two, erase_zero_fin_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.prod_singleton,
    Nat.add_sub_cancel_left] at h
  rw [h, add_comm 1 μ₂]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hexp : μ₁ + μ₂ - m - (μ₁ - 1) = μ₂ + 1 - m := by omega
  rw [hexp]

/-- Specialization of the root-velocity formula to $N = 2$ for the second zero $x_2(t)$ of
multiplicity $\mu_2 \ge 1$ alongside a first zero $x_1(t)$ of multiplicity $\mu_1$. -/
theorem deriv_zero_two_snd_of_hasDerivAt {μ₁ μ₂ : ℕ} {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ}
    {dy : ℕ → ℂ} {t : ℝ} (hμ₂ : 0 < μ₂)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hdy : ∀ m ∈ Finset.Icc 1 (μ₁ + μ₂),
      HasDerivAt (fun s ↦ polyCoeff ![μ₁, μ₂] ![x₁ s, x₂ s] m) (dy m) t)
    (hne : x₁ t ≠ x₂ t) :
    dx₂ = - ((Nat.factorial μ₂ : ℂ) * (x₂ t - x₁ t) ^ μ₁)⁻¹ *
      ∑ m ∈ Finset.Icc 1 (1 + μ₁),
        dy m * ((Nat.factorial (μ₁ + μ₂ - m) : ℂ) / (Nat.factorial (μ₁ + 1 - m) : ℂ)) *
          (x₂ t) ^ (μ₁ + 1 - m) := by
  have hx : ∀ j : Fin 2, HasDerivAt (![x₁, x₂] j) (![dx₁, dx₂] j) t := by
    intro j
    fin_cases j
    · exact hx₁
    · exact hx₂
  have hdy' : ∀ m ∈ Finset.Icc 1 (totalMultiplicity ![μ₁, μ₂]),
      HasDerivAt (fun s ↦ polyCoeff ![μ₁, μ₂] (fun j ↦ ![x₁, x₂] j s) m) (dy m) t := by
    intro m hm
    rw [totalMultiplicity_fin_two] at hm
    simpa only [fun_fin_two_vec] using hdy m hm
  have hsep : ∀ l : Fin 2, l ≠ 1 → ![x₁, x₂] 1 t ≠ ![x₁, x₂] l t := by
    intro l hl
    fin_cases l
    · exact hne.symm
    · exact absurd rfl hl
  have h := deriv_zero_eq_of_hasDerivAt ![μ₁, μ₂] (1 : Fin 2) hμ₂ hx hdy' hsep
  rw [totalMultiplicity_fin_two, erase_one_fin_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.prod_singleton,
    Nat.add_sub_cancel] at h
  rw [h, add_comm 1 μ₁]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hexp : μ₁ + μ₂ - m - (μ₂ - 1) = μ₁ + 1 - m := by omega
  rw [hexp]

/-! ### Non-degenerate intended-domain witness ($N = 2$, $\mu = (3, 1)$) -/

private lemma polyCoeff_three_one_eval (a b : ℂ) :
    polyCoeff ![3, 1] ![a, b] 1 = -(3 * a + b) ∧
      polyCoeff ![3, 1] ![a, b] 2 = 3 * a ^ 2 + 3 * a * b ∧
      polyCoeff ![3, 1] ![a, b] 3 = -(a ^ 3 + 3 * a ^ 2 * b) ∧
      polyCoeff ![3, 1] ![a, b] 4 = a ^ 3 * b := by
  have hpoly : monicPolyWithZeros ![3, 1] ![a, b] =
      Polynomial.X ^ 4 + Polynomial.C (-(3 * a + b)) * Polynomial.X ^ 3 +
        Polynomial.C (3 * a ^ 2 + 3 * a * b) * Polynomial.X ^ 2 +
        Polynomial.C (-(a ^ 3 + 3 * a ^ 2 * b)) * Polynomial.X +
        Polynomial.C (a ^ 3 * b) := by
    rw [monicPolyWithZeros_fin_two, pow_one]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hM : totalMultiplicity ![3, 1] = 4 := by
    simp
  have hcoeff : ∀ k : ℕ, (monicPolyWithZeros ![3, 1] ![a, b]).coeff k =
      (Polynomial.X ^ 4 : Polynomial ℂ).coeff k +
        (Polynomial.C (-(3 * a + b)) * Polynomial.X ^ 3).coeff k +
        (Polynomial.C (3 * a ^ 2 + 3 * a * b) * Polynomial.X ^ 2).coeff k +
        (Polynomial.C (-(a ^ 3 + 3 * a ^ 2 * b)) * Polynomial.X).coeff k +
        (Polynomial.C (a ^ 3 * b)).coeff k := by
    intro k
    rw [hpoly]
    simp only [Polynomial.coeff_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [polyCoeff_def, hM, show 4 - 1 = 3 from rfl, hcoeff 3]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  · rw [polyCoeff_def, hM, show 4 - 2 = 2 from rfl, hcoeff 2]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  · rw [polyCoeff_def, hM, show 4 - 3 = 1 from rfl, hcoeff 1]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  · rw [polyCoeff_def, hM, show 4 - 4 = 0 from rfl, hcoeff 0]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num

/-- Concrete non-degenerate intended-domain witness for $N = 2$, $\mu = (3, 1)$,
$x_1(t) = t + 1$, and $x_2(t) = 2t + 3$ at $t = 0$: all hypotheses of the general
differentiation, constraint, and root-velocity theorems hold simultaneously, with
$\dot{y}_1(0) = -5$, $\dot{y}_2(0) = 21$, $\dot{y}_3(0) = -27$, and $\dot{y}_4(0) = 11$. -/
theorem multipleZeros_witness_three_one :
    let μ : Fin 2 → ℕ := ![3, 1]
    let x : Fin 2 → ℝ → ℂ := ![fun s : ℝ ↦ (s : ℂ) + 1, fun s : ℝ ↦ 2 * (s : ℂ) + 3]
    let dx : Fin 2 → ℂ := ![1, 2]
    let dy : ℕ → ℂ := fun m ↦ match m with
      | 1 => -5
      | 2 => 21
      | 3 => -27
      | 4 => 11
      | _ => 0
    totalMultiplicity μ = 4 ∧
      (∀ n, 0 < μ n) ∧
      (∀ n, HasDerivAt (x n) (dx n) 0) ∧
      (∀ m ∈ Finset.Icc 1 (totalMultiplicity μ),
        HasDerivAt (fun s ↦ polyCoeff μ (fun n ↦ x n s) m) (dy m) 0) ∧
      (∀ l n, l ≠ n → x n 0 ≠ x l 0) ∧
      (∀ k < μ 0 - 1,
        ∑ m ∈ Finset.Icc 1 (totalMultiplicity μ - k),
          dy m * ((Nat.factorial (totalMultiplicity μ - m) : ℂ) /
            (Nat.factorial (totalMultiplicity μ - m - k) : ℂ)) *
            (x 0 0) ^ (totalMultiplicity μ - m - k) = 0) := by
  intro μ x dx dy
  have hM : totalMultiplicity μ = 4 := by
    simp [μ]
  have hμpos : ∀ n, 0 < μ n := by
    intro n
    fin_cases n <;> simp [μ]
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hx0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + 1) 1 0 :=
    hofReal.add_const 1
  have hx1 : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ) + 3) 2 0 := by
    simpa using (hofReal.const_mul (2 : ℂ)).add_const 3
  have hx : ∀ n, HasDerivAt (x n) (dx n) 0 := by
    intro n
    fin_cases n
    · exact hx0
    · exact hx1
  have hdy : ∀ m ∈ Finset.Icc 1 (totalMultiplicity μ),
      HasDerivAt (fun s ↦ polyCoeff μ (fun n ↦ x n s) m) (dy m) 0 := by
    intro m hm
    rw [hM, Finset.mem_Icc] at hm
    have hcoeff : ∀ s : ℝ, (fun n ↦ x n s) = ![(s : ℂ) + 1, 2 * (s : ℂ) + 3] :=
      fun s ↦ fun_fin_two_vec s
    have h1234 := fun s : ℝ ↦ polyCoeff_three_one_eval ((s : ℂ) + 1) (2 * (s : ℂ) + 3)
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · have hfun : (fun s : ℝ ↦ polyCoeff μ (fun n ↦ x n s) 1) =
          fun s : ℝ ↦ -(3 * ((s : ℂ) + 1) + (2 * (s : ℂ) + 3)) := by
        ext s
        rw [hcoeff s]
        exact (h1234 s).1
      rw [hfun]
      convert ((hx0.const_mul 3).add hx1).neg using 1
      norm_num [dy]
    · have hfun : (fun s : ℝ ↦ polyCoeff μ (fun n ↦ x n s) 2) =
          fun s : ℝ ↦ 3 * ((s : ℂ) + 1) ^ 2 + 3 * ((s : ℂ) + 1) * (2 * (s : ℂ) + 3) := by
        ext s
        rw [hcoeff s]
        exact (h1234 s).2.1
      rw [hfun]
      convert ((hx0.pow 2).const_mul 3).add ((hx0.const_mul 3).mul hx1) using 1
      norm_num [dy]
    · have hfun : (fun s : ℝ ↦ polyCoeff μ (fun n ↦ x n s) 3) =
          fun s : ℝ ↦ -(((s : ℂ) + 1) ^ 3 + 3 * ((s : ℂ) + 1) ^ 2 * (2 * (s : ℂ) + 3)) := by
        ext s
        rw [hcoeff s]
        exact (h1234 s).2.2.1
      rw [hfun]
      convert ((hx0.pow 3).add (((hx0.pow 2).const_mul 3).mul hx1)).neg using 1
      norm_num [dy]
    · have hfun : (fun s : ℝ ↦ polyCoeff μ (fun n ↦ x n s) 4) =
          fun s : ℝ ↦ ((s : ℂ) + 1) ^ 3 * (2 * (s : ℂ) + 3) := by
        ext s
        rw [hcoeff s]
        exact (h1234 s).2.2.2
      rw [hfun]
      convert (hx0.pow 3).mul hx1 using 1
      norm_num [dy]
  have hsep : ∀ l n, l ≠ n → x n 0 ≠ x l 0 := by
    intro l n hln
    fin_cases l <;> fin_cases n
    · exact absurd rfl hln
    · norm_num [x]
    · norm_num [x]
    · exact absurd rfl hln
  refine ⟨hM, hμpos, hx, hdy, hsep, ?_⟩
  intro k hk
  exact linear_constraint_of_hasDerivAt μ 0 hk hx hdy


end Papers.arxiv_1904_00496

end

