module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuohui Zhang, "Intertwining Operator for
   $Sp(4,\mathbb{R})$ and Orthogonal Polynomials", arXiv:1909.01510 (arXiv:1909.01510v1),
   https://arxiv.org/abs/1909.01510v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.Analysis.OrthogonalPolynomials.Hahn
public import Papers.arxiv_1909_01510.HypergeometricProduct

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rank-One Intertwining Entries, Involution, ${}_3F_2(1)$ Formula, and Hahn Polynomials

Formalization of Subsections 6.2–6.3 (Propositions 6.1, , ,
and Definition ) from Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials*
(`arXiv:1909.01510v1`, `Sp4.tex`).

## Main declarations

* `intertwiningQ`, `intertwiningT`, `intIntertwiningS`: rank-one Gindikin–Karpelevich kernel
  $Q(z, \nu)$ and simple intertwining matrix entries $T^n_{m_2}(z)$, $S^{j,n}_{m_1,m_2}(z)$
  (Proposition 6.1, , ).
* `intIntertwiningS_zero`, `normalizedS`, `intWeightParityFinset`, `normalizedS_involution`:
  trivial-$K$-type normalization $S^{(0,n)}_{0,0}(z) = \sqrt{\pi}\,\Gamma(z - 1/2)/\Gamma(z)$
  and parity-filtered involution $\sum_{m_2} \mathcal{S}_{m_1,m_2}(z)\mathcal{S}_{m_2,m_3}(1-z)
  = \delta_{m_1,m_3}$.
* `mellinTransform`, `inverseMellinTransform`, `mellinTransform_inverseMellinTransform`:
  Mellin transform, inverse Mellin transform, and strip inversion.
* `intIntertwiningS_eq_terminating3F2`, `normalizedS_eq_terminating3F2`,
  `intIntertwiningS_eq_hahnPoly`: closed-form ${}_3F_2(1)$ and discrete Hahn polynomial
  representations.

## Source correspondence

* `Sp4.tex` (`arXiv:1909.01510v1`):
  - Lines 1049–1080,
    1263–1332, 1561–1567,
    1596–1655.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_1909_01510

/-! ### 1. Rank-One Kernels, Normalization, and Parity-Filtered Involution -/

section KernelsAndInvolution

/-- **Mellin transform** $\mathcal{M}(f)(z) = \int_0^\infty f(x) x^{z - 1}\,dx$
(`Sp4.tex` Definition , lines 1312–1317), recalled from `mellin`. -/
public abbrev mellinTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (z : ℂ) : E :=
  mellin f z

/-- **Inverse Mellin transform**
$\mathcal{M}^{-1}(F)(x) = \frac{1}{2\pi i}\int_{\gamma - i\infty}^{\gamma + i\infty} F(z)
x^{-z}\,dz$
(`Sp4.tex` Definition , lines 1318–1327),
  recalled from `mellinInv`. -/
public abbrev inverseMellinTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : ℝ) (F : ℂ → E) (x : ℝ) : E :=
  mellinInv γ F x

/-- **Mellin inversion on a horizontal strip** $\mathcal{M}(\mathcal{M}^{-1}(F))(z) = F(z)$
(`Sp4.tex` Definition , lines 1327–1330), recalled from
`MeasureTheory.mellin_mellinInv_eq_of_strip`. -/
theorem mellinTransform_inverseMellinTransform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {a b γ : ℝ} {F : ℂ → E} {z : ℂ}
    (hγ : γ ∈ Set.Ioo a b) (hz_lo : a < z.re) (hz_hi : z.re < b)
    (hdiff : DifferentiableOn ℂ F {w : ℂ | a < w.re ∧ w.re < b})
    (hint : ∀ σ ∈ Set.Ioo a b, Complex.VerticalIntegrable F σ)
    (hdecay : ∀ σ₁ σ₂, a < σ₁ → σ₂ < b → ∀ ε > 0, ∃ T₀ : ℝ,
      ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Set.Icc σ₁ σ₂, ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε) :
    mellinTransform (inverseMellinTransform γ F) z = F z :=
  MeasureTheory.mellin_mellinInv_eq_of_strip hγ hz_lo hz_hi hdiff hint hdecay

/-- Rank-one Gindikin–Karpelevich Cauchy–Beta kernel. -/
def intertwiningQ (z ν : ℂ) : ℂ := Complex.cauchyBetaKernel z ν

/-- Explicit Gamma-ratio expansion of `intertwiningQ` (`Sp4.tex` eq. `(\ref{QDef})`). -/
theorem intertwiningQ_def (z ν : ℂ) :
    intertwiningQ z ν = (Real.pi : ℂ) * (2 : ℂ) ^ (2 - 2 * z) * Complex.Gamma (2 * z - 1) /
      (Complex.Gamma (z + ν) * Complex.Gamma (z - ν)) := Complex.cauchyBetaKernel_def z ν

@[simp, grind =]
theorem intertwiningQ_neg (z ν : ℂ) : intertwiningQ z (-ν) = intertwiningQ z ν :=
  Complex.cauchyBetaKernel_neg z ν

/-- Legendre duplication value `Q(z, 0) = √π * Γ(z - 1/2) / Γ(z)`. -/
theorem intertwiningQ_zero {z : ℂ} (hz : ∀ k : ℕ, 2 * z - 1 ≠ -(k : ℂ)) :
    intertwiningQ z 0 = (Real.sqrt Real.pi : ℂ) * Complex.Gamma (z - 1 / 2) / Complex.Gamma z :=
  Complex.cauchyBetaKernel_zero hz

/-- Rank-one simple intertwining diagonal factor `T^n_{m₂}(z) = i^(-n + m₂) * Q(z, (m₂ - n)/2)`
(`Sp4.tex` eq. `(\ref{TMat})`). -/
def intertwiningT (n m₂ : ℤ) (z : ℂ) : ℂ :=
  I ^ (-n + m₂) * intertwiningQ z (((m₂ - n : ℤ) : ℂ) / 2)

/-- Definitional expansion of `intertwiningT`. -/
theorem intertwiningT_def (n m₂ : ℤ) (z : ℂ) :
    intertwiningT n m₂ z = I ^ (-n + m₂) * intertwiningQ z (((m₂ - n : ℤ) : ℂ) / 2) := rfl

/-- Integer-spin simple intertwining matrix entry `S^{j,n}_{m₁, m₂}(z)` (Proposition 6.1). -/
def intIntertwiningS (j : ℕ) (m₁ m₂ : ℤ) (z : ℂ) : ℂ :=
  ∑ m₄ ∈ Icc (-(j : ℤ)) j,
    intChangeM j m₁ m₄ * intChangeN j m₄ m₂ * (-1 : ℂ) ^ m₄ * intertwiningQ z m₄

/-- Definitional expansion of `intIntertwiningS`. -/
theorem intIntertwiningS_def (j : ℕ) (m₁ m₂ : ℤ) (z : ℂ) :
    intIntertwiningS j m₁ m₂ z = ∑ m₄ ∈ Icc (-(j : ℤ)) j,
      intChangeM j m₁ m₄ * intChangeN j m₄ m₂ * (-1 : ℂ) ^ m₄ * intertwiningQ z m₄ := rfl

/-- Trivial-$K$-type evaluation `S^{(0,n)}_{0,0}(z) = √π * Γ(z - 1/2) / Γ(z)`. -/
theorem intIntertwiningS_zero {z : ℂ} (hz : ∀ k : ℕ, 2 * z - 1 ≠ -(k : ℂ)) :
    intIntertwiningS 0 0 0 z =
      (Real.sqrt Real.pi : ℂ) * Complex.Gamma (z - 1 / 2) / Complex.Gamma z := by
  simp only [intIntertwiningS_def, Nat.cast_zero, neg_zero, Icc_self, sum_singleton,
    intChangeM_zero_zero, intChangeN_zero_zero, zpow_zero, one_mul, Int.cast_zero]
  exact intertwiningQ_zero hz

/-- Normalized simple intertwining matrix entry `𝒮^{j,n}_{m₁, m₂}(z)` (`Sp4.tex` line 1644). -/
def normalizedS (j : ℕ) (m₁ m₂ : ℤ) (z : ℂ) : ℂ :=
  intIntertwiningS j m₁ m₂ z /
    ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (z - 1 / 2) / Complex.Gamma z)

/-- Definitional expansion of `normalizedS`. -/
theorem normalizedS_def (j : ℕ) (m₁ m₂ : ℤ) (z : ℂ) :
    normalizedS j m₁ m₂ z = intIntertwiningS j m₁ m₂ z /
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (z - 1 / 2) / Complex.Gamma z) := rfl

/-- Allowed $M$-invariant weight set `M(j, n; δ, δ) = {m ∈ [-j, j] | n - m - δ ≡ 0 (mod 2)}`. -/
def intWeightParityFinset (j : ℕ) (n δ : ℤ) : Finset ℤ :=
  (Icc (-(j : ℤ)) j).filter fun m ↦ Even (n - m - δ)

@[simp, grind =]
theorem mem_intWeightParityFinset {j : ℕ} {n δ m : ℤ} :
    m ∈ intWeightParityFinset j n δ ↔ (-(j : ℤ) ≤ m ∧ m ≤ j) ∧ Even (n - m - δ) := by
  simp [intWeightParityFinset]

private lemma neg_one_zpow_even {k : ℤ} (hk : Even k) : (-1 : ℂ) ^ k = 1 := by
  rcases hk with ⟨r, rfl⟩; rw [← two_mul, zpow_mul]; norm_num

private lemma neg_one_zpow_odd {k : ℤ} (hk : Odd k) : (-1 : ℂ) ^ k = -1 := by
  rcases hk with ⟨r, rfl⟩; rw [zpow_add₀ (by norm_num), zpow_one, zpow_mul]; norm_num

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rcases Int.even_or_odd k with h | h <;>
    [rw [neg_one_zpow_even h.neg, neg_one_zpow_even h];
     rw [neg_one_zpow_odd h.neg, neg_one_zpow_odd h]]

private lemma intWeightNorm_ne_zero {j : ℕ} {m : ℤ} (hm : -(j : ℤ) ≤ m ∧ m ≤ j) :
    intWeightNorm j m ≠ 0 := by
  rw [intWeightNorm_def]; simp only [hm, and_self, ↓reduceDIte, weightNorm_def, ofReal_ne_zero]
  have hp : (0 : ℝ) < (((2 * j - (j - m).toNat)! * (j - m).toNat ! : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  exact (Real.sqrt_pos.mpr hp).ne'

private lemma intWeightNorm_sq {j : ℕ} {m : ℤ} (hm : -(j : ℤ) ≤ m ∧ m ≤ j) :
    intWeightNorm j m ^ 2 = (((j + m).toNat ! * (j - m).toNat ! : ℕ) : ℂ) := by
  rw [intWeightNorm_def]; simp only [hm, and_self, ↓reduceDIte, weightNorm_def, ← ofReal_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast,
    show 2 * j - (j - m).toNat = (j + m).toNat by omega]

private lemma intWeightNorm_neg {j : ℕ} {m : ℤ} (hm : -(j : ℤ) ≤ m ∧ m ≤ j) :
    intWeightNorm j (-m) = intWeightNorm j m := by
  have hnm : -(j : ℤ) ≤ -m ∧ -m ≤ j := ⟨by omega, by omega⟩
  rw [intWeightNorm_def, intWeightNorm_def]
  simp only [hm, hnm, and_self, ↓reduceDIte, weightNorm_def]; congr 3
  rw [show 2 * j - (j - -m).toNat = (j - m).toNat by omega,
    show (j - -m).toNat = 2 * j - (j - m).toNat by omega, mul_comm]

private lemma coeff_C_add_C_mul_X_pow (a b : ℂ) (p k : ℕ) :
    ((C a + C b * Polynomial.X) ^ p).coeff k = (p.choose k : ℂ) * a ^ (p - k) * b ^ k := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ r : ℕ, ((C b * Polynomial.X) ^ r * C a ^ (p - r) * (p.choose r : ℂ[X])).coeff k =
      if r = k then (p.choose k : ℂ) * a ^ (p - k) * b ^ k else 0 := fun r ↦ by
    rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast,
      show C (b ^ r) * Polynomial.X ^ r * C (a ^ (p - r)) * C (p.choose r : ℂ) =
        C ((p.choose r : ℂ) * a ^ (p - r) * b ^ r) * Polynomial.X ^ r by
        simp only [map_mul]; ring, coeff_C_mul_X_pow]
    by_cases hr : r = k
    · subst hr; simp
    · simp [hr, Ne.symm hr]
  simp_rw [hterm, Finset.sum_ite_eq', mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

private lemma coeff_one_add_mul_one_sub_swap (p q r : ℕ) :
    ((1 + Polynomial.X : ℂ[X]) ^ q * (1 - Polynomial.X : ℂ[X]) ^ p).coeff r =
      (-1 : ℂ) ^ r * ((1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ q).coeff r := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun _ ↦ by simp [add_comm]) fun ⟨a, b⟩ hab ↦ ?_
  have hab' : a + b = r := by simpa using hab
  have h1 : ∀ u s : ℕ, ((1 + Polynomial.X : ℂ[X]) ^ u).coeff s = (u.choose s : ℂ) := fun u s ↦ by
    simpa using coeff_C_add_C_mul_X_pow 1 1 u s
  have h2 : ∀ u s : ℕ, ((1 - Polynomial.X : ℂ[X]) ^ u).coeff s =
      (u.choose s : ℂ) * (-1 : ℂ) ^ s := fun u s ↦ by
    simpa [sub_eq_add_neg] using coeff_C_add_C_mul_X_pow 1 (-1) u s
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, h1, h2]
  rw [show (-1 : ℂ) ^ b = (-1 : ℂ) ^ r * (-1 : ℂ) ^ a by
    rw [← pow_add, show r + a = b + 2 * a by omega, pow_add, pow_mul]; norm_num]; ring

private lemma intChangeM_eq_polyCoeff {j : ℕ} {m₃ m₄ : ℤ}
    (hm₃ : -(j : ℤ) ≤ m₃ ∧ m₃ ≤ j) (hm₄ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j) :
    intChangeM j m₃ m₄ =
      (intWeightNorm j m₄ / intWeightNorm j m₃) * I ^ (-m₃ + m₄) * (2⁻¹ : ℂ) ^ j *
        ((1 + Polynomial.X : ℂ[X]) ^ (j - m₃).toNat *
          (1 - Polynomial.X : ℂ[X]) ^ (j + m₃).toNat).coeff (j - m₄).toNat := by
  set p := (j - m₃).toNat; set q := (j + m₃).toNat; set r := (j - m₄).toNat
  have hinv : ∀ u : ℕ, (2⁻¹ : ℂ) ^ u = (2 : ℂ) ^ (-(u : ℂ)) := fun u ↦ by
    rw [show -(u : ℂ) = -((u : ℕ) : ℂ) by rfl, cpow_neg, cpow_natCast, inv_pow]
  have h2j : (2 : ℂ) ^ (-((m₄ : ℤ) : ℂ)) * (2⁻¹ : ℂ) ^ r = (2⁻¹ : ℂ) ^ j := by
    rw [hinv, hinv, ← cpow_add _ _ two_ne_zero]; congr 1
    have hr : (r : ℂ) = (j : ℂ) - m₄ := by exact_mod_cast (by omega : (r : ℤ) = j - m₄)
    rw [hr]; ring
  rw [intChangeM_eq_jacobiPoly_eval_zero hm₃ hm₄, Polynomial.jacobiPoly_def, eval_finsetSum,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← h2j]
  simp only [Finset.mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hp_eq : ((-m₃ + m₄ : ℤ) : ℂ) + (r : ℂ) = (p : ℂ) := by
    exact_mod_cast (by omega : (-m₃ + m₄) + (r : ℤ) = p)
  have hq_eq : ((m₃ + m₄ : ℤ) : ℂ) + (r : ℂ) = (q : ℂ) := by
    exact_mod_cast (by omega : (m₃ + m₄) + (r : ℤ) = q)
  have h1 : ((1 + Polynomial.X : ℂ[X]) ^ p).coeff k = (p.choose k : ℂ) := by
    simpa using coeff_C_add_C_mul_X_pow 1 1 p k
  have h2 : ((1 - Polynomial.X : ℂ[X]) ^ q).coeff (r - k) =
      (q.choose (r - k) : ℂ) * (-1 : ℂ) ^ (r - k) := by
    simpa [sub_eq_add_neg] using coeff_C_add_C_mul_X_pow 1 (-1) q (r - k)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one,
    zero_sub, zero_add, h1, h2]
  rw [show (j - m₄).toNat = r from rfl, hp_eq, hq_eq, Ring.choose_natCast, Ring.choose_natCast]
  have h2r : (2⁻¹ : ℂ) ^ r = ((-1 : ℂ) / 2) ^ (r - k) * (1 / 2 : ℂ) ^ k * (-1 : ℂ) ^ (r - k) := by
    rw [div_pow, div_pow, one_pow, show (-1 : ℂ) ^ (r - k) / (2 : ℂ) ^ (r - k) *
      (1 / (2 : ℂ) ^ k) * (-1 : ℂ) ^ (r - k) = ((-1 : ℂ) ^ (r - k) * (-1 : ℂ) ^ (r - k)) *
      ((2 : ℂ) ^ (r - k) * (2 : ℂ) ^ k)⁻¹ by ring, ← pow_add, ← two_mul, pow_mul, ← pow_add,
      Nat.sub_add_cancel hkr, inv_pow]; norm_num
  have hsq : (-1 : ℂ) ^ (r - k) * (-1 : ℂ) ^ (r - k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [h2r]
  linear_combination -(intWeightNorm j m₄ * (intWeightNorm j m₃)⁻¹ * I ^ (-m₃ + m₄) *
    (2 : ℂ) ^ (-((m₄ : ℤ) : ℂ)) * (p.choose k : ℂ) * (q.choose (r - k) : ℂ) *
    (-1 / 2 : ℂ) ^ (r - k) * (1 / 2 : ℂ) ^ k) * hsq

private lemma intChangeN_eq_neg_one_mul_M {j : ℕ} {m₅ m₂ : ℤ}
    (hm₅ : -(j : ℤ) ≤ m₅ ∧ m₅ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) :
    intChangeN j m₅ m₂ = (-1 : ℂ) ^ (m₅ - m₂) * intChangeM j m₅ m₂ := by
  rw [intChangeN_eq_jacobiPoly_eval_zero hm₅ hm₂, intChangeM_eq_jacobiPoly_eval_zero hm₅ hm₂]
  have hi2 : (I : ℂ) ^ (-2 : ℤ) = -1 := by norm_num
  rw [show I ^ (m₅ - m₂) = (-1 : ℂ) ^ (m₅ - m₂) * I ^ (-m₅ + m₂) by
    rw [show m₅ - m₂ = (-m₅ + m₂) + (-2) * (-(m₅ - m₂)) by ring, zpow_add₀ I_ne_zero, zpow_mul,
      hi2, neg_one_zpow_neg]; ring]; ring

private lemma intChangeN_neg_left {j : ℕ} {m₄ m₂ : ℤ}
    (hm₄ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) :
    (-1 : ℂ) ^ m₂ * intChangeN j m₄ m₂ = (-1 : ℂ) ^ ((j : ℤ) - m₄) * intChangeN j (-m₄) m₂ := by
  have hnm₄ : -(j : ℤ) ≤ -m₄ ∧ -m₄ ≤ j := ⟨by omega, by omega⟩
  rw [intChangeN_eq_neg_one_mul_M hm₄ hm₂, intChangeN_eq_neg_one_mul_M hnm₄ hm₂,
    intChangeM_eq_polyCoeff hm₄ hm₂, intChangeM_eq_polyCoeff hnm₄ hm₂, intWeightNorm_neg hm₄,
    show (j - -m₄).toNat = (j + m₄).toNat by omega,
    show (j + -m₄).toNat = (j - m₄).toNat by omega, coeff_one_add_mul_one_sub_swap]
  have hi2 : (I : ℂ) ^ (-2 : ℤ) = -1 := by norm_num
  have hI : I ^ (-m₄ + m₂) = (-1 : ℂ) ^ m₄ * I ^ (m₄ + m₂) := by
    rw [show -m₄ + m₂ = (m₄ + m₂) + (-2) * m₄ by ring, zpow_add₀ I_ne_zero, zpow_mul, hi2,
      mul_comm]
  have hsign : (-1 : ℂ) ^ m₂ * (-1 : ℂ) ^ (m₄ - m₂) * (-1 : ℂ) ^ m₄ *
      (-1 : ℂ) ^ (j - m₂).toNat = (-1 : ℂ) ^ ((j : ℤ) - m₄) * (-1 : ℂ) ^ (-m₄ - m₂) := by
    rw [← zpow_natCast (-1 : ℂ), show ((j - m₂).toNat : ℤ) = (j : ℤ) - m₂ by omega]
    iterate 4 rw [← zpow_add₀ (by norm_num)]
    rw [show m₂ + (m₄ - m₂) + m₄ + ((j : ℤ) - m₂) = ((j : ℤ) - m₄ + (-m₄ - m₂)) +
        2 * (m₄ + m₄) by ring, zpow_add₀ (by norm_num), zpow_mul]; norm_num
  rw [hI, show -(-m₄) + m₂ = m₄ + m₂ by ring]
  linear_combination (intWeightNorm j m₂ / intWeightNorm j m₄) * I ^ (m₄ + m₂) * (2⁻¹ : ℂ) ^ j *
    ((1 + Polynomial.X : ℂ[X]) ^ (j + m₄).toNat *
      (1 - Polynomial.X : ℂ[X]) ^ (j - m₄).toNat).coeff (j - m₂).toNat * hsign

private lemma sum_parity_intChangeN_mul_M {j : ℕ} {n δ m₄ m₅ : ℤ}
    (hm₄ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j) (hm₅ : -(j : ℤ) ≤ m₅ ∧ m₅ ≤ j) :
    ∑ m₂ ∈ intWeightParityFinset j n δ, intChangeN j m₄ m₂ * intChangeM j m₂ m₅ =
      (2⁻¹ : ℂ) * (if m₄ = m₅ then 1 else 0) +
        (2⁻¹ : ℂ) * (-1 : ℂ) ^ ((j : ℤ) - m₄ + n - δ) * (if -m₄ = m₅ then 1 else 0) := by
  have hfilt : ∑ m₂ ∈ intWeightParityFinset j n δ, intChangeN j m₄ m₂ * intChangeM j m₂ m₅ =
      ∑ m₂ ∈ Icc (-(j : ℤ)) j,
        (2⁻¹ : ℂ) * (1 + (-1 : ℂ) ^ (n - m₂ - δ)) * (intChangeN j m₄ m₂ * intChangeM j m₂ m₅) := by
    rw [intWeightParityFinset, sum_filter]; refine sum_congr rfl fun m₂ _ ↦ ?_
    rcases Int.even_or_odd (n - m₂ - δ) with he | ho <;>
      [simp only [he, ↓reduceIte, neg_one_zpow_even he];
       simp only [Int.not_even_iff_odd.mpr ho, ↓reduceIte, neg_one_zpow_odd ho]] <;> ring
  have halt : ∑ m₂ ∈ Icc (-(j : ℤ)) j,
        (-1 : ℂ) ^ (n - m₂ - δ) * (intChangeN j m₄ m₂ * intChangeM j m₂ m₅) =
      (-1 : ℂ) ^ ((j : ℤ) - m₄ + n - δ) * (if -m₄ = m₅ then 1 else 0) := by
    have hnm₄ : -(j : ℤ) ≤ -m₄ ∧ -m₄ ≤ j := ⟨by omega, by omega⟩
    rw [← intChangeN_mul_M hnm₄ hm₅, Finset.mul_sum]; refine sum_congr rfl fun m₂ hm₂ ↦ ?_
    have h1 : (-1 : ℂ) ^ (n - m₂ - δ) = (-1 : ℂ) ^ (n - δ) * (-1 : ℂ) ^ m₂ := by
      rw [show n - m₂ - δ = (n - δ) + -m₂ by ring, zpow_add₀ (by norm_num), neg_one_zpow_neg]
    have h2 : (-1 : ℂ) ^ (n - δ) * (-1 : ℂ) ^ ((j : ℤ) - m₄) =
        (-1 : ℂ) ^ ((j : ℤ) - m₄ + n - δ) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [h1, mul_assoc ((-1 : ℂ) ^ (n - δ)), ← mul_assoc ((-1 : ℂ) ^ m₂),
      intChangeN_neg_left hm₄ (mem_Icc.mp hm₂), ← mul_assoc, ← mul_assoc, h2]; ring
  have hsplit : ∑ m₂ ∈ Icc (-(j : ℤ)) j,
        (2⁻¹ : ℂ) * (1 + (-1 : ℂ) ^ (n - m₂ - δ)) * (intChangeN j m₄ m₂ * intChangeM j m₂ m₅) =
      (2⁻¹ : ℂ) * (∑ m₂ ∈ Icc (-(j : ℤ)) j, intChangeN j m₄ m₂ * intChangeM j m₂ m₅) +
        (2⁻¹ : ℂ) * ∑ m₂ ∈ Icc (-(j : ℤ)) j,
          (-1 : ℂ) ^ (n - m₂ - δ) * (intChangeN j m₄ m₂ * intChangeM j m₂ m₅) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hfilt, hsplit, intChangeN_mul_M hm₄ hm₅, halt, mul_assoc]

private lemma gamma_ne_zero_of_ne_int {w : ℂ} (hw : ∀ k : ℤ, w ≠ (k : ℂ)) :
    Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hw (-(m : ℤ)) (by simpa using hm)

/-- **Parity-filtered involution for `normalizedS`** (`Sp4.tex` eq. `(\ref{NormalizeS})`,
line 1654): for `m₁, m₃ ∈ intWeightParityFinset j n δ` and `z : ℂ` avoiding integers and
half-integers, `∑ m₂ ∈ intWeightParityFinset j n δ, 𝒮(z)_{m₁,m₂} * 𝒮(1 - z)_{m₂,m₃} = δ_{m₁,m₃}`. -/
theorem normalizedS_involution {j : ℕ} {n δ m₁ m₃ : ℤ} {z : ℂ}
    (hm₁ : m₁ ∈ intWeightParityFinset j n δ) (hm₃ : m₃ ∈ intWeightParityFinset j n δ)
    (hz : ∀ k : ℤ, z ≠ (k : ℂ)) (hz' : ∀ k : ℤ, z - 1 / 2 ≠ (k : ℂ)) :
    ∑ m₂ ∈ intWeightParityFinset j n δ,
        normalizedS j m₁ m₂ z * normalizedS j m₂ m₃ (1 - z) =
      if m₁ = m₃ then 1 else 0 := by
  obtain ⟨hm₁_bd, hm₁_ev⟩ := mem_intWeightParityFinset.mp hm₁
  obtain ⟨hm₃_bd, _⟩ := mem_intWeightParityFinset.mp hm₃
  set c₀ : ℂ := ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (z - 1 / 2) / Complex.Gamma z) *
    ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((1 - z) - 1 / 2) / Complex.Gamma (1 - z))
  have hc₀_eq : c₀ = (Real.pi : ℂ) * (Complex.Gamma (z - 1 / 2) / Complex.Gamma z) *
      (Complex.Gamma (1 / 2 - z) / Complex.Gamma (1 - z)) := by
    have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    dsimp only [c₀]; rw [show (1 - z) - 1 / 2 = 1 / 2 - z by ring]
    linear_combination (Complex.Gamma (z - 1 / 2) / Complex.Gamma z) *
      (Complex.Gamma (1 / 2 - z) / Complex.Gamma (1 - z)) * hpi
  have hc₀_ne : c₀ ≠ 0 := by
    rw [hc₀_eq]
    refine mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      (div_ne_zero (gamma_ne_zero_of_ne_int hz') (gamma_ne_zero_of_ne_int hz)))
      (div_ne_zero
        (gamma_ne_zero_of_ne_int fun m h ↦ hz' (-m) (by push_cast; linear_combination -h))
        (gamma_ne_zero_of_ne_int fun m h ↦ hz (1 - m) (by push_cast; linear_combination -h)))
  have hunnorm : ∑ m₂ ∈ intWeightParityFinset j n δ,
        intIntertwiningS j m₁ m₂ z * intIntertwiningS j m₂ m₃ (1 - z) =
      c₀ * (if m₁ = m₃ then 1 else 0) := by
    simp_rw [intIntertwiningS_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hstep1 : ∑ m₄ ∈ Icc (-(j : ℤ)) j, ∑ m₂ ∈ intWeightParityFinset j n δ,
          ∑ m₅ ∈ Icc (-(j : ℤ)) j,
            intChangeM j m₁ m₄ * intChangeN j m₄ m₂ * (-1 : ℂ) ^ m₄ * intertwiningQ z m₄ *
              (intChangeM j m₂ m₅ * intChangeN j m₅ m₃ * (-1 : ℂ) ^ m₅ *
                intertwiningQ (1 - z) m₅) =
        ∑ m₄ ∈ Icc (-(j : ℤ)) j, ∑ m₅ ∈ Icc (-(j : ℤ)) j,
          ((-1 : ℂ) ^ m₄ * (-1 : ℂ) ^ m₅ * intChangeM j m₁ m₄ * intChangeN j m₅ m₃ *
            (intertwiningQ z m₄ * intertwiningQ (1 - z) m₅)) *
          ∑ m₂ ∈ intWeightParityFinset j n δ, intChangeN j m₄ m₂ * intChangeM j m₂ m₅ := by
      refine sum_congr rfl fun m₄ _ ↦ ?_; rw [Finset.sum_comm]
      refine sum_congr rfl fun m₅ _ ↦ ?_; rw [Finset.mul_sum]
      exact sum_congr rfl fun m₂ _ ↦ by ring
    rw [hstep1]
    have hstep2 : ∑ m₄ ∈ Icc (-(j : ℤ)) j, ∑ m₅ ∈ Icc (-(j : ℤ)) j,
          ((-1 : ℂ) ^ m₄ * (-1 : ℂ) ^ m₅ * intChangeM j m₁ m₄ * intChangeN j m₅ m₃ *
            (intertwiningQ z m₄ * intertwiningQ (1 - z) m₅)) *
          ∑ m₂ ∈ intWeightParityFinset j n δ, intChangeN j m₄ m₂ * intChangeM j m₂ m₅ =
        (2⁻¹ : ℂ) * c₀ * (∑ m₄ ∈ Icc (-(j : ℤ)) j, intChangeM j m₁ m₄ * intChangeN j m₄ m₃) +
          (2⁻¹ : ℂ) * c₀ * (-1 : ℂ) ^ (n - m₃ - δ) *
            ∑ m₄ ∈ Icc (-(j : ℤ)) j, intChangeM j m₁ m₄ * intChangeN j m₄ m₃ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun m₄ hm₄ ↦ ?_
      have hm₄_bd := mem_Icc.mp hm₄
      have hnm₄_mem : -m₄ ∈ Icc (-(j : ℤ)) j := mem_Icc.mpr ⟨by omega, by omega⟩
      have hcongr : ∑ m₅ ∈ Icc (-(j : ℤ)) j,
            ((-1 : ℂ) ^ m₄ * (-1 : ℂ) ^ m₅ * intChangeM j m₁ m₄ * intChangeN j m₅ m₃ *
              (intertwiningQ z m₄ * intertwiningQ (1 - z) m₅)) *
            ∑ m₂ ∈ intWeightParityFinset j n δ, intChangeN j m₄ m₂ * intChangeM j m₂ m₅ =
          (∑ m₅ ∈ Icc (-(j : ℤ)) j, if m₄ = m₅ then (2⁻¹ : ℂ) * ((-1 : ℂ) ^ m₄ * (-1 : ℂ) ^ m₅) *
            intChangeM j m₁ m₄ * intChangeN j m₅ m₃ *
            (intertwiningQ z m₄ * intertwiningQ (1 - z) m₅) else 0) +
          (∑ m₅ ∈ Icc (-(j : ℤ)) j, if -m₄ = m₅ then (2⁻¹ : ℂ) * ((-1 : ℂ) ^ m₄ * (-1 : ℂ) ^ m₅) *
            (-1 : ℂ) ^ ((j : ℤ) - m₄ + n - δ) * intChangeM j m₁ m₄ * intChangeN j m₅ m₃ *
            (intertwiningQ z m₄ * intertwiningQ (1 - z) m₅) else 0) := by
        rw [← Finset.sum_add_distrib]; refine sum_congr rfl fun m₅ hm₅ ↦ ?_
        rw [sum_parity_intChangeN_mul_M hm₄_bd (mem_Icc.mp hm₅), mul_add]
        congr 1 <;> split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq (Icc (-(j : ℤ)) j) m₄,
        Finset.sum_ite_eq (Icc (-(j : ℤ)) j) (-m₄), ite_eq_left_iff.mpr (fun hn ↦ (hn hm₄).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hnm₄_mem).elim)]
      have hsq4 : (-1 : ℂ) ^ m₄ * (-1 : ℂ) ^ m₄ = 1 := by
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
      have hsq4' : (-1 : ℂ) ^ m₄ * (-1 : ℂ) ^ (-m₄) = 1 := by rw [neg_one_zpow_neg, hsq4]
      have hQ_neg : intertwiningQ (1 - z) ((-m₄ : ℤ) : ℂ) = intertwiningQ (1 - z) m₄ := by
        rw [Int.cast_neg, intertwiningQ_neg]
      have hQ_prod : intertwiningQ z m₄ * intertwiningQ (1 - z) m₄ = c₀ :=
        hc₀_eq ▸ Complex.cauchyBetaKernel_intCast_mul_one_sub hz hz'
      have hN_flip : (-1 : ℂ) ^ ((j : ℤ) - m₄ + n - δ) * intChangeN j (-m₄) m₃ =
          (-1 : ℂ) ^ (n - m₃ - δ) * intChangeN j m₄ m₃ := by
        rw [show (j : ℤ) - m₄ + n - δ = (n - δ) + ((j : ℤ) - m₄) by ring,
          zpow_add₀ (by norm_num), mul_assoc, (intChangeN_neg_left hm₄_bd hm₃_bd).symm,
          ← mul_assoc, ← zpow_add₀ (by norm_num),
          show n - δ + m₃ = (n - m₃ - δ) + 2 * m₃ by ring, zpow_add₀ (by norm_num), zpow_mul]
        norm_num
      rw [hsq4, hsq4', hQ_neg, hQ_prod]
      linear_combination (2⁻¹ : ℂ) * c₀ * intChangeM j m₁ m₄ * hN_flip
    rw [hstep2, intChangeM_mul_N hm₁_bd hm₃_bd]
    split_ifs with heq
    · subst heq; rw [neg_one_zpow_even hm₁_ev]; ring
    · ring
  have hdiv : ∑ m₂ ∈ intWeightParityFinset j n δ,
        normalizedS j m₁ m₂ z * normalizedS j m₂ m₃ (1 - z) =
      (∑ m₂ ∈ intWeightParityFinset j n δ,
        intIntertwiningS j m₁ m₂ z * intIntertwiningS j m₂ m₃ (1 - z)) / c₀ := by
    rw [Finset.sum_div]; exact sum_congr rfl fun m₂ _ ↦ by simp only [normalizedS_def, c₀]; ring
  rw [hdiv, hunnorm, mul_div_cancel_left₀ _ hc₀_ne]

end KernelsAndInvolution

/-! ### 2. Closed-Form ${}_3F_2(1)$ and Discrete Hahn Polynomial Representations -/

section ClosedForm3F2AndHahn

private lemma sum_coeff_one_add_mul_one_sub_mul_pow (d p : ℕ) (hp : p ≤ d)
    (u : ℂ[X]) {v : ℂ[X]} (hv : v ≠ 0) :
    ∑ k ∈ range (d + 1),
        C (((1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)).coeff k) *
          u ^ k * v ^ (d - k) = (v + u) ^ p * (v - u) ^ (d - p) := by
  let P : ℂ[X] := (1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)
  have hdeg : P.natDegree ≤ d := by
    have h1 : ((1 + Polynomial.X : ℂ[X]) ^ p).natDegree ≤ p := by simp
    have h2 : ((1 - Polynomial.X : ℂ[X]) ^ (d - p)).natDegree ≤ d - p :=
      natDegree_pow_le.trans (by simp [sub_eq_add_neg])
    exact natDegree_mul_le.trans ((Nat.add_le_add h1 h2).trans (by omega))
  let ι : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  let Q : (RatFunc ℂ)[X] := P.map (algebraMap ℂ (RatFunc ℂ))
  have hv' : ι v ≠ 0 := by simpa [ι] using (IsFractionRing.injective ℂ[X] (RatFunc ℂ)).ne hv
  have hQ_eval : Q.eval (ι u / ι v) = ∑ k ∈ range (d + 1), Q.coeff k * (ι u / ι v) ^ k :=
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hdeg)) _
  have hmul : ι v ^ d * Q.eval (ι u / ι v) =
      ∑ k ∈ range (d + 1), Q.coeff k * ι u ^ k * ι v ^ (d - k) := by
    rw [hQ_eval, Finset.mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [div_pow, show ι v ^ d = ι v ^ k * ι v ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hkd]]
    field_simp [pow_ne_zero k hv']
  have hQ_prod : Q = (1 + Polynomial.X) ^ p * (1 - Polynomial.X) ^ (d - p) := by
    simp [Q, P, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub]
  have hval : ι v ^ d * Q.eval (ι u / ι v) = (ι v + ι u) ^ p * (ι v - ι u) ^ (d - p) := by
    rw [hQ_prod, eval_mul, eval_pow, eval_pow, eval_add, eval_sub, eval_one, eval_X,
      show ι v ^ d = ι v ^ p * ι v ^ (d - p) by rw [← pow_add, Nat.add_sub_of_le hp],
      mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_add, mul_sub, mul_one, mul_div_cancel₀ _ hv']
  have hsum : ι (∑ k ∈ range (d + 1), C (P.coeff k) * u ^ k * v ^ (d - k)) =
      ∑ k ∈ range (d + 1), Q.coeff k * ι u ^ k * ι v ^ (d - k) := by
    rw [map_sum]; refine sum_congr rfl fun k _ ↦ ?_; simp only [map_mul, map_pow, Q, coeff_map]; rfl
  apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  change ι (∑ k ∈ range (d + 1), C (P.coeff k) * u ^ k * v ^ (d - k)) =
    ι ((v + u) ^ p * (v - u) ^ (d - p))
  rw [hsum, ← hmul, hval]; simp only [map_mul, map_pow, map_add, map_sub]

private lemma sum_m4_intChangeM_mul_N_exp {j : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) (θ : ℝ) :
    ∑ m₄ ∈ Icc (-(j : ℤ)) j,
        intChangeM j m₁ m₄ * intChangeN j m₄ m₂ * (-1 : ℂ) ^ m₄ *
          exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ)) =
      (intWeightNorm j m₂ / intWeightNorm j m₁) * I ^ (-m₁ - m₂) *
        ((C (Real.cos θ : ℂ) + C (-I * (Real.sin θ : ℂ)) * Polynomial.X) ^ (j - m₁).toNat *
          (C (I * (Real.sin θ : ℂ)) + C (-(Real.cos θ : ℂ)) * Polynomial.X) ^
            (j + m₁).toNat).coeff (j - m₂).toNat := by
  set p₁ := (j - m₁).toNat; set q₁ := (j + m₁).toNat; set p₂ := (j - m₂).toNat
  let u : ℂ[X] := C (exp (-I * (θ : ℂ))) * (1 + Polynomial.X)
  let v : ℂ[X] := C (exp (I * (θ : ℂ))) * (1 - Polynomial.X)
  have hv : v ≠ 0 := fun h ↦ by
    have he := congrArg (eval 0) h; simp [v] at he
  have hpoly := congrArg (fun Q : ℂ[X] ↦ Q.coeff p₂)
    (sum_coeff_one_add_mul_one_sub_mul_pow (2 * j) p₁ (by omega) u hv)
  rw [finsetSum_coeff, show 2 * j - p₁ = q₁ by omega] at hpoly
  have hexp1 : exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) := by
    rw [mul_comm I, exp_mul_I, ofReal_cos, ofReal_sin]; ring
  have hexp2 : exp (-I * (θ : ℂ)) = (Real.cos θ : ℂ) - I * (Real.sin θ : ℂ) := by
    rw [show -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]; ring
  have hvu_add : v + u = C 2 * (C (Real.cos θ : ℂ) + C (-I * (Real.sin θ : ℂ)) * Polynomial.X) := by
    dsimp only [u, v]; rw [hexp1, hexp2]; simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hvu_sub : v - u =
      C 2 * (C (I * (Real.sin θ : ℂ)) + C (-(Real.cos θ : ℂ)) * Polynomial.X) := by
    dsimp only [u, v]; rw [hexp1, hexp2]; simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have h2pull : (C (2 : ℂ) * (C (Real.cos θ : ℂ) + C (-I * (Real.sin θ : ℂ)) * Polynomial.X)) ^ p₁ *
      (C (2 : ℂ) * (C (I * (Real.sin θ : ℂ)) + C (-(Real.cos θ : ℂ)) * Polynomial.X)) ^ q₁ =
      C ((2 : ℂ) ^ (2 * j)) *
        ((C (Real.cos θ : ℂ) + C (-I * (Real.sin θ : ℂ)) * Polynomial.X) ^ p₁ *
          (C (I * (Real.sin θ : ℂ)) + C (-(Real.cos θ : ℂ)) * Polynomial.X) ^ q₁) := by
    rw [mul_pow, mul_pow, ← map_pow C (2 : ℂ) p₁, ← map_pow C (2 : ℂ) q₁,
      mul_mul_mul_comm, ← map_mul, ← pow_add, show p₁ + q₁ = 2 * j by omega]
  rw [hvu_add, hvu_sub, h2pull, coeff_C_mul] at hpoly
  have hbij : ∑ m ∈ Icc (-(j : ℤ)) j, intChangeM j m₁ m * intChangeN j m m₂ * (-1 : ℂ) ^ m *
        exp (I * (2 * (m : ℂ)) * (θ : ℂ)) =
      ∑ p₄ ∈ range (2 * j + 1), intChangeM j m₁ ((j : ℤ) - p₄) *
        intChangeN j ((j : ℤ) - p₄) m₂ * (-1 : ℂ) ^ ((j : ℤ) - p₄) *
        exp (I * (2 * (((j : ℤ) - (p₄ : ℤ) : ℤ) : ℂ)) * (θ : ℂ)) :=
    sum_bij (fun m _ ↦ (j - m).toNat) (fun m hm ↦ by have := mem_Icc.mp hm; simp; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by have := mem_Icc.mp hm₁; have := mem_Icc.mp hm₂; omega)
      (fun p hp ↦ ⟨(j : ℤ) - p, mem_Icc.mpr ⟨by have := mem_range.mp hp; omega, by omega⟩,
        by have := mem_range.mp hp; omega⟩)
      (fun m hm ↦ by have := mem_Icc.mp hm; rw [show (j : ℤ) - ((j - m).toNat : ℤ) = m by omega])
  have hsum : ∑ p₄ ∈ range (2 * j + 1), intChangeM j m₁ ((j : ℤ) - p₄) *
        intChangeN j ((j : ℤ) - p₄) m₂ * (-1 : ℂ) ^ ((j : ℤ) - p₄) *
        exp (I * (2 * (((j : ℤ) - (p₄ : ℤ) : ℤ) : ℂ)) * (θ : ℂ)) =
      (intWeightNorm j m₂ / intWeightNorm j m₁) * I ^ (-m₁ - m₂) * (2⁻¹ : ℂ) ^ (2 * j) *
        ∑ p₄ ∈ range (2 * j + 1),
          (C (((1 + Polynomial.X : ℂ[X]) ^ p₁ * (1 - Polynomial.X : ℂ[X]) ^ q₁).coeff p₄) *
            u ^ p₄ * v ^ (2 * j - p₄)).coeff p₂ := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun p₄ hp₄ ↦ ?_
    have hp₄_lt := mem_range.mp hp₄
    set m₄ : ℤ := (j : ℤ) - p₄
    have hm₄ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j := ⟨by omega, by omega⟩
    rw [intChangeM_eq_polyCoeff hm₁ hm₄, intChangeN_eq_neg_one_mul_M hm₄ hm₂,
      intChangeM_eq_polyCoeff hm₄ hm₂]
    have hw : (intWeightNorm j m₄ / intWeightNorm j m₁) *
        (intWeightNorm j m₂ / intWeightNorm j m₄) = intWeightNorm j m₂ / intWeightNorm j m₁ := by
      field_simp [intWeightNorm_ne_zero hm₄, intWeightNorm_ne_zero hm₁]
    have hI : I ^ (-m₁ + m₄) * (-1 : ℂ) ^ (m₄ - m₂) * I ^ (-m₄ + m₂) * (-1 : ℂ) ^ m₄ =
        I ^ (-m₁ - m₂) := by
      have hi2 : (I : ℂ) ^ (2 : ℤ) = -1 := by norm_num
      have hs : (-1 : ℂ) ^ (m₄ - m₂) * (-1 : ℂ) ^ m₄ = (-1 : ℂ) ^ (-m₂) := by
        rw [← zpow_add₀ (by norm_num), show m₄ - m₂ + m₄ = -m₂ + 2 * m₄ by ring,
          zpow_add₀ (by norm_num), zpow_mul]; norm_num
      have hsI : I ^ (-m₁ + m₄) * I ^ (-m₄ + m₂) = I ^ (-m₁ - m₂) * (-1 : ℂ) ^ m₂ := by
        rw [← zpow_add₀ I_ne_zero, show (-m₁ + m₄) + (-m₄ + m₂) = (-m₁ - m₂) + 2 * m₂ by ring,
          zpow_add₀ I_ne_zero, zpow_mul, hi2]
      calc _ = (I ^ (-m₁ + m₄) * I ^ (-m₄ + m₂)) * ((-1 : ℂ) ^ (m₄ - m₂) * (-1 : ℂ) ^ m₄) := by ring
        _ = I ^ (-m₁ - m₂) * ((-1 : ℂ) ^ m₂ * (-1 : ℂ) ^ (-m₂)) := by rw [hsI, hs]; ring
        _ = _ := by rw [neg_one_zpow_neg, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
    have huv : (C (((1 + Polynomial.X : ℂ[X]) ^ p₁ * (1 - Polynomial.X : ℂ[X]) ^ q₁).coeff p₄) *
          u ^ p₄ * v ^ (2 * j - p₄)).coeff p₂ =
        (((1 + Polynomial.X : ℂ[X]) ^ p₁ * (1 - Polynomial.X : ℂ[X]) ^ q₁).coeff p₄) *
          (((1 + Polynomial.X : ℂ[X]) ^ p₄ *
            (1 - Polynomial.X : ℂ[X]) ^ (2 * j - p₄)).coeff p₂) *
          exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ)) := by
      dsimp only [u, v]
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow,
        show C (((1 + Polynomial.X : ℂ[X]) ^ p₁ * (1 - Polynomial.X : ℂ[X]) ^ q₁).coeff p₄) *
            (C (exp (-I * (θ : ℂ)) ^ p₄) * (1 + Polynomial.X) ^ p₄) *
            (C (exp (I * (θ : ℂ)) ^ (2 * j - p₄)) * (1 - Polynomial.X) ^ (2 * j - p₄)) =
          C ((((1 + Polynomial.X : ℂ[X]) ^ p₁ * (1 - Polynomial.X : ℂ[X]) ^ q₁).coeff p₄) *
            (exp (-I * (θ : ℂ)) ^ p₄ * exp (I * (θ : ℂ)) ^ (2 * j - p₄))) *
            ((1 + Polynomial.X) ^ p₄ * (1 - Polynomial.X) ^ (2 * j - p₄)) by
          simp only [map_mul]; ring,
        coeff_C_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      rw [show (p₄ : ℂ) * (-I * (θ : ℂ)) + ((2 * j - p₄ : ℕ) : ℂ) * (I * (θ : ℂ)) =
          I * (2 * (m₄ : ℂ)) * (θ : ℂ) by
        rw [Nat.cast_sub (by omega : p₄ ≤ 2 * j)]; dsimp only [m₄]; push_cast; ring]; ring
    have h2jj : (2⁻¹ : ℂ) ^ j * (2⁻¹ : ℂ) ^ j = (2⁻¹ : ℂ) ^ (2 * j) := by rw [← pow_add, two_mul]
    rw [huv, show (j - m₄).toNat = p₄ by omega, show (j + m₄).toNat = 2 * j - p₄ by omega]
    calc _ = ((intWeightNorm j m₄ / intWeightNorm j m₁) *
                (intWeightNorm j m₂ / intWeightNorm j m₄)) *
              (I ^ (-m₁ + m₄) * (-1 : ℂ) ^ (m₄ - m₂) * I ^ (-m₄ + m₂) * (-1 : ℂ) ^ m₄) *
              ((2⁻¹ : ℂ) ^ j * (2⁻¹ : ℂ) ^ j) *
              (((1 + Polynomial.X : ℂ[X]) ^ p₁ * (1 - Polynomial.X : ℂ[X]) ^ q₁).coeff p₄ *
                ((1 + Polynomial.X : ℂ[X]) ^ p₄ *
                  (1 - Polynomial.X : ℂ[X]) ^ (2 * j - p₄)).coeff p₂) *
              exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ)) := by ring
      _ = _ := by rw [hw, hI, h2jj]; ring
  rw [hbij, hsum, hpoly]
  have h2cancel : (2⁻¹ : ℂ) ^ (2 * j) * (2 : ℂ) ^ (2 * j) = 1 :=
    inv_pow (2 : ℂ) (2 * j) ▸ inv_mul_cancel₀ (pow_ne_zero (2 * j) two_ne_zero)
  linear_combination (intWeightNorm j m₂ / intWeightNorm j m₁) * I ^ (-m₁ - m₂) *
    ((C (Real.cos θ : ℂ) + C (-I * (Real.sin θ : ℂ)) * Polynomial.X) ^ p₁ *
      (C (I * (Real.sin θ : ℂ)) + C (-(Real.cos θ : ℂ)) * Polynomial.X) ^ q₁).coeff p₂ * h2cancel

private lemma integrableOn_Ioo_cos_cpow_mul_sin_even_pow {w : ℂ} (hw : 1 / 2 < w.re) (r : ℕ) :
    IntegrableOn (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.sin θ : ℂ) ^ (2 * r))
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  induction r generalizing w with
  | zero =>
    exact (Complex.integrableOn_Ioo_cos_cpow_mul_exp (a := 2 * w - 2) (b := 0)
      (by simp; linarith)).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  | succ r ihr =>
    refine ((ihr hw).sub (ihr (w := w + 1) (by simp; linarith))).congr_fun
      (fun θ hθ ↦ ?_) measurableSet_Ioo
    have hc : (Real.cos θ : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
    have hs2 : (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 := by exact_mod_cast Real.sin_sq θ
    have hcp : (Real.cos θ : ℂ) ^ (2 * (w + 1) - 2) =
        (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.cos θ : ℂ) ^ 2 := by
      rw [show 2 * (w + 1) - 2 = (2 * w - 2) + (2 : ℕ) by push_cast; ring,
        cpow_add _ _ hc, cpow_natCast]
    simp only [Pi.sub_apply]
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, hs2, hcp]; ring

private lemma integral_Ioo_cos_cpow_mul_sin_even_pow {w : ℂ} (hw : 1 / 2 < w.re) (r : ℕ) :
    ∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.sin θ : ℂ) ^ (2 * r) =
      Complex.Gamma (w - 1 / 2) * Complex.Gamma ((r : ℂ) + 1 / 2) /
        Complex.Gamma (w + (r : ℂ)) := by
  induction r generalizing w with
  | zero =>
    have h0 := Complex.integral_Ioo_cos_cpow_mul_exp (a := 2 * w - 2) (b := 0) (by simp; linarith)
    have hc : (∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.sin θ : ℂ) ^ (2 * 0)) =
        ∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Real.cos θ : ℂ) ^ (2 * w - 2) * exp (I * 0 * (θ : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp
    have hker := Complex.cauchyBetaKernel_zero fun k hk ↦ by
      have := congrArg re hk; simp at this; linarith
    rw [Complex.cauchyBetaKernel_def, add_zero, sub_zero] at hker
    have hgh : Complex.Gamma ((0 : ℕ) + (1 / 2 : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
      rw [Nat.cast_zero, zero_add, Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
        ofReal_cpow Real.pi_pos.le, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring]
    rw [hc, h0, show -(2 * w - 2) = 2 - 2 * w by ring, show 2 * w - 2 + 1 = 2 * w - 1 by ring,
      show (2 * w - 2 + 0) / 2 + 1 = w by ring, show (2 * w - 2 - 0) / 2 + 1 = w by ring,
      hker, hgh, Nat.cast_zero, add_zero, mul_comm]
  | succ r ihr =>
    have hw1 : 1 / 2 < (w + 1).re := by simp; linarith
    have hsplit : (∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.sin θ : ℂ) ^ (2 * (r + 1))) =
        (∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.sin θ : ℂ) ^ (2 * r)) -
        (∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Real.cos θ : ℂ) ^ (2 * (w + 1) - 2) * (Real.sin θ : ℂ) ^ (2 * r)) := by
      rw [← integral_sub (integrableOn_Ioo_cos_cpow_mul_sin_even_pow hw r)
        (integrableOn_Ioo_cos_cpow_mul_sin_even_pow hw1 r)]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hc : (Real.cos θ : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
      have hs2 : (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 := by
        exact_mod_cast Real.sin_sq θ
      have hcp : (Real.cos θ : ℂ) ^ (2 * (w + 1) - 2) =
          (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.cos θ : ℂ) ^ 2 := by
        rw [show 2 * (w + 1) - 2 = (2 * w - 2) + (2 : ℕ) by push_cast; ring,
          cpow_add _ _ hc, cpow_natCast]
      change (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.sin θ : ℂ) ^ (2 * (r + 1)) =
        (Real.cos θ : ℂ) ^ (2 * w - 2) * (Real.sin θ : ℂ) ^ (2 * r) -
        (Real.cos θ : ℂ) ^ (2 * (w + 1) - 2) * (Real.sin θ : ℂ) ^ (2 * r)
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, hs2, hcp]; ring
    rw [hsplit, ihr hw, ihr hw1]
    have hwr : w + (r : ℂ) ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
    have hwh : w - 1 / 2 ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
    have hr : (r : ℂ) + 1 / 2 ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
    have hG1 : Complex.Gamma (w + ((r + 1 : ℕ) : ℂ)) = (w + (r : ℂ)) * Complex.Gamma (w + r) := by
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hwr]
    have hG2 : Complex.Gamma (w + 1 - 1 / 2) = (w - 1 / 2) * Complex.Gamma (w - 1 / 2) := by
      rw [show w + 1 - (1 / 2 : ℂ) = (w - 1 / 2) + 1 by ring, Complex.Gamma_add_one _ hwh]
    have hG3 : Complex.Gamma (((r + 1 : ℕ) : ℂ) + 1 / 2) =
        ((r : ℂ) + 1 / 2) * Complex.Gamma ((r : ℂ) + 1 / 2) := by
      rw [show ((r + 1 : ℕ) : ℂ) + 1 / 2 = ((r : ℂ) + 1 / 2) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hr]
    have hGwr0 : Complex.Gamma (w + (r : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [show w + 1 + (r : ℂ) = w + ((r + 1 : ℕ) : ℂ) by push_cast; ring, hG1, hG2, hG3]
    field_simp [hwr, hGwr0]; ring

private lemma gamma_mul_ascPochhammer_halfInt (s : ℤ) (k : ℕ) :
    Complex.Gamma ((s : ℂ) + 1 / 2) * (ascPochhammer ℂ k).eval ((s : ℂ) + 1 / 2) =
      Complex.Gamma (((k : ℤ) + s : ℤ) + 1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (((k : ℤ) + s : ℤ) : ℂ) + (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
      have h2 : ((2 * ((k : ℤ) + s) + 1 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        simp only [Int.cast_add, Int.cast_natCast] at h0; linear_combination 2 * h0
      have h2z := Int.cast_injective h2; omega
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, mul_comm, Nat.cast_succ,
      show (((k : ℤ) + 1 + s : ℤ) : ℂ) + 1 / 2 = (((k : ℤ) + s : ℤ) : ℂ) + 1 / 2 + 1 by
        push_cast; ring, Complex.Gamma_add_one _ hne]
    push_cast; ring

private lemma gamma_mul_ascPochhammer_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    Complex.Gamma w * (ascPochhammer ℂ k).eval w = Complex.Gamma (w + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : w + (k : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg re h0; simp at this; linarith
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, mul_comm, Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one _ hne]

private lemma ascPoch_neg_natCast_eq (n l : ℕ) :
    (ascPochhammer ℂ l).eval (-(n : ℂ)) = (-1 : ℂ) ^ l * (n.choose l : ℂ) * (l ! : ℂ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

private lemma gamma_halfInt_refl (k : ℤ) :
    Complex.Gamma ((k : ℂ) + 1 / 2) * Complex.Gamma (1 - ((k : ℂ) + 1 / 2)) =
      (-1 : ℂ) ^ k * Real.pi := by
  rw [Complex.Gamma_mul_Gamma_one_sub]
  have hsin : Complex.sin (Real.pi * ((k : ℂ) + 1 / 2)) = (-1 : ℂ) ^ k := by
    rw [show (Real.pi : ℂ) * ((k : ℂ) + 1 / 2) = (((k : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_sin, Real.sin_add_pi_div_two, Real.cos_int_mul_pi, ofReal_zpow]
    push_cast; rfl
  rw [hsin, div_eq_mul_inv, ← zpow_neg_one, ← zpow_mul, mul_neg_one, neg_one_zpow_neg, mul_comm]

private lemma gamma_halfInt_ne_zero (k : ℤ) : Complex.Gamma ((k : ℂ) + 1 / 2) ≠ 0 := fun h0 ↦ by
  have h0' := congrArg (· * Complex.Gamma (1 - ((k : ℂ) + 1 / 2))) h0
  rw [zero_mul, gamma_halfInt_refl] at h0'
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) (ofReal_ne_zero.mpr Real.pi_ne_zero) h0'

private lemma ascPoch_halfInt_ne_zero (k : ℤ) (n : ℕ) :
    (ascPochhammer ℂ n).eval ((k : ℂ) + 1 / 2) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨r, _, hr⟩
  have h2 : ((2 * (k + r) + 1 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by push_cast; linear_combination 2 * hr
  have h2z := Int.cast_injective h2; omega

private lemma intIntertwiningS_eq_sum_gamma_of_re_gt {j : ℕ} {m₁ m₂ : ℤ} {s : ℤ} {z : ℂ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j)
    (hs : m₁ + m₂ = 2 * s) (hz : (j : ℝ) + 1 / 2 < z.re) :
    intIntertwiningS j m₁ m₂ z =
      (intWeightNorm j m₂ / intWeightNorm j m₁) *
        ∑ k ∈ range ((j - m₂).toNat + 1),
          if k ≤ (j - m₁).toNat ∧ (j - m₂).toNat - k ≤ (j + m₁).toNat then
            ((j - m₁).toNat.choose k : ℂ) *
              ((j + m₁).toNat.choose ((j - m₂).toNat - k) : ℂ) *
              (-1 : ℂ) ^ ((j - m₂).toNat - k) *
              (Complex.Gamma (z + ((j : ℤ) - s - k : ℤ) - 1 / 2) *
                Complex.Gamma (((k : ℤ) + s : ℤ) + 1 / 2) / Complex.Gamma (z + j))
          else 0 := by
  have hz_half : 1 / 2 < z.re := by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  have hterm_int : ∀ m₄ ∈ Icc (-(j : ℤ)) j, intertwiningQ z m₄ =
      ∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        (Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ)) := fun m₄ _ ↦ by
    have ht := Complex.integral_Ioo_cos_cpow_mul_exp (a := 2 * z - 2) (b := 2 * (m₄ : ℂ))
      (by simp; linarith)
    rw [intertwiningQ_def, ht, show -(2 * z - 2) = 2 - 2 * z by ring,
      show 2 * z - 2 + 1 = 2 * z - 1 by ring,
      show (2 * z - 2 + 2 * (m₄ : ℂ)) / 2 + 1 = z + m₄ by ring,
      show (2 * z - 2 - 2 * (m₄ : ℂ)) / 2 + 1 = z - m₄ by ring]
  have hint_fn : ∀ m₄ : ℤ, IntegrableOn
      (fun θ : ℝ ↦ intChangeM j m₁ m₄ * intChangeN j m₄ m₂ * (-1 : ℂ) ^ m₄ *
        ((Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ))))
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := fun m₄ ↦
    (Complex.integrableOn_Ioo_cos_cpow_mul_exp (a := 2 * z - 2) (b := 2 * (m₄ : ℂ))
      (by simp; linarith)).const_mul _
  set p₁ := (j - m₁).toNat; set q₁ := (j + m₁).toNat; set p₂ := (j - m₂).toNat
  have hS_int : intIntertwiningS j m₁ m₂ z = (intWeightNorm j m₂ / intWeightNorm j m₁) *
      ∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        (Real.cos θ : ℂ) ^ (2 * z - 2) * (I ^ (-m₁ - m₂) *
          ((C (Real.cos θ : ℂ) + C (-I * (Real.sin θ : ℂ)) * Polynomial.X) ^ p₁ *
            (C (I * (Real.sin θ : ℂ)) + C (-(Real.cos θ : ℂ)) * Polynomial.X) ^ q₁).coeff p₂) := by
    rw [intIntertwiningS_def]
    calc _ = ∑ m₄ ∈ Icc (-(j : ℤ)) j, ∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
            intChangeM j m₁ m₄ * intChangeN j m₄ m₂ * (-1 : ℂ) ^ m₄ *
              ((Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ))) :=
          sum_congr rfl fun m₄ hm₄ ↦ by rw [hterm_int m₄ hm₄, integral_const_mul]
      _ = ∫ θ in Set.Ioo (-Real.pi / 2) (Real.pi / 2), ∑ m₄ ∈ Icc (-(j : ℤ)) j,
            intChangeM j m₁ m₄ * intChangeN j m₄ m₂ * (-1 : ℂ) ^ m₄ *
              ((Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ))) :=
          (MeasureTheory.integral_finsetSum _ fun m₄ _ ↦ hint_fn m₄).symm
      _ = _ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          rw [show (∑ m₄ ∈ Icc (-(j : ℤ)) j, intChangeM j m₁ m₄ * intChangeN j m₄ m₂ *
              (-1 : ℂ) ^ m₄ * ((Real.cos θ : ℂ) ^ (2 * z - 2) *
                exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ)))) = (Real.cos θ : ℂ) ^ (2 * z - 2) *
              ∑ m₄ ∈ Icc (-(j : ℤ)) j, intChangeM j m₁ m₄ * intChangeN j m₄ m₂ * (-1 : ℂ) ^ m₄ *
                exp (I * (2 * (m₄ : ℂ)) * (θ : ℂ)) by
            rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
            sum_m4_intChangeM_mul_N_exp hm₁ hm₂ θ]; dsimp only [p₁, q₁, p₂]; ring
  have hI_pow : ∀ k : ℕ, k ≤ p₂ → p₂ - k ≤ q₁ →
      I ^ (-m₁ - m₂) * (-I : ℂ) ^ k * I ^ (q₁ - (p₂ - k)) = 1 := fun k _ hkq ↦ by
    have hi2 : (I : ℂ) ^ (2 : ℤ) = -1 := by norm_num
    rw [show (-I : ℂ) = (-1 : ℂ) * I by ring, mul_pow, ← zpow_natCast I, ← zpow_natCast I,
      ← zpow_natCast (-1 : ℂ), show (-m₁ - m₂ : ℤ) = -2 * s by omega,
      show ((q₁ - (p₂ - k) : ℕ) : ℤ) = 2 * s + k by omega]
    calc _ = (-1 : ℂ) ^ (k : ℤ) * (I ^ (-2 * s) * I ^ (k : ℤ) * I ^ (2 * s + k)) := by ring
      _ = (-1 : ℂ) ^ (k : ℤ) * I ^ (2 * (k : ℤ)) := by
          rw [← zpow_add₀ I_ne_zero, ← zpow_add₀ I_ne_zero]; congr 2; ring
      _ = 1 := by rw [zpow_mul, hi2, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  let termFn : ℕ → ℝ → ℂ := fun k θ ↦ if k ≤ p₁ ∧ p₂ - k ≤ q₁ then
      (p₁.choose k : ℂ) * (q₁.choose (p₂ - k) : ℂ) * (-1 : ℂ) ^ (p₂ - k) *
        ((Real.cos θ : ℂ) ^ (2 * (z + ((j : ℤ) - s - k).toNat) - 2) *
          (Real.sin θ : ℂ) ^ (2 * ((k : ℤ) + s).toNat)) else 0
  have hterm_int : ∀ k ∈ range (p₂ + 1),
      IntegrableOn (termFn k) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := fun k _ ↦ by
    dsimp only [termFn]; split_ifs
    · exact (integrableOn_Ioo_cos_cpow_mul_sin_even_pow (by simp; linarith) _).const_mul _
    · exact integrableOn_zero
  have hpoly_Ioo : Set.EqOn
      (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ (2 * z - 2) * (I ^ (-m₁ - m₂) *
        ((C (Real.cos θ : ℂ) + C (-I * (Real.sin θ : ℂ)) * Polynomial.X) ^ p₁ *
          (C (I * (Real.sin θ : ℂ)) + C (-(Real.cos θ : ℂ)) * Polynomial.X) ^ q₁).coeff p₂))
      (fun θ : ℝ ↦ ∑ k ∈ range (p₂ + 1), termFn k θ)
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := fun θ hθ ↦ by
    have hcos_ne : (Real.cos θ : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
    dsimp only [termFn]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum, Finset.mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hk2 : k ≤ p₂ := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_C_add_C_mul_X_pow, coeff_C_add_C_mul_X_pow]
    split_ifs with hkp
    · have hdk : p₁ - k + (p₂ - k) = 2 * ((j : ℤ) - s - k).toNat := by omega
      have hrk : k + (q₁ - (p₂ - k)) = 2 * ((k : ℤ) + s).toNat := by omega
      have hcos_split : (Real.cos θ : ℂ) ^ (2 * z - 2) * (Real.cos θ : ℂ) ^ (p₁ - k) *
            (Real.cos θ : ℂ) ^ (p₂ - k) =
          (Real.cos θ : ℂ) ^ (2 * (z + ((j : ℤ) - s - k).toNat) - 2) := by
        rw [mul_assoc, ← pow_add, hdk, ← cpow_natCast, ← cpow_add _ _ hcos_ne]; congr 1; push_cast
        ring
      have hsin_split : (Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ (q₁ - (p₂ - k)) =
          (Real.sin θ : ℂ) ^ (2 * ((k : ℤ) + s).toNat) := by rw [← pow_add, hrk]
      rw [mul_pow, mul_pow, show (-(Real.cos θ : ℂ)) ^ (p₂ - k) =
          (-1 : ℂ) ^ (p₂ - k) * (Real.cos θ : ℂ) ^ (p₂ - k) by rw [neg_eq_neg_one_mul, mul_pow]]
      calc _ = (p₁.choose k : ℂ) * (q₁.choose (p₂ - k) : ℂ) * (-1 : ℂ) ^ (p₂ - k) *
              (I ^ (-m₁ - m₂) * (-I : ℂ) ^ k * I ^ (q₁ - (p₂ - k))) *
              ((Real.cos θ : ℂ) ^ (2 * z - 2) * (Real.cos θ : ℂ) ^ (p₁ - k) *
                (Real.cos θ : ℂ) ^ (p₂ - k)) *
              ((Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ (q₁ - (p₂ - k))) := by ring
        _ = _ := by rw [hI_pow k hk2 hkp.2, mul_one, hcos_split, hsin_split]; ring
    · by_cases hk1 : k ≤ p₁
      · rw [Nat.choose_eq_zero_of_lt (by omega : q₁ < p₂ - k)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : p₁ < k)]; simp
  rw [hS_int, setIntegral_congr_fun measurableSet_Ioo hpoly_Ioo,
    MeasureTheory.integral_finsetSum _ hterm_int]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  dsimp only [termFn]; split_ifs with hkp
  · rw [integral_const_mul, integral_Ioo_cos_cpow_mul_sin_even_pow (by simp; linarith)]
    dsimp only [p₁, q₁, p₂] at *
    have hk2 : k ≤ p₂ := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1 : (((j : ℤ) - s - k).toNat : ℂ) = ((j : ℤ) - s - k : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    have h2 : (((k : ℤ) + s).toNat : ℂ) = ((k : ℤ) + s : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [h1, h2, show z + (((j : ℤ) - s - k : ℤ) : ℂ) + (((k : ℤ) + s : ℤ) : ℂ) = z + j by
      push_cast; ring]
  · simp

private lemma intIntertwiningS_eq_terminating3F2_of_re_gt {j : ℕ} {m₁ m₂ : ℤ} {z : ℂ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j)
    (heven : Even (m₁ + m₂)) (hz : (j : ℝ) + 1 / 2 < z.re) :
    intIntertwiningS j m₁ m₂ z =
      ((-1 : ℂ) ^ ((m₁ + m₂) / 2) * ((2 * j)! : ℂ) * Real.pi /
          (intWeightNorm j m₁ * intWeightNorm j m₂)) *
        (Complex.Gamma ((2 * z - m₁ + m₂ - 1) / 2) /
          (Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) *
            Complex.Gamma (j + z))) *
        Hypergeometric.terminatingGeneralized (j + m₁).toNat
          ![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j]
          ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] 1 := by
  rcases heven with ⟨s, hs⟩
  have hs' : m₁ + m₂ = 2 * s := by omega
  have hs_div : (m₁ + m₂) / 2 = s := by omega
  set p₁ := (j - m₁).toNat; set q₁ := (j + m₁).toNat; set p₂ := (j - m₂).toNat
  set A : ℂ := z + (-(m₁ : ℂ) + (m₂ : ℂ) - 1) / 2
  set E₀ : ℂ := -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2
  have hA_re : 0 < A.re := by
    have h1 : A.re = z.re + ((-m₁ + m₂ - 1 : ℝ) / 2) := by
      dsimp only [A]; simp [add_re, sub_re, neg_re, div_ofNat_re]
    have h2 : (-2 * (j : ℝ)) ≤ -m₁ + m₂ := by exact_mod_cast (by omega : -2 * (j : ℤ) ≤ -m₁ + m₂)
    linarith
  set d₀ : ℤ := -(j : ℤ) + (m₂ - m₁) / 2
  have hd0_shift : (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) = (d₀ : ℂ) + 1 / 2 := by
    obtain ⟨t, ht⟩ : Even (m₂ - m₁) := ⟨s - m₁, by omega⟩
    have h2 : -(m₁ : ℂ) + (m₂ : ℂ) = 2 * t := by exact_mod_cast (by omega : -m₁ + m₂ = 2 * t)
    dsimp only [d₀]; rw [show (m₂ - m₁) / 2 = t by omega]; push_cast; linear_combination h2 / 2
  have hE0_eq : E₀ = (d₀ : ℂ) + 1 / 2 := by dsimp only [E₀]; rw [← hd0_shift]; push_cast; ring
  have hG_E0_ne : Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) ≠ 0 :=
    hd0_shift ▸ gamma_halfInt_ne_zero d₀
  have hRHS_poch : (ascPochhammer ℂ p₂).eval (-((2 * j : ℕ) : ℂ)) ≠ 0 ∧
      (ascPochhammer ℂ p₂).eval E₀ ≠ 0 := by
    refine ⟨?_, hE0_eq ▸ ascPoch_halfInt_ne_zero d₀ p₂⟩
    rw [ascPoch_neg_natCast_eq]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))
      (Nat.cast_ne_zero.mpr p₂.factorial_ne_zero)
  have h3F2_rev : Hypergeometric.terminatingGeneralized q₁
        ![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j] ![-((2 * j : ℕ) : ℂ), E₀] 1 =
      Hypergeometric.terminatingGeneralized p₂
        ![-(p₂ : ℂ), -(q₁ : ℂ), -(j : ℂ) + z - 1] ![-((2 * j : ℕ) : ℂ), E₀] 1 := by
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := ![2, 1, 0], invFun := ![2, 1, 0],
        left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
    have hp2c : -(p₂ : ℂ) = (m₂ : ℂ) - j := by exact_mod_cast (by omega : -((p₂ : ℕ) : ℤ) = m₂ - j)
    have hq1c : -(q₁ : ℂ) = -(j : ℂ) - m₁ := by
      exact_mod_cast (by omega : -((q₁ : ℕ) : ℤ) = -j - m₁)
    have hperm : (![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j] : Fin 3 → ℂ) =
        ![-(p₂ : ℂ), -(q₁ : ℂ), -(j : ℂ) + z - 1] ∘ σ := by
      funext i; fin_cases i <;> simp [σ, hp2c, hq1c]
    rw [hperm, Hypergeometric.terminatingGeneralized_comp_perm_upper]
    rcases le_or_gt q₁ p₂ with hle | hlt
    · exact (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 1) (m := q₁) (M := p₂)
        (a := ![-(p₂ : ℂ), -(q₁ : ℂ), -(j : ℂ) + z - 1])
        ![-((2 * j : ℕ) : ℂ), E₀] 1 rfl hle).trans
        (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 0) (m := p₂) (M := p₂)
          (a := ![-(p₂ : ℂ), -(q₁ : ℂ), -(j : ℂ) + z - 1])
          ![-((2 * j : ℕ) : ℂ), E₀] 1 rfl le_rfl).symm
    · exact (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 1) (m := q₁) (M := q₁)
        (a := ![-(p₂ : ℂ), -(q₁ : ℂ), -(j : ℂ) + z - 1])
        ![-((2 * j : ℕ) : ℂ), E₀] 1 rfl le_rfl).trans
        (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 0) (m := p₂) (M := q₁)
          (a := ![-(p₂ : ℂ), -(q₁ : ℂ), -(j : ℂ) + z - 1])
          ![-((2 * j : ℕ) : ℂ), E₀] 1 rfl hlt.le).symm
  rw [h3F2_rev, intIntertwiningS_eq_sum_gamma_of_re_gt hm₁ hm₂ hs' hz]
  have hth := Hypergeometric.thomae_terminating_3F2_sum p₂
    (-(q₁ : ℂ)) (-(j : ℂ) + z - 1) (-((2 * j : ℕ) : ℂ)) E₀
  have hp1c : (p₁ : ℂ) = (j : ℂ) - m₁ := by exact_mod_cast (by omega : (p₁ : ℤ) = j - m₁)
  have hq1c : (q₁ : ℂ) = (j : ℂ) + m₁ := by exact_mod_cast (by omega : (q₁ : ℤ) = j + m₁)
  have hp2c : (p₂ : ℂ) = (j : ℂ) - m₂ := by exact_mod_cast (by omega : (p₂ : ℕ) = (j : ℤ) - m₂)
  have hE0_sub : E₀ - (-(q₁ : ℂ)) = (s : ℂ) + 1 / 2 := by
    dsimp only [E₀]; rw [hq1c]
    have hhs : (m₁ + m₂ : ℂ) = 2 * s := by exact_mod_cast hs'
    linear_combination hhs / 2
  have hD_sub : -((2 * j : ℕ) : ℂ) - (-(q₁ : ℂ)) = -(p₁ : ℂ) := by
    rw [hp1c, hq1c, Nat.cast_mul]; push_cast; ring
  have hDE_sub : -((2 * j : ℕ) : ℂ) + E₀ - (-(q₁ : ℂ)) - (-(j : ℂ) + z - 1) =
      1 - A - (p₂ : ℂ) := by dsimp only [A, E₀]; rw [hq1c, hp2c, Nat.cast_mul]; push_cast; ring
  rw [hE0_sub, hD_sub, hDE_sub] at hth
  have hlhs_th : Hypergeometric.terminatingGeneralized p₂
        ![-(p₂ : ℂ), -(q₁ : ℂ), -(j : ℂ) + z - 1] ![-((2 * j : ℕ) : ℂ), E₀] 1 *
      ((ascPochhammer ℂ p₂).eval (-((2 * j : ℕ) : ℂ)) * (ascPochhammer ℂ p₂).eval E₀) =
      ∑ k ∈ range (p₂ + 1), (p₂.choose k : ℂ) * (-1 : ℂ) ^ k *
        (ascPochhammer ℂ k).eval (-(q₁ : ℂ)) * (ascPochhammer ℂ k).eval (-(j : ℂ) + z - 1) *
        (ascPochhammer ℂ (p₂ - k)).eval (-((2 * j : ℕ) : ℂ) + k) *
        (ascPochhammer ℂ (p₂ - k)).eval (E₀ + k) := by
    rw [Hypergeometric.terminatingGeneralized_def, Finset.sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkp2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hdk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkp2 hRHS_poch.1
    have hek := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkp2 hRHS_poch.2
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hds : (ascPochhammer ℂ p₂).eval (-((2 * j : ℕ) : ℂ)) =
        (ascPochhammer ℂ k).eval (-((2 * j : ℕ) : ℂ)) *
          (ascPochhammer ℂ (p₂ - k)).eval (-((2 * j : ℕ) : ℂ) + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkp2, Hypergeometric.ascPochhammer_eval_add]
    have hes : (ascPochhammer ℂ p₂).eval E₀ =
        (ascPochhammer ℂ k).eval E₀ * (ascPochhammer ℂ (p₂ - k)).eval (E₀ + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkp2, Hypergeometric.ascPochhammer_eval_add]
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [ascPoch_neg_natCast_eq p₂ k, hds, hes]; field_simp [hkf, hdk, hek]
  have hRHS_eq_sum : (∑ k ∈ range (p₂ + 1),
        (p₂.choose k : ℂ) * (ascPochhammer ℂ k).eval (-(p₁ : ℂ)) *
          (ascPochhammer ℂ k).eval ((s : ℂ) + 1 / 2) *
          (ascPochhammer ℂ (p₂ - k)).eval (1 - A - (p₂ : ℂ) + k) *
          (ascPochhammer ℂ (p₂ - k)).eval (-(q₁ : ℂ))) *
      (Complex.Gamma A * Complex.Gamma ((s : ℂ) + 1 / 2) / Complex.Gamma (z + j)) =
      (-1 : ℂ) ^ p₂ * (p₂ ! : ℂ) * ∑ k ∈ range (p₂ + 1),
        if k ≤ p₁ ∧ p₂ - k ≤ q₁ then
          (p₁.choose k : ℂ) * (q₁.choose (p₂ - k) : ℂ) * (-1 : ℂ) ^ (p₂ - k) *
            (Complex.Gamma (z + ((j : ℤ) - s - k : ℤ) - 1 / 2) *
              Complex.Gamma (((k : ℤ) + s : ℤ) + 1 / 2) / Complex.Gamma (z + j))
        else 0 := by
    rw [Finset.sum_mul, Finset.mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkp2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [ascPoch_neg_natCast_eq p₁ k, ascPoch_neg_natCast_eq q₁ (p₂ - k)]
    split_ifs with hkp
    · have hrefl := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (p₂ - k) A
      rw [show 1 - A - ((p₂ - k : ℕ) : ℂ) = 1 - A - (p₂ : ℂ) + k by
        rw [Nat.cast_sub hkp2]; ring] at hrefl
      have hGA_shift : Complex.Gamma A * (ascPochhammer ℂ (p₂ - k)).eval A =
          Complex.Gamma (z + ((j : ℤ) - s - k : ℤ) - 1 / 2) := by
        rw [gamma_mul_ascPochhammer_of_re_pos hA_re]; congr 1
        dsimp only [A]; rw [Nat.cast_sub hkp2, hp2c]
        have hhs : (m₁ + m₂ : ℂ) = 2 * s := by exact_mod_cast hs'
        have harg : (j : ℂ) - k - (((j : ℤ) - s - k : ℤ) : ℂ) - s = 0 := by push_cast; ring
        linear_combination -hhs / 2 + harg
      have hcomb_p2 : (p₂.choose k : ℂ) * (k ! : ℂ) * ((p₂ - k)! : ℂ) = (p₂ ! : ℂ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkp2)
      have hpow_p2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (p₂ - k) = (-1 : ℂ) ^ p₂ := by
        rw [← pow_add, Nat.add_sub_of_le hkp2]
      rw [hrefl]
      calc _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (p₂ - k)) *
              ((p₂.choose k : ℂ) * (k ! : ℂ) * ((p₂ - k)! : ℂ)) *
              (p₁.choose k : ℂ) * (q₁.choose (p₂ - k) : ℂ) * (-1 : ℂ) ^ (p₂ - k) *
              ((Complex.Gamma A * (ascPochhammer ℂ (p₂ - k)).eval A) *
                (Complex.Gamma ((s : ℂ) + 1 / 2) * (ascPochhammer ℂ k).eval ((s : ℂ) + 1 / 2)) /
                Complex.Gamma (z + j)) := by ring
        _ = _ := by rw [hpow_p2, hcomb_p2, hGA_shift, gamma_mul_ascPochhammer_halfInt]; ring
    · by_cases hk1 : k ≤ p₁
      · rw [Nat.choose_eq_zero_of_lt (by omega : q₁ < p₂ - k)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : p₁ < k)]; simp
  have hE0_gamma : Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) *
        (ascPochhammer ℂ p₂).eval E₀ = Complex.Gamma (1 - ((s : ℂ) + 1 / 2)) := by
    rw [hd0_shift, hE0_eq, gamma_mul_ascPochhammer_halfInt d₀ p₂]; congr 2
    obtain ⟨t, ht⟩ : Even (m₂ - m₁) := ⟨s - m₁, by omega⟩
    have hts : (((p₂ : ℤ) + d₀ : ℤ) : ℂ) = -((s : ℤ) : ℂ) := by
      dsimp only [d₀]; rw [show (m₂ - m₁) / 2 = t by omega]
      exact_mod_cast (by omega : (p₂ : ℤ) + (-j + t) = -s)
    push_cast at hts ⊢; linear_combination hts
  have hcomb_den : (((2 * j).choose p₂ : ℂ) * (p₂ ! : ℂ)) * ((j + m₂).toNat ! : ℂ) =
      ((2 * j)! : ℂ) := by
    rw [show (j + m₂).toNat = 2 * j - p₂ by omega]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : p₂ ≤ 2 * j))
  have hnorm_sq : intWeightNorm j m₂ / intWeightNorm j m₁ *
      (intWeightNorm j m₁ * intWeightNorm j m₂) = (((j + m₂).toNat ! * (p₂ ! : ℕ) : ℕ) : ℂ) := by
    rw [show intWeightNorm j m₂ / intWeightNorm j m₁ * (intWeightNorm j m₁ * intWeightNorm j m₂) =
      intWeightNorm j m₂ ^ 2 by field_simp [intWeightNorm_ne_zero hm₁], intWeightNorm_sq hm₂]
  have hpoch_id : ((ascPochhammer ℂ p₂).eval (-((2 * j : ℕ) : ℂ)) * (ascPochhammer ℂ p₂).eval E₀) *
      (Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) *
        Complex.Gamma ((s : ℂ) + 1 / 2) * ((j + m₂).toNat ! : ℂ)) =
      (-1 : ℂ) ^ p₂ * ((2 * j)! : ℂ) * ((-1 : ℂ) ^ s * Real.pi) := by
    calc _ = ((ascPochhammer ℂ p₂).eval (-((2 * j : ℕ) : ℂ)) * ((j + m₂).toNat ! : ℂ)) *
              ((Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) *
                (ascPochhammer ℂ p₂).eval E₀) * Complex.Gamma ((s : ℂ) + 1 / 2)) := by ring
      _ = ((-1 : ℂ) ^ p₂ * (((2 * j).choose p₂ : ℂ) * (p₂ ! : ℂ) * ((j + m₂).toNat ! : ℂ))) *
              (Complex.Gamma ((s : ℂ) + 1 / 2) * Complex.Gamma (1 - ((s : ℂ) + 1 / 2))) := by
            rw [ascPoch_neg_natCast_eq, hE0_gamma]; ring
      _ = _ := by rw [hcomb_den, gamma_halfInt_refl]
  set T3F2 := Hypergeometric.terminatingGeneralized p₂
    ![-(p₂ : ℂ), -(q₁ : ℂ), -(j : ℂ) + z - 1] ![-((2 * j : ℕ) : ℂ), E₀] 1
  set Ssum := ∑ k ∈ range (p₂ + 1), if k ≤ p₁ ∧ p₂ - k ≤ q₁ then
      (p₁.choose k : ℂ) * (q₁.choose (p₂ - k) : ℂ) * (-1 : ℂ) ^ (p₂ - k) *
        (Complex.Gamma (z + ((j : ℤ) - s - k : ℤ) - 1 / 2) *
          Complex.Gamma (((k : ℤ) + s : ℤ) + 1 / 2) / Complex.Gamma (z + j)) else 0
  have hstep := congrArg (· * (Complex.Gamma A * Complex.Gamma ((s : ℂ) + 1 / 2) /
      Complex.Gamma (z + j))) (hlhs_th.trans hth)
  rw [hRHS_eq_sum] at hstep
  have hS_solve : (((j + m₂).toNat ! * (p₂ ! : ℕ) : ℕ) : ℂ) * Ssum *
      Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) =
      T3F2 * ((-1 : ℂ) ^ s * ((2 * j)! : ℂ) * Real.pi *
        (Complex.Gamma A / Complex.Gamma (z + j))) := by
    refine mul_left_cancel₀ (pow_ne_zero p₂ (by norm_num) : (-1 : ℂ) ^ p₂ ≠ 0) ?_
    calc _ = ((-1 : ℂ) ^ p₂ * (p₂ ! : ℂ) * Ssum) *
            (Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) *
              ((j + m₂).toNat ! : ℂ)) := by rw [Nat.cast_mul]; ring
      _ = T3F2 * (((ascPochhammer ℂ p₂).eval (-((2 * j : ℕ) : ℂ)) * (ascPochhammer ℂ p₂).eval E₀) *
            (Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) *
              Complex.Gamma ((s : ℂ) + 1 / 2) * ((j + m₂).toNat ! : ℂ))) *
            (Complex.Gamma A / Complex.Gamma (z + j)) := by
          linear_combination -(Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) *
            ((j + m₂).toNat ! : ℂ)) * hstep
      _ = _ := by rw [hpoch_id]; ring
  have hw_ne : intWeightNorm j m₁ * intWeightNorm j m₂ ≠ 0 :=
    mul_ne_zero (intWeightNorm_ne_zero hm₁) (intWeightNorm_ne_zero hm₂)
  rw [show (2 * z - m₁ + m₂ - 1) / 2 = A by dsimp only [A]; ring, hs_div]
  calc intWeightNorm j m₂ / intWeightNorm j m₁ * Ssum
      = (((j + m₂).toNat ! * (p₂ ! : ℕ) : ℕ) : ℂ) * Ssum *
          Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) /
          ((intWeightNorm j m₁ * intWeightNorm j m₂) *
            Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2)) := by
        rw [← hnorm_sq, mul_div_mul_right _ _ hG_E0_ne]; field_simp [hw_ne]
    _ = _ := by rw [hS_solve, show (j : ℂ) + z = z + (j : ℂ) by ring]; ring

private lemma two_mul_ne_int_iff (z : ℂ) :
    (∀ k : ℤ, 2 * z ≠ (k : ℂ)) ↔ (∀ k : ℤ, z ≠ (k : ℂ)) ∧ (∀ k : ℤ, z - 1 / 2 ≠ (k : ℂ)) :=
  ⟨fun h ↦ ⟨fun k hk ↦ h (2 * k) (by push_cast; linear_combination 2 * hk),
    fun k hk ↦ h (2 * k + 1) (by push_cast; linear_combination 2 * hk)⟩,
   fun ⟨hz, hz'⟩ k hk ↦ by
    rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact hz r (by push_cast at hk ⊢; linear_combination hk / 2)
    · exact hz' r (by push_cast at hk ⊢; linear_combination hk / 2)⟩

private lemma isOpen_not_halfInt : IsOpen {z : ℂ | ∀ k : ℤ, 2 * z ≠ (k : ℂ)} := by
  have hset : {z : ℂ | ∀ k : ℤ, 2 * z ≠ (k : ℂ)} =
      (fun z : ℂ ↦ 2 * z) ⁻¹' (Set.range ((↑) : ℤ → ℂ))ᶜ := by
    ext z; simp [Set.mem_compl_iff, Set.mem_range, eq_comm]
  rw [hset]; exact Complex.isOpen_compl_range_intCast.preimage (continuous_const.mul continuous_id)

private lemma differentiableAt_ascPochhammer_eval (k : ℕ) (c w : ℂ) :
    DifferentiableAt ℂ (fun u : ℂ ↦ (ascPochhammer ℂ k).eval (u + c)) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [ascPochhammer_succ_eval]
    exact ih.mul ((differentiableAt_id.add_const c).add_const (k : ℂ))

/-- **Closed-form ${}_3F_2(1)$ representation of `intIntertwiningS`** (`Sp4.tex` eq.
`(\ref{SExpression})`, lines 1561–1567) for all `z : ℂ` avoiding integers and half-integers,
proved by trigonometric Cauchy–Beta integration (`1 / 2 + j < z.re`), Thomae's transformation,
and holomorphic continuation on `ℂ \ (1/2)ℤ`. -/
theorem intIntertwiningS_eq_terminating3F2 {j : ℕ} {m₁ m₂ : ℤ} {z : ℂ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j)
    (heven : Even (m₁ + m₂)) (hz : ∀ k : ℤ, z ≠ (k : ℂ)) (hz' : ∀ k : ℤ, z - 1 / 2 ≠ (k : ℂ)) :
    intIntertwiningS j m₁ m₂ z =
      ((-1 : ℂ) ^ ((m₁ + m₂) / 2) * ((2 * j)! : ℂ) * Real.pi /
          (intWeightNorm j m₁ * intWeightNorm j m₂)) *
        (Complex.Gamma ((2 * z - m₁ + m₂ - 1) / 2) /
          (Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) *
            Complex.Gamma (j + z))) *
        Hypergeometric.terminatingGeneralized (j + m₁).toNat
          ![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j]
          ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] 1 := by
  let U : Set ℂ := {w : ℂ | ∀ k : ℤ, 2 * w ≠ (k : ℂ)}
  let lhs : ℂ → ℂ := intIntertwiningS j m₁ m₂
  let rhs : ℂ → ℂ := fun w ↦
    ((-1 : ℂ) ^ ((m₁ + m₂) / 2) * ((2 * j)! : ℂ) * Real.pi /
        (intWeightNorm j m₁ * intWeightNorm j m₂)) *
      (Complex.Gamma ((2 * w - m₁ + m₂ - 1) / 2) /
        (Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) * Complex.Gamma (j + w))) *
      Hypergeometric.terminatingGeneralized (j + m₁).toNat
        ![-(j : ℂ) + w - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j]
        ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] 1
  have hU_eq : U = (Set.range (fun k : ℤ ↦ (k : ℂ) / 2))ᶜ := by
    ext w; simp only [U, Set.mem_compl_iff, Set.mem_range, Set.mem_ofPred_eq, not_exists]
    exact forall_congr' fun k ↦ ⟨fun h e ↦ h (by rw [← e]; ring), fun h e ↦ h (by rw [← e]; ring)⟩
  have hU_conn : IsPreconnected U := hU_eq ▸
    ((Set.countable_range _).isConnected_compl_of_one_lt_rank
      (by norm_num [Complex.rank_real_complex])).isPreconnected
  have hlhs_diff : DifferentiableOn ℂ lhs U := fun w (hw : ∀ k : ℤ, 2 * w ≠ (k : ℂ)) ↦ by
    refine (DifferentiableAt.fun_sum fun m₄ _ ↦ ?_).differentiableWithinAt
    refine DifferentiableAt.mul (differentiableAt_const _) ?_
    have h2w : ∀ k : ℕ, 2 * w - 1 ≠ -(k : ℂ) := fun k hk ↦
      hw (1 - (k : ℤ)) (by push_cast; linear_combination hk)
    have h1 : DifferentiableAt ℂ
        (fun u : ℂ ↦ (Real.pi : ℂ) * (2 : ℂ) ^ (2 - 2 * u) * Complex.Gamma (2 * u - 1)) w :=
      ((differentiableAt_const _).mul (((differentiableAt_const 2).sub
        ((differentiableAt_const 2).mul differentiableAt_id)).const_cpow (Or.inl two_ne_zero))).mul
        ((Complex.differentiableAt_Gamma _ h2w).comp w
          (((differentiableAt_const 2).mul differentiableAt_id).sub_const 1))
    have h2 := (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const (m₄ : ℂ))).differentiableAt (x := w)
    have h3 := (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.sub_const (m₄ : ℂ))).differentiableAt (x := w)
    have hQ : (fun u : ℂ ↦ intertwiningQ u m₄) = fun u : ℂ ↦
        ((Real.pi : ℂ) * (2 : ℂ) ^ (2 - 2 * u) * Complex.Gamma (2 * u - 1)) *
        ((Complex.Gamma (u + (m₄ : ℂ)))⁻¹ * (Complex.Gamma (u - (m₄ : ℂ)))⁻¹) := by
      ext u; rw [intertwiningQ_def, div_eq_mul_inv, mul_inv]
    rw [hQ]; exact h1.mul (h2.mul h3)
  have hrhs_diff : DifferentiableOn ℂ rhs U := fun w (hw : ∀ k : ℤ, 2 * w ≠ (k : ℂ)) ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    have harg : ∀ k : ℕ, (2 * w - m₁ + m₂ - 1) / 2 ≠ -(k : ℂ) := fun k hk ↦
      hw (-(2 * (k : ℤ)) + m₁ - m₂ + 1) (by push_cast; linear_combination 2 * hk)
    have hG1 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((2 * u - m₁ + m₂ - 1) / 2)) w :=
      (Complex.differentiableAt_Gamma _ harg).comp w (by fun_prop)
    have hG2 := (Complex.differentiable_one_div_Gamma.comp
      (differentiable_const (j : ℂ) |>.add differentiable_id)).differentiableAt (x := w)
    have h3F2 : DifferentiableAt ℂ (fun u : ℂ ↦ Hypergeometric.terminatingGeneralized (j + m₁).toNat
        ![-(j : ℂ) + u - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j]
        ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] 1) w := by
      simp only [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
        Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine DifferentiableAt.fun_sum fun k _ ↦ ?_
      have hp : DifferentiableAt ℂ (fun u : ℂ ↦ (ascPochhammer ℂ k).eval (-(j : ℂ) + u - 1)) w := by
        simpa only [show ∀ u : ℂ, -(j : ℂ) + u - 1 = u + (-(j : ℂ) - 1) from fun _ ↦ by ring]
          using differentiableAt_ascPochhammer_eval k (-(j : ℂ) - 1) w
      fun_prop
    have hrewrite : rhs = fun u : ℂ ↦
        (((-1 : ℂ) ^ ((m₁ + m₂) / 2) * ((2 * j)! : ℂ) * Real.pi /
          (intWeightNorm j m₁ * intWeightNorm j m₂)) *
          (Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2))⁻¹) *
          (Complex.Gamma ((2 * u - m₁ + m₂ - 1) / 2) * (Complex.Gamma ((j : ℂ) + u))⁻¹) *
          Hypergeometric.terminatingGeneralized (j + m₁).toNat
            ![-(j : ℂ) + u - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j]
            ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] 1 := by
      ext u; simp only [rhs, div_eq_mul_inv, mul_inv]; ring
    rw [hrewrite]; exact (((differentiableAt_const _).mul (hG1.mul hG2)).mul h3F2)
  set z₀ : ℂ := (j : ℂ) + 5 / 4
  have hz₀_mem : z₀ ∈ U := fun k hk ↦ by
    have h4 : ((4 * j + 5 : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
      dsimp only [z₀] at hk; push_cast; linear_combination 2 * hk
    have h4z := Int.cast_injective h4; omega
  have hclos : z₀ ∈ closure ({w : ℂ | lhs w = rhs w} \ {z₀}) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine ⟨z₀ + I * (((N : ℝ) + 1)⁻¹ : ℂ), ⟨?_, ?_⟩, ?_⟩
    · refine intIntertwiningS_eq_terminating3F2_of_re_gt hm₁ hm₂ heven ?_
      dsimp only [z₀]; simp; norm_num
    · simp only [Set.mem_singleton_iff, add_eq_left, mul_eq_zero, I_ne_zero, inv_eq_zero, false_or]
      intro h0; exact absurd (congrArg re h0) (by simp; linarith)
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, one_mul, norm_inv,
        show ((N : ℝ) : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hNp.le, inv_lt_comm₀ hNp hε, ← one_div]
      linarith
  exact (hlhs_diff.analyticOnNhd isOpen_not_halfInt).eqOn_of_preconnected_of_mem_closure
    (hrhs_diff.analyticOnNhd isOpen_not_halfInt) hU_conn hz₀_mem hclos
    ((two_mul_ne_int_iff z).mpr ⟨hz, hz'⟩)

/-- **Normalized ${}_3F_2(1)$ formula for `normalizedS`** (`Sp4.tex` eq. lines 1648–1650). -/
theorem normalizedS_eq_terminating3F2 {j : ℕ} {m₁ m₂ : ℤ} {z : ℂ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j)
    (heven : Even (m₁ + m₂)) (hz : ∀ k : ℤ, z ≠ (k : ℂ)) (hz' : ∀ k : ℤ, z - 1 / 2 ≠ (k : ℂ)) :
    normalizedS j m₁ m₂ z =
      ((-1 : ℂ) ^ ((m₁ + m₂) / 2) * ((2 * j)! : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (intWeightNorm j m₁ * intWeightNorm j m₂ *
            Complex.Gamma (((1 - 2 * (j : ℤ) - m₁ + m₂ : ℤ) : ℂ) / 2))) *
        (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
          Complex.gammaPochhammer z j) *
        Hypergeometric.terminatingGeneralized (j + m₁).toNat
          ![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j]
          ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] 1 := by
  rw [normalizedS_def, intIntertwiningS_eq_terminating3F2 hm₁ hm₂ heven hz hz',
    Complex.gammaPochhammer_def, Complex.gammaPochhammer_def]
  have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [show (2 * z - m₁ + m₂ - 1) / 2 = z - 1 / 2 + -(((m₁ - m₂ : ℤ) : ℂ) / 2) by push_cast; ring,
    show (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) =
      (((1 - 2 * (j : ℤ) - m₁ + m₂ : ℤ) : ℂ) / 2) by push_cast; ring,
    show (j : ℂ) + z = z + (j : ℂ) by ring, ← hpi]
  field_simp [gamma_ne_zero_of_ne_int hz, gamma_ne_zero_of_ne_int hz',
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Discrete Hahn polynomial representation of `intIntertwiningS`** (`Sp4.tex` Abstract &
Section 6.3, ). -/
theorem intIntertwiningS_eq_hahnPoly {j : ℕ} {m₁ m₂ : ℤ} {z : ℂ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j)
    (heven : Even (m₁ + m₂)) (hz : ∀ k : ℤ, z ≠ (k : ℂ)) (hz' : ∀ k : ℤ, z - 1 / 2 ≠ (k : ℂ)) :
    intIntertwiningS j m₁ m₂ z =
      ((-1 : ℂ) ^ ((m₁ + m₂) / 2) * ((2 * j)! : ℂ) * Real.pi /
          (intWeightNorm j m₁ * intWeightNorm j m₂)) *
        (Complex.Gamma ((2 * z - m₁ + m₂ - 1) / 2) /
          (Complex.Gamma (((-2 * (j : ℤ) - m₁ + m₂ + 1 : ℤ) : ℂ) / 2) * Complex.Gamma (j + z))) *
        (Polynomial.hahnPoly (-(j : ℂ) - ((m₁ - m₂ + 1 : ℤ) : ℂ) / 2)
          (z - (j : ℂ) - ((m₁ + m₂ + 3 : ℤ) : ℂ) / 2)
          (2 * j) (j + m₁).toNat).eval ((j - m₂ : ℤ) : ℂ) := by
  rw [intIntertwiningS_eq_terminating3F2 hm₁ hm₂ heven hz hz']
  set n := (j + m₁).toNat; set α : ℂ := -(j : ℂ) - ((m₁ - m₂ + 1 : ℤ) : ℂ) / 2
  set β : ℂ := z - (j : ℂ) - ((m₁ + m₂ + 3 : ℤ) : ℂ) / 2; set x : ℂ := ((j - m₂ : ℤ) : ℂ)
  have hnc : (n : ℂ) = (j : ℂ) + m₁ := by exact_mod_cast (by omega : (n : ℤ) = j + m₁)
  let σu : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 0, 2], invFun := ![1, 0, 2],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  let σl : Equiv.Perm (Fin 2) :=
    { toFun := ![1, 0], invFun := ![1, 0],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hu : (![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j] : Fin 3 → ℂ) =
      ![-(n : ℂ), (n : ℂ) + α + β + 1, -x] ∘ σu := by
    funext i; fin_cases i <;> dsimp only [σu, α, β, x] <;> simp [hnc] <;> ring
  have hl : (![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] : Fin 2 → ℂ) =
      ![α + 1, -((2 * j : ℕ) : ℂ)] ∘ σl := by
    funext i; fin_cases i
    · dsimp only [σl, α]; simp
    · dsimp only [σl, α]; simp; ring
  rw [hu, hl, Hypergeometric.terminatingGeneralized_comp_perm_upper,
    Hypergeometric.terminatingGeneralized_comp_perm_lower,
    ← Polynomial.eval_hahnPoly_eq_terminatingGeneralized]

end ClosedForm3F2AndHahn

end Papers.arxiv_1909_01510
