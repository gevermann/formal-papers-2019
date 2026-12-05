module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Alexey Glazyrin, Ryan
   Matzke, Josiah Park, Oleksandr Vlasiuk, "Energy on spheres and discreteness of minimizing
   measures", arXiv:1908.10354 (v1), https://arxiv.org/abs/1908.10354, DOI:
   https://doi.org/10.1016/j.jfa.2021.108995. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Fin.Basic

import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Alternating Vandermonde Kernel and Pólya–Szegő Sine-Asymptotic Coefficient

Develops the alternating Vandermonde kernel vector `v_j = (-1)^j / ((2k - j)! j!)` on
`Fin (2 * k + 1)` together with its moment annihilation for degrees `< 2k`, the Pólya–Szegő zero
bound for finite real linear combinations of positive exponential functions `p ↦ ∑ i, a_i r_i^p`,
and the nonvanishing of the leading sine-asymptotic coefficient `pFrameSineCoeff k p` away from the
`k - 1` positive even integers `{2, 4, ..., 2 * (k - 1)}`.

## Main declarations

* `Papers.arxiv_1908_10354.vandermondeKernelVec`,
  `Papers.arxiv_1908_10354.vandermondeKernelVec_def`,
  `Papers.arxiv_1908_10354.vandermondeKernelVec_apply`,
  `Papers.arxiv_1908_10354.vandermondeKernelVec_symm`,
  `Papers.arxiv_1908_10354.vandermondeKernelVec_ne_zero`,
  `Papers.arxiv_1908_10354.sum_pow_mul_vandermondeKernelVec_eq_zero`.
* `Papers.arxiv_1908_10354.finite_and_ncard_zeros_sum_rpow_le`:
  Pólya–Szegő zero bound for exponential sums.
* `Papers.arxiv_1908_10354.pFrameSineCoeff`,
  `Papers.arxiv_1908_10354.pFrameSineCoeff_def`,
  `Papers.arxiv_1908_10354.pFrameSineCoeff_eq_two_mul_sum`,
  `Papers.arxiv_1908_10354.pFrameSineCoeff_two_mul_eq_zero`,
  `Papers.arxiv_1908_10354.pFrameSineCoeff_ne_zero`.

## Source correspondence

Coverage of `arXiv:1908.10354v1` (Section 4):
- Eqs. `(4.3)`–`(4.4)`:
  `Papers.arxiv_1908_10354.vandermondeKernelVec`,
  `Papers.arxiv_1908_10354.vandermondeKernelVec_symm`,
  `Papers.arxiv_1908_10354.vandermondeKernelVec_ne_zero`,
  `Papers.arxiv_1908_10354.sum_pow_mul_vandermondeKernelVec_eq_zero`.
- Pólya–Szegő exponential-sum zero bound (proof of Proposition 4.2):
  `Papers.arxiv_1908_10354.finite_and_ncard_zeros_sum_rpow_le`,
  `Papers.arxiv_1908_10354.pFrameSineCoeff`,
  `Papers.arxiv_1908_10354.pFrameSineCoeff_eq_two_mul_sum`,
  `Papers.arxiv_1908_10354.pFrameSineCoeff_two_mul_eq_zero`,
  `Papers.arxiv_1908_10354.pFrameSineCoeff_ne_zero`.

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1908_10354

/-! ### 1. Alternating Vandermonde kernel vector -/

section VandermondeKernel

/-- Alternating Vandermonde kernel weight `(-1)^j / ((2k - j)! j!)` for `j : Fin (2 * k + 1)`. -/
noncomputable def vandermondeKernelVec (k : ℕ) (j : Fin (2 * k + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) / (((2 * k - (j : ℕ)).factorial : ℝ) * ((j : ℕ).factorial : ℝ))

/-- Definitional characterization of `Papers.arxiv_1908_10354.vandermondeKernelVec`. -/
theorem vandermondeKernelVec_def (k : ℕ) :
    vandermondeKernelVec k = fun j : Fin (2 * k + 1) ↦
      (-1 : ℝ) ^ (j : ℕ) / (((2 * k - (j : ℕ)).factorial : ℝ) * ((j : ℕ).factorial : ℝ)) :=
  (rfl)

@[simp, grind =]
theorem vandermondeKernelVec_apply (k : ℕ) (j : Fin (2 * k + 1)) :
    vandermondeKernelVec k j =
      (-1 : ℝ) ^ (j : ℕ) / (((2 * k - (j : ℕ)).factorial : ℝ) * ((j : ℕ).factorial : ℝ)) :=
  (rfl)

/-- Reflection symmetry `v_{2k - j} = v_j` of
`Papers.arxiv_1908_10354.vandermondeKernelVec`. -/
theorem vandermondeKernelVec_symm (k : ℕ) (j : Fin (2 * k + 1)) :
    vandermondeKernelVec k j.rev = vandermondeKernelVec k j := by
  simp only [vandermondeKernelVec_apply, Fin.val_rev]
  have hj : (j : ℕ) ≤ 2 * k := Nat.le_of_lt_succ j.isLt
  have hsub1 : 2 * k + 1 - ((j : ℕ) + 1) = 2 * k - (j : ℕ) := by omega
  have hsub2 : 2 * k - (2 * k - (j : ℕ)) = (j : ℕ) := by omega
  rw [hsub1, hsub2, mul_comm (((j : ℕ).factorial : ℝ))]
  congr 1
  have hmul : (-1 : ℝ) ^ (2 * k - (j : ℕ)) * (-1 : ℝ) ^ (j : ℕ) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hj, pow_mul, neg_one_sq, one_pow]
  have hsq : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℝ) ^ (2 * k - (j : ℕ))
        = (-1 : ℝ) ^ (2 * k - (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) := by
          rw [hsq, mul_one]
    _ = ((-1 : ℝ) ^ (2 * k - (j : ℕ)) * (-1 : ℝ) ^ (j : ℕ)) * (-1 : ℝ) ^ (j : ℕ) := by ring
    _ = (-1 : ℝ) ^ (j : ℕ) := by rw [hmul, one_mul]

/-- Every entry of `Papers.arxiv_1908_10354.vandermondeKernelVec` is nonzero. -/
theorem vandermondeKernelVec_ne_zero (k : ℕ) (j : Fin (2 * k + 1)) :
    vandermondeKernelVec k j ≠ 0 := by
  rw [vandermondeKernelVec_apply]
  refine div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero ?_ ?_)
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma sum_range_alternating_choose_mul_pow (n : ℕ) :
    ∀ m < n, ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * (j : ℝ) ^ m = 0 := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm
    cases m with
    | zero =>
      have h := add_pow (-1 : ℝ) 1 (n + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at h
      simpa only [pow_zero, mul_one] using h.symm
    | succ r =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero r), mul_zero, add_zero]
      have hterm (j : ℕ) :
          (-1 : ℝ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (r + 1) =
            -((n + 1 : ℝ)) * ((-1 : ℝ) ^ j * (n.choose j : ℝ) * (((j : ℝ) + 1) ^ r)) := by
        have habs : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
        rw [pow_succ (-1 : ℝ) j, pow_succ ((j + 1 : ℕ) : ℝ) r]
        push_cast at habs ⊢
        linear_combination (-((-1 : ℝ) ^ j * ((j : ℝ) + 1) ^ r)) * habs
      simp_rw [hterm, ← Finset.mul_sum]
      suffices h0 : ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (n.choose j : ℝ) * ((j : ℝ) + 1) ^ r = 0 by
        rw [h0, mul_zero]
      have hexp (j : ℕ) :
          (-1 : ℝ) ^ j * (n.choose j : ℝ) * ((j : ℝ) + 1) ^ r =
            ∑ l ∈ Finset.range (r + 1),
              (r.choose l : ℝ) * ((-1 : ℝ) ^ j * (n.choose j : ℝ) * (j : ℝ) ^ l) := by
        rw [add_pow (j : ℝ) 1 r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [one_pow, mul_one]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [← Finset.mul_sum, ih l (by have := Finset.mem_range.mp hl; omega), mul_zero]

/-- Moment annihilation of `Papers.arxiv_1908_10354.vandermondeKernelVec`: for every degree
`m < 2 * k`, `∑ j : Fin (2 * k + 1), (j : ℝ) ^ m * vandermondeKernelVec k j = 0`. -/
theorem sum_pow_mul_vandermondeKernelVec_eq_zero {k m : ℕ} (hm : m < 2 * k) :
    ∑ j : Fin (2 * k + 1), ((j : ℕ) : ℝ) ^ m * vandermondeKernelVec k j = 0 := by
  have hfac_ne : (((2 * k).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hfac_ne
  rw [mul_zero, Finset.mul_sum]
  have hterm (j : Fin (2 * k + 1)) :
      ((2 * k).factorial : ℝ) * (((j : ℕ) : ℝ) ^ m * vandermondeKernelVec k j) =
        (-1 : ℝ) ^ (j : ℕ) * ((2 * k).choose (j : ℕ) : ℝ) * ((j : ℕ) : ℝ) ^ m := by
    rw [vandermondeKernelVec_apply]
    have hch : (((2 * k).choose (j : ℕ) : ℝ)) * ((j : ℕ).factorial : ℝ) *
        ((2 * k - (j : ℕ)).factorial : ℝ) = ((2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)
    have h1 : ((2 * k - (j : ℕ)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((j : ℕ).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hch]
    field_simp
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (-1 : ℝ) ^ j * ((2 * k).choose j : ℝ) * (j : ℝ) ^ m)]
  exact sum_range_alternating_choose_mul_pow (2 * k) m hm

end VandermondeKernel

/-! ### 2. Pólya–Szegő Rolle exponential-sum zero bound -/

section ExponentialSumZeros

/-- **Pólya–Szegő exponential-sum zero bound**: for `1 ≤ k`, strictly increasing positive bases
`r : Fin k → ℝ`, and nonzero real coefficients `a : Fin k → ℝ`, the zero set
`{p : ℝ | ∑ i : Fin k, a i * (r i) ^ p = 0}` is finite and has cardinality at most `k - 1`. -/
theorem finite_and_ncard_zeros_sum_rpow_le {k : ℕ} (hk : 1 ≤ k) {r a : Fin k → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr_mono : StrictMono r) (ha : ∀ i, a i ≠ 0) :
    {p : ℝ | ∑ i : Fin k, a i * (r i) ^ p = 0}.Finite ∧
      {p : ℝ | ∑ i : Fin k, a i * (r i) ^ p = 0}.ncard ≤ k - 1 := by
  let Z : Set ℝ := {p : ℝ | ∑ i : Fin k, a i * (r i) ^ p = 0}
  let lam : Fin k → ℝ := fun i ↦ Real.log (r i)
  have hlam : StrictMono lam := fun i j hij ↦ Real.log_lt_log (hr_pos i) (hr_mono hij)
  have hfun (p : ℝ) : ∑ i : Fin k, a i * (r i) ^ p = PaperLib.Real.expPoly a lam p := by
    rw [PaperLib.Real.expPoly_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (hr_pos i) p]
  have hcard : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Z → S.card ≤ k - 1 := by
    intro S hSZ
    have hbound := PaperLib.Real.sum_zeroMultiplicity_expPoly_le_card_sub_one hlam
      ⟨⟨0, hk⟩, ha ⟨0, hk⟩⟩ (S := S) (mult := fun _ ↦ 1) fun p hp ↦
        ⟨le_rfl, (PaperLib.Real.hasZeroMultiplicityAt_one_iff _ p).mpr
          (by rw [← hfun]; exact hSZ hp)⟩
    simpa using hbound
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hSZ, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf k
    have hle := hcard S hSZ
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hfin]
  exact hcard hfin.toFinset (by rw [hfin.coe_toFinset])

end ExponentialSumZeros

/-! ### 3. Nonvanishing of the leading sine coefficient `b_p` -/

section SineCoeff

/-- Leading coefficient `b_p = ∑ j : Fin (2 * k + 1), v_j * |k - j|^p` in the asymptotic
expansion of the great-circle sine cross term. -/
noncomputable def pFrameSineCoeff (k : ℕ) (p : ℝ) : ℝ :=
  ∑ j : Fin (2 * k + 1), vandermondeKernelVec k j * |(k : ℝ) - (j : ℕ)| ^ p

/-- Definitional characterization of `Papers.arxiv_1908_10354.pFrameSineCoeff`. -/
theorem pFrameSineCoeff_def (k : ℕ) (p : ℝ) :
    pFrameSineCoeff k p =
      ∑ j : Fin (2 * k + 1), vandermondeKernelVec k j * |(k : ℝ) - (j : ℕ)| ^ p :=
  (rfl)

/-- Folded half-sum formula for `Papers.arxiv_1908_10354.pFrameSineCoeff` when `0 < p`, using
reflection symmetry of `vandermondeKernelVec` and vanishing of the center term `j = k`. -/
theorem pFrameSineCoeff_eq_two_mul_sum (k : ℕ) {p : ℝ} (hp : 0 < p) :
    pFrameSineCoeff k p = 2 * ∑ j : Fin k, (-1 : ℝ) ^ (j : ℕ) *
      (((k : ℝ) - (j : ℕ)) ^ p /
        (((2 * k - (j : ℕ)).factorial : ℝ) * ((j : ℕ).factorial : ℝ))) := by
  rw [pFrameSineCoeff_def]
  let g : ℕ → ℝ := fun j ↦
    ((-1 : ℝ) ^ j / (((2 * k - j).factorial : ℝ) * (j.factorial : ℝ))) * |(k : ℝ) - (j : ℝ)| ^ p
  have hlhs : ∑ j : Fin (2 * k + 1), vandermondeKernelVec k j * |(k : ℝ) - (j : ℕ)| ^ p =
      ∑ j ∈ Finset.range (2 * k + 1), g j := by
    rw [← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g, vandermondeKernelVec_apply]
  rw [hlhs, show 2 * k + 1 = k + (k + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ']
  have hmid : g (k + 0) = 0 := by
    simp only [g, add_zero, sub_self, abs_zero, Real.zero_rpow hp.ne', mul_zero]
  rw [hmid, add_zero]
  have hrefl : ∑ j ∈ Finset.range k, g (k + (j + 1)) = ∑ j ∈ Finset.range k, g j := by
    rw [← Finset.sum_range_reflect (fun j ↦ g (k + (j + 1))) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hidx : k + (k - 1 - j + 1) = 2 * k - j := by omega
    rw [hidx]
    let fj : Fin (2 * k + 1) := ⟨j, by omega⟩
    have hrev_val : (fj.rev : ℕ) = 2 * k - j := by simp [fj, Fin.val_rev]
    have hsym := vandermondeKernelVec_symm k fj
    simp only [vandermondeKernelVec_apply, hrev_val, fj] at hsym
    simp only [g]
    rw [hsym]
    congr 2
    rw [Nat.cast_sub (by omega : j ≤ 2 * k)]
    push_cast
    rw [show (k : ℝ) - (2 * (k : ℝ) - (j : ℝ)) = -((k : ℝ) - (j : ℝ)) by ring, abs_neg]
  rw [hrefl, ← two_mul, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (-1 : ℝ) ^ j * (((k : ℝ) - (j : ℝ)) ^ p /
      (((2 * k - j).factorial : ℝ) * (j.factorial : ℝ))))]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
  simp only [g, abs_of_nonneg (sub_nonneg.mpr hjk)]
  ring

/-- `Papers.arxiv_1908_10354.pFrameSineCoeff k` vanishes at every even nonnegative integer `2 * m`
with `m < k`. -/
theorem pFrameSineCoeff_two_mul_eq_zero {k m : ℕ} (hmk : m < k) :
    pFrameSineCoeff k (2 * (m : ℝ)) = 0 := by
  rw [pFrameSineCoeff_def]
  have hpow (j : Fin (2 * k + 1)) :
      |(k : ℝ) - (j : ℕ)| ^ (2 * (m : ℝ)) = ((k : ℝ) - (j : ℕ)) ^ (2 * m) := by
    rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul, sq_abs, ← pow_mul]
  simp_rw [hpow]
  have hexp (j : Fin (2 * k + 1)) :
      vandermondeKernelVec k j * ((k : ℝ) - (j : ℕ)) ^ (2 * m) =
        ∑ l ∈ Finset.range (2 * m + 1),
          (((2 * m).choose l : ℝ) * (-1 : ℝ) ^ l * (k : ℝ) ^ (2 * m - l)) *
            (((j : ℕ) : ℝ) ^ l * vandermondeKernelVec k j) := by
    rw [show (k : ℝ) - (j : ℕ) = -((j : ℕ) : ℝ) + (k : ℝ) by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (-((j : ℕ) : ℝ)) ^ l = (-1 : ℝ) ^ l * ((j : ℕ) : ℝ) ^ l by
      rw [← mul_pow, neg_one_mul]]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [← Finset.mul_sum,
    sum_pow_mul_vandermondeKernelVec_eq_zero (by have := Finset.mem_range.mp hl; omega),
    mul_zero]

/-- Nonvanishing of `Papers.arxiv_1908_10354.pFrameSineCoeff k p` for `1 ≤ k`, `0 < p`, and `p`
distinct from the `k - 1` positive even integers `2, 4, ..., 2 * (k - 1)`. -/
theorem pFrameSineCoeff_ne_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hp_ne : ∀ m : ℕ, 1 ≤ m → m < k → p ≠ 2 * (m : ℝ)) :
    pFrameSineCoeff k p ≠ 0 := by
  classical
  let r : Fin k → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ)
  let a : Fin k → ℝ := fun i ↦ 2 * vandermondeKernelVec k ⟨k - 1 - (i : ℕ), by omega⟩
  have hr_pos : ∀ i : Fin k, 0 < r i := fun i ↦ by positivity
  have hr_mono : StrictMono r := fun i j hij ↦ by
    dsimp only [r]
    exact_mod_cast Nat.succ_lt_succ hij
  have ha_ne : ∀ i : Fin k, a i ≠ 0 := fun i ↦
    mul_ne_zero two_ne_zero (vandermondeKernelVec_ne_zero k _)
  have hcoeff_eq (q : ℝ) (hq : 0 < q) :
      pFrameSineCoeff k q = ∑ i : Fin k, a i * (r i) ^ q := by
    rw [pFrameSineCoeff_eq_two_mul_sum k hq, Finset.mul_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev, a, r, vandermondeKernelVec_apply]
    have hjk : (j : ℕ) < k := j.isLt
    have hsub1 : k - 1 - (k - ((j : ℕ) + 1)) = (j : ℕ) := by omega
    have hsub2 : ((k - ((j : ℕ) + 1) : ℕ) : ℝ) + 1 = (k : ℝ) - (j : ℕ) := by
      rw [Nat.cast_sub (by omega : (j : ℕ) + 1 ≤ k)]
      push_cast
      ring
    rw [hsub1, hsub2]
    ring
  let Z : Set ℝ := {q : ℝ | ∑ i : Fin k, a i * (r i) ^ q = 0}
  obtain ⟨hZ_fin, hZ_card⟩ := finite_and_ncard_zeros_sum_rpow_le hk hr_pos hr_mono ha_ne
  let E : Finset ℝ := (Finset.Ico 1 k).image (fun m : ℕ ↦ 2 * (m : ℝ))
  have hE_sub : (E : Set ℝ) ⊆ Z := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m < k := (Finset.mem_Ico.mp hm).2
    have hq_pos : 0 < 2 * (m : ℝ) := by positivity
    change ∑ i : Fin k, a i * (r i) ^ (2 * (m : ℝ)) = 0
    rw [← hcoeff_eq (2 * (m : ℝ)) hq_pos]
    exact pFrameSineCoeff_two_mul_eq_zero hmk
  have hE_card : E.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (fun m₁ m₂ h ↦ by
      have : (m₁ : ℝ) = (m₂ : ℝ) := mul_left_cancel₀ two_ne_zero h
      exact_mod_cast this), Nat.card_Ico]
  intro hp0
  have hpZ : p ∈ Z := by
    change ∑ i : Fin k, a i * (r i) ^ p = 0
    rw [← hcoeff_eq p hp, hp0]
  have hp_not_E : p ∉ E := by
    intro hmem
    obtain ⟨m, hm, hEq⟩ := Finset.mem_image.mp hmem
    exact hp_ne m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 hEq.symm
  have hins_sub : ((insert p E : Finset ℝ) : Set ℝ) ⊆ Z := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hpZ hE_sub
  have hle : ((insert p E : Finset ℝ) : Set ℝ).ncard ≤ Z.ncard := Set.ncard_le_ncard hins_sub hZ_fin
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hp_not_E, hE_card] at hle
  change Z.ncard ≤ k - 1 at hZ_card
  omega

end SineCoeff

end Papers.arxiv_1908_10354
