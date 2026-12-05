module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Martin Halwaß, "A note on
   the singular value decomposition of (skew-)involutory and (skew-)coninvolutory matrices",
   arXiv:1905.11106, https://arxiv.org/abs/1905.11106. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_1905_11106.Basic

import PaperLib.Analysis.Spectral.HermiteCalculus.Interpolation
import PaperLib.LinearAlgebra.Charpoly.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Matrix-Exponential Characterization of Coninvolutory Matrices

Section 4 matrix-exponential and real-entry characterization of
coninvolutory matrices from Heike Faßbender and Martin Halwaß, *"A note on the singular value
decomposition of (skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106`),
without assuming diagonalizability.

## Main declarations

- `isConinvolutory_exp_I_smul_real`, `exists_real_exp_of_isConinvolutory`,
  `isConinvolutory_iff_exists_real_exp`: a complex square matrix `A` is coninvolutory if and only
  if `A = NormedSpace.exp (Complex.I • R.map Complex.ofReal)` for some real matrix `R` (proved in
  full generality without assuming diagonalizability, via Lagrange–Hermite spectral projectors and
  the nilpotent polynomial logarithm).
- `isConinvolutory_ofReal_iff_isInvolutory`, `IsConinvolutory.isInvolutory_of_map_ofReal`,
  `isConinvolutory_iff_isInvolutory_of_real`: equivalence between coninvolutivity and involutivity
  for real matrices.
- `exists_nondiagonalizable_coninvolutory_exp_witness_fin2`: non-vacuity witness showing that
  `[[1, I], [0, 1]] = exp (I • [[0, 1], [0, 0]])` is coninvolutory and non-diagonalizable.

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106`), Section 4
  (lines 692–694).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix Polynomial PaperLib.Polynomial

section ConjugationHelpers

private lemma map_conj_eq_conjTranspose_transpose {m n : Type*} (A : Matrix m n ℂ) :
    A.map (starRingEnd ℂ) = (Aᴴ)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma map_conj_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_conj_aeval {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (p : ℂ[X]) :
    (aeval A p).map (starRingEnd ℂ) =
      aeval (A.map (starRingEnd ℂ)) (p.map (starRingEnd ℂ)) :=
  map_aeval_eq_aeval_map (ψ := (starRingEnd ℂ).mapMatrix) (RingHom.ext fun c ↦ by
    ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]) p A

end ConjugationHelpers

section RealAndForward

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any real square matrix `R`, `NormedSpace.exp (Complex.I • R.map Complex.ofReal)` is
coninvolutory. -/
theorem isConinvolutory_exp_I_smul_real (R : Matrix n n ℝ) :
    IsConinvolutory (NormedSpace.exp (Complex.I • R.map Complex.ofReal)) := by
  let M : Matrix n n ℂ := Complex.I • R.map Complex.ofReal
  have hMconj : M.map (starRingEnd ℂ) = -M := by ext i j; simp [M, Complex.conj_I]
  have hexp_conj : (NormedSpace.exp M).map (starRingEnd ℂ) =
      NormedSpace.exp (M.map (starRingEnd ℂ)) := by
    rw [map_conj_eq_conjTranspose_transpose, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose,
      ← map_conj_eq_conjTranspose_transpose]
  rw [isConinvolutory_iff, hexp_conj, hMconj,
    ← Matrix.exp_add_of_commute M (-M) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

/-- A real matrix lifted to `ℂ` is coninvolutory if and only if it is involutory. -/
theorem isConinvolutory_ofReal_iff_isInvolutory (B : Matrix n n ℝ) :
    IsConinvolutory (B.map Complex.ofReal) ↔ IsInvolutory (B.map Complex.ofReal) := by
  have hconj : (B.map Complex.ofReal).map (starRingEnd ℂ) = B.map Complex.ofReal := by
    ext i j; simp
  rw [isConinvolutory_iff, hconj, isInvolutory_iff, sq]

/-- A coninvolutory matrix with real entries is involutory. -/
theorem IsConinvolutory.isInvolutory_of_map_ofReal {A : Matrix n n ℂ} {B : Matrix n n ℝ}
    (hB : A = B.map Complex.ofReal) (hA : IsConinvolutory A) : IsInvolutory A := by
  rw [hB] at hA ⊢; exact (isConinvolutory_ofReal_iff_isInvolutory B).mp hA

/-- Any complex matrix invariant under entrywise conjugation is coninvolutory if and only if it is
involutory. -/
theorem isConinvolutory_iff_isInvolutory_of_real {A : Matrix n n ℂ}
    (hreal : A.map (starRingEnd ℂ) = A) : IsConinvolutory A ↔ IsInvolutory A := by
  rw [isConinvolutory_iff, hreal, isInvolutory_iff, sq]

end RealAndForward

section NilpotentExpLog

private noncomputable def nilpotentLogPoly (m : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.Ico 1 m, C ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) * X ^ k

private noncomputable def truncExpPoly (m : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range m, C ((Nat.factorial j : ℂ)⁻¹) * p ^ j

private noncomputable def geomAltPoly (m : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range m, (-X : ℂ[X]) ^ j

private lemma neg_X_pow_eq (k : ℕ) : (-X : ℂ[X]) ^ k = C ((-1 : ℂ) ^ k) * X ^ k := by
  rw [neg_pow, show (-1 : ℂ[X]) ^ k = C ((-1 : ℂ) ^ k) from by simp]

private lemma X_dvd_nilpotentLogPoly (m : ℕ) : X ∣ nilpotentLogPoly m := by
  refine Finset.dvd_sum fun k hk ↦ ?_
  exact dvd_mul_of_dvd_right (dvd_pow_self X (by have := (Finset.mem_Ico.mp hk).1; omega)) _

private lemma eval_zero_nilpotentLogPoly (m : ℕ) : (nilpotentLogPoly m).eval 0 = 0 := by
  have h := X_dvd_nilpotentLogPoly m
  rw [← sub_zero X, ← C_0] at h
  exact dvd_iff_isRoot.mp h

private lemma derivative_nilpotentLogPoly (m : ℕ) :
    derivative (nilpotentLogPoly m) = geomAltPoly (m - 1) := by
  rw [nilpotentLogPoly, geomAltPoly, map_sum]
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      derivative (C ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) * X ^ k) = (-X : ℂ[X]) ^ (k - 1) := by
    intro k hk
    have hk_ne : (k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)
    rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hk_ne,
      neg_X_pow_eq]
  rw [Finset.sum_congr rfl hterm]
  rcases m with _ | m
  · simp
  · rw [Nat.succ_sub_one, ← Nat.Ico_zero_eq_range]
    simpa [Nat.zero_add, Nat.add_comm] using
      (Finset.sum_Ico_add_right_sub_eq (f := fun j ↦ (-X : ℂ[X]) ^ j) 0 m 1)

private lemma mul_geomAltPoly (m : ℕ) : (1 + X) * geomAltPoly m = 1 - (-X) ^ m := by
  simpa only [sub_neg_eq_add, geomAltPoly] using mul_neg_geom_sum (-X : ℂ[X]) m

private lemma X_pow_dvd_truncExpPoly_nilpotentLogPoly (m : ℕ) :
    X ^ (m + 1) ∣ truncExpPoly (m + 1) (nilpotentLogPoly (m + 1)) - (1 + X) := by
  let L := nilpotentLogPoly (m + 1)
  let P := truncExpPoly (m + 1) L
  let Q := geomAltPoly (m + 1)
  have hXpow_L : X ^ m ∣ L ^ m := pow_dvd_pow_of_dvd (X_dvd_nilpotentLogPoly (m + 1)) m
  have hderP : derivative P =
      (P - C ((Nat.factorial m : ℂ)⁻¹) * L ^ m) * derivative L := by
    have hsplit : P - C ((Nat.factorial m : ℂ)⁻¹) * L ^ m = truncExpPoly m L := by
      rw [show P = truncExpPoly m L + C ((Nat.factorial m : ℂ)⁻¹) * L ^ m from by
        dsimp only [P, truncExpPoly]; rw [Finset.sum_range_succ], add_sub_cancel_right]
    rw [hsplit]; dsimp only [P, truncExpPoly]; rw [map_sum, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, derivative_C, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [derivative_C_mul, derivative_pow, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
      mul_inv]
    calc C (((j + 1 : ℕ) : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹) *
          (C ((j + 1 : ℕ) : ℂ) * L ^ j * derivative L)
        = (C (((j + 1 : ℕ) : ℂ)⁻¹) * C ((j + 1 : ℕ) : ℂ) * C ((Nat.factorial j : ℂ)⁻¹)) *
            L ^ j * derivative L := by simp only [map_mul]; ring
      _ = C ((Nat.factorial j : ℂ)⁻¹) * L ^ j * derivative L := by
          rw [← map_mul, inv_mul_cancel₀ hj_ne, map_one, one_mul]
  have h1 : X ^ m ∣ (1 + X) * derivative L - 1 := by
    rw [derivative_nilpotentLogPoly, Nat.add_sub_cancel, mul_geomAltPoly, neg_X_pow_eq,
      show 1 - C ((-1 : ℂ) ^ m) * X ^ m - 1 = -(C ((-1 : ℂ) ^ m) * X ^ m) by ring]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have h2 : X ^ m ∣ (1 + X) * derivative P - P := by
    rw [show (1 + X) * derivative P - P =
        -(1 + X) * C ((Nat.factorial m : ℂ)⁻¹) * L ^ m * derivative L +
          P * ((1 + X) * derivative L - 1) by rw [hderP]; ring]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hXpow_L _) _)
      (dvd_mul_of_dvd_right h1 _)
  have hQ_eq : (1 + X) * Q = 1 - (-X) ^ (m + 1) := mul_geomAltPoly (m + 1)
  have h3 : X ^ m ∣ Q + (1 + X) * derivative Q := by
    have h := congrArg derivative hQ_eq
    rw [derivative_mul, derivative_add, derivative_one, derivative_X, zero_add, one_mul,
      derivative_sub, derivative_one, zero_sub] at h
    rw [h, neg_X_pow_eq, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have hder_QP : X ^ m ∣ derivative (Q * P - 1) := by
    have hprod : X ^ m ∣ (1 + X) * derivative (Q * P) := by
      rw [show (1 + X) * derivative (Q * P) =
          (Q + (1 + X) * derivative Q) * P + Q * ((1 + X) * derivative P - P) by
        rw [derivative_mul]; ring]
      exact dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_right h2 _)
    have hcop1 : IsCoprime (X : ℂ[X]) (1 + X) := ⟨-1, 1, by ring⟩
    rw [derivative_sub, derivative_one, sub_zero]
    exact (hcop1.pow_left (m := m)).dvd_of_dvd_mul_left hprod
  have hcoeff0 : (Q * P - 1).coeff 0 = 0 := by
    have hQ0 : Q.eval 0 = 1 := by
      dsimp only [Q, geomAltPoly]; rw [Finset.sum_range_succ']; simp [eval_finsetSum]
    have hP0 : P.eval 0 = 1 := by
      dsimp only [P, truncExpPoly]; rw [Finset.sum_range_succ']
      simp [L, eval_finsetSum, eval_zero_nilpotentLogPoly]
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_one, hQ0, hP0, mul_one, sub_self]
  have hdvd_QP : X ^ (m + 1) ∣ Q * P - 1 := by
    rw [X_pow_dvd_iff]; rintro (_ | d) hd
    · exact hcoeff0
    · have hcoeff := (X_pow_dvd_iff.mp hder_QP) d (by omega)
      rw [coeff_derivative] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right (by exact_mod_cast Nat.succ_ne_zero d)
  have hmul : X ^ (m + 1) ∣ P - (1 + X) - (-X) ^ (m + 1) * P := by
    rw [show P - (1 + X) - (-X) ^ (m + 1) * P = (1 + X) * (Q * P - 1) by
      calc P - (1 + X) - (-X) ^ (m + 1) * P = (1 - (-X) ^ (m + 1)) * P - (1 + X) := by ring
        _ = ((1 + X) * Q) * P - (1 + X) := by rw [hQ_eq]
        _ = (1 + X) * (Q * P - 1) := by ring]
    exact dvd_mul_of_dvd_right hdvd_QP _
  have hnegX : X ^ (m + 1) ∣ (-X) ^ (m + 1) * P := by
    rw [neg_X_pow_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  simpa only [sub_add_cancel] using dvd_add hmul hnegX

private lemma exp_eq_sum_of_pow_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {x : Matrix n n ℂ} {m : ℕ} (hx : x ^ m = 0) :
    NormedSpace.exp x = ∑ k ∈ Finset.range m, (Nat.factorial k : ℂ)⁻¹ • x ^ k := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [← Nat.add_sub_of_le hk, pow_add, hx, zero_mul, smul_zero]

private lemma exp_aeval_nilpotentLogPoly {n : Type*} [Fintype n] [DecidableEq n]
    {y : Matrix n n ℂ} {m : ℕ} (hy : y ^ m = 0) :
    NormedSpace.exp (aeval y (nilpotentLogPoly m)) = 1 + y := by
  rcases m with _ | m
  · have h1 : (1 : Matrix n n ℂ) = 0 := by simpa using hy
    have hz (M : Matrix n n ℂ) : M = 0 := by rw [← Matrix.one_mul M, h1, zero_mul]
    rw [hz (NormedSpace.exp _), hz (1 + y)]
  · have hpow : aeval y (nilpotentLogPoly (m + 1)) ^ (m + 1) = 0 := by
      obtain ⟨q, hq⟩ := X_dvd_nilpotentLogPoly (m + 1)
      rw [← map_pow, hq, mul_pow, map_mul, map_pow, aeval_X, hy, zero_mul]
    rw [exp_eq_sum_of_pow_eq_zero hpow,
      show (∑ k ∈ Finset.range (m + 1),
          (Nat.factorial k : ℂ)⁻¹ • aeval y (nilpotentLogPoly (m + 1)) ^ k) =
        aeval y (truncExpPoly (m + 1) (nilpotentLogPoly (m + 1))) by
      simp [truncExpPoly, map_sum, Algebra.algebraMap_eq_smul_one]]
    obtain ⟨q, hq⟩ := X_pow_dvd_truncExpPoly_nilpotentLogPoly m
    have hsub := congrArg (aeval y) hq
    rwa [map_sub, map_add, map_one, aeval_X, map_mul, map_pow, aeval_X, hy, zero_mul,
      sub_eq_zero] at hsub

private lemma eq_zero_of_pow_eq_zero_of_sum_Ico_eq_zero {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ {m : ℕ} {w : Matrix n n ℂ},
      w ^ m = 0 → (∑ k ∈ Finset.Ico 1 m, (Nat.factorial k : ℂ)⁻¹ • w ^ k) = 0 → w = 0
  | 0, w, hw, _ => by
    have h1 : (1 : Matrix n n ℂ) = 0 := by simpa using hw
    rw [← Matrix.one_mul w, h1, zero_mul]
  | 1, w, hw, _ => by simpa using hw
  | m + 2, w, hw, hsum => by
    have hmul : (∑ k ∈ Finset.Ico 1 (m + 2), (Nat.factorial k : ℂ)⁻¹ • w ^ k) * w ^ m = 0 := by
      rw [hsum, zero_mul]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2), add_mul, Finset.sum_mul] at hmul
    have hbot : ((Nat.factorial 1 : ℂ)⁻¹ • w ^ 1) * w ^ m = w ^ (m + 1) := by
      rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, ← pow_succ']
    have hrest : (∑ k ∈ Finset.Ico 2 (m + 2),
        ((Nat.factorial k : ℂ)⁻¹ • w ^ k) * w ^ m) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [smul_mul_assoc, ← pow_add, ← Nat.add_sub_of_le (by omega : m + 2 ≤ k + m), pow_add,
        hw, zero_mul, smul_zero]
    rw [hbot, hrest, add_zero] at hmul
    have hsum' : ∑ k ∈ Finset.Ico 1 (m + 1), (Nat.factorial k : ℂ)⁻¹ • w ^ k = 0 := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), hmul, smul_zero, add_zero] at hsum
      exact hsum
    exact eq_zero_of_pow_eq_zero_of_sum_Ico_eq_zero hmul hsum'

private lemma aeval_nilpotentLogPoly_inv_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {u v : Matrix n n ℂ} {m : ℕ} (hu : u ^ m = 0)
    (huv₁ : (1 + u) * (1 + v) = 1) (huv₂ : (1 + v) * (1 + u) = 1) :
    aeval v (nilpotentLogPoly m) = -aeval u (nilpotentLogPoly m) := by
  rcases m with _ | m
  · simp [nilpotentLogPoly]
  · let q : ℂ[X] := geomAltPoly (m + 1)
    have haev_q : (1 + u) * aeval u q = 1 := by
      have h := congrArg (aeval u) (mul_geomAltPoly (m + 1))
      rwa [map_mul, map_add, map_one, aeval_X, map_sub, map_one, map_pow, map_neg, aeval_X,
        show (-u) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) • u ^ (m + 1) by
          rw [← neg_one_smul ℂ u, smul_pow], hu, smul_zero, sub_zero] at h
    have hv_eq : v = aeval u (q - 1) := by
      have h1 : 1 + v = aeval u q := by
        rw [show aeval u q = ((1 + v) * (1 + u)) * aeval u q by rw [huv₂, one_mul],
          mul_assoc, haev_q, mul_one]
      rw [map_sub, map_one, ← h1, add_sub_cancel_left]
    let r : ℂ[X] := (nilpotentLogPoly (m + 1)).comp (q - 1)
    have hv_log : aeval v (nilpotentLogPoly (m + 1)) = aeval u r := by
      rw [hv_eq, ← Polynomial.aeval_comp]
    have hq_eval : q.eval 0 = 1 := by
      dsimp only [q, geomAltPoly]; rw [Finset.sum_range_succ']; simp [eval_finsetSum]
    have hX_r : X ∣ r := by
      rw [← sub_zero X, ← C_0, dvd_iff_isRoot]; change r.eval 0 = 0
      simp [r, eval_comp, hq_eval, eval_zero_nilpotentLogPoly]
    have hX_q : X ∣ q - 1 := by
      rw [← sub_zero X, ← C_0, dvd_iff_isRoot]; change (q - 1).eval 0 = 0; simp [hq_eval]
    have hsum_pow : (aeval u (nilpotentLogPoly (m + 1)) + aeval v (nilpotentLogPoly (m + 1))) ^
        (m + 1) = 0 := by
      obtain ⟨s, hs⟩ := pow_dvd_pow_of_dvd (dvd_add (X_dvd_nilpotentLogPoly (m + 1)) hX_r) (m + 1)
      rw [hv_log, ← map_add, ← map_pow, hs, map_mul, map_pow, aeval_X, hu, zero_mul]
    have hv_pow : v ^ (m + 1) = 0 := by
      obtain ⟨s, hs⟩ := pow_dvd_pow_of_dvd hX_q (m + 1)
      rw [hv_eq, ← map_pow, hs, map_mul, map_pow, aeval_X, hu, zero_mul]
    have hcomm : Commute (aeval u (nilpotentLogPoly (m + 1)))
        (aeval v (nilpotentLogPoly (m + 1))) := by
      rw [hv_log, Commute, SemiconjBy, ← map_mul, mul_comm, map_mul]
    have hexp_sum : NormedSpace.exp
        (aeval u (nilpotentLogPoly (m + 1)) + aeval v (nilpotentLogPoly (m + 1))) = 1 := by
      rw [Matrix.exp_add_of_commute _ _ hcomm, exp_aeval_nilpotentLogPoly hu,
        exp_aeval_nilpotentLogPoly hv_pow, huv₁]
    rw [exp_eq_sum_of_pow_eq_zero hsum_pow, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m)] at hexp_sum
    simp only [Nat.zero_add, Nat.succ_eq_add_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, one_smul] at hexp_sum
    exact eq_neg_of_add_eq_zero_right
      (eq_zero_of_pow_eq_zero_of_sum_Ico_eq_zero hsum_pow (add_eq_left.mp hexp_sum))

private lemma idempotent_pow {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P * P = P) : ∀ {k : ℕ}, 1 ≤ k → P ^ k = P
  | 0, hk => by omega
  | 1, _ => pow_one P
  | k + 2, _ => by rw [pow_succ, idempotent_pow hP (Nat.succ_pos k), hP]

private lemma exp_smul_idempotent {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P * P = P) (z : ℂ) :
    NormedSpace.exp (z • P) = (1 - P) + Complex.exp z • P := by
  have h1 : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ * z ^ k) • P) (Complex.exp z • P) := by
    have hz : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ * z ^ k) (Complex.exp z) := by
      simpa only [smul_eq_mul, Complex.exp_eq_exp_ℂ] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
    exact hz.smul_const P
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then (1 - P : Matrix n n ℂ) else 0) (1 - P) :=
    hasSum_ite_eq 0 (1 - P)
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine (tsum_congr fun k ↦ ?_).trans (h0.add h1).tsum_eq
  rcases k with _ | k
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add, smul_pow,
      idempotent_pow hP (Nat.succ_pos k), smul_smul]

end NilpotentExpLog

section ScalarPhase

private noncomputable def coninvolLogScalar (μ : ℂ) : ℂ :=
  if ‖μ‖ = 1 then Complex.I * Complex.arg μ
  else if 1 < ‖μ‖ then Complex.log μ
  else -star (Complex.log (star μ)⁻¹)

private lemma complex_exp_coninvolLogScalar {μ : ℂ} (hμ : μ ≠ 0) :
    Complex.exp (coninvolLogScalar μ) = μ := by
  rw [coninvolLogScalar]
  split_ifs with h1 h2
  · have hmul := Complex.norm_mul_exp_arg_mul_I μ
    rwa [h1, Complex.ofReal_one, one_mul, mul_comm] at hmul
  · exact Complex.exp_log hμ
  · have hstar_inv : (star μ)⁻¹ ≠ 0 := inv_ne_zero (star_ne_zero.mpr hμ)
    rw [Complex.exp_neg, show star (Complex.log (star μ)⁻¹) =
        starRingEnd ℂ (Complex.log (star μ)⁻¹) from rfl, Complex.exp_conj,
      Complex.exp_log hstar_inv, starRingEnd_apply, star_inv₀, star_star, inv_inv]

private lemma star_coninvolLogScalar {μ : ℂ} (hμ : μ ≠ 0) :
    star (coninvolLogScalar μ) = -coninvolLogScalar ((star μ)⁻¹) := by
  have hnorm : ‖(star μ)⁻¹‖ = ‖μ‖⁻¹ := by
    rw [norm_inv, show star μ = starRingEnd ℂ μ from rfl, Complex.norm_conj]
  have hinv_star : (star ((star μ)⁻¹))⁻¹ = μ := by rw [star_inv₀, star_star, inv_inv]
  by_cases h1 : ‖μ‖ = 1
  · have hμ_inv : (star μ)⁻¹ = μ := by
      have hmul : star μ * μ = 1 := by
        rw [mul_comm]; change μ * starRingEnd ℂ μ = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, one_pow, Complex.ofReal_one]
      exact inv_eq_of_mul_eq_one_right hmul
    simp only [coninvolLogScalar, h1, ↓reduceIte, hμ_inv]
    change starRingEnd ℂ (Complex.I * Complex.arg μ) = -(Complex.I * Complex.arg μ)
    simp [Complex.conj_I]
  · have hnorm_ne1 : ‖(star μ)⁻¹‖ ≠ 1 := fun h ↦
      h1 (inv_injective (by simpa only [inv_one, hnorm] using h))
    by_cases hgt : 1 < ‖μ‖
    · have hlt : ¬ 1 < ‖(star μ)⁻¹‖ := by
        rw [hnorm, one_lt_inv₀ (norm_pos_iff.mpr hμ)]; linarith
      simp only [coninvolLogScalar, h1, hgt, hnorm_ne1, hlt, ↓reduceIte, hinv_star, neg_neg]
    · have hgt' : 1 < ‖(star μ)⁻¹‖ := by
        rw [hnorm, one_lt_inv₀ (norm_pos_iff.mpr hμ)]
        exact lt_of_le_of_ne (not_lt.mp hgt) h1
      simp only [coninvolLogScalar, h1, hgt, hnorm_ne1, hgt', ↓reduceIte, star_neg, star_star]

end ScalarPhase

section SpectralPairing

private lemma minpoly_map_conj {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    minpoly ℂ (A.map (starRingEnd ℂ)) = (minpoly ℂ A).map (starRingEnd ℂ) := by
  let Abar := A.map (starRingEnd ℂ)
  have hmon₁ : (minpoly ℂ Abar).Monic := minpoly.monic (Matrix.isIntegral Abar)
  have hmon₂ : ((minpoly ℂ A).map (starRingEnd ℂ)).Monic :=
    (minpoly.monic (Matrix.isIntegral A)).map (starRingEnd ℂ)
  have hdvd₁ : minpoly ℂ Abar ∣ (minpoly ℂ A).map (starRingEnd ℂ) :=
    minpoly.dvd ℂ Abar (by rw [← map_conj_aeval, minpoly.aeval]; ext i j; simp)
  have hdvd₂ : (minpoly ℂ A).map (starRingEnd ℂ) ∣ minpoly ℂ Abar := by
    have haev : aeval A ((minpoly ℂ Abar).map (starRingEnd ℂ)) = 0 := by
      have h := map_conj_aeval Abar (minpoly ℂ Abar)
      rw [show Abar.map (starRingEnd ℂ) = A from by ext i j; simp [Abar], minpoly.aeval] at h
      simpa using h.symm
    have hmap := map_dvd (starRingEnd ℂ) (minpoly.dvd ℂ A haev)
    rwa [Polynomial.map_map, show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from by
      ext z; simp, Polynomial.map_id] at hmap
  exact (eq_of_monic_of_dvd_of_natDegree_le hmon₁ hmon₂ hdvd₁
    (natDegree_le_of_dvd hdvd₂ hmon₁.ne_zero)).symm

private lemma isRoot_minpoly_map_conj_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (μ : ℂ) :
    (minpoly ℂ (A.map (starRingEnd ℂ))).IsRoot (star μ) ↔ (minpoly ℂ A).IsRoot μ := by
  rw [minpoly_map_conj, IsRoot.def, eval_map, ← starRingEnd_apply, eval₂_hom, map_eq_zero]
  rfl

private lemma rootMultiplicity_minpoly_map_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (μ : ℂ) :
    (minpoly ℂ (A.map (starRingEnd ℂ))).rootMultiplicity (star μ) =
      (minpoly ℂ A).rootMultiplicity μ := by
  rw [minpoly_map_conj]
  have hm_ne : minpoly ℂ A ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  refine le_antisymm ?_ ?_
  · rw [le_rootMultiplicity_iff hm_ne]
    have hcomp : ((minpoly ℂ A).map (starRingEnd ℂ)).map (starRingEnd ℂ) = minpoly ℂ A := by
      rw [Polynomial.map_map]; simp
    simpa only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hcomp, starRingEnd_apply,
      star_star] using map_dvd (starRingEnd ℂ)
      (pow_rootMultiplicity_dvd ((minpoly ℂ A).map (starRingEnd ℂ)) (star μ))
  · rw [le_rootMultiplicity_iff (map_ne_zero hm_ne)]
    simpa only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, starRingEnd_apply] using
      map_dvd (starRingEnd ℂ) (pow_rootMultiplicity_dvd (minpoly ℂ A) μ)

private lemma not_isRoot_minpoly_zero_of_mul_eq_one {n : Type*} [Finite n]
    {T Tinv : Module.End ℂ (n → ℂ)} (hinvT : Tinv * T = 1) :
    ¬ (minpoly ℂ T).IsRoot 0 := by
  intro hroot
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot; rw [C_0, sub_zero] at hq
  have hm_ne : minpoly ℂ T ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral T)
  have hq_ne : q ≠ 0 := fun hq0 ↦ hm_ne (by rw [hq, hq0, mul_zero])
  have haev : aeval T q = 0 := by
    have h0 := minpoly.aeval ℂ T; rw [hq, map_mul, aeval_X] at h0
    rw [← one_mul (aeval T q), ← hinvT, mul_assoc, h0, mul_zero]
  have hdeg_le := natDegree_le_of_dvd (minpoly.dvd ℂ T haev) hq_ne
  have hdeg_eq : (minpoly ℂ T).natDegree = 1 + q.natDegree := by
    rw [hq, natDegree_X_mul hq_ne, Nat.add_comm]
  omega

private noncomputable def endSpectralProj {n : Type*}
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) : Module.End ℂ (n → ℂ) := by
  classical
  let s := (minpoly ℂ T).roots.toFinset
  exact if μ ∈ s then
    aeval T (lagrangeHermiteFactor s (minpoly ℂ T).rootMultiplicity μ *
      ∏ ν ∈ s.erase μ, (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν)
  else 0

private lemma endSpectralProj_eq {n : Type*} [DecidableEq ℂ]
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) :
    endSpectralProj T μ =
      if μ ∈ (minpoly ℂ T).roots.toFinset then
        aeval T
          (lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset (minpoly ℂ T).rootMultiplicity μ *
            ∏ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ,
              (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν)
      else 0 := by
  rw [endSpectralProj]
  congr!

private lemma mem_roots_minpoly_iff {n : Type*} [Finite n] [DecidableEq ℂ]
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) :
    μ ∈ (minpoly ℂ T).roots.toFinset ↔ (minpoly ℂ T).IsRoot μ := by
  rw [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero (LinearMap.isIntegral T))]

private lemma prod_roots_minpoly_end {n : Type*} [Finite n] [DecidableEq ℂ]
    (T : Module.End ℂ (n → ℂ)) :
    ∏ ν ∈ (minpoly ℂ T).roots.toFinset, (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν =
      minpoly ℂ T := by
  have hm := minpoly.monic (LinearMap.isIntegral T)
  conv_rhs => rw [(IsAlgClosed.splits (minpoly ℂ T)).eq_prod_roots_of_monic hm]
  rw [Finset.prod_multiset_map_count]
  exact Finset.prod_congr rfl fun ν _ ↦ by rw [count_roots]

private lemma endSpectralProj_of_not_isRoot {n : Type*} [Finite n]
    {T : Module.End ℂ (n → ℂ)} {μ : ℂ} (hμ : ¬ (minpoly ℂ T).IsRoot μ) :
    endSpectralProj T μ = 0 := by
  classical
  rw [endSpectralProj_eq, ite_eq_right_iff]
  exact fun hmem ↦ False.elim (hμ ((mem_roots_minpoly_iff T μ).mp hmem))

private lemma endSpectralProj_eq_hermiteInterpolant {n : Type*} [Finite n]
    (T : Module.End ℂ (n → ℂ)) {μ : ℂ} (hμ : (minpoly ℂ T).IsRoot μ) :
    endSpectralProj T μ =
      aeval T (hermiteInterpolant (minpoly ℂ T) (fun ν k ↦ if ν = μ ∧ k = 0 then 1 else 0)) := by
  classical
  have hmem := (mem_roots_minpoly_iff T μ).mpr hμ
  simp only [endSpectralProj_eq, hmem, ↓reduceIte]
  rw [lagrangeHermiteFactor_mul_prod_erase_eq_hermiteInterpolant _ _ hmem, prod_roots_minpoly_end T]

private lemma pow_rootMultiplicity_mul_endSpectralProj {n : Type*} [Finite n]
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) :
    (T - μ • (1 : Module.End ℂ (n → ℂ))) ^ (minpoly ℂ T).rootMultiplicity μ *
      endSpectralProj T μ = 0 := by
  classical
  by_cases hμ : (minpoly ℂ T).IsRoot μ
  · have hmem := (mem_roots_minpoly_iff T μ).mpr hμ
    simp only [endSpectralProj_eq, hmem, ↓reduceIte]
    have hX : aeval T (X - C μ) = T - μ • (1 : Module.End ℂ (n → ℂ)) := by
      simp [Algebra.algebraMap_eq_smul_one]
    have hmul : (X - C μ) ^ (minpoly ℂ T).rootMultiplicity μ *
        ∏ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ,
          (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν = minpoly ℂ T := by
      rw [Finset.mul_prod_erase (minpoly ℂ T).roots.toFinset
        (fun ν ↦ (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν) hmem, prod_roots_minpoly_end T]
    have hpoly : (X - C μ) ^ (minpoly ℂ T).rootMultiplicity μ *
        (lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset (minpoly ℂ T).rootMultiplicity μ *
          ∏ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ,
            (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν) =
        lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset (minpoly ℂ T).rootMultiplicity μ *
          minpoly ℂ T := by
      calc (X - C μ) ^ (minpoly ℂ T).rootMultiplicity μ *
            (lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset (minpoly ℂ T).rootMultiplicity μ *
              ∏ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ,
                (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν)
          = lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset (minpoly ℂ T).rootMultiplicity μ *
              ((X - C μ) ^ (minpoly ℂ T).rootMultiplicity μ *
                ∏ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ,
                  (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν) := by ring
        _ = _ := by rw [hmul]
    rw [← hX, ← map_pow, ← map_mul, hpoly, map_mul, minpoly.aeval, mul_zero]
  · rw [endSpectralProj_of_not_isRoot hμ, mul_zero]

private lemma endSpectralProj_mul_pow_rootMultiplicity {n : Type*} [Finite n]
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) :
    endSpectralProj T μ *
      (T - μ • (1 : Module.End ℂ (n → ℂ))) ^ (minpoly ℂ T).rootMultiplicity μ = 0 := by
  classical
  by_cases hμ : (minpoly ℂ T).IsRoot μ
  · have hmem := (mem_roots_minpoly_iff T μ).mpr hμ
    have hcomm : Commute (endSpectralProj T μ)
        ((T - μ • (1 : Module.End ℂ (n → ℂ))) ^ (minpoly ℂ T).rootMultiplicity μ) := by
      simp only [endSpectralProj_eq, hmem, ↓reduceIte]
      have hX : (T - μ • (1 : Module.End ℂ (n → ℂ))) ^ (minpoly ℂ T).rootMultiplicity μ =
          aeval T ((X - C μ) ^ (minpoly ℂ T).rootMultiplicity μ) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hX, Commute, SemiconjBy, ← map_mul, mul_comm, map_mul]
    rw [hcomm.eq, pow_rootMultiplicity_mul_endSpectralProj]
  · rw [endSpectralProj_of_not_isRoot hμ, zero_mul]

private lemma endSpectralProj_mul_self {n : Type*} [Finite n]
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) :
    endSpectralProj T μ * endSpectralProj T μ = endSpectralProj T μ := by
  classical
  by_cases hμ : (minpoly ℂ T).IsRoot μ
  · have hmem := (mem_roots_minpoly_iff T μ).mpr hμ
    let s := (minpoly ℂ T).roots.toFinset
    let m := (minpoly ℂ T).rootMultiplicity
    let p := lagrangeHermiteFactor s m μ * ∏ ν ∈ s.erase μ, (X - C ν) ^ m ν
    have hdvd : minpoly ℂ T ∣ p ^ 2 - p := by
      rw [← prod_roots_minpoly_end T]
      exact prod_dvd_sq_sub_lagrangeHermiteFactor_mul_prod_erase s m hmem
    have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℂ T)
    rw [map_sub, map_pow, sub_eq_zero, sq] at h0
    simpa only [endSpectralProj_eq, hmem, ↓reduceIte, s, m, p] using h0
  · rw [endSpectralProj_of_not_isRoot hμ, mul_zero]

private lemma endSpectralProj_mul_of_ne {n : Type*} [Finite n]
    (T : Module.End ℂ (n → ℂ)) {μ ν : ℂ} (hμν : μ ≠ ν) :
    endSpectralProj T μ * endSpectralProj T ν = 0 := by
  classical
  by_cases hμ : (minpoly ℂ T).IsRoot μ
  · by_cases hν : (minpoly ℂ T).IsRoot ν
    · have hmemμ := (mem_roots_minpoly_iff T μ).mpr hμ
      have hmemν := (mem_roots_minpoly_iff T ν).mpr hν
      let s := (minpoly ℂ T).roots.toFinset
      let m := (minpoly ℂ T).rootMultiplicity
      have hdvd : minpoly ℂ T ∣
          (lagrangeHermiteFactor s m μ * ∏ j ∈ s.erase μ, (X - C j) ^ m j) *
            (lagrangeHermiteFactor s m ν * ∏ j ∈ s.erase ν, (X - C j) ^ m j) := by
        rw [← prod_roots_minpoly_end T]
        exact prod_dvd_lagrangeHermiteFactor_mul_prod_erase_mul s m hμν
      have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℂ T)
      rw [map_mul] at h0
      simpa only [endSpectralProj_eq, hmemμ, hmemν, ↓reduceIte, s, m] using h0
    · rw [endSpectralProj_of_not_isRoot hν, mul_zero]
  · rw [endSpectralProj_of_not_isRoot hμ, zero_mul]

private lemma sum_endSpectralProj {n : Type*} [Finite n] [DecidableEq ℂ]
    (T : Module.End ℂ (n → ℂ)) :
    ∑ μ ∈ (minpoly ℂ T).roots.toFinset, endSpectralProj T μ = 1 := by
  by_cases hV : Nontrivial (n → ℂ)
  · have hm_ne := minpoly.ne_zero (LinearMap.isIntegral T)
    have hdeg : 0 < (minpoly ℂ T).natDegree := LinearMap.natDegree_minpoly_pos T
    have hne_deg : (minpoly ℂ T).degree ≠ 0 := by
      rw [degree_eq_natDegree hm_ne]; exact_mod_cast hdeg.ne'
    have hroots_ne : (minpoly ℂ T).roots.toFinset.Nonempty := by
      obtain ⟨μ, hμ⟩ := (IsAlgClosed.splits (minpoly ℂ T)).exists_eval_eq_zero hne_deg
      exact ⟨μ, (mem_roots_minpoly_iff T μ).mpr hμ⟩
    have hpos : ∀ μ ∈ (minpoly ℂ T).roots.toFinset, 0 < (minpoly ℂ T).rootMultiplicity μ :=
      fun μ hμ ↦ (rootMultiplicity_pos hm_ne).mpr ((mem_roots_minpoly_iff T μ).mp hμ)
    have haev := congrArg (aeval T) (sum_lagrangeHermiteFactor_mul_prod_erase hpos hroots_ne)
    rw [map_sum, map_one] at haev; rw [← haev]
    exact Finset.sum_congr rfl fun μ hμ ↦ by simp only [endSpectralProj_eq, hμ, ↓reduceIte]
  · rw [not_nontrivial_iff_subsingleton] at hV; exact Subsingleton.elim _ _

private lemma commute_endSpectralProj {n : Type*} [Finite n]
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) : Commute (endSpectralProj T μ) T := by
  classical
  by_cases hμ : (minpoly ℂ T).IsRoot μ
  · have hmem := (mem_roots_minpoly_iff T μ).mpr hμ
    simp only [endSpectralProj_eq, hmem, ↓reduceIte]
    let p := lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset
      (minpoly ℂ T).rootMultiplicity μ *
      ∏ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ,
        (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν
    change aeval T p * T = T * aeval T p
    calc aeval T p * T = aeval T p * aeval T (X : ℂ[X]) := by rw [aeval_X]
      _ = aeval T ((X : ℂ[X]) * p) := by rw [← map_mul, mul_comm]
      _ = T * aeval T p := by rw [map_mul, aeval_X]
  · rw [endSpectralProj_of_not_isRoot hμ]; exact Commute.zero_left T

private lemma range_endSpectralProj {n : Type*} [Finite n]
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) :
    LinearMap.range (endSpectralProj T μ) = T.maxGenEigenspace μ := by
  classical
  rw [T.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ, Module.End.genEigenspace_nat]
  by_cases hμ : (minpoly ℂ T).IsRoot μ
  · refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp,
        pow_rootMultiplicity_mul_endSpectralProj, LinearMap.zero_apply]
    · have hm_ne := minpoly.ne_zero (LinearMap.isIntegral T)
      have hmem := (mem_roots_minpoly_iff T μ).mpr hμ
      have hpos : ∀ ν ∈ (minpoly ℂ T).roots.toFinset, 0 < (minpoly ℂ T).rootMultiplicity ν :=
        fun ν hν ↦ (rootMultiplicity_pos hm_ne).mpr ((mem_roots_minpoly_iff T ν).mp hν)
      have hpoly := one_sub_lagrangeHermiteFactor_mul_prod_erase_eq hpos hmem
      rw [mul_comm ((X - C μ) ^ (minpoly ℂ T).rootMultiplicity μ)] at hpoly
      have haev := congrArg (aeval T) hpoly
      rw [map_sub, map_one] at haev
      simp only [endSpectralProj_eq, hmem, ↓reduceIte]
      have h1 : 1 - aeval T (lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset
            (minpoly ℂ T).rootMultiplicity μ *
            ∏ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ,
              (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν) =
          aeval T (∑ k ∈ (minpoly ℂ T).roots.toFinset.erase μ,
            lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset (minpoly ℂ T).rootMultiplicity k *
              ∏ j ∈ ((minpoly ℂ T).roots.toFinset.erase μ).erase k,
                (X - C j) ^ (minpoly ℂ T).rootMultiplicity j) *
          (T - μ • (1 : Module.End ℂ (n → ℂ))) ^ (minpoly ℂ T).rootMultiplicity μ := by
        rw [haev, map_mul, show aeval T ((X - C μ) ^ (minpoly ℂ T).rootMultiplicity μ) =
            (T - μ • (1 : Module.End ℂ (n → ℂ))) ^ (minpoly ℂ T).rootMultiplicity μ by
          simp [Algebra.algebraMap_eq_smul_one]]
      have hx0 : (1 - aeval T (lagrangeHermiteFactor (minpoly ℂ T).roots.toFinset
          (minpoly ℂ T).rootMultiplicity μ *
          ∏ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ,
            (X - C ν) ^ (minpoly ℂ T).rootMultiplicity ν)) x = 0 := by
        rw [h1, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
      rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx0
      exact ⟨x, hx0.symm⟩
  · rw [endSpectralProj_of_not_isRoot hμ, rootMultiplicity_eq_zero hμ, pow_zero,
      Module.End.one_eq_id, LinearMap.ker_id, LinearMap.range_zero]

private lemma ker_endSpectralProj {n : Type*} [Finite n]
    (T : Module.End ℂ (n → ℂ)) (μ : ℂ) :
    LinearMap.ker (endSpectralProj T μ) = ⨆ (ν : ℂ) (_ : ν ≠ μ), T.maxGenEigenspace ν := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun ν hν x hx ↦ ?_)
  · have hsum : ∑ ν ∈ (minpoly ℂ T).roots.toFinset, endSpectralProj T ν x = x := by
      rw [← LinearMap.sum_apply, sum_endSpectralProj, one_apply_eq_self]
    have hx_erase : ∑ ν ∈ (minpoly ℂ T).roots.toFinset.erase μ, endSpectralProj T ν x = x := by
      by_cases hμ : μ ∈ (minpoly ℂ T).roots.toFinset
      · rw [← Finset.add_sum_erase _ _ hμ, LinearMap.mem_ker.mp hx, zero_add] at hsum; exact hsum
      · rwa [Finset.erase_eq_self.mpr hμ]
    rw [← hx_erase]
    refine Submodule.sum_mem _ fun ν hν ↦
      Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hν) ?_)
    rw [← range_endSpectralProj]; exact LinearMap.mem_range_self _ x
  · rw [← range_endSpectralProj] at hx; obtain ⟨y, rfl⟩ := hx
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, endSpectralProj_mul_of_ne T hν.symm,
      LinearMap.zero_apply]

private lemma toMatrix'_hermiteSpectralProj_map_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (μ : ℂ) :
    (LinearMap.toMatrix' (endSpectralProj (Matrix.toLin' A) μ)).map (starRingEnd ℂ) =
      LinearMap.toMatrix'
        (endSpectralProj (Matrix.toLin' (A.map (starRingEnd ℂ))) (star μ)) := by
  let Abar := A.map (starRingEnd ℂ)
  let T : Module.End ℂ (n → ℂ) := Matrix.toLin' A
  let Tbar : Module.End ℂ (n → ℂ) := Matrix.toLin' Abar
  have hminT : minpoly ℂ T = minpoly ℂ A := Matrix.minpoly_toLin' A
  have hminTbar : minpoly ℂ Tbar = minpoly ℂ Abar := Matrix.minpoly_toLin' Abar
  by_cases hμ : (minpoly ℂ T).IsRoot μ
  · have hμ_bar : (minpoly ℂ Tbar).IsRoot (star μ) := by
      rw [hminTbar]; exact (isRoot_minpoly_map_conj_iff A μ).mpr (hminT ▸ hμ)
    rw [endSpectralProj_eq_hermiteInterpolant T hμ,
      endSpectralProj_eq_hermiteInterpolant Tbar hμ_bar]
    let d : ℂ → ℕ → ℂ := fun ν k ↦ if ν = μ ∧ k = 0 then 1 else 0
    let p := hermiteInterpolant (minpoly ℂ T) d
    have htoMat (M : Matrix n n ℂ) (q : ℂ[X]) :
        LinearMap.toMatrix' (aeval (Matrix.toLin' M : Module.End ℂ (n → ℂ)) q) = aeval M q := by
      change LinearMap.toMatrixAlgEquiv' (aeval (Matrix.toLin' M) q) = aeval M q
      rw [← Polynomial.aeval_algHom_apply LinearMap.toMatrixAlgEquiv',
        show LinearMap.toMatrixAlgEquiv' (Matrix.toLin' M) = M from
          LinearMap.toMatrix'_toLin' M]
    rw [htoMat A p, htoMat Abar _, map_conj_aeval]
    congr 1
    have hdeg_p : (p.map (starRingEnd ℂ)).degree < (minpoly ℂ Tbar).degree := by
      rw [degree_map_eq_of_injective (starRingEnd ℂ).injective p, hminTbar, minpoly_map_conj,
        degree_map_eq_of_injective (starRingEnd ℂ).injective _, ← hminT]
      exact degree_hermiteInterpolant_lt (minpoly.monic (LinearMap.isIntegral T)) d
    refine eq_hermiteInterpolant_of_degree_lt (minpoly.monic (LinearMap.isIntegral Tbar))
      (IsAlgClosed.splits (minpoly ℂ Tbar)) hdeg_p fun ν j hj ↦ ?_
    rw [hminTbar, ← star_star ν, rootMultiplicity_minpoly_map_conj A (star ν), ← hminT] at hj
    have heval := eval_iterate_derivative_hermiteInterpolant
      (minpoly.monic (LinearMap.isIntegral T)) d hj
    rw [iterate_derivative_map, eval_map,
      show ν = starRingEnd ℂ (star ν) from (Complex.conj_conj ν).symm,
      eval₂_hom, starRingEnd_apply, heval]
    by_cases hνμ : ν = star μ
    · subst hνμ; cases j <;> simp [d]
    · have h1 : (starRingEnd ℂ) ν ≠ μ := fun h ↦ hνμ (by rw [← h, starRingEnd_apply, star_star])
      have h2 : ν ≠ starRingEnd ℂ μ := hνμ
      simp [d, h1, h2]
  · have hμ_bar : ¬ (minpoly ℂ Tbar).IsRoot (star μ) := by
      rw [hminTbar, isRoot_minpoly_map_conj_iff, ← hminT]; exact hμ
    rw [endSpectralProj_of_not_isRoot hμ, endSpectralProj_of_not_isRoot hμ_bar, map_zero]
    ext i j; simp

private lemma genEigenspace_inv_eq {n : Type*}
    {T Tinv : Module.End ℂ (n → ℂ)} (hTT : T * Tinv = 1) (hinvT : Tinv * T = 1)
    {lam : ℂ} (hlam : lam ≠ 0) (k : ℕ) :
    Tinv.genEigenspace lam k = T.genEigenspace lam⁻¹ k := by
  rw [Module.End.genEigenspace_nat, Module.End.genEigenspace_nat]
  have hfac₁ : Tinv - lam • (1 : Module.End ℂ (n → ℂ)) = ((-lam) • Tinv) * (T - lam⁻¹ • 1) := by
    calc Tinv - lam • (1 : Module.End ℂ (n → ℂ))
        = (-lam) • 1 - (-1 : ℂ) • Tinv := by rw [neg_smul, neg_one_smul]; abel
      _ = (-lam) • (Tinv * T) - ((-lam) * lam⁻¹) • Tinv := by
          rw [hinvT, neg_mul, mul_inv_cancel₀ hlam]
      _ = ((-lam) • Tinv) * (T - lam⁻¹ • 1) := by
          rw [mul_sub, smul_mul_assoc, smul_mul_smul_comm, mul_one]
  have hcomm_T : Commute Tinv T := hinvT.trans hTT.symm
  have hcomm₁ : Commute ((-lam) • Tinv) (T - lam⁻¹ • (1 : Module.End ℂ (n → ℂ))) :=
    (hcomm_T.sub_right ((Commute.one_right Tinv).smul_right _)).smul_left _
  have hunit : (((-lam⁻¹) • T) ^ k) * (((-lam) • Tinv) ^ k) = 1 := by
    rw [← ((hcomm_T.symm.smul_right _).smul_left _).mul_pow, smul_mul_smul_comm, neg_mul_neg,
      inv_mul_cancel₀ hlam, one_smul, hTT, one_pow]
  rw [hfac₁, hcomm₁.mul_pow]
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [LinearMap.mem_ker] at hx ⊢
    have hx' := congrArg (((-lam⁻¹) • T) ^ k) hx
    change (((-lam⁻¹) • T) ^ k * (((-lam) • Tinv) ^ k * (T - lam⁻¹ • 1) ^ k)) x =
        (((-lam⁻¹) • T) ^ k) 0 at hx'
    rwa [← mul_assoc, hunit, one_mul, map_zero] at hx'
  · rw [LinearMap.mem_ker, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]

private lemma maxGenEigenspace_inv_eq {n : Type*}
    {T Tinv : Module.End ℂ (n → ℂ)} (hTT : T * Tinv = 1) (hinvT : Tinv * T = 1)
    {lam : ℂ} (hlam : lam ≠ 0) :
    Tinv.maxGenEigenspace lam = T.maxGenEigenspace lam⁻¹ := by
  ext x
  have h (k : ℕ) : ((Tinv - lam • (1 : Module.End ℂ (n → ℂ))) ^ k) x = 0 ↔
      ((T - lam⁻¹ • (1 : Module.End ℂ (n → ℂ))) ^ k) x = 0 := by
    have hmem := congrArg (x ∈ ·) (genEigenspace_inv_eq hTT hinvT hlam k)
    simpa only [Module.End.genEigenspace_nat, LinearMap.mem_ker] using iff_of_eq hmem
  simp only [Module.End.mem_maxGenEigenspace, h]

private lemma maxGenEigenspace_zero_eq_bot {n : Type*}
    {T Tinv : Module.End ℂ (n → ℂ)} (hinvT : Tinv * T = 1) :
    T.maxGenEigenspace 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  obtain ⟨k, hk⟩ := (T.mem_maxGenEigenspace 0 x).mp hx; simp only [zero_smul, sub_zero] at hk
  have hpow (m : ℕ) : Tinv ^ m * T ^ m = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc Tinv T, hinvT, one_mul, ih]
  simpa [hk] using congrArg (· x) (hpow k).symm

private lemma hermiteSpectralProj_inv_eq {n : Type*} [Finite n]
    {T Tinv : Module.End ℂ (n → ℂ)} (hTT : T * Tinv = 1) (hinvT : Tinv * T = 1) (lam : ℂ) :
    endSpectralProj Tinv lam = endSpectralProj T lam⁻¹ := by
  classical
  by_cases hlam : lam = 0
  · subst hlam
    rw [_root_.inv_zero, endSpectralProj_of_not_isRoot
        (not_isRoot_minpoly_zero_of_mul_eq_one hTT),
      endSpectralProj_of_not_isRoot (not_isRoot_minpoly_zero_of_mul_eq_one hinvT)]
  · have hr := (range_endSpectralProj Tinv lam).trans
      (maxGenEigenspace_inv_eq hTT hinvT hlam) |>.trans
      (range_endSpectralProj T lam⁻¹).symm
    have hk : LinearMap.ker (endSpectralProj Tinv lam) =
        LinearMap.ker (endSpectralProj T lam⁻¹) := by
      rw [ker_endSpectralProj, ker_endSpectralProj]
      refine le_antisymm (iSup₂_le fun ν hν ↦ ?_) (iSup₂_le fun τ hτ ↦ ?_)
      · by_cases hν0 : ν = 0
        · subst hν0; rw [maxGenEigenspace_zero_eq_bot hTT]; exact bot_le
        · rw [maxGenEigenspace_inv_eq hTT hinvT hν0]
          exact le_iSup₂ (f := fun τ _ ↦ T.maxGenEigenspace τ) ν⁻¹ (inv_injective.ne hν)
      · by_cases hτ0 : τ = 0
        · subst hτ0; rw [maxGenEigenspace_zero_eq_bot hinvT]; exact bot_le
        · rw [show T.maxGenEigenspace τ = Tinv.maxGenEigenspace τ⁻¹ from by
            rw [maxGenEigenspace_inv_eq hTT hinvT (inv_ne_zero hτ0), inv_inv]]
          exact le_iSup₂ (f := fun ν _ ↦ Tinv.maxGenEigenspace ν) τ⁻¹
            fun h ↦ hτ (by rw [← h, inv_inv])
    refine LinearMap.ext fun x ↦ ?_
    have h1 : endSpectralProj T lam⁻¹ (endSpectralProj Tinv lam x) =
        endSpectralProj Tinv lam x := by
      obtain ⟨y, hy⟩ := hr ▸ LinearMap.mem_range_self (endSpectralProj Tinv lam) x
      rw [← hy, ← mul_apply_eq_comp, endSpectralProj_mul_self T lam⁻¹]
    have h2 : endSpectralProj T lam⁻¹ (x - endSpectralProj Tinv lam x) = 0 :=
      LinearMap.mem_ker.mp (hk ▸ LinearMap.mem_ker.mpr (by
        rw [map_sub, ← mul_apply_eq_comp, endSpectralProj_mul_self Tinv lam, sub_self]))
    rw [map_sub, h1, sub_eq_zero] at h2; exact h2.symm

private lemma rootMultiplicity_minpoly_conj_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsConinvolutory A) (μ : ℂ) :
    (minpoly ℂ (Matrix.toLin' A)).rootMultiplicity ((star μ)⁻¹) =
      (minpoly ℂ (Matrix.toLin' A)).rootMultiplicity μ := by
  let Abar := A.map (starRingEnd ℂ)
  let T : Module.End ℂ (n → ℂ) := Matrix.toLin' A
  let Tbar : Module.End ℂ (n → ℂ) := Matrix.toLin' Abar
  by_cases hμ : μ = 0
  · subst hμ; simp
  · have hTT : T * Tbar = 1 := by
      rw [show T * Tbar = Matrix.toLin' (A * Abar) from (Matrix.toLin'_mul A Abar).symm,
        isConinvolutory_iff.mp hA, Matrix.toLin'_one]; rfl
    have hbarT : Tbar * T = 1 := by
      rw [show Tbar * T = Matrix.toLin' (Abar * A) from (Matrix.toLin'_mul Abar A).symm,
        hA.conj_mul_self, Matrix.toLin'_one]; rfl
    have hge_le : ∀ k : ℕ, (minpoly ℂ Tbar).rootMultiplicity (star μ) ≤ k ↔
        (minpoly ℂ T).rootMultiplicity ((star μ)⁻¹) ≤ k := fun k ↦ by
      rw [← Module.End.genEigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le,
        ← Module.End.genEigenspace_eq_maxGenEigenspace_iff_rootMultiplicity_minpoly_le,
        genEigenspace_inv_eq hTT hbarT (star_ne_zero.mpr hμ) k,
        maxGenEigenspace_inv_eq hTT hbarT (star_ne_zero.mpr hμ)]
    rw [le_antisymm ((hge_le _).mp le_rfl) ((hge_le _).mpr le_rfl),
      Matrix.minpoly_toLin', Matrix.minpoly_toLin']
    exact rootMultiplicity_minpoly_map_conj A μ

end SpectralPairing

section MainTheorem

private lemma idempotent_block_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A P₁ P₂ : Matrix n n ℂ} (h2A : Commute P₂ A) (h12 : P₁ * P₂ = 0) :
    ((1 - P₁) + P₁ * A) * ((1 - P₂) + P₂ * A) = (1 - (P₁ + P₂)) + (P₁ + P₂) * A := by
  have h1 : (1 - P₁) * (1 - P₂) = 1 - (P₁ + P₂) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, h12, sub_zero]; abel
  have h2 : (1 - P₁) * (P₂ * A) = P₂ * A := by
    rw [sub_mul, one_mul, ← mul_assoc, h12, zero_mul, sub_zero]
  have h3 : (P₁ * A) * (1 - P₂) = P₁ * A := by
    rw [mul_sub, mul_one, mul_assoc P₁ A P₂, ← h2A.eq, ← mul_assoc P₁ P₂ A, h12, zero_mul,
      sub_zero]
  have h4 : (P₁ * A) * (P₂ * A) = 0 := by
    rw [mul_assoc P₁ A (P₂ * A), ← mul_assoc A P₂ A, ← h2A.eq, mul_assoc P₂ A A,
      ← mul_assoc P₁ P₂ _, h12, zero_mul]
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, add_mul]; abel

private lemma noncommProd_idempotent_block {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (E : ℂ → Matrix n n ℂ)
    (hcommA : ∀ μ, Commute (E μ) A) (horth : ∀ μ ν, μ ≠ ν → E μ * E ν = 0)
    (t : Finset ℂ)
    (hF : (t : Set ℂ).Pairwise (fun μ ν ↦
      Commute ((1 - E μ) + E μ * A) ((1 - E ν) + E ν * A))) :
    t.noncommProd (fun μ ↦ (1 - E μ) + E μ * A) hF =
      (1 - ∑ μ ∈ t, E μ) + (∑ μ ∈ t, E μ) * A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert μ s hμs ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hμs,
      ih (hF.mono (Finset.subset_insert _ _)), Finset.sum_insert hμs]
    refine idempotent_block_mul (Commute.sum_left _ _ _ fun ν _ ↦ hcommA ν) ?_
    exact (Finset.mul_sum _ _ _).trans
      (Finset.sum_eq_zero fun ν hν ↦ horth μ ν (fun h ↦ hμs (h ▸ hν)))

/-- Every coninvolutory matrix `A : Matrix n n ℂ` can be expressed as
`A = NormedSpace.exp (Complex.I • R.map Complex.ofReal)` for some real matrix `R : Matrix n n ℝ`.
This holds in full generality without assuming `A` is diagonalizable. -/
theorem exists_real_exp_of_isConinvolutory {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsConinvolutory A) :
    ∃ R : Matrix n n ℝ, A = NormedSpace.exp (Complex.I • R.map Complex.ofReal) := by
  classical
  by_cases hn : IsEmpty n
  · exact ⟨0, by ext i; exact isEmptyElim i⟩
  let Abar : Matrix n n ℂ := A.map (starRingEnd ℂ)
  let T : Module.End ℂ (n → ℂ) := Matrix.toLin' A
  let Tbar : Module.End ℂ (n → ℂ) := Matrix.toLin' Abar
  have hTT : T * Tbar = 1 := by
    rw [show T * Tbar = Matrix.toLin' (A * Abar) from (Matrix.toLin'_mul A Abar).symm,
      isConinvolutory_iff.mp hA, Matrix.toLin'_one]; rfl
  have hbarT : Tbar * T = 1 := by
    rw [show Tbar * T = Matrix.toLin' (Abar * A) from (Matrix.toLin'_mul Abar A).symm,
      hA.conj_mul_self, Matrix.toLin'_one]; rfl
  let E : ℂ → Matrix n n ℂ := fun μ ↦ LinearMap.toMatrix' (endSpectralProj T μ)
  let s : Finset ℂ := (minpoly ℂ T).roots.toFinset
  let m : ℂ → ℕ := fun μ ↦ (minpoly ℂ T).rootMultiplicity μ
  have hE_eq (μ : ℂ) : E μ = LinearMap.toMatrixAlgEquiv' (endSpectralProj T μ) := rfl
  have hE_idem : ∀ μ, E μ * E μ = E μ := fun μ ↦ by
    rw [hE_eq, ← map_mul, endSpectralProj_mul_self]
  have hE_orth : ∀ μ ν, μ ≠ ν → E μ * E ν = 0 := fun μ ν hμν ↦ by
    rw [hE_eq, hE_eq, ← map_mul, endSpectralProj_mul_of_ne T hμν, map_zero]
  have hE_sum : ∑ μ ∈ s, E μ = 1 := by
    simp_rw [hE_eq]; rw [← map_sum, sum_endSpectralProj T, map_one]
  have hE_commA : ∀ μ, Commute (E μ) A := fun μ ↦ by
    rw [hE_eq, show A = LinearMap.toMatrixAlgEquiv' T from (LinearMap.toMatrix'_toLin' A).symm]
    exact (commute_endSpectralProj T μ).map LinearMap.toMatrixAlgEquiv'
  have hE_conj : ∀ μ, (E μ).map (starRingEnd ℂ) = E ((star μ)⁻¹) := fun μ ↦ by
    rw [show (E μ).map (starRingEnd ℂ) =
        LinearMap.toMatrix' (endSpectralProj Tbar (star μ)) from
      toMatrix'_hermiteSpectralProj_map_conj A μ, hermiteSpectralProj_inv_eq hTT hbarT (star μ)]
  have hm_eq : ∀ μ, m ((star μ)⁻¹) = m μ := fun μ ↦ rootMultiplicity_minpoly_conj_inv hA μ
  have hm_ne0 : minpoly ℂ T ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral T)
  have hs_mem : ∀ μ, μ ∈ s ↔ (star μ)⁻¹ ∈ s := fun μ ↦ by
    simp only [s, Multiset.mem_toFinset, mem_roots hm_ne0, ← rootMultiplicity_pos hm_ne0]
    change 0 < m μ ↔ 0 < m ((star μ)⁻¹); rw [hm_eq μ]
  have hμ_ne0 : ∀ μ ∈ s, μ ≠ 0 := fun μ hμ h0 ↦
    not_isRoot_minpoly_zero_of_mul_eq_one hbarT
      (h0 ▸ (mem_roots hm_ne0).mp (Multiset.mem_toFinset.mp hμ))
  let y : ℂ → Matrix n n ℂ := fun μ ↦ μ⁻¹ • (A - μ • 1)
  let N : ℂ → Matrix n n ℂ := fun μ ↦ E μ * y μ
  have hE_comm_y : ∀ μ, Commute (E μ) (y μ) := fun μ ↦
    ((hE_commA μ).sub_right ((Commute.one_right (E μ)).smul_right μ)).smul_right μ⁻¹
  have hEN : ∀ μ, E μ * N μ = N μ := fun μ ↦ by dsimp only [N]; rw [← mul_assoc, hE_idem μ]
  have hNE : ∀ μ, N μ * E μ = N μ := fun μ ↦ by
    dsimp only [N]; rw [mul_assoc, ← (hE_comm_y μ).eq, ← mul_assoc, hE_idem μ]
  have hN_pow : ∀ μ ∈ s, N μ ^ m μ = 0 := fun μ hμ ↦ by
    have hm_pos : 0 < m μ :=
      (rootMultiplicity_pos hm_ne0).mpr ((mem_roots hm_ne0).mp (Multiset.mem_toFinset.mp hμ))
    have hproj_pow : E μ * (A - μ • 1) ^ m μ = 0 := by
      simpa only [map_mul, map_pow, map_sub, map_smul, map_one,
          show LinearMap.toMatrixAlgEquiv' T = A from LinearMap.toMatrix'_toLin' A,
          ← hE_eq, map_zero] using
        congrArg LinearMap.toMatrixAlgEquiv'
          (endSpectralProj_mul_pow_rootMultiplicity T μ)
    dsimp only [N, y]
    rw [(hE_comm_y μ).mul_pow, idempotent_pow (hE_idem μ) hm_pos, smul_pow, mul_smul_comm,
      hproj_pow, smul_zero]
  let L : ℂ → Matrix n n ℂ := fun μ ↦ aeval (N μ) (nilpotentLogPoly (m μ))
  let Q_term : ℂ → Matrix n n ℂ := fun μ ↦ coninvolLogScalar μ • E μ + L μ
  let Q : Matrix n n ℂ := ∑ μ ∈ s, Q_term μ
  have hEL_left : ∀ μ, E μ * L μ = L μ := fun μ ↦ by
    obtain ⟨q, hq⟩ := X_dvd_nilpotentLogPoly (m μ)
    rw [show L μ = aeval (N μ) (nilpotentLogPoly (m μ)) from rfl, hq, map_mul, aeval_X,
      ← mul_assoc, hEN μ]
  have hEL_right : ∀ μ, L μ * E μ = L μ := fun μ ↦ by
    obtain ⟨q, hq⟩ := X_dvd_nilpotentLogPoly (m μ)
    have hq' : nilpotentLogPoly (m μ) = q * X := by rw [hq, mul_comm]
    rw [show L μ = aeval (N μ) (nilpotentLogPoly (m μ)) from rfl, hq', map_mul, aeval_X,
      mul_assoc, hNE μ]
  have hQ_comm : (s : Set ℂ).Pairwise fun μ ν ↦ Commute (Q_term μ) (Q_term ν) := by
    have hEQ_r (μ : ℂ) : Q_term μ * E μ = Q_term μ := by
      dsimp only [Q_term]; rw [add_mul, smul_mul_assoc, hE_idem μ, hEL_right μ]
    have hEQ_l (μ : ℂ) : E μ * Q_term μ = Q_term μ := by
      dsimp only [Q_term]; rw [mul_add, mul_smul_comm, hE_idem μ, hEL_left μ]
    intro μ _ ν _ hμν
    have hmul0 (a b : ℂ) (hab : a ≠ b) : Q_term a * Q_term b = 0 := by
      rw [← hEQ_r a, ← hEQ_l b, mul_assoc (Q_term a), ← mul_assoc (E a), hE_orth a b hab,
        zero_mul, mul_zero]
    rw [Commute, SemiconjBy, hmul0 μ ν hμν, hmul0 ν μ hμν.symm]
  have hexp_term : ∀ μ ∈ s, NormedSpace.exp (Q_term μ) = (1 - E μ) + E μ * A := fun μ hμ ↦ by
    have hcomm_cL : Commute (coninvolLogScalar μ • E μ) (L μ) := by
      rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, hEL_left μ, hEL_right μ]
    rw [show Q_term μ = coninvolLogScalar μ • E μ + L μ from rfl,
      Matrix.exp_add_of_commute _ _ hcomm_cL, exp_smul_idempotent (hE_idem μ),
      complex_exp_coninvolLogScalar (hμ_ne0 μ hμ), exp_aeval_nilpotentLogPoly (hN_pow μ hμ)]
    have h1EN : (1 - E μ) * N μ = 0 := by
      dsimp only [N]; rw [sub_mul, one_mul, ← mul_assoc, hE_idem μ, sub_self]
    have hμ_inv : μ • (E μ + N μ) = E μ * A := by
      dsimp only [N, y]
      rw [smul_add, mul_smul_comm, smul_smul, mul_inv_cancel₀ (hμ_ne0 μ hμ), one_smul,
        show μ • E μ = E μ * (μ • (1 : Matrix n n ℂ)) by rw [mul_smul_comm, mul_one],
        ← mul_add, add_sub_cancel]
    rw [add_mul, mul_add, mul_add, mul_one, mul_one, h1EN, add_zero, smul_mul_assoc, hEN μ,
      ← smul_add, hμ_inv]
  have hexp_Q : NormedSpace.exp Q = A := by
    calc NormedSpace.exp Q
        = s.noncommProd (fun μ ↦ NormedSpace.exp (Q_term μ))
            (fun _ hi _ hj _ ↦ (hQ_comm.forall₂ hi hj).exp) :=
          Matrix.exp_sum_of_commute s Q_term hQ_comm
      _ = s.noncommProd (fun μ ↦ (1 - E μ) + E μ * A) _ :=
          Finset.noncommProd_congr rfl (fun μ hμ ↦ hexp_term μ hμ) _
      _ = (1 - ∑ μ ∈ s, E μ) + (∑ μ ∈ s, E μ) * A :=
          noncommProd_idempotent_block A E hE_commA hE_orth s _
      _ = A := by rw [hE_sum, sub_self, zero_add, one_mul]
  have hQ_conj : Q.map (starRingEnd ℂ) = -Q := by
    have hterm_conj : ∀ μ ∈ s, (Q_term μ).map (starRingEnd ℂ) = -Q_term ((star μ)⁻¹) := by
      intro μ hμ
      let ν := (star μ)⁻¹
      have hν : ν ∈ s := (hs_mem μ).mp hμ
      have hμ0 : μ ≠ 0 := hμ_ne0 μ hμ
      have hstar0 : star μ ≠ 0 := star_ne_zero.mpr hμ0
      have hEν_Nbar : E ν * (N μ).map (starRingEnd ℂ) = (N μ).map (starRingEnd ℂ) := by
        dsimp only [N]; rw [map_conj_mul, hE_conj μ, ← mul_assoc, hE_idem ν]
      have hprod_Eν : (E ν + N ν) * (E ν + (N μ).map (starRingEnd ℂ)) = E ν := by
        have hleft : E ν + N ν = E ν * (star μ • A) := by
          dsimp only [N, y]
          rw [show E ν + E ν * ν⁻¹ • (A - ν • 1) = E ν * (1 + ν⁻¹ • (A - ν • 1)) by
              rw [mul_add, mul_one], show ν⁻¹ = star μ from inv_inv (star μ), smul_sub,
            smul_smul, mul_inv_cancel₀ hstar0, one_smul, add_sub_cancel]
        have hright : E ν + (N μ).map (starRingEnd ℂ) = E ν * ((star μ)⁻¹ • Abar) := by
          dsimp only [N, y]; rw [map_conj_mul, hE_conj μ]
          have hy_bar : (μ⁻¹ • (A - μ • (1 : Matrix n n ℂ))).map (starRingEnd ℂ) =
              (star μ)⁻¹ • Abar - 1 := by
            ext i j; by_cases hij : i = j
            · subst hij
              simp [Abar, mul_sub, inv_mul_cancel₀ (show starRingEnd ℂ μ ≠ 0 from hstar0)]
            · simp [Abar, hij]
          rw [show E ν + E ν * (μ⁻¹ • (A - μ • 1)).map (starRingEnd ℂ) =
              E ν * (1 + ((star μ)⁻¹ • Abar - 1)) by rw [mul_add, mul_one, hy_bar],
            add_sub_cancel]
        have hAA : (star μ • A) * ((star μ)⁻¹ • Abar) = 1 := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hstar0, one_smul,
            isConinvolutory_iff.mp hA]
        calc (E ν + N ν) * (E ν + (N μ).map (starRingEnd ℂ))
            = (E ν * (star μ • A)) * (E ν * ((star μ)⁻¹ • Abar)) := by rw [hleft, hright]
          _ = (E ν * E ν) * ((star μ • A) * ((star μ)⁻¹ • Abar)) := by
              simp only [mul_assoc]
              rw [← mul_assoc (star μ • A) (E ν), ← ((hE_commA ν).smul_right (star μ)).eq]
              simp only [mul_assoc]
          _ = E ν := by rw [hE_idem ν, hAA, mul_one]
      have huv₁ : (1 + N ν) * (1 + (N μ).map (starRingEnd ℂ)) = 1 := by
        have hexp : E ν + (N ν + (N μ).map (starRingEnd ℂ) +
            N ν * (N μ).map (starRingEnd ℂ)) = E ν := by
          calc E ν + (N ν + (N μ).map (starRingEnd ℂ) + N ν * (N μ).map (starRingEnd ℂ))
              = (E ν + N ν) * (E ν + (N μ).map (starRingEnd ℂ)) := by
                rw [add_mul, mul_add, mul_add, hE_idem ν, hEν_Nbar, hNE ν]; abel
            _ = E ν := hprod_Eν
        rw [show (1 + N ν) * (1 + (N μ).map (starRingEnd ℂ)) =
            1 + (N ν + (N μ).map (starRingEnd ℂ) + N ν * (N μ).map (starRingEnd ℂ)) by
          rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]; abel,
          add_eq_left.mp hexp, add_zero]
      have hL_poly_conj : (nilpotentLogPoly (m μ)).map (starRingEnd ℂ) =
          nilpotentLogPoly (m ν) := by
        rw [hm_eq μ]; dsimp only [nilpotentLogPoly]; rw [Polynomial.map_sum]; simp
      have hL_conj : (L μ).map (starRingEnd ℂ) = -L ν := by
        dsimp only [L]; rw [map_conj_aeval, hL_poly_conj]
        exact aeval_nilpotentLogPoly_inv_sub_one (hN_pow ν hν) huv₁ (mul_eq_one_comm.mp huv₁)
      rw [show (Q_term μ).map (starRingEnd ℂ) = star (coninvolLogScalar μ) •
            (E μ).map (starRingEnd ℂ) + (L μ).map (starRingEnd ℂ) from by
          ext i j; simp [Q_term],
        hE_conj μ, star_coninvolLogScalar hμ0, hL_conj, neg_smul, neg_add]
    rw [show Q.map (starRingEnd ℂ) = ∑ μ ∈ s, (Q_term μ).map (starRingEnd ℂ) from by
        ext i j; simp [Q, Matrix.sum_apply],
      Finset.sum_congr rfl hterm_conj, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij (fun μ _ ↦ (star μ)⁻¹) (fun μ hμ ↦ (hs_mem μ).mp hμ) ?_ ?_
      fun _ _ ↦ rfl
    · intro μ₁ _ μ₂ _ h; simpa using congrArg (fun z : ℂ ↦ (star z)⁻¹) h
    · intro ν hν; exact ⟨(star ν)⁻¹, (hs_mem ν).mp hν, by simp⟩
  let R : Matrix n n ℝ := ((-Complex.I) • Q).map Complex.re
  refine ⟨R, ?_⟩
  have hRQ : Complex.I • R.map Complex.ofReal = Q := by
    ext i j
    have hre0 : (Q i j).re = 0 := by
      linarith [show (Q i j).re = -(Q i j).re by
        simpa using congrArg Complex.re (congr_fun₂ hQ_conj i j)]
    apply Complex.ext <;> simp [R, hre0]
  rw [hRQ, hexp_Q]

/-- A square complex matrix `A : Matrix n n ℂ` is coninvolutory if and only if
`A = NormedSpace.exp (Complex.I • R.map Complex.ofReal)` for some real matrix
`R : Matrix n n ℝ`. -/
theorem isConinvolutory_iff_exists_real_exp {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} :
    IsConinvolutory A ↔
      ∃ R : Matrix n n ℝ, A = NormedSpace.exp (Complex.I • R.map Complex.ofReal) :=
  ⟨exists_real_exp_of_isConinvolutory, fun ⟨R, hR⟩ ↦ hR ▸ isConinvolutory_exp_I_smul_real R⟩

end MainTheorem

section Witness

/-- Non-diagonalizable `2 × 2` coninvolutory matrix-exponential witness:
`A = [[1, I], [0, 1]] = exp (I • [[0, 1], [0, 0]])` is coninvolutory and not diagonalizable. -/
theorem exists_nondiagonalizable_coninvolutory_exp_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      IsConinvolutory A ∧ ¬ Matrix.IsDiagonalizable A ∧
        A = NormedSpace.exp (Complex.I • R.map Complex.ofReal) := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let M : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • R.map Complex.ofReal
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
  have hM2 : M ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [M, R, Matrix.mul_apply]
  have hexp : NormedSpace.exp M = A := by
    rw [exp_eq_sum_of_pow_eq_zero hM2, Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, R, A]
  have hnotdiag : ¬ Matrix.IsDiagonalizable A := by
    intro hdiag; rcases Matrix.isDiagonalizable_iff.mp hdiag with ⟨u, d, hd⟩
    have hA1 : (A - 1) ^ 2 = 0 := by
      rw [sq]; ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Matrix.one_apply]
    let U : Matrix (Fin 2) (Fin 2) ℂ := u
    let Uinv : Matrix (Fin 2) (Fin 2) ℂ := (u⁻¹ : GL (Fin 2) ℂ)
    have hUU : U * Uinv = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hUinvU : Uinv * U = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hd1 : diagonal (fun i ↦ d i - 1) ^ 2 = 0 := by
      have hconj : Uinv * (A - 1) * U = diagonal (fun i ↦ d i - 1) := by
        rw [mul_sub, sub_mul, mul_one, hUinvU, hd]; ext i j; by_cases hij : i = j <;> simp [hij]
      calc diagonal (fun i ↦ d i - 1) ^ 2
          = Uinv * ((A - 1) * ((U * Uinv) * (A - 1))) * U := by
            rw [← hconj, sq]; simp only [mul_assoc]
        _ = 0 := by rw [hUU, one_mul, ← sq, hA1, mul_zero, zero_mul]
    have hd_one : d = fun _ ↦ 1 := funext fun i ↦ sub_eq_zero.mp <| mul_self_eq_zero.mp <| by
      simpa only [sq, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.zero_apply] using
        congr_fun₂ hd1 i i
    have hA_one : A = 1 := by
      rw [hd_one, Matrix.diagonal_one] at hd
      rw [← mul_one A, ← hUU, ← mul_assoc A, ← one_mul (A * U), ← hUU, mul_assoc U,
        ← mul_assoc Uinv, hd, mul_one, hUU]
    have h01 := congr_fun₂ hA_one 0 1; simp [A] at h01
  exact ⟨A, R, hexp ▸ isConinvolutory_exp_I_smul_real R, hnotdiag, hexp.symm⟩

end Witness

end Papers.arxiv_1905_11106
