module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingkai Ouyang, David R. White, Earl T.
   Campbell, "Compilation by stochastic Hamiltonian sparsification", arXiv:1910.06255,
   https://arxiv.org/abs/1910.06255, DOI: https://doi.org/10.22331/q-2020-02-27-235. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Diamond norm, Liouville superoperators, and unitary channels

Defines the stabilized trace-to-trace operator norm (diamond norm) on finite-dimensional complex
matrix superoperators `Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ` directly on top of `Matrix.traceNorm`
(`CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition`) and the `L²` operator norm
`Matrix.toEuclideanCLM` (`Mathlib.Analysis.CStarAlgebra.Matrix`), together with unitary channels,
Liouville generators `L_X(ρ) = -i (X ρ - ρ X)`, superoperator exponentials, Bochner integral
bounds, and contraction telescoping lemmas.

## Main definitions

* `Papers.arxiv_1910_06255.tensorId`: tensor extension `Φ ⊗ id_κ` on block matrices
  `Matrix (ι × κ) (ι × κ) ℂ`.
* `Papers.arxiv_1910_06255.diamondNorm`: the diamond norm
  `‖Φ‖_◇ = sup { ‖(Φ ⊗ id_ι)(X)‖₁ | ‖X‖₁ ≤ 1 }`.
* `Papers.arxiv_1910_06255.unitaryChannel`: conjugation superoperator `ρ ↦ U ρ Uᴴ`.
* `Papers.arxiv_1910_06255.liouvillian`: Liouville superoperator `L_X(ρ) = -i (X ρ - ρ X)`.
* `Papers.arxiv_1910_06255.superOpExp`: exponential `exp(Φ)` of a superoperator.

## Main results

* `Papers.arxiv_1910_06255.traceNorm_mul_le_opNorm_mul_traceNorm`: matrix Hölder inequality
  `‖A * M‖₁ ≤ ‖A‖_∞ * ‖M‖₁`.
* `Papers.arxiv_1910_06255.diamondNorm_comp_le`: submultiplicativity of the diamond norm.
* `Papers.arxiv_1910_06255.diamondNorm_liouvillian_le`: `‖L_X‖_◇ ≤ 2 ‖X‖_∞`.
* `Papers.arxiv_1910_06255.superOpExp_smul_liouvillian`: `exp(s • L_H)(ρ) = e^{-isH} ρ e^{isH}`
  for Hermitian `H` (`main.tex:230-232`).
* `Papers.arxiv_1910_06255.diamondNorm_pow_sub_pow_le`: telescoping bound
  `‖Φ ^ r - Ψ ^ r‖_◇ ≤ r * ‖Φ - Ψ‖_◇` for contractions (`main.tex:324`).
-/

public section

namespace Papers.arxiv_1910_06255

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

section MatrixHolder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A unitary matrix has `L²` operator norm at most `1`. -/
theorem opNorm_unitary_le_one {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact le_of_eq ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v)

/-- Submultiplicativity of the `L²` operator norm on square complex matrices. -/
theorem opNorm_mul_le (A B : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A * B)‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖ := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.cstar_norm_def] using Matrix.l2_opNorm_mul A B

/-- Taking the conjugate transpose preserves the `L²` operator norm. -/
theorem opNorm_conjTranspose (A : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ‖ =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.cstar_norm_def] using Matrix.l2_opNorm_conjTranspose A

/-- The identity matrix has `L²` operator norm at most `1`. -/
theorem opNorm_one_le :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ)

/-- Tensoring a matrix on the right with the identity preserves the `L²` operator norm bound:
`‖A ⊗ₖ 1‖_∞ ≤ ‖A‖_∞`. -/
theorem opNorm_kronecker_one_le (A : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix κ κ ℂ))‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix κ κ ℂ)) v‖ ^ 2 ≤
      (‖T‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let vk : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i : ι ↦ v.ofLp (i, k))
    have hstep : ‖T vk‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖vk‖ ^ 2 := by
      have hle : ‖T vk‖ ≤ ‖T‖ * ‖vk‖ := T.le_opNorm vk
      nlinarith [norm_nonneg (T vk), norm_nonneg T, norm_nonneg vk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hstep
    convert hstep using 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
        Matrix.kronecker_one_mulVec_apply]
    · rw [Finset.mul_sum]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg v))).mp hsq

/-- For a matrix `M`, its `L²` operator norm is bounded by its trace norm:
`‖M‖_∞ ≤ ‖M‖₁`. -/
theorem opNorm_le_traceNorm (M : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖ ≤ M.traceNorm := by
  obtain ⟨V, hV, hVM⟩ := M.exists_unitary_polar
  set H := CFC.sqrt (Mᴴ * M)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  have hM_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ := by
    rw [← hVM]
    calc
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V * H)‖
          ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V‖ *
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ := opNorm_mul_le V H
      _ ≤ 1 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ :=
          mul_le_mul_of_nonneg_right (opNorm_unitary_le_one hV) (norm_nonneg _)
      _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ := one_mul _
  let U := star hH_herm.eigenvectorUnitary
  let e := hH_herm.eigenvalues
  let D : Matrix ι ι ℂ := diagonal fun i ↦ (e i : ℂ)
  have hUD : Unitary.conjStarAlgAut ℂ _ U H = D := hH_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hH_eq : H = (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) * D *
      ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ := by
    have h1 : (U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ = D := by
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hUD
    have hU_mem : (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ :=
      hH_herm.eigenvectorUnitary.2
    have hmul1 : (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
        ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU_mem
    have hUval : (U : Matrix ι ι ℂ) = ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ := rfl
    rw [hUval, conjTranspose_conjTranspose] at h1
    calc
      H = 1 * H * 1 := by simp
      _ = ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
            ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ) * H *
          ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
            ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ) := by rw [hmul1]
      _ = (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
          (((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ * H *
            (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ)) *
          ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) * D *
          ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ := by rw [h1]
  have hH_le_D : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D‖ := by
    rw [hH_eq]
    have hU1 : (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ :=
      hH_herm.eigenvectorUnitary.2
    have hU2 : ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ ∈ unitaryGroup ι ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hU1
    calc
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) * D *
              ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ)‖
          ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) * D)‖ *
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              ((hH_herm.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ‖ := opNorm_mul_le _ _
      _ ≤ (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ)‖ *
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D‖) * 1 := by
          refine mul_le_mul (opNorm_mul_le _ _) (opNorm_unitary_le_one hU2) (norm_nonneg _) ?_
          exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ ≤ (1 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D‖) * 1 := by
          gcongr
          exact opNorm_unitary_le_one hU1
      _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D‖ := by ring
  have hD_le : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D‖ ≤ ∑ i : ι, |e i| := by
    open scoped Matrix.Norms.L2Operator in
    have hD_eq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D‖ = ‖fun i : ι ↦ (e i : ℂ)‖ := by
      simpa only [Matrix.cstar_norm_def] using Matrix.l2_opNorm_diagonal (fun i : ι ↦ (e i : ℂ))
    rw [hD_eq]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦ ?_
    rw [Complex.norm_real]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (e j)) (Finset.mem_univ i)
  have htr : ∑ i : ι, |e i| = M.traceNorm := by
    rw [← hH_herm.traceNorm_eq_sum_abs_eigenvalues]
    have hM_tr : M.traceNorm = H.traceNorm := by
      have hH_tr : H.traceNorm = H.trace.re := by
        have hsqrt : CFC.sqrt (Hᴴ * H) = H := by
          apply CFC.sqrt_unique _ hH_psd.nonneg
          rw [hH_herm.eq]
        unfold Matrix.traceNorm
        rw [hsqrt]
      rw [hH_tr]
      rfl
    exact hM_tr.symm
  exact (hM_norm.trans hH_le_D).trans (hD_le.trans (le_of_eq htr))

/-- **Matrix Hölder inequality (left)**: `‖A * M‖₁ ≤ ‖A‖_∞ * ‖M‖₁`. -/
theorem traceNorm_mul_le_opNorm_mul_traceNorm (A M : Matrix ι ι ℂ) :
    (A * M).traceNorm ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * M.traceNorm := by
  obtain ⟨U, hU, hAM, _⟩ := (A * M).traceNorm_eq_max_re_trace
  obtain ⟨V, hV, hVM⟩ := M.exists_unitary_polar
  set H := CFC.sqrt (Mᴴ * M)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  let Q : Matrix ι ι ℂ := (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hQ_mem : Q ∈ unitaryGroup ι ℂ := hH_herm.eigenvectorUnitary.2
  have hQ_star_mem : Qᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hQ_mem
  have hU_star_mem : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  let e := hH_herm.eigenvalues
  let D : Matrix ι ι ℂ := diagonal fun i ↦ (e i : ℂ)
  have hH_eq : H = Q * D * Qᴴ := by
    have hUD : Unitary.conjStarAlgAut ℂ _ (star hH_herm.eigenvectorUnitary) H = D :=
      hH_herm.conjStarAlgAut_star_eigenvectorUnitary
    have h1 : Qᴴ * H * Q = D := by
      simpa [Q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hUD
    have hQQ : Q * Qᴴ = 1 := by
      simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hQ_mem
    calc
      H = 1 * H * 1 := by simp
      _ = (Q * Qᴴ) * H * (Q * Qᴴ) := by rw [hQQ]
      _ = Q * (Qᴴ * H * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * D * Qᴴ := by rw [h1]
  set W : Matrix ι ι ℂ := Qᴴ * Uᴴ * A * V * Q
  have htrace : (Uᴴ * (A * M)).trace = (W * D).trace := by
    rw [← hVM, hH_eq]
    calc
      (Uᴴ * (A * (V * (Q * D * Qᴴ)))).trace
          = ((Uᴴ * A * V * Q * D) * Qᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Qᴴ * (Uᴴ * A * V * Q * D)).trace := trace_mul_comm _ _
      _ = (W * D).trace := by simp only [W, Matrix.mul_assoc]
  have hW_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) W‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := by
    have hle1 := opNorm_mul_le (Qᴴ * Uᴴ * A * V) Q
    have hle2 := opNorm_mul_le (Qᴴ * Uᴴ * A) V
    have hle3 := opNorm_mul_le (Qᴴ * Uᴴ) A
    have hle4 := opNorm_mul_le Qᴴ Uᴴ
    have hQ1 := opNorm_unitary_le_one hQ_mem
    have hQs1 := opNorm_unitary_le_one hQ_star_mem
    have hUs1 := opNorm_unitary_le_one hU_star_mem
    have hV1 := opNorm_unitary_le_one hV
    have hQU1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Qᴴ * Uᴴ)‖ ≤ 1 := by
      calc
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Qᴴ * Uᴴ)‖
            ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Qᴴ‖ *
              ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Uᴴ‖ := hle4
        _ ≤ 1 * 1 := mul_le_mul hQs1 hUs1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) W‖
          ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Qᴴ * Uᴴ * A * V)‖ * 1 :=
            hle1.trans (mul_le_mul_of_nonneg_left hQ1 (norm_nonneg _))
      _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Qᴴ * Uᴴ * A * V)‖ := mul_one _
      _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Qᴴ * Uᴴ * A)‖ * 1 :=
            hle2.trans (mul_le_mul_of_nonneg_left hV1 (norm_nonneg _))
      _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Qᴴ * Uᴴ * A)‖ := mul_one _
      _ ≤ 1 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ :=
            hle3.trans (mul_le_mul_of_nonneg_right hQU1 (norm_nonneg _))
      _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := one_mul _
  have he_nonneg : ∀ i : ι, 0 ≤ e i := hH_psd.eigenvalues_nonneg
  have hsum_e : ∑ i : ι, e i = M.traceNorm := by
    have htr_D : D.trace.re = H.trace.re := by
      have h1 : D.trace = (Qᴴ * H * Q).trace := by
        have hUD : Unitary.conjStarAlgAut ℂ _ (star hH_herm.eigenvectorUnitary) H = D :=
          hH_herm.conjStarAlgAut_star_eigenvectorUnitary
        have h2 : Qᴴ * H * Q = D := by
          simpa [Q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hUD
        rw [h2]
      have hQQ : Q * Qᴴ = 1 := by
        simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hQ_mem
      rw [h1, trace_mul_cycle, hQQ, Matrix.one_mul]
    calc
      ∑ i : ι, e i = D.trace.re := by
        simp [D, Matrix.trace_diagonal, Complex.re_sum]
      _ = H.trace.re := htr_D
      _ = M.traceNorm := rfl
  rw [← hAM, htrace]
  calc
    (W * D).trace.re = ∑ i : ι, (W i i * (e i : ℂ)).re := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, D, Complex.re_sum]
    _ = ∑ i : ι, (W i i).re * e i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Complex.mul_re]
    _ ≤ ∑ i : ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * e i := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (he_nonneg i)
      have hre : (W i i).re ≤ ‖W i i‖ := Complex.re_le_norm (W i i)
      have hentry : ‖W i i‖ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) W‖ := by
        open scoped Matrix.Norms.L2Operator in
        simpa only [Matrix.cstar_norm_def] using Matrix.norm_apply_le_l2_opNorm W i i
      exact (hre.trans hentry).trans hW_norm
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ∑ i : ι, e i := by
      rw [← Finset.mul_sum]
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * M.traceNorm := by
      rw [hsum_e]

/-- **Matrix Hölder inequality (right)**: `‖M * A‖₁ ≤ ‖M‖₁ * ‖A‖_∞`. -/
theorem traceNorm_mul_le_traceNorm_mul_opNorm (M A : Matrix ι ι ℂ) :
    (M * A).traceNorm ≤ M.traceNorm * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := by
  calc
    (M * A).traceNorm = (M * A)ᴴ.traceNorm := (Matrix.traceNorm_conjTranspose _).symm
    _ = (Aᴴ * Mᴴ).traceNorm := by rw [conjTranspose_mul]
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ‖ * Mᴴ.traceNorm :=
        traceNorm_mul_le_opNorm_mul_traceNorm Aᴴ Mᴴ
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * M.traceNorm := by
        rw [opNorm_conjTranspose, Matrix.traceNorm_conjTranspose]
    _ = M.traceNorm * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := mul_comm _ _

end MatrixHolder

section TensorAndDiamondNorm

variable {ι κ : Type*}

/-- Blockwise tensor extension `Φ ⊗ id_κ` of a linear superoperator
`Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ` to `Matrix (ι × κ) (ι × κ) ℂ`. -/
def tensorId (κ : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X p q := Φ (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1
  map_add' X Y := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    have hblock : Matrix.of (fun a b ↦ (X + Y) (a, k₁) (b, k₂)) =
        Matrix.of (fun a b ↦ X (a, k₁) (b, k₂)) + Matrix.of (fun a b ↦ Y (a, k₁) (b, k₂)) := by
      ext a b; rfl
    change Φ (Matrix.of fun a b ↦ (X + Y) (a, k₁) (b, k₂)) i₁ i₂ =
      Φ (Matrix.of fun a b ↦ X (a, k₁) (b, k₂)) i₁ i₂ +
      Φ (Matrix.of fun a b ↦ Y (a, k₁) (b, k₂)) i₁ i₂
    rw [hblock, map_add]
    rfl
  map_smul' c X := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    have hblock : Matrix.of (fun a b ↦ (c • X) (a, k₁) (b, k₂)) =
        c • Matrix.of (fun a b ↦ X (a, k₁) (b, k₂)) := by
      ext a b; rfl
    change Φ (Matrix.of fun a b ↦ (c • X) (a, k₁) (b, k₂)) i₁ i₂ =
      c * Φ (Matrix.of fun a b ↦ X (a, k₁) (b, k₂)) i₁ i₂
    rw [hblock, map_smul]
    rfl

/-- Evaluation formula for `tensorId`. -/
theorem tensorId_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (X : Matrix (ι × κ) (ι × κ) ℂ) (p q : ι × κ) :
    tensorId κ Φ X p q = Φ (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1 := by
  rfl

/-- `tensorId` maps the identity superoperator to the identity superoperator. -/
@[simp]
theorem tensorId_id : tensorId κ (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) =
    LinearMap.id := by
  ext X ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl

/-- `tensorId` maps the zero superoperator to zero. -/
@[simp]
theorem tensorId_zero : tensorId κ (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 0 := by
  ext X ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl

/-- Additivity of `tensorId`. -/
theorem tensorId_add (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    tensorId κ (Φ + Ψ) = tensorId κ Φ + tensorId κ Ψ := by
  ext X ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl

/-- Subtractivity of `tensorId`. -/
theorem tensorId_sub (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    tensorId κ (Φ - Ψ) = tensorId κ Φ - tensorId κ Ψ := by
  ext X ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl

/-- Negation law for `tensorId`. -/
theorem tensorId_neg (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    tensorId κ (-Φ) = -tensorId κ Φ := by
  ext X ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl

/-- Complex scalar homogeneity of `tensorId`. -/
theorem tensorId_smul (c : ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    tensorId κ (c • Φ) = c • tensorId κ Φ := by
  ext X ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl

/-- Real scalar homogeneity of `tensorId`. -/
theorem tensorId_real_smul (r : ℝ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    tensorId κ (r • Φ) = r • tensorId κ Φ := by
  ext X ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl

/-- Functoriality of `tensorId` under composition. -/
theorem tensorId_comp (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    tensorId κ (Φ.comp Ψ) = (tensorId κ Φ).comp (tensorId κ Ψ) := by
  ext X ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl

/-- Action of `tensorId` on elementary Kronecker products `A ⊗ₖ B`. -/
theorem tensorId_kronecker (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    tensorId κ Φ (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  have hblock : Matrix.of (fun a b ↦ (A ⊗ₖ B) (a, k₁) (b, k₂)) = B k₁ k₂ • A := by
    ext a b
    simp [Matrix.kroneckerMap_apply, mul_comm]
  rw [tensorId_apply, hblock, map_smul]
  simp [Matrix.kroneckerMap_apply, mul_comm]

/-- Left multiplication superoperator `ρ ↦ A * ρ`. -/
def leftMulSuperOp [Fintype ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := A * ρ
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

/-- Right multiplication superoperator `ρ ↦ ρ * B`. -/
def rightMulSuperOp [Fintype ι] (B : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := ρ * B
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

/-- Conjugation superoperator `ρ ↦ U * ρ * Uᴴ`. -/
def unitaryChannel [Fintype ι] (U : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := U * ρ * Uᴴ
  map_add' ρ σ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- Evaluation formula for `unitaryChannel`. -/
theorem unitaryChannel_apply [Fintype ι] (U ρ : Matrix ι ι ℂ) :
    unitaryChannel U ρ = U * ρ * Uᴴ := by
  rfl

/-- Composition of conjugation channels:
`unitaryChannel U * unitaryChannel V = unitaryChannel (U * V)`. -/
theorem unitaryChannel_mul [Fintype ι] (U V : Matrix ι ι ℂ) :
    unitaryChannel U * unitaryChannel V = unitaryChannel (U * V) := by
  ext ρ i j
  change (U * (V * ρ * Vᴴ) * Uᴴ) i j = ((U * V) * ρ * (U * V)ᴴ) i j
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Liouville superoperator `L_X(ρ) = -i (X * ρ - ρ * X)` (`main.tex:227-228`). -/
def liouvillian [Fintype ι] (X : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := (-Complex.I) • (X * ρ - ρ * X)
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]
    abel
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, RingHom.id_apply]
    rw [smul_comm]

/-- Evaluation formula for `liouvillian`. -/
theorem liouvillian_apply [Fintype ι] (X ρ : Matrix ι ι ℂ) :
    liouvillian X ρ = (-Complex.I) • (X * ρ - ρ * X) := by
  rfl

private theorem kronecker_conjTranspose_eq (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [Matrix.kroneckerMap_apply]

/-- Tensoring `leftMulSuperOp A` with the identity multiplies on the left by `A ⊗ₖ 1`. -/
theorem tensorId_leftMulSuperOp [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (X : Matrix (ι × κ) (ι × κ) ℂ) :
    tensorId κ (leftMulSuperOp A) X = (A ⊗ₖ (1 : Matrix κ κ ℂ)) * X := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [tensorId_apply, leftMulSuperOp, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single k₁]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ k₁) h

/-- Tensoring `rightMulSuperOp B` with the identity multiplies on the right by `B ⊗ₖ 1`. -/
theorem tensorId_rightMulSuperOp [Fintype ι] [Fintype κ] [DecidableEq κ] (B : Matrix ι ι ℂ)
    (X : Matrix (ι × κ) (ι × κ) ℂ) :
    tensorId κ (rightMulSuperOp B) X = X * (B ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [tensorId_apply, rightMulSuperOp, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single k₂]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ k₂) h

/-- Tensoring `unitaryChannel U` with the identity conjugates by `U ⊗ₖ 1`. -/
theorem tensorId_unitaryChannel [Fintype ι] [Fintype κ] [DecidableEq κ] (U : Matrix ι ι ℂ)
    (X : Matrix (ι × κ) (ι × κ) ℂ) :
    tensorId κ (unitaryChannel U) X =
      (U ⊗ₖ (1 : Matrix κ κ ℂ)) * X * (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ := by
  have hcomp : unitaryChannel U = (rightMulSuperOp Uᴴ).comp (leftMulSuperOp U) := by
    ext ρ i j; rfl
  rw [hcomp, tensorId_comp, LinearMap.comp_apply, tensorId_leftMulSuperOp,
    tensorId_rightMulSuperOp, kronecker_conjTranspose_eq, conjTranspose_one]

/-- The **diamond norm** (stabilized trace-to-trace operator norm) of a superoperator
`Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ` (`main.tex:265-271`):
`‖Φ‖_◇ = sup { ‖(Φ ⊗ id_ι)(X)‖₁ | X ∈ M_{ι×ι}(ℂ), ‖X‖₁ ≤ 1 }`. -/
noncomputable def diamondNorm [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ,
    X.traceNorm ≤ 1 ∧ r = (tensorId ι Φ X).traceNorm }

section DiamondNormProps

variable [Fintype ι] [DecidableEq ι]

private theorem traceNorm_finset_sum_le {α : Type*} (s : Finset α)
    (f : α → Matrix (ι × ι) (ι × ι) ℂ) :
    (∑ x ∈ s, f x).traceNorm ≤ ∑ x ∈ s, (f x).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem traceNorm_tensorId_le_const_mul (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (X : Matrix (ι × ι) (ι × ι) ℂ) :
    (tensorId ι Φ X).traceNorm ≤
      (∑ p : ι × ι, ∑ q : ι × ι,
        (tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm) * X.traceNorm := by
  have hX : X = ∑ p : ι × ι, ∑ q : ι × ι, X p q • Matrix.single p q (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro p _ hp
      exact Finset.sum_eq_zero fun q _ ↦ by simp [hp]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hT : tensorId ι Φ X =
      ∑ p : ι × ι, ∑ q : ι × ι, X p q • tensorId ι Φ (Matrix.single p q (1 : ℂ)) := by
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul]
  rw [hT]
  calc
    (∑ p : ι × ι, ∑ q : ι × ι, X p q • tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm
        ≤ ∑ p : ι × ι,
            (∑ q : ι × ι, X p q • tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm :=
          traceNorm_finset_sum_le _ _
    _ ≤ ∑ p : ι × ι, ∑ q : ι × ι,
            (X p q • tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm :=
          Finset.sum_le_sum fun p _ ↦ traceNorm_finset_sum_le _ _
    _ = ∑ p : ι × ι, ∑ q : ι × ι,
            ‖X p q‖ * (tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
            Matrix.traceNorm_smul _ _
    _ ≤ ∑ p : ι × ι, ∑ q : ι × ι,
            X.traceNorm * (tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg _)
          have h1 : ‖X p q‖ ≤ ‖Matrix.toEuclideanCLM (n := ι × ι) (𝕜 := ℂ) X‖ := by
            open scoped Matrix.Norms.L2Operator in
            simpa only [Matrix.cstar_norm_def] using Matrix.norm_apply_le_l2_opNorm X p q
          exact h1.trans (opNorm_le_traceNorm X)
    _ = (∑ p : ι × ι, ∑ q : ι × ι,
            (tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm) * X.traceNorm := by
          simp_rw [← Finset.mul_sum, mul_comm X.traceNorm]

private theorem diamondNorm_set_bddAbove (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    BddAbove { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ,
      X.traceNorm ≤ 1 ∧ r = (tensorId ι Φ X).traceNorm } := by
  refine ⟨∑ p : ι × ι, ∑ q : ι × ι, (tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  have hC : 0 ≤ ∑ p : ι × ι, ∑ q : ι × ι, (tensorId ι Φ (Matrix.single p q (1 : ℂ))).traceNorm :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Matrix.traceNorm_nonneg _
  exact (traceNorm_tensorId_le_const_mul Φ X).trans (mul_le_of_le_one_right hC hX)

private theorem diamondNorm_set_nonempty (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ,
      X.traceNorm ≤ 1 ∧ r = (tensorId ι Φ X).traceNorm }.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- The diamond norm is nonnegative. -/
theorem diamondNorm_nonneg (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : 0 ≤ diamondNorm Φ :=
  le_csSup (diamondNorm_set_bddAbove Φ) ⟨0, by simp, by simp⟩

/-- Upper-bound characterization of the diamond norm. -/
theorem diamondNorm_le_iff {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {C : ℝ} (_hC : 0 ≤ C) :
    diamondNorm Φ ≤ C ↔
      ∀ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 → (tensorId ι Φ X).traceNorm ≤ C := by
  unfold diamondNorm
  constructor
  · intro h X hX
    exact (le_csSup (diamondNorm_set_bddAbove Φ) ⟨X, hX, rfl⟩).trans h
  · intro h
    refine csSup_le (diamondNorm_set_nonempty Φ) ?_
    rintro r ⟨X, hX, rfl⟩
    exact h X hX

/-- Fundamental operator-norm inequality for the diamond norm:
`‖(Φ ⊗ id_ι)(X)‖₁ ≤ ‖Φ‖_◇ * ‖X‖₁` for all `X`. -/
theorem traceNorm_tensorId_le_diamondNorm_mul (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (X : Matrix (ι × ι) (ι × ι) ℂ) :
    (tensorId ι Φ X).traceNorm ≤ diamondNorm Φ * X.traceNorm := by
  by_cases hX : X.traceNorm = 0
  · have hX0 : X = 0 := (Matrix.traceNorm_eq_zero_iff X).mp hX
    simp [hX0]
  · have hpos : 0 < X.traceNorm := lt_of_le_of_ne (Matrix.traceNorm_nonneg X) (Ne.symm hX)
    set Y : Matrix (ι × ι) (ι × ι) ℂ := ((X.traceNorm⁻¹ : ℝ) : ℂ) • X
    have hY_norm : Y.traceNorm ≤ 1 := by
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hle : (tensorId ι Φ Y).traceNorm ≤ diamondNorm Φ :=
      le_csSup (diamondNorm_set_bddAbove Φ) ⟨Y, hY_norm, rfl⟩
    have hscale : (tensorId ι Φ Y).traceNorm = X.traceNorm⁻¹ * (tensorId ι Φ X).traceNorm := by
      rw [map_smul, Matrix.traceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    rw [hscale] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    have hcancel : X.traceNorm⁻¹ * (tensorId ι Φ X).traceNorm * X.traceNorm =
        (tensorId ι Φ X).traceNorm := by
      field_simp [hpos.ne']
    linarith

@[simp]
theorem diamondNorm_zero : diamondNorm (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 0 := by
  refine le_antisymm ?_ (diamondNorm_nonneg _)
  exact (diamondNorm_le_iff le_rfl).mpr fun X _ ↦ by simp

/-- Negation preserves the diamond norm. -/
@[simp]
theorem diamondNorm_neg (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (-Φ) = diamondNorm Φ := by
  unfold diamondNorm
  congr 1
  ext r
  simp [tensorId_neg]

/-- Complex scalar homogeneity of the diamond norm. -/
theorem diamondNorm_smul (c : ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (c • Φ) = ‖c‖ * diamondNorm Φ := by
  refine le_antisymm ?_ ?_
  · refine (diamondNorm_le_iff
        (mul_nonneg (norm_nonneg c) (diamondNorm_nonneg Φ))).mpr fun X hX ↦ ?_
    rw [tensorId_smul, LinearMap.smul_apply, Matrix.traceNorm_smul]
    calc
      ‖c‖ * (tensorId ι Φ X).traceNorm
          ≤ ‖c‖ * (diamondNorm Φ * X.traceNorm) :=
            mul_le_mul_of_nonneg_left (traceNorm_tensorId_le_diamondNorm_mul Φ X) (norm_nonneg c)
      _ ≤ ‖c‖ * (diamondNorm Φ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg Φ)) (norm_nonneg c)
      _ = ‖c‖ * diamondNorm Φ := by ring
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine (diamondNorm_le_iff (div_nonneg (diamondNorm_nonneg _) hcpos.le)).mpr fun X hX ↦ ?_
      rw [le_div_iff₀' hcpos]
      have hle := traceNorm_tensorId_le_diamondNorm_mul (c • Φ) X
      rw [tensorId_smul, LinearMap.smul_apply, Matrix.traceNorm_smul] at hle
      exact hle.trans (mul_le_of_le_one_right (diamondNorm_nonneg _) hX)

/-- Real scalar homogeneity of the diamond norm. -/
theorem diamondNorm_real_smul (r : ℝ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (r • Φ) = |r| * diamondNorm Φ := by
  have h : r • Φ = (r : ℂ) • Φ := by
    ext X i j
    simp [Complex.real_smul]
  rw [h, diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- **Triangle inequality** for the diamond norm. -/
theorem diamondNorm_add_le (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  refine (diamondNorm_le_iff (add_nonneg (diamondNorm_nonneg Φ) (diamondNorm_nonneg Ψ))).mpr
    fun X hX ↦ ?_
  rw [tensorId_add, LinearMap.add_apply]
  have h1 : (tensorId ι Φ X).traceNorm ≤ diamondNorm Φ :=
    (traceNorm_tensorId_le_diamondNorm_mul Φ X).trans
      (mul_le_of_le_one_right (diamondNorm_nonneg Φ) hX)
  have h2 : (tensorId ι Ψ X).traceNorm ≤ diamondNorm Ψ :=
    (traceNorm_tensorId_le_diamondNorm_mul Ψ X).trans
      (mul_le_of_le_one_right (diamondNorm_nonneg Ψ) hX)
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add h1 h2)

/-- Triangle inequality for subtraction in diamond norm. -/
theorem diamondNorm_sub_le (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (Φ - Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  rw [sub_eq_add_neg]
  exact (diamondNorm_add_le Φ (-Ψ)).trans (by rw [diamondNorm_neg])

/-- Triangle inequality for finite sums in diamond norm. -/
theorem diamondNorm_sum_le {α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, diamondNorm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (diamondNorm_add_le _ _).trans (add_le_add_right ih _)

/-- **Submultiplicativity** of the diamond norm under superoperator composition. -/
theorem diamondNorm_comp_le (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (Φ.comp Ψ) ≤ diamondNorm Φ * diamondNorm Ψ := by
  refine (diamondNorm_le_iff (mul_nonneg (diamondNorm_nonneg Φ) (diamondNorm_nonneg Ψ))).mpr
    fun X hX ↦ ?_
  rw [tensorId_comp, LinearMap.comp_apply]
  calc
    (tensorId ι Φ (tensorId ι Ψ X)).traceNorm
        ≤ diamondNorm Φ * (tensorId ι Ψ X).traceNorm :=
          traceNorm_tensorId_le_diamondNorm_mul Φ _
    _ ≤ diamondNorm Φ * (diamondNorm Ψ * X.traceNorm) :=
          mul_le_mul_of_nonneg_left (traceNorm_tensorId_le_diamondNorm_mul Ψ X)
            (diamondNorm_nonneg Φ)
    _ ≤ diamondNorm Φ * (diamondNorm Ψ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg Ψ)) (diamondNorm_nonneg Φ)
    _ = diamondNorm Φ * diamondNorm Ψ := by ring

/-- Submultiplicativity written with `Module.End` multiplication `Φ * Ψ`. -/
theorem diamondNorm_mul_le (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (Φ * Ψ) ≤ diamondNorm Φ * diamondNorm Ψ :=
  diamondNorm_comp_le Φ Ψ

/-- The identity superoperator has diamond norm at most `1`. -/
theorem diamondNorm_id_le_one :
    diamondNorm (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) ≤ 1 :=
  (diamondNorm_le_iff zero_le_one).mpr fun X hX ↦ by
    simpa only [tensorId_id, LinearMap.id_apply] using hX

/-- The identity superoperator has diamond norm `1` on any nonempty Hilbert space. -/
theorem diamondNorm_id [Nonempty ι] :
    diamondNorm (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 1 := by
  refine le_antisymm diamondNorm_id_le_one ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set E : Matrix (ι × ι) (ι × ι) ℂ := Matrix.single (i₀, i₀) (i₀, i₀) (1 : ℂ)
  have hE_herm : E.IsHermitian := by
    ext p q
    simp [E, Matrix.single, and_comm]
  have hE_sq : E * E = E := by
    ext p q
    simp only [Matrix.mul_apply, E, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single (i₀, i₀)]
    · by_cases hp : (i₀, i₀) = p <;> by_cases hq : (i₀, i₀) = q <;> simp [hp, hq]
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hE_psd : E.PosSemidef := by
    have hE2 : Eᴴ * E = E := by rw [hE_herm.eq, hE_sq]
    exact hE2 ▸ Matrix.posSemidef_conjTranspose_mul_self E
  have hE_norm : E.traceNorm = 1 := by
    have hsqrt : CFC.sqrt (Eᴴ * E) = E := by
      apply CFC.sqrt_unique _ hE_psd.nonneg
      rw [hE_herm.eq, hE_sq]
    unfold Matrix.traceNorm
    rw [hsqrt]
    simp [Matrix.trace, Matrix.diag, E, Matrix.single]
  have hle : (tensorId ι LinearMap.id E).traceNorm ≤ diamondNorm LinearMap.id :=
    le_csSup (diamondNorm_set_bddAbove LinearMap.id) ⟨E, hE_norm.le, rfl⟩
  simpa only [tensorId_id, LinearMap.id_apply, hE_norm] using hle

/-- A superoperator vanishes iff its diamond norm is zero. -/
theorem diamondNorm_eq_zero_iff (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm Φ = 0 ↔ Φ = 0 := by
  constructor
  · intro h
    ext ρ i j
    by_cases hne : Nonempty ι
    · obtain ⟨k₀⟩ := hne
      set P : Matrix ι ι ℂ := Matrix.single k₀ k₀ (1 : ℂ)
      have h0 : (tensorId ι Φ (ρ ⊗ₖ P)).traceNorm = 0 :=
        le_antisymm (by simpa [h] using traceNorm_tensorId_le_diamondNorm_mul Φ (ρ ⊗ₖ P))
          (Matrix.traceNorm_nonneg _)
      have hmat : tensorId ι Φ (ρ ⊗ₖ P) = 0 := (Matrix.traceNorm_eq_zero_iff _).mp h0
      have hentry := congrFun (congrFun hmat (i, k₀)) (j, k₀)
      rw [tensorId_kronecker] at hentry
      simpa [P, Matrix.kroneckerMap_apply, Matrix.single] using hentry
    · exact False.elim (hne ⟨i⟩)
  · rintro rfl
    exact diamondNorm_zero

/-- Unitary conjugation preserves the trace norm on the stabilized space, hence has diamond norm
at most `1`. -/
theorem diamondNorm_unitaryChannel_le_one {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    diamondNorm (unitaryChannel U) ≤ 1 := by
  refine (diamondNorm_le_iff zero_le_one).mpr fun X hX ↦ ?_
  rw [tensorId_unitaryChannel]
  have hU1 : (U ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ * (U ⊗ₖ (1 : Matrix ι ι ℂ)) = 1 := by
    have hUU : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
    rw [kronecker_conjTranspose_eq, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hUU, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [Matrix.traceNorm_isometry_conj hU1]
  exact hX

/-- Unitary conjugation has diamond norm `1` on a nonempty Hilbert space. -/
theorem diamondNorm_unitaryChannel [Nonempty ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    diamondNorm (unitaryChannel U) = 1 := by
  refine le_antisymm (diamondNorm_unitaryChannel_le_one hU) ?_
  have hcomp : (unitaryChannel Uᴴ).comp (unitaryChannel U) = LinearMap.id := by
    ext ρ i j
    simp only [LinearMap.comp_apply, unitaryChannel, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply, conjTranspose_conjTranspose]
    have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    calc
      (Uᴴ * (U * ρ * Uᴴ) * U) i j = ((Uᴴ * U) * ρ * (Uᴴ * U)) i j := by
        simp only [Matrix.mul_assoc]
      _ = ρ i j := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hUstar : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  have h1 : (1 : ℝ) ≤ diamondNorm (unitaryChannel Uᴴ) * diamondNorm (unitaryChannel U) := by
    rw [← diamondNorm_id (ι := ι), ← hcomp]
    exact diamondNorm_comp_le _ _
  have h2 := diamondNorm_unitaryChannel_le_one hUstar
  nlinarith [diamondNorm_nonneg (unitaryChannel U)]

/-- **Fundamental Liouvillian diamond-norm bound** (`main.tex:354, 1127`):
`‖L_X‖_◇ ≤ 2 ‖X‖_∞`. -/
theorem diamondNorm_liouvillian_le (X : Matrix ι ι ℂ) :
    diamondNorm (liouvillian X) ≤ 2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ := by
  have hdecomp : liouvillian X = (-Complex.I) • (leftMulSuperOp X - rightMulSuperOp X) := by
    ext ρ i j; rfl
  rw [hdecomp, diamondNorm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (diamondNorm_sub_le (leftMulSuperOp X) (rightMulSuperOp X)).trans ?_
  have hL : diamondNorm (leftMulSuperOp X) ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ := by
    refine (diamondNorm_le_iff (norm_nonneg _)).mpr fun M hM ↦ ?_
    rw [tensorId_leftMulSuperOp]
    calc
      ((X ⊗ₖ (1 : Matrix ι ι ℂ)) * M).traceNorm
          ≤ ‖Matrix.toEuclideanCLM (n := ι × ι) (𝕜 := ℂ) (X ⊗ₖ (1 : Matrix ι ι ℂ))‖ *
            M.traceNorm := traceNorm_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ * 1 :=
            mul_le_mul (opNorm_kronecker_one_le X) hM (Matrix.traceNorm_nonneg M) (norm_nonneg _)
      _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ := mul_one _
  have hR : diamondNorm (rightMulSuperOp X) ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ := by
    refine (diamondNorm_le_iff (norm_nonneg _)).mpr fun M hM ↦ ?_
    rw [tensorId_rightMulSuperOp]
    calc
      (M * (X ⊗ₖ (1 : Matrix ι ι ℂ))).traceNorm
          ≤ M.traceNorm *
            ‖Matrix.toEuclideanCLM (n := ι × ι) (𝕜 := ℂ) (X ⊗ₖ (1 : Matrix ι ι ℂ))‖ :=
            traceNorm_mul_le_traceNorm_mul_opNorm _ _
      _ ≤ 1 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ :=
            mul_le_mul hM (opNorm_kronecker_one_le X) (norm_nonneg _) zero_le_one
      _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ := one_mul _
  linarith

/-- Any power of a diamond-norm contraction is a diamond-norm contraction. -/
theorem diamondNorm_pow_le_one {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : diamondNorm Φ ≤ 1) (n : ℕ) : diamondNorm (Φ ^ n) ≤ 1 := by
  induction n with
  | zero => exact diamondNorm_id_le_one
  | succ n ih =>
    rw [pow_succ]
    calc
      diamondNorm (Φ ^ n * Φ) ≤ diamondNorm (Φ ^ n) * diamondNorm Φ := diamondNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hΦ (diamondNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Telescoping bound for repeated channels** (`main.tex:324`):
for contractions `Φ, Ψ` (`‖Φ‖_◇ ≤ 1`, `‖Ψ‖_◇ ≤ 1`), `‖Φ^r - Ψ^r‖_◇ ≤ r * ‖Φ - Ψ‖_◇`. -/
theorem diamondNorm_pow_sub_pow_le {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : diamondNorm Φ ≤ 1) (hΨ : diamondNorm Ψ ≤ 1) (r : ℕ) :
    diamondNorm (Φ ^ r - Ψ ^ r) ≤ (r : ℝ) * diamondNorm (Φ - Ψ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Φ ^ (r + 1) - Ψ ^ (r + 1) = Φ ^ r * (Φ - Ψ) + (Φ ^ r - Ψ ^ r) * Ψ := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      abel
    rw [hsplit, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 : diamondNorm (Φ ^ r * (Φ - Ψ)) ≤ diamondNorm (Φ - Ψ) :=
      (diamondNorm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_right (diamondNorm_pow_le_one hΦ r) (diamondNorm_nonneg _)).trans
          (le_of_eq (one_mul _))
    have h2 : diamondNorm ((Φ ^ r - Ψ ^ r) * Ψ) ≤ (r : ℝ) * diamondNorm (Φ - Ψ) :=
      (diamondNorm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_left hΨ (diamondNorm_nonneg _)).trans <|
          (le_of_eq (mul_one _)).trans ih
    exact (diamondNorm_add_le _ _).trans (by linarith)

/-- Product of a list of diamond-norm contractions is a diamond-norm contraction. -/
theorem diamondNorm_listProd_le_one (l : List (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (hl : ∀ Φ ∈ l, diamondNorm Φ ≤ 1) : diamondNorm l.prod ≤ 1 := by
  induction l with
  | nil => exact diamondNorm_id_le_one
  | cons a t ih =>
    rw [List.prod_cons]
    have ha : diamondNorm a ≤ 1 := hl a List.mem_cons_self
    have ht : diamondNorm t.prod ≤ 1 := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    exact (diamondNorm_mul_le a t.prod).trans
      ((mul_le_mul ha ht (diamondNorm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))

/-- Telescoping bound for list products of diamond-norm contractions. -/
theorem diamondNorm_listProd_sub_le {α : Type*} (l : List α)
    (f g : α → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hf : ∀ a ∈ l, diamondNorm (f a) ≤ 1) (hg : ∀ a ∈ l, diamondNorm (g a) ≤ 1) :
    diamondNorm ((l.map f).prod - (l.map g).prod) ≤
      (l.map fun a ↦ diamondNorm (f a - g a)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hsplit : f a * (t.map f).prod - g a * (t.map g).prod =
        (f a - g a) * (t.map f).prod + g a * ((t.map f).prod - (t.map g).prod) := by
      rw [sub_mul, mul_sub]; abel
    rw [hsplit]
    have htf : diamondNorm (t.map f).prod ≤ 1 := diamondNorm_listProd_le_one _ fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact hf b (List.mem_cons_of_mem a hb)
    have hga : diamondNorm (g a) ≤ 1 := hg a List.mem_cons_self
    have h1 : diamondNorm ((f a - g a) * (t.map f).prod) ≤ diamondNorm (f a - g a) :=
      (diamondNorm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left htf (diamondNorm_nonneg _)).trans (le_of_eq (mul_one _)))
    have h2 : diamondNorm (g a * ((t.map f).prod - (t.map g).prod)) ≤
        (t.map fun b ↦ diamondNorm (f b - g b)).sum :=
      (diamondNorm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_right hga (diamondNorm_nonneg _)).trans <|
          (le_of_eq (one_mul _)).trans
            (ih (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
                (fun b hb ↦ hg b (List.mem_cons_of_mem a hb)))
    exact (diamondNorm_add_le _ _).trans (add_le_add h1 h2)

end DiamondNormProps

end TensorAndDiamondNorm

section LiouvillianAlgebra

variable {ι : Type*} [Fintype ι]

/-- Additivity of `liouvillian`. -/
theorem liouvillian_add (A B : Matrix ι ι ℂ) :
    liouvillian (A + B) = liouvillian A + liouvillian B := by
  ext ρ i j
  simp only [liouvillian, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
  ring

/-- Subtractivity of `liouvillian`. -/
theorem liouvillian_sub (A B : Matrix ι ι ℂ) :
    liouvillian (A - B) = liouvillian A - liouvillian B := by
  ext ρ i j
  simp only [liouvillian, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_apply, Matrix.sub_apply]
  ring

/-- Complex scalar homogeneity of `liouvillian`. -/
theorem liouvillian_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    liouvillian (c • A) = c • liouvillian A := by
  ext ρ i j
  simp only [liouvillian, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Real scalar homogeneity of `liouvillian`. -/
theorem liouvillian_real_smul (r : ℝ) (A : Matrix ι ι ℂ) :
    liouvillian (r • A) = r • liouvillian A := by
  ext ρ i j
  simp only [liouvillian, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
  ring

/-- Linearity of `liouvillian` over finite sums. -/
theorem liouvillian_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    liouvillian (∑ a ∈ s, f a) = ∑ a ∈ s, liouvillian (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ρ i j; simp [liouvillian]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, liouvillian_add, ih]

/-- Commutator of two Liouville operators: `[L_A, L_B] = L_{-i[A, B]}`. -/
theorem liouvillian_commutator (A B : Matrix ι ι ℂ) :
    liouvillian A * liouvillian B - liouvillian B * liouvillian A =
      liouvillian ((-Complex.I) • (A * B - B * A)) := by
  ext ρ i j
  have h1 : (liouvillian A * liouvillian B) ρ =
      -(A * (B * ρ) - A * (ρ * B) - (B * ρ) * A + (ρ * B) * A) := by
    change liouvillian A (liouvillian B ρ) = _
    simp only [liouvillian, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul,
      ← smul_sub, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul,
      Matrix.mul_sub, Matrix.sub_mul]
    abel
  have h2 : (liouvillian B * liouvillian A) ρ =
      -(B * (A * ρ) - B * (ρ * A) - (A * ρ) * B + (ρ * A) * B) := by
    change liouvillian B (liouvillian A ρ) = _
    simp only [liouvillian, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul,
      ← smul_sub, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul,
      Matrix.mul_sub, Matrix.sub_mul]
    abel
  have h3 : liouvillian ((-Complex.I) • (A * B - B * A)) ρ =
      -((A * B - B * A) * ρ - ρ * (A * B - B * A)) := by
    simp only [liouvillian, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_sub, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  have hmat : (liouvillian A * liouvillian B - liouvillian B * liouvillian A) ρ =
      liouvillian ((-Complex.I) • (A * B - B * A)) ρ := by
    rw [LinearMap.sub_apply, h1, h2, h3]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  exact congrFun (congrFun hmat i) j

/-- Conjugation of a Liouvillian by a unitary channel:
`U (·) Uᴴ ∘ L_X ∘ Uᴴ (·) U = L_{U X Uᴴ}`. -/
theorem unitaryChannel_comp_liouvillian_comp_conj [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    unitaryChannel U * liouvillian X * unitaryChannel Uᴴ = liouvillian (U * X * Uᴴ) := by
  have hUUs : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  ext ρ i j
  have hmat : (unitaryChannel U * liouvillian X * unitaryChannel Uᴴ) ρ =
      liouvillian (U * X * Uᴴ) ρ := by
    change unitaryChannel U (liouvillian X (unitaryChannel Uᴴ ρ)) = _
    simp only [unitaryChannel, liouvillian, LinearMap.coe_mk, AddHom.coe_mk,
      conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    have h1 : U * (X * (Uᴴ * (ρ * (U * Uᴴ)))) = U * (X * (Uᴴ * ρ)) := by
      rw [hUUs, Matrix.mul_one]
    have h2 : U * (Uᴴ * (ρ * (U * (X * Uᴴ)))) = ρ * (U * (X * Uᴴ)) := by
      rw [← Matrix.mul_assoc U Uᴴ, hUUs, Matrix.one_mul]
    rw [h1, h2]
  exact congrFun (congrFun hmat i) j

end LiouvillianAlgebra

section SuperOpExpAndCalculus

open scoped Matrix.Norms.L2Operator

section ToCLM

variable {ι : Type*} [Fintype ι]

/-- Continuous linear map lift of a superoperator under the `L²` operator norm on `Matrix ι ι ℂ`. -/
noncomputable def toCLM (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  Φ.toContinuousLinearMap

/-- Pointwise evaluation of `toCLM Φ`. -/
theorem toCLM_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    toCLM Φ ρ = Φ ρ := by
  rfl

/-- Zero preservation for `toCLM`. -/
theorem toCLM_zero : toCLM (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 0 := by
  ext ρ i j; rfl

/-- Additivity of `toCLM`. -/
theorem toCLM_add (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    toCLM (Φ + Ψ) = toCLM Φ + toCLM Ψ := by
  ext ρ i j; rfl

/-- Subtractivity of `toCLM`. -/
theorem toCLM_sub (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    toCLM (Φ - Ψ) = toCLM Φ - toCLM Ψ := by
  ext ρ i j; rfl

/-- Complex homogeneity of `toCLM`. -/
theorem toCLM_smul (c : ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    toCLM (c • Φ) = c • toCLM Φ := by
  ext ρ i j; rfl

/-- Real homogeneity of `toCLM`. -/
theorem toCLM_real_smul (r : ℝ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    toCLM (r • Φ) = r • toCLM Φ := by
  ext ρ i j; rfl

/-- Multiplicativity of `toCLM`. -/
theorem toCLM_mul (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    toCLM (Φ * Ψ) = toCLM Φ * toCLM Ψ := by
  ext ρ i j; rfl

/-- Identity preservation for `toCLM`. -/
theorem toCLM_one : toCLM (1 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 1 := by
  ext ρ i j; rfl

/-- Power preservation for `toCLM`. -/
theorem toCLM_pow (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (n : ℕ) :
    toCLM (Φ ^ n) = toCLM Φ ^ n := by
  induction n with
  | zero => exact toCLM_one
  | succ n ih => rw [pow_succ, pow_succ, toCLM_mul, ih]

/-- Underlying linear map of `toCLM Φ` is `Φ`. -/
theorem toCLM_toLinearMap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    (toCLM Φ).toLinearMap = Φ := by
  ext ρ i j; rfl

/-- Finite-sum preservation for `toCLM`. -/
theorem toCLM_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    toCLM (∑ a ∈ s, f a) = ∑ a ∈ s, toCLM (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ρ i j; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, toCLM_add, ih]

end ToCLM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential `exp(Φ) = ∑_{k ≥ 0} Φ^k / k!` of a complex matrix superoperator. -/
noncomputable def superOpExp (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (NormedSpace.exp (toCLM Φ)).toLinearMap

/-- Relation between `toCLM` and `superOpExp`. -/
theorem toCLM_superOpExp (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    toCLM (superOpExp Φ) = NormedSpace.exp (toCLM Φ) := by
  ext ρ i j; rfl

/-- Pointwise evaluation of `superOpExp Φ`. -/
theorem superOpExp_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    superOpExp Φ ρ = NormedSpace.exp (toCLM Φ) ρ := by
  rfl

/-- The superoperator exponential of `0` is the identity superoperator. -/
@[simp]
theorem superOpExp_zero :
    superOpExp (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := by
  ext ρ i j
  simp [superOpExp, toCLM]

/-- Exponential of a sum of commuting superoperators factors as a product. -/
theorem superOpExp_add_of_commute {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (h : Commute Φ Ψ) :
    superOpExp (Φ + Ψ) = superOpExp Φ * superOpExp Ψ := by
  have hclm : Commute (toCLM Φ) (toCLM Ψ) := by
    change toCLM Φ * toCLM Ψ = toCLM Ψ * toCLM Φ
    rw [← toCLM_mul, ← toCLM_mul, h.eq]
  have hexp : NormedSpace.exp (toCLM (Φ + Ψ)) =
      NormedSpace.exp (toCLM Φ) * NormedSpace.exp (toCLM Ψ) := by
    rw [toCLM_add]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hclm
      ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)).symm ▸
        edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)).symm ▸
        edist_lt_top _ _)
  ext ρ i j
  have h1 := congrArg (fun T ↦ (T ρ) i j) hexp
  simpa [superOpExp, toCLM] using h1

/-- Integer multiple exponentiation identity `exp(n • Φ) = exp(Φ)^n`. -/
theorem superOpExp_nsmul (n : ℕ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superOpExp (n • Φ) = superOpExp Φ ^ n := by
  induction n with
  | zero => simp [superOpExp_zero]; rfl
  | succ n ih =>
    rw [add_smul, one_smul, pow_succ, ← ih]
    exact superOpExp_add_of_commute (Commute.smul_left (Commute.refl Φ) n)

/-- One-parameter semigroup law for `superOpExp`. -/
theorem superOpExp_real_add (s t : ℝ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superOpExp ((s + t) • Φ) = superOpExp (s • Φ) * superOpExp (t • Φ) := by
  rw [add_smul]
  exact superOpExp_add_of_commute (((Commute.refl Φ).smul_left s).smul_right t)

/-- Right inverse identity `exp(s • Φ) * exp(-s • Φ) = 1`. -/
theorem superOpExp_mul_neg (s : ℝ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superOpExp (s • Φ) * superOpExp ((-s) • Φ) = 1 := by
  rw [← superOpExp_real_add, add_neg_cancel, zero_smul, superOpExp_zero]
  rfl

/-- Left inverse identity `exp(-s • Φ) * exp(s • Φ) = 1`. -/
theorem superOpExp_neg_mul (s : ℝ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superOpExp ((-s) • Φ) * superOpExp (s • Φ) = 1 := by
  rw [← superOpExp_real_add, neg_add_cancel, zero_smul, superOpExp_zero]
  rfl

/-- For any Hermitian matrix `H` and real time `s`, `exp(-i s H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  have hstar : star (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)) =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) := by
    rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
    simp
  rw [hstar, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)]
  · rw [← add_smul]
    simp
  · exact ((Commute.refl H).smul_left _).smul_right _
  · exact (NormedSpace.expSeries_radius_eq_top ℂ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _
  · exact (NormedSpace.expSeries_radius_eq_top ℂ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _

/-- **Lindblad unitary evolution identity** (`main.tex:230-232`):
for Hermitian `H` and `s : ℝ`, `exp(s • L_H)(ρ) = exp(-i s H) * ρ * exp(-i s H)ᴴ`. -/
theorem superOpExp_smul_liouvillian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    superOpExp (s • liouvillian H) =
      unitaryChannel (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  ext ρ i j
  let U : ℝ → Matrix ι ι ℂ := fun τ ↦ NormedSpace.exp (τ • ((-Complex.I) • H))
  let V : ℝ → Matrix ι ι ℂ := fun τ ↦ NormedSpace.exp (τ • (Complex.I • H))
  have hU_eq : ∀ τ : ℝ, U τ = NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) := fun τ ↦ by
    change NormedSpace.exp (τ • ((-Complex.I) • H)) = _
    congr 1
    ext a b
    simp [Complex.real_smul]; ring
  have hV_eq : ∀ τ : ℝ, V τ = (U τ)ᴴ := fun τ ↦ by
    rw [hU_eq, ← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
    change NormedSpace.exp (τ • (Complex.I • H)) = _
    congr 1
    ext a b
    simp [Complex.real_smul]; ring
  have hU_deriv : ∀ τ : ℝ, HasDerivAt U (((-Complex.I) • H) * U τ) τ := fun τ ↦
    hasDerivAt_exp_smul_const' ((-Complex.I) • H) τ
  have hV_deriv : ∀ τ : ℝ, HasDerivAt V (V τ * (Complex.I • H)) τ := fun τ ↦
    hasDerivAt_exp_smul_const (Complex.I • H) τ
  let g : ℝ → Matrix ι ι ℂ := fun τ ↦ U τ * ρ * V τ
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g (toCLM (liouvillian H) (g τ)) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun τ ↦ U τ * ρ) (((-Complex.I) • H) * U τ * ρ) τ :=
      (hU_deriv τ).mul_const ρ
    have h2 : HasDerivAt (fun τ ↦ (U τ * ρ) * V τ)
        ((((-Complex.I) • H) * U τ * ρ) * V τ + (U τ * ρ) * (V τ * (Complex.I • H))) τ :=
      h1.mul (hV_deriv τ)
    convert h2 using 1
    simp only [toCLM, LinearMap.coe_toContinuousLinearMap', liouvillian, LinearMap.coe_mk,
      AddHom.coe_mk, g, Matrix.mul_smul, Matrix.mul_assoc, smul_sub, neg_smul, sub_neg_eq_add]
    rw [Matrix.neg_mul, Matrix.smul_mul]
  let hfun : ℝ → Matrix ι ι ℂ := fun τ ↦
    NormedSpace.exp (τ • (-toCLM (liouvillian H))) (g τ)
  have hbil : IsBoundedBilinearMap ℝ
      (fun p : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) × Matrix ι ι ℂ ↦ p.1 p.2) :=
    { add_left := fun T₁ T₂ x ↦ rfl
      smul_left := fun r T x ↦ rfl
      add_right := fun T x₁ x₂ ↦ T.map_add x₁ x₂
      smul_right := fun r T x ↦ T.map_smul_of_tower r x
      bound := ⟨1, zero_lt_one, fun T x ↦ by rw [one_mul]; exact T.le_opNorm x⟩ }
  have hh_deriv : ∀ τ : ℝ, HasDerivAt hfun 0 τ := fun τ ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • (-toCLM (liouvillian H))))
        (NormedSpace.exp (τ • (-toCLM (liouvillian H))) * (-toCLM (liouvillian H))) τ :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-toCLM (liouvillian H)) τ
    have hcomp :=
      ((hbil.hasFDerivAt (NormedSpace.exp (τ • (-toCLM (liouvillian H))), g τ)).comp τ
        (hexp.hasFDerivAt.prodMk (hg_deriv τ).hasFDerivAt)).hasDerivAt
    exact hcomp.congr_deriv (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, IsBoundedBilinearMap.deriv_apply,
        ContinuousLinearMap.mul_def, neg_apply, map_neg, add_neg_cancel])
  have hconst : hfun s = hfun 0 := is_const_of_deriv_eq_zero
    (fun τ ↦ (hh_deriv τ).differentiableAt) (fun τ ↦ (hh_deriv τ).deriv) s 0
  have h0 : hfun 0 = ρ := by
    simp [hfun, g, U, V]
  rw [h0] at hconst
  have happly : NormedSpace.exp (s • toCLM (liouvillian H)) (hfun s) =
      NormedSpace.exp (s • toCLM (liouvillian H)) ρ := congrArg _ hconst
  have hcancel : NormedSpace.exp (s • toCLM (liouvillian H))
      (NormedSpace.exp (s • (-toCLM (liouvillian H))) (g s)) = g s := by
    have hcomm : Commute (s • toCLM (liouvillian H)) (s • (-toCLM (liouvillian H))) := by
      rw [smul_neg]
      exact (((Commute.refl _).smul_left s).smul_right s).neg_right
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
        ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)).symm ▸
          edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)).symm ▸
          edist_lt_top _ _)]
    simp
  change (NormedSpace.exp (toCLM (s • liouvillian H)) ρ) i j =
    (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) * ρ *
      (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H))ᴴ) i j
  rw [toCLM_real_smul, ← happly, hcancel]
  simp only [g, hU_eq, hV_eq]

/-- `exp(s • L_H)` is a diamond-norm contraction for every Hermitian `H` and `s : ℝ`. -/
theorem diamondNorm_superOpExp_smul_liouvillian_le_one {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (s : ℝ) :
    diamondNorm (superOpExp (s • liouvillian H)) ≤ 1 := by
  rw [superOpExp_smul_liouvillian hH s]
  exact diamondNorm_unitaryChannel_le_one (exp_neg_I_smul_mem_unitaryGroup hH s)

/-- `exp(s • L_H)` is an `L²` operator-norm contraction on matrices for Hermitian `H`. -/
theorem opNorm_superOpExp_smul_liouvillian_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ)
    (Z : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (superOpExp (s • liouvillian H) Z)‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Z‖ := by
  rw [superOpExp_smul_liouvillian hH s, unitaryChannel_apply]
  set U := NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)
  have hU : U ∈ unitaryGroup ι ℂ := exp_neg_I_smul_mem_unitaryGroup hH s
  have hU_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U‖ ≤ 1 := opNorm_unitary_le_one hU
  calc
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U * Z * Uᴴ)‖
        ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U * Z)‖ *
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Uᴴ‖ := opNorm_mul_le _ _
    _ ≤ (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U‖ *
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Z‖) *
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U‖ := by
        rw [opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (opNorm_mul_le U Z) (norm_nonneg _)
    _ ≤ (1 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Z‖) * 1 := by
        gcongr
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Z‖ := by ring

/-- Operator-norm commutator bound `‖L_A(Z)‖_∞ ≤ 2 ‖A‖_∞ ‖Z‖_∞`. -/
theorem opNorm_liouvillian_apply_le (A Z : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (liouvillian A Z)‖ ≤
      2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ *
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Z‖ := by
  rw [liouvillian_apply, map_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, map_sub]
  refine (norm_sub_le _ _).trans ?_
  have h1 := opNorm_mul_le A Z
  have h2 := opNorm_mul_le Z A
  linarith

/-- Conjugation intertwining identity:
`exp(s • L_H) * L_X = L_{exp(s • L_H)(X)} * exp(s • L_H)` for Hermitian `H`. -/
theorem superOpExp_conj_liouvillian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ)
    (X : Matrix ι ι ℂ) :
    superOpExp (s • liouvillian H) * liouvillian X =
      liouvillian (superOpExp (s • liouvillian H) X) * superOpExp (s • liouvillian H) := by
  rw [superOpExp_smul_liouvillian hH s, unitaryChannel_apply]
  set U := NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)
  have hU : U ∈ unitaryGroup ι ℂ := exp_neg_I_smul_mem_unitaryGroup hH s
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  have hconj := unitaryChannel_comp_liouvillian_comp_conj hU X
  calc
    unitaryChannel U * liouvillian X
        = unitaryChannel U * liouvillian X * (unitaryChannel Uᴴ * unitaryChannel U) := by
          rw [unitaryChannel_mul, hUU]
          have h1 : unitaryChannel (1 : Matrix ι ι ℂ) = 1 := by
            ext ρ i j; simp [unitaryChannel_apply]
          rw [h1, mul_one]
    _ = (unitaryChannel U * liouvillian X * unitaryChannel Uᴴ) * unitaryChannel U := by
          simp only [mul_assoc]
    _ = liouvillian (U * X * Uᴴ) * unitaryChannel U := by rw [hconj]

/-- **Bochner integral bound for the diamond norm**:
for any continuous curve of superoperators `f : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)` and
`a ≤ b`, if `‖f t‖_◇ ≤ M t` on `[a, b]` with continuous `M`, then
`‖∫ t in a..b, f t‖_◇ ≤ ∫ t in a..b, M t`. -/
theorem diamondNorm_intervalIntegral_le
    (f : ℝ → (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ))
    {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    {M : ℝ → ℝ} (hM_cont : ContinuousOn M (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, diamondNorm (f t).toLinearMap ≤ M t) :
    diamondNorm (∫ t in a..b, f t).toLinearMap ≤ ∫ t in a..b, M t := by
  have hM_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ M t := fun t ht ↦
    (diamondNorm_nonneg _).trans (hbound t ht)
  have hint_M_nonneg : 0 ≤ ∫ t in a..b, M t :=
    intervalIntegral.integral_nonneg hab hM_nonneg
  refine (diamondNorm_le_iff hint_M_nonneg).mpr fun X hX ↦ ?_
  obtain ⟨U, hU, htr, _⟩ :=
    (tensorId ι (∫ t in a..b, f t).toLinearMap X).traceNorm_eq_max_re_trace
  rw [← htr]
  let _ : FiniteDimensional ℝ (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :=
    Module.Finite.trans ℂ _
  let ℓ_lin : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun Φ ↦ (Uᴴ * tensorId ι Φ.toLinearMap X).trace.re
      map_add' := fun Φ Ψ ↦ by
        have h1 : tensorId ι (Φ + Ψ).toLinearMap X =
            tensorId ι Φ.toLinearMap X + tensorId ι Ψ.toLinearMap X := by
          ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rfl
        rw [h1, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r Φ ↦ by
        have h1 : tensorId ι (r • Φ).toLinearMap X =
            r • tensorId ι Φ.toLinearMap X := by
          ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
          simp only [tensorId_apply, Matrix.smul_apply, Complex.real_smul]
          change (r • Φ (Matrix.of fun a b ↦ X (a, k₁) (b, k₂))) i₁ i₂ = _
          simp [Complex.real_smul]
        rw [h1, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, RingHom.id_apply] }
  let ℓ : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →L[ℝ] ℝ := ℓ_lin.toContinuousLinearMap
  have hf_int : IntervalIntegrable f MeasureTheory.volume a b :=
    hf.intervalIntegrable_of_Icc hab
  have hcomm : ℓ (∫ t in a..b, f t) = ∫ t in a..b, ℓ (f t) :=
    (ℓ.intervalIntegral_comp_comm hf_int).symm
  have hℓ_eval : ∀ Φ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ,
      ℓ Φ = (Uᴴ * tensorId ι Φ.toLinearMap X).trace.re := fun _ ↦ rfl
  rw [← hℓ_eval, hcomm]
  refine intervalIntegral.integral_mono_on hab
    ((ℓ.continuous.comp_continuousOn hf).intervalIntegrable_of_Icc hab)
    (hM_cont.intervalIntegrable_of_Icc hab) fun t ht ↦ ?_
  rw [hℓ_eval]
  calc
    (Uᴴ * tensorId ι (f t).toLinearMap X).trace.re
        ≤ (tensorId ι (f t).toLinearMap X).traceNorm :=
          Matrix.re_trace_conjTranspose_mul_le_traceNorm _ U hU
    _ ≤ diamondNorm (f t).toLinearMap * X.traceNorm :=
          traceNorm_tensorId_le_diamondNorm_mul _ X
    _ ≤ diamondNorm (f t).toLinearMap * 1 :=
          mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg _)
    _ = diamondNorm (f t).toLinearMap := mul_one _
    _ ≤ M t := hbound t ht

end SuperOpExpAndCalculus

end Papers.arxiv_1910_06255
