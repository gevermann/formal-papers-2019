module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lu and Daniel M. Tartakovsky,
   "Predictive Accuracy of Dynamic Mode Decomposition", arXiv:1905.01587 (v1),
   https://arxiv.org/abs/1905.01587. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_1905_01587.DmdAlgorithm

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal

/-!
# DMD Predictive Accuracy: Local and Global Truncation Error Analysis

Formalization of Section 3.1, Section 3.2 (*Main Results*), Assumption 3.1, Lemma 3.1, Theorem 3.1,
Remark 3.1 (Eq. `(3.11)`), and Theorem 3.2, together with verified counterexamples and sharp
repairs for statement discrepancies in `arXiv:1905.01587v1`.

## Main declarations

- **Spectral stability assumption (Assumption 3.1, Eq. `(3.1)`)**:
  `Papers.arxiv_1905_01587.SatisfiesSpectralRadiusLeOne`, linking eigenvalues in `spectrum ℂ A`
  with the spectral-norm contraction condition `‖A‖ ≤ 1` when `A` is Hermitian or normal
  (`Papers.arxiv_1905_01587.l2_opNorm_le_one_of_isStarNormal_of_spectral`).
- **Discrete stability / maximum principle (Lemma 3.1, Eqs. `(3.2)`–`(3.5)`)**:
  `Papers.arxiv_1905_01587.norm_linearInhomTrajectory_succ_le` and
  `Papers.arxiv_1905_01587.norm_linearInhomTrajectory_le_convex_interp` under `‖A‖ ≤ 1` (and for
  normal `A` satisfying Assumption 3.1), plus the non-normal counterexample
  `Papers.arxiv_1905_01587.nonnormal_assumption31_norm_growth_counterexample`.
- **Local truncation error (Theorem 3.1, Eqs. `(3.7)`–`(3.10)`)**:
  `Papers.arxiv_1905_01587.dmdBMatrix`, `Papers.arxiv_1905_01587.dmdLocalTruncationError`,
  `Papers.arxiv_1905_01587.norm_dmdLocalTruncationError_le`, and the forcing-history bound
  `Papers.arxiv_1905_01587.norm_dmdLocalTruncationError_le_inhom` (`ε_m`).
- **Global truncation error (Theorem 3.2, Eqs. `(3.12)`–`(3.15)`)**:
  `Papers.arxiv_1905_01587.dmdGlobalError`, exact error-propagation identity
  `Papers.arxiv_1905_01587.dmdGlobalError_eq_sum_of_lt` (accounting for the `I_N` vs. `Φ * Φ⁻¹`
  distinction at `k = 0`), repaired sharp global error bounds
  `Papers.arxiv_1905_01587.norm_dmdGlobalError_le_sharp_op`,
  `Papers.arxiv_1905_01587.norm_dmdGlobalError_le_sharp_frobenius`, and
  `Papers.arxiv_1905_01587.norm_dmdGlobalError_order_dt_pred`, plus compiling `Fin 2`
  counterexamples to Eqs. `(3.11)`, `(3.13)`, and `(3.14)` in the source paper.

## Source correspondence

- `DMD_error_analysis.tex` (`arXiv:1905.01587v1`):
  - Assumption 3.1 (Eq. `(3.1)`):
    `Papers.arxiv_1905_01587.SatisfiesSpectralRadiusLeOne`.
  - Lemma 3.1 (Eq. `(3.2)`):
    `Papers.arxiv_1905_01587.norm_linearInhomTrajectory_succ_le`,
    `Papers.arxiv_1905_01587.norm_linearInhomTrajectory_le_convex_interp`,
    `Papers.arxiv_1905_01587.norm_linearInhomTrajectory_le_of_isStarNormal`.
  - Theorem 3.1 (Eqs. `(3.7)`–`(3.10)`):
    `Papers.arxiv_1905_01587.dmdBMatrix`, `Papers.arxiv_1905_01587.dmdLocalTruncationError`,
    `Papers.arxiv_1905_01587.norm_dmdLocalTruncationError_le`,
    `Papers.arxiv_1905_01587.norm_dmdLocalTruncationError_le_inhom`.
  - Remark 3.1 (Eq. `(3.11)`):
    `Papers.arxiv_1905_01587.opNorm_sub_eq_zero_of_mul_modes`,
    `Papers.arxiv_1905_01587.frobenius_norm_ne_l2_opNorm_counterexample`.
  - Theorem 3.2 (Eqs. `(3.12)`–`(3.15)` and the asymptotic order-reduction remark):
    `Papers.arxiv_1905_01587.dmdGlobalError`,
    `Papers.arxiv_1905_01587.dmdGlobalError_eq_sum_of_lt`,
    `Papers.arxiv_1905_01587.norm_dmdGlobalError_le_sharp_op`,
    `Papers.arxiv_1905_01587.norm_dmdGlobalError_le_sharp_frobenius`,
    `Papers.arxiv_1905_01587.norm_dmdGlobalError_order_dt_pred`, plus counterexamples to the
    unmodified source bound `(3.13)` and proof equality `(3.14)`.

## Formalization notes

Documents and formalizes counterexamples and repaired statements for:
1. Lemma 3.1: Assumption 3.1 alone does not imply `‖A‖_2 = ρ(A) ≤ 1` for non-normal matrices;
   repaired under `‖A‖_2 ≤ 1` (equivalently for normal matrices under Assumption 3.1) and fixed-`θ`
   convex forcing interpolation.
2. Theorem 3.1: Eq. `(3.10)` still depends on `n` when `f ≠ 0` unless a uniform / summable forcing
   bound is assumed, and the proof shifts from `(2.4)` to `(2.5)`.
3. Remark 3.1 (Eq. `(3.11)`): equates Frobenius and `L²` operator norms, assumes square
   invertibility of `Φ`, and writes `Λ Φ w` instead of `Φ Λ w`.
4. Theorem 3.2: Eq. `(3.14)` omits `Φ Φ⁻¹` on `τ^n` when `r < N`, Eq. `(3.13)` drops `‖Φ Λ^k‖_F`
   factors from `(3.15)`, and the `O(Δt^{q-1})` remark uses explicit `‖e^m‖_2`, propagator, and
   horizon bounds. See `README.md` (`## Formalization Notes`) for details.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_1905_01587

/-! ### 1. Assumption 3.1: Spectral Radius vs. Euclidean Operator Norm -/

section SpectralAssumption

/-- Spectral stability predicate (Eq. `(3.1)`): every complex eigenvalue `μ ∈ spectrum ℂ A`
satisfies `‖μ‖ ≤ 1`. Over `ℝ`, this applies to the complexified matrix `A.map Complex.ofRealHom`. -/
def SatisfiesSpectralRadiusLeOne {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1

theorem satisfiesSpectralRadiusLeOne_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    SatisfiesSpectralRadiusLeOne A ↔ ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1 := by
  exact Iff.rfl

@[simp, grind =]
theorem satisfiesSpectralRadiusLeOne_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    SatisfiesSpectralRadiusLeOne A ↔ ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1 := by
  exact Iff.rfl

/-- Real matrix variant of Assumption 3.1: every complex eigenvalue of `A.map Complex.ofRealHom`
has modulus at most `1`. -/
def SatisfiesRealSpectralRadiusLeOne {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  SatisfiesSpectralRadiusLeOne (A.map (Complex.ofRealHom : ℝ →+* ℂ))

theorem satisfiesRealSpectralRadiusLeOne_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    SatisfiesRealSpectralRadiusLeOne A ↔
      SatisfiesSpectralRadiusLeOne (A.map (Complex.ofRealHom : ℝ →+* ℂ)) := by
  exact Iff.rfl

/-- **Sharp bridge for normal complex matrices**: if `A` is normal (`IsStarNormal A`) and
satisfies Assumption 3.1 (`∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1`), then its Euclidean operator norm
satisfies `‖A‖ ≤ 1`. -/
theorem l2_opNorm_le_one_of_isStarNormal_of_spectral {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} [IsStarNormal A]
    (hA : SatisfiesSpectralRadiusLeOne A) :
    open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨U, hU, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hU1 : (U : Matrix (Fin N) (Fin N) ℂ) * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : star U * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hA_eq : A = U * Matrix.diagonal d * star U := by
    calc A = (U * star U) * A * (U * star U) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * A * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * star U := by rw [hdiag]
  have hnorm_eq : ‖A‖ = ‖Matrix.diagonal d‖ := by
    rw [hA_eq]
    let Us : Matrix.unitaryGroup (Fin N) ℂ := ⟨U, hU⟩
    change ‖(Us : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
      ((star Us : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)‖ = _
    rw [Matrix.l2_opNorm_mul_unitary, Matrix.l2_opNorm_unitary_mul]
  rw [hnorm_eq, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  have hi_spec : d i ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff]
    intro hunit
    let v : Fin N → ℂ := U *ᵥ Pi.single i (1 : ℂ)
    have hdiag_vec : (star U * A * U) *ᵥ Pi.single i (1 : ℂ) = d i • Pi.single i (1 : ℂ) := by
      rw [hdiag]
      ext j
      rw [Matrix.mulVec_diagonal]
      by_cases hji : j = i <;> simp [hji]
    have hA_vec : A *ᵥ v = d i • v := by
      calc A *ᵥ v = ((U * star U) * A) *ᵥ (U *ᵥ Pi.single i 1) := by
            rw [hU1, Matrix.one_mul]
        _ = U *ᵥ ((star U * A * U) *ᵥ Pi.single i 1) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (d i • Pi.single i (1 : ℂ)) := by rw [hdiag_vec]
        _ = d i • v := by rw [Matrix.mulVec_smul]
    have hmul_zero : (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) (d i) - A) *ᵥ v = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hA_vec, sub_self]
    have hvec_ne : v ≠ 0 := by
      intro hz
      have hp : (Pi.single i (1 : ℂ) : Fin N → ℂ) = 0 := by
        calc (Pi.single i (1 : ℂ) : Fin N → ℂ) = (star U * U) *ᵥ Pi.single i (1 : ℂ) := by
              rw [hU2, Matrix.one_mulVec]
          _ = star U *ᵥ v := by simp only [v, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hz, Matrix.mulVec_zero]
      have hpi := congr_fun hp i
      simp at hpi
    have hzero : v = 0 := (Matrix.mulVec_injective_iff_isUnit).mpr hunit (by
      simpa [Matrix.mulVec_zero] using hmul_zero)
    exact hvec_ne hzero
  exact hA (d i) hi_spec

/-- **Real Hermitian/symmetric spectral bridge**: if `A : Matrix (Fin N) (Fin N) ℝ` is symmetric
(`A.IsHermitian`) and every real eigenvalue `hA.eigenvalues i` satisfies `|hA.eigenvalues i| ≤ 1`,
then `‖A‖ ≤ 1` in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_le_one_of_isHermitian_of_abs_eigenvalues_le_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (heig : ∀ i : Fin N, |hA.eigenvalues i| ≤ 1) :
    open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hA]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    simpa only [Real.norm_eq_abs] using heig i

/-- **Counterexample to spectral radius implying contraction for non-normal matrices**:
The non-normal upper-triangular matrix `A = [[1/2, 2], [0, 1/2]]` has every complex eigenvalue
equal to `1/2` (hence satisfies `SatisfiesSpectralRadiusLeOne A`), yet with
`f = 0`, `Δt = 1`, and `u^0 = (0, 1)ᵀ`, `‖u^1‖_2 = √(17/4) > 1 = ‖u^0‖_2`. -/
theorem nonnormal_assumption31_norm_growth_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 2, 2], ![0, 1 / 2]]
    let u0 : Fin 2 → ℂ := ![0, 1]
    SatisfiesSpectralRadiusLeOne A ∧
      ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
        (linearInhomTrajectory A 1 (fun _ _ ↦ 0) u0 1)‖ >
      ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm u0‖ := by
  intro A u0
  refine ⟨fun μ hμ ↦ ?_, ?_⟩
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = 0 := by
      by_contra hne
      exact hμ ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
    have hdet_eval : (μ - 1 / 2) * (μ - 1 / 2) = 0 := by
      simpa [A, Matrix.det_fin_two] using hdet
    have hμ_eq : μ = 1 / 2 := sub_eq_zero.mp (mul_self_eq_zero.mp hdet_eval)
    rw [hμ_eq]
    norm_num
  · have hu0_norm : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm u0‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [u0]
    have hu1_norm_sq :
        ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
          (linearInhomTrajectory A 1 (fun _ _ ↦ 0) u0 1)‖ ^ 2 = 17 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [linearInhomTrajectory_succ, A, u0]
      norm_num
    rw [hu0_norm]
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℂ).symm
      (linearInhomTrajectory A 1 (fun _ _ ↦ 0) u0 1))]

end SpectralAssumption

/-! ### 2. Lemma 3.1: Repaired Discrete Maximum Principle / Stability Bound -/

section Lemma31

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

/-- Helper converting a vector `v : Fin N → 𝕜` to Euclidean norm `‖v‖_2`. -/
noncomputable def vecL2Norm (v : Fin N → 𝕜) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin N) 𝕜).symm v‖

theorem vecL2Norm_def (v : Fin N → 𝕜) :
    vecL2Norm v = ‖(EuclideanSpace.equiv (Fin N) 𝕜).symm v‖ := by
  rfl

@[simp, grind =]
theorem vecL2Norm_zero : vecL2Norm (0 : Fin N → 𝕜) = 0 := by
  simp [vecL2Norm_def]

theorem vecL2Norm_nonneg (v : Fin N → 𝕜) : 0 ≤ vecL2Norm v := by
  rw [vecL2Norm_def]
  exact norm_nonneg _

theorem vecL2Norm_add_le (v w : Fin N → 𝕜) :
    vecL2Norm (v + w) ≤ vecL2Norm v + vecL2Norm w := by
  rw [vecL2Norm_def, vecL2Norm_def, vecL2Norm_def]
  exact norm_add_le ((EuclideanSpace.equiv (Fin N) 𝕜).symm v)
    ((EuclideanSpace.equiv (Fin N) 𝕜).symm w)

theorem vecL2Norm_sub_le (v w : Fin N → 𝕜) :
    vecL2Norm (v - w) ≤ vecL2Norm v + vecL2Norm w := by
  rw [vecL2Norm_def, vecL2Norm_def, vecL2Norm_def]
  exact norm_sub_le ((EuclideanSpace.equiv (Fin N) 𝕜).symm v)
    ((EuclideanSpace.equiv (Fin N) 𝕜).symm w)

theorem vecL2Norm_sum_le {ι : Type*} (s : Finset ι) (g : ι → Fin N → 𝕜) :
    vecL2Norm (∑ k ∈ s, g k) ≤ ∑ k ∈ s, vecL2Norm (g k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecL2Norm_add_le _ _).trans (add_le_add_right ih _)

theorem vecL2Norm_smul (c : 𝕜) (v : Fin N → 𝕜) :
    vecL2Norm (c • v) = ‖c‖ * vecL2Norm v := by
  simpa [vecL2Norm_def] using norm_smul c ((EuclideanSpace.equiv (Fin N) 𝕜).symm v)

theorem vecL2Norm_mulVec_le {M : ℕ} (A : Matrix (Fin N) (Fin M) 𝕜) (v : Fin M → 𝕜) :
    open scoped Matrix.Norms.L2Operator in
    vecL2Norm (A *ᵥ v) ≤ ‖A‖ * vecL2Norm v := by
  rw [vecL2Norm_def, vecL2Norm_def]
  exact A.l2_opNorm_mulVec ((EuclideanSpace.equiv (Fin M) 𝕜).symm v)

theorem vecL2Norm_mulVec_le_frobenius {M : ℕ} (A : Matrix (Fin N) (Fin M) 𝕜) (v : Fin M → 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    vecL2Norm (A *ᵥ v) ≤ ‖A‖ * vecL2Norm v := by
  have hop := Matrix.opNorm_toEuclideanLin_le_frobenius_norm A
  have hv :
      vecL2Norm (A *ᵥ v) ≤
        ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) (m := Fin N) (n := Fin M)).trans
          LinearMap.toContinuousLinearMap A‖ * vecL2Norm v := by
    exact (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm
      ((EuclideanSpace.equiv (Fin M) 𝕜).symm v)
  exact hv.trans (mul_le_mul_of_nonneg_right hop (vecL2Norm_nonneg v))

/-- **One-step discrete stability bound (Eq. `(3.2)`)**:
When `‖A‖_2 ≤ 1`, `Δt ≥ 0`, and `‖f^*_n‖_2 ≤ max ‖f^n‖_2 ‖f^{n+1}‖_2` (e.g. for any convex
combination of `f^n` and `f^{n+1}`), the trajectory of `(2.4)` satisfies
`‖u^{n+1}‖_2 ≤ ‖u^n‖_2 + Δt * max ‖f^n‖_2 ‖f^{n+1}‖_2`. -/
theorem norm_linearInhomTrajectory_succ_le
    {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1)
    {dt : ℝ} (hdt : 0 ≤ dt) {f fStar : ℕ → Fin N → 𝕜}
    (hfStar : ∀ k, vecL2Norm (fStar k) ≤ max (vecL2Norm (f k)) (vecL2Norm (f (k + 1))))
    (u0 : Fin N → 𝕜) (n : ℕ) :
    vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 (n + 1)) ≤
      vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 n) +
        dt * max (vecL2Norm (f n)) (vecL2Norm (f (n + 1))) := by
  rw [linearInhomTrajectory_succ]
  calc vecL2Norm (A *ᵥ linearInhomTrajectory A (dt : 𝕜) fStar u0 n + (dt : 𝕜) • fStar n)
      ≤ vecL2Norm (A *ᵥ linearInhomTrajectory A (dt : 𝕜) fStar u0 n) +
          vecL2Norm ((dt : 𝕜) • fStar n) := vecL2Norm_add_le _ _
    _ ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) *
          vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 n) +
          ‖(dt : 𝕜)‖ * vecL2Norm (fStar n) := by
        gcongr
        · exact vecL2Norm_mulVec_le A _
        · exact (vecL2Norm_smul (dt : 𝕜) (fStar n)).le
    _ ≤ 1 * vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 n) +
          dt * max (vecL2Norm (f n)) (vecL2Norm (f (n + 1))) := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hdt]
        exact add_le_add
          (mul_le_mul_of_nonneg_right hA (vecL2Norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hfStar n) hdt)
    _ = vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 n) +
          dt * max (vecL2Norm (f n)) (vecL2Norm (f (n + 1))) := by rw [one_mul]

/-- **Multi-step discrete maximum principle (Eq. `(3.2)`)**:
Iterating the one-step bound gives
`‖u^n‖_2 ≤ ‖u^0‖_2 + Δt * ∑_{k=0}^{n-1} max ‖f^k‖_2 ‖f^{k+1}‖_2`
when `‖f^*_k‖_2 ≤ max ‖f^k‖_2 ‖f^{k+1}‖_2` (see `norm_linearInhomTrajectory_le_convex_interp`
for the `(3.2)` max-of-sums bound under convex interpolation). -/
theorem norm_linearInhomTrajectory_le_sum_max
    {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1)
    {dt : ℝ} (hdt : 0 ≤ dt) {f fStar : ℕ → Fin N → 𝕜}
    (hfStar : ∀ k, vecL2Norm (fStar k) ≤ max (vecL2Norm (f k)) (vecL2Norm (f (k + 1))))
    (u0 : Fin N → 𝕜) (n : ℕ) :
    vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 n) ≤
      vecL2Norm u0 +
        dt * ∑ k ∈ Finset.range n, max (vecL2Norm (f k)) (vecL2Norm (f (k + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := norm_linearInhomTrajectory_succ_le hA hdt hfStar u0 n
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Under convex linear interpolation `f^*_k = (1 - θ) f^k + θ f^{k+1}` (`θ ∈ [0, 1]`),
the `max (∑_{k=0}^{n-1} ‖f^k‖_2) (∑_{k=1}^n ‖f^k‖_2)` bound holds directly because
`∑_{k=0}^{n-1} ‖f^*_k‖_2 ≤ (1 - θ) ∑_{k=0}^{n-1} ‖f^k‖_2 + θ ∑_{k=1}^n ‖f^k‖_2 ≤ max(...)`. -/
theorem norm_linearInhomTrajectory_le_convex_interp
    {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1)
    {dt θ : ℝ} (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : ℕ → Fin N → 𝕜) (u0 : Fin N → 𝕜) (n : ℕ) :
    let fStar : ℕ → Fin N → 𝕜 := fun k ↦ ((1 - θ : ℝ) : 𝕜) • f k + (θ : 𝕜) • f (k + 1)
    vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 n) ≤
      vecL2Norm u0 +
        dt * max (∑ k ∈ Finset.range n, vecL2Norm (f k))
          (∑ k ∈ Finset.range n, vecL2Norm (f (k + 1))) := by
  intro fStar
  have hf_bound :
      ∀ k, vecL2Norm (fStar k) ≤ (1 - θ) * vecL2Norm (f k) + θ * vecL2Norm (f (k + 1)) := by
    intro k
    dsimp [fStar]
    refine (vecL2Norm_add_le _ _).trans ?_
    rw [vecL2Norm_smul, vecL2Norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
  have hsum :
      vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 n) ≤
        vecL2Norm u0 + dt * ∑ k ∈ Finset.range n, vecL2Norm (fStar k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [linearInhomTrajectory_succ, Finset.sum_range_succ, mul_add]
      have h1 :
          vecL2Norm (A *ᵥ linearInhomTrajectory A (dt : 𝕜) fStar u0 n + (dt : 𝕜) • fStar n) ≤
            vecL2Norm (A *ᵥ linearInhomTrajectory A (dt : 𝕜) fStar u0 n) +
              vecL2Norm ((dt : 𝕜) • fStar n) := vecL2Norm_add_le _ _
      have h2 :
          vecL2Norm (A *ᵥ linearInhomTrajectory A (dt : 𝕜) fStar u0 n) ≤
            vecL2Norm (linearInhomTrajectory A (dt : 𝕜) fStar u0 n) :=
        (vecL2Norm_mulVec_le A _).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (vecL2Norm_nonneg _))
      have h3 : vecL2Norm ((dt : 𝕜) • fStar n) = dt * vecL2Norm (fStar n) := by
        rw [vecL2Norm_smul, RCLike.norm_ofReal, abs_of_nonneg hdt]
      linarith
  have hsum_le :
      ∑ k ∈ Finset.range n, vecL2Norm (fStar k) ≤
        max (∑ k ∈ Finset.range n, vecL2Norm (f k))
          (∑ k ∈ Finset.range n, vecL2Norm (f (k + 1))) := by
    calc ∑ k ∈ Finset.range n, vecL2Norm (fStar k)
        ≤ ∑ k ∈ Finset.range n, ((1 - θ) * vecL2Norm (f k) + θ * vecL2Norm (f (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hf_bound k
      _ = (1 - θ) * ∑ k ∈ Finset.range n, vecL2Norm (f k) +
            θ * ∑ k ∈ Finset.range n, vecL2Norm (f (k + 1)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (1 - θ) * max (∑ k ∈ Finset.range n, vecL2Norm (f k))
              (∑ k ∈ Finset.range n, vecL2Norm (f (k + 1))) +
            θ * max (∑ k ∈ Finset.range n, vecL2Norm (f k))
              (∑ k ∈ Finset.range n, vecL2Norm (f (k + 1))) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      _ = max (∑ k ∈ Finset.range n, vecL2Norm (f k))
            (∑ k ∈ Finset.range n, vecL2Norm (f (k + 1))) := by ring
  exact hsum.trans (by gcongr)

/-- Discrete maximum principle corollary for normal matrices `A` satisfying
`SatisfiesSpectralRadiusLeOne A`. -/
theorem norm_linearInhomTrajectory_le_of_isStarNormal
    {A : Matrix (Fin N) (Fin N) ℂ} [IsStarNormal A]
    (hSpec : SatisfiesSpectralRadiusLeOne A)
    {dt θ : ℝ} (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : ℕ → Fin N → ℂ) (u0 : Fin N → ℂ) (n : ℕ) :
    let fStar : ℕ → Fin N → ℂ := fun k ↦ ((1 - θ : ℝ) : ℂ) • f k + (θ : ℂ) • f (k + 1)
    vecL2Norm (linearInhomTrajectory A (dt : ℂ) fStar u0 n) ≤
      vecL2Norm u0 +
        dt * max (∑ k ∈ Finset.range n, vecL2Norm (f k))
          (∑ k ∈ Finset.range n, vecL2Norm (f (k + 1))) :=
  norm_linearInhomTrajectory_le_convex_interp
    (l2_opNorm_le_one_of_isStarNormal_of_spectral hSpec) hdt hθ0 hθ1 f u0 n

end Lemma31

/-! ### 3. Theorem 3.1: Local Truncation Error and Remark 3.1 (Eq. `(3.11)`) -/

section Theorem31

variable {𝕜 : Type*} [RCLike 𝕜] {N r : ℕ}

/-- The DMD transition increment matrix `B = Φ * Λ * Φ⁻¹ - I_N` (Eq. `(3.6)`). -/
def dmdBMatrix (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  Phi * Matrix.diagonal lam * PhiInv - 1

theorem dmdBMatrix_def (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) :
    dmdBMatrix Phi lam PhiInv = Phi * Matrix.diagonal lam * PhiInv - 1 := by
  rfl

/-- Local truncation error `τ^n = u^n - u^{n-1} - B u^{n-1}` at step `n ≥ 1` (Eq. `(3.7)`). -/
def dmdLocalTruncationError (u : ℕ → Fin N → 𝕜)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (n : ℕ) : Fin N → 𝕜 :=
  u n - u (n - 1) - dmdBMatrix Phi lam PhiInv *ᵥ u (n - 1)

theorem dmdLocalTruncationError_def (u : ℕ → Fin N → 𝕜)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (n : ℕ) :
    dmdLocalTruncationError u Phi lam PhiInv n =
      u n - u (n - 1) - dmdBMatrix Phi lam PhiInv *ᵥ u (n - 1) := by
  rfl

/-- Simplification `τ^{n+1} = u^{n+1} - (Φ * Λ * Φ⁻¹) *ᵥ u^n` (Eq. `(3.9)`). -/
theorem dmdLocalTruncationError_succ_eq (u : ℕ → Fin N → 𝕜)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (n : ℕ) :
    dmdLocalTruncationError u Phi lam PhiInv (n + 1) =
      u (n + 1) - (Phi * Matrix.diagonal lam * PhiInv) *ᵥ u n := by
  rw [dmdLocalTruncationError_def, Nat.add_sub_cancel, dmdBMatrix_def,
    Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- **Local truncation error bound for homogeneous linear trajectories** (`u^{n+1} = K *ᵥ u^n`):
When `‖K - Φ Λ Φ⁻¹‖_F ≤ c_m` and `‖u^k‖_2 ≤ M_u` for all `k`, for every `n ≥ 1`,
`‖τ^n‖_2 ≤ c_m * M_u`. -/
theorem norm_dmdLocalTruncationError_le
    {K : Matrix (Fin N) (Fin N) 𝕜} {u : ℕ → Fin N → 𝕜}
    (hu : ∀ k, u (k + 1) = K *ᵥ u k)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜)
    {c_m M_u : ℝ}
    (hc : open scoped Matrix.Norms.Frobenius in
      ‖K - Phi * Matrix.diagonal lam * PhiInv‖ ≤ c_m)
    (hMu : ∀ k, vecL2Norm (u k) ≤ M_u)
    {n : ℕ} (hn : 1 ≤ n) :
    vecL2Norm (dmdLocalTruncationError u Phi lam PhiInv n) ≤ c_m * M_u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  open scoped Matrix.Norms.Frobenius in
  rw [dmdLocalTruncationError_succ_eq, hu k, ← Matrix.sub_mulVec]
  exact (vecL2Norm_mulVec_le_frobenius (K - Phi * Matrix.diagonal lam * PhiInv) (u k)).trans
    (mul_le_mul hc (hMu k) (vecL2Norm_nonneg _)
      (norm_nonneg (K - Phi * Matrix.diagonal lam * PhiInv) |>.trans hc))

/-- **Uniform-in-`n` local truncation error bound for unforced contractions** (`‖K‖_2 ≤ 1`):
`‖τ^n‖_2 ≤ ‖K - Φ Λ Φ⁻¹‖_F * ‖u^0‖_2` for all `n ≥ 1`. -/
theorem norm_dmdLocalTruncationError_le_of_opNorm_le_one
    {K : Matrix (Fin N) (Fin N) 𝕜}
    (hK : open scoped Matrix.Norms.L2Operator in ‖K‖ ≤ 1)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (u0 : Fin N → 𝕜) {n : ℕ} (hn : 1 ≤ n) :
    open scoped Matrix.Norms.Frobenius in
    vecL2Norm (dmdLocalTruncationError (linearHomTrajectory K u0) Phi lam PhiInv n) ≤
      ‖K - Phi * Matrix.diagonal lam * PhiInv‖ * vecL2Norm u0 := by
  have hbound : ∀ k, vecL2Norm (linearHomTrajectory K u0 k) ≤ vecL2Norm u0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [linearHomTrajectory_succ]
      exact (vecL2Norm_mulVec_le K _).trans
        ((mul_le_of_le_one_left (vecL2Norm_nonneg _) hK).trans ih)
  exact norm_dmdLocalTruncationError_le (linearHomTrajectory_succ K u0) Phi lam PhiInv
    (le_refl _) hbound hn

/-- **Uniform-in-`n` local truncation error bound under summable forcing `S_f`**:
If `u^{n+1} = 𝒜 u^n + Δt f^*_n` (`‖𝒜‖_2 ≤ 1`, convex interpolation of `f`) with partial sums
`∑_{k=0}^{M-1} ‖f^k‖_2 ≤ S_f` and `‖f^k‖_2 ≤ F_sup`, then `‖τ^n‖_2` is bounded uniformly in `n` by
`‖𝒜 - Φ Λ Φ⁻¹‖_F * (‖u^0‖_2 + Δt S_f) + Δt * F_sup`. -/
theorem norm_dmdLocalTruncationError_le_inhom
    {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1)
    {dt θ : ℝ} (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : ℕ → Fin N → 𝕜) (u0 : Fin N → 𝕜)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜)
    {S_f F_sup : ℝ}
    (hSf : ∀ M : ℕ, ∑ k ∈ Finset.range M, vecL2Norm (f k) ≤ S_f)
    (hFsup : ∀ k : ℕ, vecL2Norm (f k) ≤ F_sup)
    {n : ℕ} (hn : 1 ≤ n) :
    open scoped Matrix.Norms.Frobenius in
    let fStar : ℕ → Fin N → 𝕜 := fun k ↦ ((1 - θ : ℝ) : 𝕜) • f k + (θ : 𝕜) • f (k + 1)
    let u := linearInhomTrajectory A (dt : 𝕜) fStar u0
    vecL2Norm (dmdLocalTruncationError u Phi lam PhiInv n) ≤
      ‖A - Phi * Matrix.diagonal lam * PhiInv‖ * (vecL2Norm u0 + dt * S_f) + dt * F_sup := by
  intro fStar u
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [dmdLocalTruncationError_succ_eq]
  have hu_step : u (k + 1) = A *ᵥ u k + (dt : 𝕜) • fStar k := linearInhomTrajectory_succ _ _ _ _ k
  rw [hu_step, add_sub_right_comm, ← Matrix.sub_mulVec]
  have htr :
      vecL2Norm ((A - Phi * Matrix.diagonal lam * PhiInv) *ᵥ u k + (dt : 𝕜) • fStar k) ≤
        vecL2Norm ((A - Phi * Matrix.diagonal lam * PhiInv) *ᵥ u k) +
          vecL2Norm ((dt : 𝕜) • fStar k) := vecL2Norm_add_le _ _
  have h1 :
      vecL2Norm ((A - Phi * Matrix.diagonal lam * PhiInv) *ᵥ u k) ≤
        (open scoped Matrix.Norms.Frobenius in ‖A - Phi * Matrix.diagonal lam * PhiInv‖) *
          (vecL2Norm u0 + dt * S_f) := by
    refine (vecL2Norm_mulVec_le_frobenius _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (open scoped Matrix.Norms.Frobenius in norm_nonneg _)
    have hstab := norm_linearInhomTrajectory_le_convex_interp hA hdt hθ0 hθ1 f u0 k
    have hmax :
        max (∑ j ∈ Finset.range k, vecL2Norm (f j))
          (∑ j ∈ Finset.range k, vecL2Norm (f (j + 1))) ≤ S_f := by
      refine max_le (hSf k) ?_
      have hsub :
          ∑ j ∈ Finset.range k, vecL2Norm (f (j + 1)) ≤
            ∑ j ∈ Finset.range (k + 1), vecL2Norm (f j) := by
        rw [Finset.sum_range_succ']
        linarith [vecL2Norm_nonneg (f 0)]
      exact hsub.trans (hSf (k + 1))
    exact hstab.trans (by gcongr)
  have h2 : vecL2Norm ((dt : 𝕜) • fStar k) ≤ dt * F_sup := by
    rw [vecL2Norm_smul, RCLike.norm_ofReal, abs_of_nonneg hdt]
    refine mul_le_mul_of_nonneg_left ?_ hdt
    calc vecL2Norm (fStar k)
        ≤ vecL2Norm (((1 - θ : ℝ) : 𝕜) • f k) + vecL2Norm ((θ : 𝕜) • f (k + 1)) :=
          vecL2Norm_add_le _ _
      _ = (1 - θ) * vecL2Norm (f k) + θ * vecL2Norm (f (k + 1)) := by
          rw [vecL2Norm_smul, vecL2Norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * F_sup + θ * F_sup :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hFsup k) (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left (hFsup (k + 1)) hθ0)
      _ = F_sup := by ring
  linarith

/-- **Exact operator-norm vanishing for full-rank exact eigenmodes (Remark 3.1, Eq. `(3.11)`)**:
When `Phi : Matrix (Fin N) (Fin N) 𝕜` is square and invertible (`IsUnit Phi`) and
`K * Phi = Phi * diagonal lam`, `‖K - Phi * diagonal lam * Phi⁻¹‖_op = 0`. -/
theorem opNorm_sub_eq_zero_of_mul_modes {K Phi : Matrix (Fin N) (Fin N) 𝕜}
    (hPhi : IsUnit Phi) (lam : Fin N → 𝕜) (hEig : K * Phi = Phi * Matrix.diagonal lam) :
    open scoped Matrix.Norms.L2Operator in
    ‖K - Phi * Matrix.diagonal lam * Phi⁻¹‖ = 0 := by
  open scoped Matrix.Norms.L2Operator in
  have hEq : K - Phi * Matrix.diagonal lam * Phi⁻¹ = 0 := by
    rw [← hEig, Matrix.mul_assoc, Matrix.mul_nonsing_inv Phi (Phi.isUnit_iff_isUnit_det.mp hPhi),
      Matrix.mul_one, sub_self]
  rw [hEq, norm_zero]

/-- Counterexample distinguishing Frobenius norm from `L²` operator norm (Remark 3.1, Eq. `(3.11)`):
on `Fin 2`, `‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖_F = √2 ≠ 1 = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖_2`. -/
theorem frobenius_norm_ne_l2_opNorm_counterexample :
    (open scoped Matrix.Norms.Frobenius in ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) ≠
      (open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) := by
  have h1 : (open scoped Matrix.Norms.Frobenius in ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) =
      Real.sqrt 2 := by
    open scoped Matrix.Norms.Frobenius in
    simp
  have h2 : (open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) = 1 := by
    open scoped Matrix.Norms.L2Operator in
    exact Matrix.l2_opNorm_one
  rw [h1, h2]
  intro h
  have hsq : Real.sqrt 2 ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Theorem31

/-! ### 4. Theorem 3.2: Global Truncation Error, Sharp Repair, and Counterexamples -/

section Theorem32

variable {𝕜 : Type*} [RCLike 𝕜] {N r : ℕ}

/-- Global truncation error `e^n = u^n - u_DMD^n` (Eq. `(3.12)`). -/
def dmdGlobalError (u : ℕ → Fin N → 𝕜)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (n : ℕ) : Fin N → 𝕜 :=
  u n - dmdPredict Phi lam PhiInv (u 0) n

theorem dmdGlobalError_def (u : ℕ → Fin N → 𝕜)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (n : ℕ) :
    dmdGlobalError u Phi lam PhiInv n = u n - dmdPredict Phi lam PhiInv (u 0) n := by
  rfl

/-- One-step global error recurrence `e^{n+1} = τ^{n+1} + (Φ * Λ * Φ⁻¹) *ᵥ e^n` (Eq. `(3.14)`),
valid whenever `PhiInv * Phi = 1`. -/
theorem dmdGlobalError_succ (u : ℕ → Fin N → 𝕜)
    {Phi : Matrix (Fin N) (Fin r) 𝕜} {PhiInv : Matrix (Fin r) (Fin N) 𝕜}
    (hInv : PhiInv * Phi = 1) (lam : Fin r → 𝕜) (n : ℕ) :
    dmdGlobalError u Phi lam PhiInv (n + 1) =
      dmdLocalTruncationError u Phi lam PhiInv (n + 1) +
        (Phi * Matrix.diagonal lam * PhiInv) *ᵥ dmdGlobalError u Phi lam PhiInv n := by
  rw [dmdGlobalError_def, dmdGlobalError_def, dmdLocalTruncationError_succ_eq,
    dmdPredict_succ_of_leftInverse hInv, Matrix.mulVec_sub]
  abel

/-- **Repaired exact global error expansion (fixing Eq. `(3.14)` at `k = 0`)**:
For `PhiInv * Phi = 1` and `m ≤ n`:
- If `n = m`, `e^n = e^m`;
- If `m < n`, `e^n = (Φ * Λ^{n-m} * Φ⁻¹) *ᵥ e^m + τ^n + ∑_{k=1}^{n-m-1} (Φ * Λ^k * Φ⁻¹) *ᵥ τ^{n-k}`
(where `τ^n` carries `I_N`, NOT `Φ * Φ⁻¹`, when `r < N`!). -/
theorem dmdGlobalError_eq_sum_of_lt (u : ℕ → Fin N → 𝕜)
    {Phi : Matrix (Fin N) (Fin r) 𝕜} {PhiInv : Matrix (Fin r) (Fin N) 𝕜}
    (hInv : PhiInv * Phi = 1) (lam : Fin r → 𝕜) {m n : ℕ} (hmn : m < n) :
    dmdGlobalError u Phi lam PhiInv n =
      (Phi * Matrix.diagonal lam ^ (n - m) * PhiInv) *ᵥ dmdGlobalError u Phi lam PhiInv m +
        dmdLocalTruncationError u Phi lam PhiInv n +
        ∑ k ∈ Finset.Ico 1 (n - m),
          (Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
            dmdLocalTruncationError u Phi lam PhiInv (n - k) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hmn
  subst hd
  have haux : ∀ d : ℕ,
      dmdGlobalError u Phi lam PhiInv (m + d + 1) =
        (Phi * Matrix.diagonal lam ^ (d + 1) * PhiInv) *ᵥ dmdGlobalError u Phi lam PhiInv m +
          dmdLocalTruncationError u Phi lam PhiInv (m + d + 1) +
          ∑ k ∈ Finset.Ico 1 (d + 1),
            (Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
              dmdLocalTruncationError u Phi lam PhiInv (m + d + 1 - k) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.zero_add, Finset.Ico_self, Finset.sum_empty, add_zero, pow_one]
      exact (dmdGlobalError_succ u hInv lam m).trans (add_comm _ _)
    | succ d ih =>
      have hstep := dmdGlobalError_succ u hInv lam (m + d + 1)
      have hpow_mul : ∀ k : ℕ, 1 ≤ k →
          (Phi * Matrix.diagonal lam * PhiInv) *
            (Phi * Matrix.diagonal lam ^ k * PhiInv) =
            Phi * Matrix.diagonal lam ^ (k + 1) * PhiInv := fun k _ ↦ by
        calc (Phi * Matrix.diagonal lam * PhiInv) * (Phi * Matrix.diagonal lam ^ k * PhiInv)
            = Phi * Matrix.diagonal lam * (PhiInv * Phi) * Matrix.diagonal lam ^ k * PhiInv := by
              simp only [Matrix.mul_assoc]
          _ = Phi * (Matrix.diagonal lam * Matrix.diagonal lam ^ k) * PhiInv := by
              rw [hInv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Phi * Matrix.diagonal lam ^ (k + 1) * PhiInv := by rw [← pow_succ']
      rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, hstep, ih]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
      rw [hpow_mul (d + 1) (by omega)]
      have hsum_shift :
          ∑ x ∈ Finset.Ico 1 (d + 1),
              ((Phi * Matrix.diagonal lam * PhiInv) *
                (Phi * Matrix.diagonal lam ^ x * PhiInv)) *ᵥ
                dmdLocalTruncationError u Phi lam PhiInv (m + d + 1 - x) =
            ∑ k ∈ Finset.Ico 2 (d + 2),
              (Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
                dmdLocalTruncationError u Phi lam PhiInv (m + d + 1 + 1 - k) := by
        refine Finset.sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_Ico] at hx ⊢; omega
        · intro x₁ _ x₂ _ h; omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          refine ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x hx
          simp only [Finset.mem_Ico] at hx
          rw [hpow_mul x hx.1, show m + d + 1 + 1 - (x + 1) = m + d + 1 - x by omega]
      rw [hsum_shift]
      have hIco_split :
          Finset.Ico 1 (d + 1 + 1) = insert 1 (Finset.Ico 2 (d + 2)) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot_mem : (1 : ℕ) ∉ Finset.Ico 2 (d + 2) := by simp
      rw [hIco_split, Finset.sum_insert hnot_mem, pow_one,
        show m + d + 1 + 1 - 1 = m + d + 1 by omega]
      abel
  simpa only [show m + d + 1 - m = d + 1 by omega] using haux d

/-- **Sharp global DMD error bound in Euclidean operator norm**:
For `PhiInv * Phi = 1`, `m ≤ n`, and `∀ k, m < k → k ≤ n → ‖τ^k‖_2 ≤ ε_m`,
- if `n = m`: `‖e^n‖_2 = ‖e^m‖_2`;
- if `m < n`:
  `‖e^n‖_2 ≤ ‖Φ * Λ^{n-m} * Φ⁻¹‖_2 * ‖e^m‖_2 +
    ε_m * (1 + ∑ k ∈ Ico 1 (n - m), ‖Φ * Λ^k * Φ⁻¹‖_2)`. -/
theorem norm_dmdGlobalError_le_sharp_op (u : ℕ → Fin N → 𝕜)
    {Phi : Matrix (Fin N) (Fin r) 𝕜} {PhiInv : Matrix (Fin r) (Fin N) 𝕜}
    (hInv : PhiInv * Phi = 1) (lam : Fin r → 𝕜) {m n : ℕ} (hmn : m ≤ n)
    {eps_m : ℝ}
    (htau : ∀ k, m < k → k ≤ n → vecL2Norm (dmdLocalTruncationError u Phi lam PhiInv k) ≤ eps_m) :
    open scoped Matrix.Norms.L2Operator in
    vecL2Norm (dmdGlobalError u Phi lam PhiInv n) ≤
      if n = m then vecL2Norm (dmdGlobalError u Phi lam PhiInv m)
      else
        ‖Phi * Matrix.diagonal lam ^ (n - m) * PhiInv‖ *
            vecL2Norm (dmdGlobalError u Phi lam PhiInv m) +
          eps_m * (1 + ∑ k ∈ Finset.Ico 1 (n - m), ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖) := by
  open scoped Matrix.Norms.L2Operator in
  by_cases heq : n = m
  · subst heq; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (heq h))]
    have hlt : m < n := lt_of_le_of_ne hmn (Ne.symm heq)
    rw [dmdGlobalError_eq_sum_of_lt u hInv lam hlt]
    let v1 := (Phi * Matrix.diagonal lam ^ (n - m) * PhiInv) *ᵥ
        dmdGlobalError u Phi lam PhiInv m
    let v2 := dmdLocalTruncationError u Phi lam PhiInv n
    let v3 := ∑ k ∈ Finset.Ico 1 (n - m),
        (Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
          dmdLocalTruncationError u Phi lam PhiInv (n - k)
    have htr0 : vecL2Norm (v1 + v2) ≤ vecL2Norm v1 + vecL2Norm v2 := vecL2Norm_add_le v1 v2
    have htr1 : vecL2Norm (v1 + v2 + v3) ≤ vecL2Norm v1 + vecL2Norm v2 + vecL2Norm v3 :=
      (vecL2Norm_add_le (v1 + v2) v3).trans (add_le_add htr0 le_rfl)
    have hsum_tri :
        vecL2Norm (∑ k ∈ Finset.Ico 1 (n - m),
            (Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
              dmdLocalTruncationError u Phi lam PhiInv (n - k)) ≤
          ∑ k ∈ Finset.Ico 1 (n - m),
            vecL2Norm ((Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
              dmdLocalTruncationError u Phi lam PhiInv (n - k)) :=
      vecL2Norm_sum_le (Finset.Ico 1 (n - m)) _
    have hterm_le :
        ∑ k ∈ Finset.Ico 1 (n - m),
            vecL2Norm ((Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
              dmdLocalTruncationError u Phi lam PhiInv (n - k)) ≤
          eps_m * ∑ k ∈ Finset.Ico 1 (n - m), ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk
      refine (vecL2Norm_mulVec_le _ _).trans ?_
      rw [mul_comm eps_m _]
      exact mul_le_mul_of_nonneg_left (htau (n - k) (by omega) (by omega)) (norm_nonneg _)
    have hhead := vecL2Norm_mulVec_le (Phi * Matrix.diagonal lam ^ (n - m) * PhiInv)
      (dmdGlobalError u Phi lam PhiInv m)
    have htau_n : vecL2Norm (dmdLocalTruncationError u Phi lam PhiInv n) ≤ eps_m :=
      htau n hlt le_rfl
    linarith

/-- **Sharp global DMD error bound in Frobenius norm**:
Under the hypotheses of `norm_dmdGlobalError_le_sharp_op`, for `m < n`,
`‖e^n‖_2 ≤ ‖Φ * Λ^{n-m}‖_F * ‖Φ⁻¹‖_F * ‖e^m‖_2 +
  ε_m * (1 + (n - m - 1) * M_frob * ‖Φ⁻¹‖_F)`. -/
theorem norm_dmdGlobalError_le_sharp_frobenius (u : ℕ → Fin N → 𝕜)
    {Phi : Matrix (Fin N) (Fin r) 𝕜} {PhiInv : Matrix (Fin r) (Fin N) 𝕜}
    (hInv : PhiInv * Phi = 1) (lam : Fin r → 𝕜) {m n : ℕ} (hmn : m < n)
    {eps_m M_frob : ℝ} (heps_nn : 0 ≤ eps_m)
    (hMfrob : ∀ k ∈ Finset.Ico 1 (n - m),
      (open scoped Matrix.Norms.Frobenius in ‖Phi * Matrix.diagonal lam ^ k‖) ≤ M_frob)
    (htau : ∀ k, m < k → k ≤ n → vecL2Norm (dmdLocalTruncationError u Phi lam PhiInv k) ≤ eps_m) :
    open scoped Matrix.Norms.Frobenius in
    vecL2Norm (dmdGlobalError u Phi lam PhiInv n) ≤
      ‖Phi * Matrix.diagonal lam ^ (n - m)‖ * ‖PhiInv‖ *
          vecL2Norm (dmdGlobalError u Phi lam PhiInv m) +
        eps_m * (1 + ((n - m - 1 : ℕ) : ℝ) * (M_frob * ‖PhiInv‖)) := by
  open scoped Matrix.Norms.Frobenius in
  have hop := norm_dmdGlobalError_le_sharp_op u hInv lam hmn.le htau
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((ne_of_gt hmn) h))] at hop
  have hconv : ∀ A : Matrix (Fin N) (Fin N) 𝕜,
      (open scoped Matrix.Norms.L2Operator in ‖A‖) ≤ ‖A‖ := fun A ↦
    Matrix.opNorm_toEuclideanLin_le_frobenius_norm A
  have h1 : (open scoped Matrix.Norms.L2Operator in
      ‖Phi * Matrix.diagonal lam ^ (n - m) * PhiInv‖) ≤
      ‖Phi * Matrix.diagonal lam ^ (n - m)‖ * ‖PhiInv‖ :=
    (hconv _).trans (Matrix.frobenius_norm_mul _ _)
  have h2 :
      (∑ k ∈ Finset.Ico 1 (n - m),
        (open scoped Matrix.Norms.L2Operator in ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖)) ≤
        ((n - m - 1 : ℕ) : ℝ) * (M_frob * ‖PhiInv‖) := by
    calc ∑ k ∈ Finset.Ico 1 (n - m),
            (open scoped Matrix.Norms.L2Operator in ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖)
        ≤ ∑ _k ∈ Finset.Ico 1 (n - m), (M_frob * ‖PhiInv‖) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact (hconv _).trans ((Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (hMfrob k hk) (norm_nonneg _)))
      _ = ((n - m - 1 : ℕ) : ℝ) * (M_frob * ‖PhiInv‖) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have h3 :
      (open scoped Matrix.Norms.L2Operator in
        ‖Phi * Matrix.diagonal lam ^ (n - m) * PhiInv‖) *
          vecL2Norm (dmdGlobalError u Phi lam PhiInv m) ≤
        ‖Phi * Matrix.diagonal lam ^ (n - m)‖ * ‖PhiInv‖ *
          vecL2Norm (dmdGlobalError u Phi lam PhiInv m) :=
    mul_le_mul_of_nonneg_right h1 (vecL2Norm_nonneg _)
  have h4 :
      eps_m * (1 + ∑ k ∈ Finset.Ico 1 (n - m),
        (open scoped Matrix.Norms.L2Operator in ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖)) ≤
        eps_m * (1 + ((n - m - 1 : ℕ) : ℝ) * (M_frob * ‖PhiInv‖)) :=
    mul_le_mul_of_nonneg_left (add_le_add_right h2 1) heps_nn
  linarith

/-- **Asymptotic time-step order reduction from `(Δt)^q` local error to `(Δt)^{q-1}` global error**:
When `0 < dt`, the prediction horizon satisfies `((n - m : ℕ) : ℝ) * dt ≤ T`, the DMD propagator
norms `‖Φ * Λ^k * Φ⁻¹‖_2 ≤ M_op` are uniformly bounded for `1 ≤ k ≤ n - m`, the initial error
at `m` satisfies `‖e^m‖_2 ≤ C_0 * dt ^ (q - 1)`, and the local truncation errors satisfy
`‖τ^k‖_2 ≤ C_1 * dt ^ q` (`q ≥ 1`), the global error at `n > m` satisfies
`‖e^n‖_2 ≤ (M_op * C_0 + C_1 * (dt + T * M_op)) * dt ^ (q - 1)`. -/
theorem norm_dmdGlobalError_order_dt_pred (u : ℕ → Fin N → 𝕜)
    {Phi : Matrix (Fin N) (Fin r) 𝕜} {PhiInv : Matrix (Fin r) (Fin N) 𝕜}
    (hInv : PhiInv * Phi = 1) (lam : Fin r → 𝕜) {m n q : ℕ} (hmn : m < n) (hq : 1 ≤ q)
    {dt T M_op C_0 C_1 : ℝ} (hdt : 0 < dt) (hMop : 0 ≤ M_op) (hC1 : 0 ≤ C_1)
    (hHoriz : ((n - m : ℕ) : ℝ) * dt ≤ T)
    (hProp : ∀ k, 1 ≤ k → k ≤ n - m →
      (open scoped Matrix.Norms.L2Operator in ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖) ≤ M_op)
    (hem : vecL2Norm (dmdGlobalError u Phi lam PhiInv m) ≤ C_0 * dt ^ (q - 1))
    (htau : ∀ k, m < k → k ≤ n →
      vecL2Norm (dmdLocalTruncationError u Phi lam PhiInv k) ≤ C_1 * dt ^ q) :
    vecL2Norm (dmdGlobalError u Phi lam PhiInv n) ≤
      (M_op * C_0 + C_1 * (dt + T * M_op)) * dt ^ (q - 1) := by
  open scoped Matrix.Norms.L2Operator in
  have hop := norm_dmdGlobalError_le_sharp_op u hInv lam hmn.le htau
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((ne_of_gt hmn) h))] at hop
  have hhead_op : ‖Phi * Matrix.diagonal lam ^ (n - m) * PhiInv‖ ≤ M_op :=
    hProp (n - m) (by omega) le_rfl
  have hsum_op :
      ∑ k ∈ Finset.Ico 1 (n - m), ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖ ≤
        ((n - m - 1 : ℕ) : ℝ) * M_op := by
    calc ∑ k ∈ Finset.Ico 1 (n - m), ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖
        ≤ ∑ _k ∈ Finset.Ico 1 (n - m), M_op := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          simp only [Finset.mem_Ico] at hk
          exact hProp k hk.1 (by omega)
      _ = ((n - m - 1 : ℕ) : ℝ) * M_op := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hnm1_dt : ((n - m - 1 : ℕ) : ℝ) * dt ≤ T := by
    have hle : ((n - m - 1 : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact (mul_le_mul_of_nonneg_right hle hdt.le).trans hHoriz
  have hpow : dt ^ q = dt * dt ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  have hterm1 :
      ‖Phi * Matrix.diagonal lam ^ (n - m) * PhiInv‖ *
          vecL2Norm (dmdGlobalError u Phi lam PhiInv m) ≤
        M_op * (C_0 * dt ^ (q - 1)) :=
    mul_le_mul hhead_op hem (vecL2Norm_nonneg _) hMop
  have hterm2 :
      (C_1 * dt ^ q) *
          (1 + ∑ k ∈ Finset.Ico 1 (n - m), ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖) ≤
        C_1 * (dt + T * M_op) * dt ^ (q - 1) := by
    have h1 :
        1 + ∑ k ∈ Finset.Ico 1 (n - m), ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖ ≤
          1 + ((n - m - 1 : ℕ) : ℝ) * M_op := add_le_add_right hsum_op 1
    have h2 :
        (C_1 * dt ^ q) *
            (1 + ∑ k ∈ Finset.Ico 1 (n - m), ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖) ≤
          (C_1 * dt ^ q) * (1 + ((n - m - 1 : ℕ) : ℝ) * M_op) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 :
        (C_1 * dt ^ q) * (1 + ((n - m - 1 : ℕ) : ℝ) * M_op) =
          C_1 * (dt + (((n - m - 1 : ℕ) : ℝ) * dt) * M_op) * dt ^ (q - 1) := by
      rw [hpow]
      ring
    have h4 :
        C_1 * (dt + (((n - m - 1 : ℕ) : ℝ) * dt) * M_op) * dt ^ (q - 1) ≤
          C_1 * (dt + T * M_op) * dt ^ (q - 1) := by
      gcongr
    linarith
  linarith

/-- **Counterexample 1 to the unguarded Frobenius global bound (Eq. `(3.13)`)**:
With `N = r = 2`, `K = 0` (`A = 0`, `f = 0`, satisfying `SatisfiesRealSpectralRadiusLeOne K` and
`‖K‖_2 ≤ 1`), unit-column `Φ = [[1, 4/5], [0, 3/5]]`, `Λ = diag(1, -1)`, `u^0 = (0, 1)ᵀ`,
`m = 2`, `n = 3`: for all `k ≥ 2`, `u^{k-1} = 0` so `τ^k = 0` (making `ε_2 = 0` valid on
`k ≥ 2`), yet `‖e^3‖_2 = √73 / 3 > √50 / 3 = ‖Φ⁻¹‖_F * (‖e^2‖_2 + (3 - 2) * 0)`. -/
theorem theorem32_unit_col_zero_matrix_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Phi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 4 / 5], ![0, 3 / 5]]
    let PhiInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(4 / 3)], ![0, 5 / 3]]
    let lam : Fin 2 → ℝ := ![1, -1]
    let u : ℕ → Fin 2 → ℝ := linearHomTrajectory K ![0, 1]
    SatisfiesRealSpectralRadiusLeOne K ∧
      (∀ j : Fin 2, ∑ i : Fin 2, (Phi i j) ^ 2 = 1) ∧
      PhiInv * Phi = 1 ∧
      (∀ k, 2 ≤ k → dmdLocalTruncationError u Phi lam PhiInv k = 0) ∧
      vecL2Norm (dmdGlobalError u Phi lam PhiInv 3) >
        (open scoped Matrix.Norms.Frobenius in ‖PhiInv‖) *
          (vecL2Norm (dmdGlobalError u Phi lam PhiInv 2) + (3 - 2 : ℝ) * 0) := by
  intro K Phi PhiInv lam u
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    have hK0 : K.map (Complex.ofRealHom : ℝ →+* ℂ) = 0 := by ext i j; simp [K]
    rw [hK0, sub_zero] at hμ
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      by_contra hne
      exact hμ ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
    have hμ0 : μ = 0 := by
      simpa [Matrix.det_fin_two] using hdet
    rw [hμ0]; norm_num
  · intro j
    fin_cases j <;> simp [Phi, Fin.sum_univ_two]; norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Phi, PhiInv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · intro k hk
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 2 := ⟨k - 2, by omega⟩
    rw [show p + 2 = (p + 1) + 1 by omega, dmdLocalTruncationError_succ_eq]
    have hu1 : u (p + 1) = 0 := by
      simp [u, linearHomTrajectory_succ, K]
    have hu2 : u (p + 1 + 1) = 0 := by
      simp [u, linearHomTrajectory_succ, K]
    rw [hu1, hu2, Matrix.mulVec_zero, sub_zero]
  · have hu2 : u 2 = 0 := by simp [u, linearHomTrajectory_succ, K]
    have hu3 : u 3 = 0 := by simp [u, linearHomTrajectory_succ, K]
    have hb : PhiInv *ᵥ u 0 = ![-(4 / 3), 5 / 3] := by
      ext i
      fin_cases i <;>
        simp [PhiInv, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he2 : vecL2Norm (dmdGlobalError u Phi lam PhiInv 2) = 1 := by
      refine (sq_eq_sq₀ (vecL2Norm_nonneg _) zero_le_one).mp ?_
      have hd2 : Matrix.diagonal lam ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lam, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      have hpred2 : dmdPredict Phi lam PhiInv (u 0) 2 = ![0, 1] := by
        rw [dmdPredict_def, hd2, Matrix.mul_one, hb]
        ext i; fin_cases i <;>
          simp [Phi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      rw [vecL2Norm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [dmdGlobalError_def, hu2, hpred2]
    have he3_sq : vecL2Norm (dmdGlobalError u Phi lam PhiInv 3) ^ 2 = 73 / 9 := by
      have hd3 : Matrix.diagonal lam ^ 3 = Matrix.diagonal lam := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lam, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      have hpred3 : dmdPredict Phi lam PhiInv (u 0) 3 = ![-(8 / 3), -1] := by
        rw [dmdPredict_def, hd3, hb]
        ext i; fin_cases i <;>
          simp [Phi, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
      rw [vecL2Norm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [dmdGlobalError_def, hu3, hpred3]
      norm_num
    have hfrob_sq : (open scoped Matrix.Norms.Frobenius in ‖PhiInv‖) ^ 2 = 50 / 9 := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.rpow_two, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PhiInv,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [he2]
    nlinarith [vecL2Norm_nonneg (dmdGlobalError u Phi lam PhiInv 3),
      (open scoped Matrix.Norms.Frobenius in norm_nonneg PhiInv)]

/-- **Counterexample 2 to the unguarded Frobenius global bound (Eq. `(3.13)`)**:
With `N = r = 2`, symmetric contraction `K = (9/10) I_2` (`‖K‖_2 < 1`), `Φ = 2 I_2`,
`Φ⁻¹ = (1/2) I_2`, `Λ = I_2`, `u^0 = (1, 0)ᵀ`, `m = 1`, `n = 2`, the bound
`‖Φ⁻¹‖_F * (‖e^1‖_2 + (2 - 1) * ε_1)` with `ε_1 = ‖K - Φ Λ Φ⁻¹‖_F * ‖u^0‖_2` fails. -/
theorem theorem32_scaled_symmetric_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℝ := (9 / 10 : ℝ) • 1
    let Phi : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let PhiInv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let lam : Fin 2 → ℝ := ![1, 1]
    let u : ℕ → Fin 2 → ℝ := linearHomTrajectory K ![1, 0]
    let eps_1 : ℝ := (open scoped Matrix.Norms.Frobenius in
      ‖K - Phi * Matrix.diagonal lam * PhiInv‖) * vecL2Norm (u 0)
    SatisfiesRealSpectralRadiusLeOne K ∧
      (open scoped Matrix.Norms.L2Operator in ‖K‖ ≤ 1) ∧
      PhiInv * Phi = 1 ∧
      (∀ k, 1 ≤ k → vecL2Norm (dmdLocalTruncationError u Phi lam PhiInv k) ≤ eps_1) ∧
      vecL2Norm (dmdGlobalError u Phi lam PhiInv 2) >
        (open scoped Matrix.Norms.Frobenius in ‖PhiInv‖) *
          (vecL2Norm (dmdGlobalError u Phi lam PhiInv 1) + (2 - 1 : ℝ) * eps_1) := by
  intro K Phi PhiInv lam u eps_1
  have hK_norm : (open scoped Matrix.Norms.L2Operator in ‖K‖) = 9 / 10 := by
    open scoped Matrix.Norms.L2Operator in
    rw [show K = (9 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      Matrix.l2_opNorm_smul_one]
    norm_num
  have hPhiInv_frob : (open scoped Matrix.Norms.Frobenius in ‖PhiInv‖) = Real.sqrt 2 / 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [show PhiInv = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      Matrix.frobenius_norm_smul_one, Fintype.card_fin]
    norm_num
    ring
  have hK_diff :
      K - Phi * Matrix.diagonal lam * PhiInv = (-1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Phi, PhiInv, lam] <;> norm_num
  have heps1_eq : eps_1 = Real.sqrt 2 / 10 := by
    dsimp [eps_1]
    have hu0 : vecL2Norm (u 0) = 1 := by
      refine (sq_eq_sq₀ (vecL2Norm_nonneg _) zero_le_one).mp ?_
      rw [vecL2Norm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [u]
    have hnorm : (open scoped Matrix.Norms.Frobenius in ‖K - Phi * Matrix.diagonal lam * PhiInv‖) =
        Real.sqrt 2 / 10 := by
      open scoped Matrix.Norms.Frobenius in
      rw [hK_diff, Matrix.frobenius_norm_smul_one, Fintype.card_fin]
      norm_num
      ring
    rw [hu0, hnorm, mul_one]
  refine ⟨?_, hK_norm.le.trans (by norm_num), ?_, ?_, ?_⟩
  · intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        K.map (Complex.ofRealHom : ℝ →+* ℂ)).det = 0 := by
      by_contra hne
      exact hμ ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
    have hdet_eval : (μ - 9 / 10) * (μ - 9 / 10) = 0 := by
      simpa [K, Matrix.det_fin_two] using hdet
    have hμ_eq : μ = 9 / 10 := sub_eq_zero.mp (mul_self_eq_zero.mp hdet_eval)
    rw [hμ_eq]; norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Phi, PhiInv, Matrix.mul_apply, Fin.sum_univ_two]
  · intro k hk
    have hbound := norm_dmdLocalTruncationError_le_of_opNorm_le_one
      (hK_norm.le.trans (by norm_num)) Phi lam PhiInv ![1, 0] hk
    dsimp only [eps_1, u]
    rw [linearHomTrajectory_zero]
    exact hbound
  · have he1 : vecL2Norm (dmdGlobalError u Phi lam PhiInv 1) = 1 / 10 := by
      refine (sq_eq_sq₀ (vecL2Norm_nonneg _) (by norm_num)).mp ?_
      rw [vecL2Norm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [dmdGlobalError_def, u, linearHomTrajectory_succ, dmdPredict_def,
        K, Phi, PhiInv, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have he2 : vecL2Norm (dmdGlobalError u Phi lam PhiInv 2) = 19 / 100 := by
      refine (sq_eq_sq₀ (vecL2Norm_nonneg _) (by norm_num)).mp ?_
      rw [vecL2Norm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [dmdGlobalError_def, u, linearHomTrajectory_succ, dmdPredict_def,
        K, Phi, PhiInv, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two]
      norm_num
    rw [he1, he2, hPhiInv_frob, heps1_eq]
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith

/-- **Counterexample to proof step `(3.14)` when `r < N`**:
For `N = 2`, `r = 1`, `K = (1/2) I_2`, `Φ = [[1], [0]]`, `Φ⁻¹ = [[1, 0]]`, `Λ = [[1]]`,
`u^0 = (0, 1)ᵀ`, `m = 1`, `n = 2`, the `k = 0` term in
`Φ Λ^{n-m} Φ⁻¹ e^m + ∑_{k=0}^{n-m-1} Φ Λ^k Φ⁻¹ τ^{n-k}` applies `Φ Φ⁻¹` to `τ^2` and
vanishes, whereas `e^2 = (0, 1/4)ᵀ ≠ 0`. -/
theorem proof_eq315_rank_deficient_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Phi : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let PhiInv : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let lam : Fin 1 → ℝ := ![1]
    let u : ℕ → Fin 2 → ℝ := linearHomTrajectory K ![0, 1]
    PhiInv * Phi = 1 ∧
      dmdGlobalError u Phi lam PhiInv 2 ≠
        (Phi * Matrix.diagonal lam ^ (2 - 1) * PhiInv) *ᵥ dmdGlobalError u Phi lam PhiInv 1 +
          ∑ k ∈ Finset.range (2 - 1),
            (Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
              dmdLocalTruncationError u Phi lam PhiInv (2 - k) := by
  intro K Phi PhiInv lam u
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [Phi, PhiInv, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hPhiLam : Phi * Matrix.diagonal lam = Phi := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Phi, lam, Matrix.mul_apply]
    have hPP : Phi * Matrix.diagonal lam * PhiInv = Matrix.of ![![1, 0], ![0, 0]] := by
      rw [hPhiLam]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Phi, PhiInv, Matrix.mul_apply]
    have hPhiPhi : Phi * PhiInv = Matrix.of ![![1, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Phi, PhiInv, Matrix.mul_apply]
    have hpred0 : PhiInv *ᵥ u 0 = ![0] := by
      ext i; fin_cases i; simp [PhiInv, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he1 : dmdGlobalError u Phi lam PhiInv 1 = ![0, 1 / 2] := by
      have hp1 : dmdPredict Phi lam PhiInv (u 0) 1 = ![0, 0] := by
        rw [dmdPredict_def, hpred0]
        ext i; fin_cases i <;> simp [Phi, lam, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [dmdGlobalError_def, hp1]
      ext i; fin_cases i <;>
        simp [u, linearHomTrajectory_succ, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he2 : dmdGlobalError u Phi lam PhiInv 2 = ![0, 1 / 4] := by
      have hp2 : dmdPredict Phi lam PhiInv (u 0) 2 = ![0, 0] := by
        rw [dmdPredict_def, hpred0]
        ext i; fin_cases i <;> simp [Phi, lam, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [dmdGlobalError_def, hp2]
      ext i; fin_cases i <;>
        simp [u, linearHomTrajectory_succ, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have htau2 : dmdLocalTruncationError u Phi lam PhiInv 2 = ![0, 1 / 4] := by
      have hB : dmdBMatrix Phi lam PhiInv = Matrix.of ![![0, 0], ![0, -1]] := by
        rw [dmdBMatrix_def, hPP]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [dmdLocalTruncationError_def, hB]
      ext i; fin_cases i <;>
        simp [u, linearHomTrajectory_succ, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hsum :
        ∑ k ∈ Finset.range (2 - 1),
          (Phi * Matrix.diagonal lam ^ k * PhiInv) *ᵥ
            dmdLocalTruncationError u Phi lam PhiInv (2 - k) =
        (Phi * PhiInv) *ᵥ dmdLocalTruncationError u Phi lam PhiInv 2 := by
      simp
    have h1 := congr_fun h 1
    rw [he2, he1, hsum, htau2, pow_one, hPP, hPhiPhi] at h1
    simp at h1

end Theorem32

end Papers.arxiv_1905_01587
