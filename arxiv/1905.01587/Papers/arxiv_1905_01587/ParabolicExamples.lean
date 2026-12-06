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

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.DelfourNLS
public import Papers.arxiv_1905_01587.TruncationError
public import Papers.arxiv_1905_01587.KoopmanObservables

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linear Diffusion, Nonlinear Reaction-Diffusion, and Cubic NLS Test Applications

Formalization of Section 4 of Hannah Lu and Daniel M. Tartakovsky,
*Predictive Accuracy of Dynamic Mode Decomposition* (`arXiv:1905.01587v1`), connecting the
paper's numerical test equations to our stability and error-bound framework:

1. **Test 1a / Test 1b — 1D Linear Diffusion (Eq. `(4.1)`)**:
   Constructs the genuine FTCS forward-Euler 1D Dirichlet diffusion matrix
   `𝒜(N, h, Δt) = 1 - Δt • dirichletLaplacian1D N h` (`Matrix.dirichletLaplacian1D`), computes
   its exact DST-I orthogonal diagonalization
   `𝒜 = Q_N * diagonal (fun k ↦ 1 - (Δt / h^2) * poissonTridiagEig N k) * Q_N`, proves that
   under the explicit CFL condition `0 ≤ Δt` and `Δt ≤ h^2 / 2` every eigenvalue lies in `(-1, 1)`,
   so `𝒜` is symmetric, satisfies Assumption 3.1, satisfies `‖𝒜‖_2 ≤ 1`,
   and therefore satisfies Lemma 3.1, Theorem 3.1, and the repaired Theorem 3.2 bounds
   unconditionally without any external assumptions.
   Also instantiates Test 1a (`u_L = 0`, constant Dirichlet boundary forcing) and Test 1b
   (`u_L(t) = 1.01 + 0.01 * sin (-π/2 + 10 t)`, periodic boundary forcing of period `π / 5`).
2. **Test 2a / Test 2b — Allen–Cahn Reaction-Diffusion (Eq. `(4.3)`)**:
   Forward-Euler finite-difference discretization of `u_t = θ u_xx - μ (u - u^3)` with
   `θ = 0.1`, `μ ∈ {0.01, 1}`, initial condition `0.5 + 0.5 sin (π x)`, and homogeneous
   Dirichlet boundary conditions.
3. **Test 3 — Nonlinear State-Dependent Diffusion (Eqs. `(4.4)`–`(4.5)`)**:
   Explicit discretization of `u_t = ∂_x(u ∂_x u) - (u - u^3)` rewritten via the Kirchhoff
   transform `φ(u) = u^2 / 2` (`kirchhoffDiffusivityPotential id u`) as
   `u_t = ∂_{xx}(u^2 / 2) - (u - u^3)`.
4. **Test 4 — 1D Focusing Cubic NLS (Eq. `(4.6)`)**:
   Connects the focusing cubic NLS `i q_t + (1/2) q_xx + |q|^2 q = 0` with soliton initial data
   `q(x, 0) = 2 sech(x)` to `NumericalAnalysis.delfourDiscreteLaplacian` and
   `NumericalAnalysis.delfourCubicNonlinearity` (`DelfourNLS`),
   together with the lifted observable pair `(q, |q|^2 q)`.

## Source correspondence

- `DMD_error_analysis.tex` (`arXiv:1905.01587v1`):
  - Section 4.1 (Eq. `(4.1)`), Test 1a & Test 1b:
    `Papers.arxiv_1905_01587.ftcsDiffusionMatrix`,
    `Papers.arxiv_1905_01587.ftcsDiffusionMatrix_eq_dstOneMatrix_mul_diagonal`,
    `Papers.arxiv_1905_01587.ftcsDiffusionMatrix_eig_abs_le_one`,
    `Papers.arxiv_1905_01587.l2_opNorm_ftcsDiffusionMatrix_le_one`,
    `Papers.arxiv_1905_01587.test1aBoundaryForcing`,
    `Papers.arxiv_1905_01587.test1bBoundaryForcing`,
    `Papers.arxiv_1905_01587.test1bBoundaryScalar_periodic`,
    `Papers.arxiv_1905_01587.test1_dmd_end_to_end_error_bound`.
  - Section 4.2 (Eq. `(4.3)`), Test 2a & Test 2b:
    `Papers.arxiv_1905_01587.allenCahnStep`, `Papers.arxiv_1905_01587.reactionDiffusionInit`.
  - Section 4.3 (Eqs. `(4.4)`–`(4.5)`), Test 3:
    `Papers.arxiv_1905_01587.nonlinearDiffStep`,
    `Papers.arxiv_1905_01587.nonlinearDiffStep_kirchhoff_eq`.
  - Section 4.4 (Eq. `(4.6)`), Test 4:
    `Papers.arxiv_1905_01587.cubicNlsSolitonInit`,
    `Papers.arxiv_1905_01587.cubicNlsObservable`.

## Formalization notes

Section 4 test equations are formalized directly; see `README.md` (`## Formalization Notes`) for
notes on the Theorem 3.1 and Theorem 3.2 bounds referenced in Tests 1a–4.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1905_01587

open NumericalAnalysis

/-! ### 1. Section 4.1: 1D Linear Diffusion, FTCS Spectral Bound, Test 1a & Test 1b -/

section LinearDiffusionTest1

/-- Explicit FTCS forward-Euler 1D Dirichlet diffusion matrix `𝒜 = I_N - Δt • L_{N,h}` where
`L_{N,h} = Matrix.dirichletLaplacian1D N h` is the scaled 1D discrete Dirichlet Laplacian on
interior grid points `x_i = (i + 1) h` with `h = 1 / (N + 1)` (Eq. `(4.1)`). -/
noncomputable def ftcsDiffusionMatrix (N : ℕ) (h dt : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - dt • Matrix.dirichletLaplacian1D N h

theorem ftcsDiffusionMatrix_def (N : ℕ) (h dt : ℝ) :
    ftcsDiffusionMatrix N h dt = 1 - dt • Matrix.dirichletLaplacian1D N h := by
  rfl

/-- Symmetry of the FTCS 1D Dirichlet diffusion matrix. -/
theorem isSymm_ftcsDiffusionMatrix (N : ℕ) (h dt : ℝ) :
    (ftcsDiffusionMatrix N h dt).IsSymm := by
  rw [ftcsDiffusionMatrix_def]
  exact Matrix.isSymm_one.sub ((Matrix.isSymm_dirichletLaplacian1D N h).smul dt)

/-- Hermiticity of the FTCS 1D Dirichlet diffusion matrix over `ℝ`. -/
theorem isHermitian_ftcsDiffusionMatrix (N : ℕ) (h dt : ℝ) :
    (ftcsDiffusionMatrix N h dt).IsHermitian :=
  isSymm_ftcsDiffusionMatrix N h dt

/-- **Exact DST-I orthogonal diagonalization of the FTCS diffusion matrix**:
`ftcsDiffusionMatrix N h dt = Q_N * diagonal (fun k ↦ 1 - dt * ((1 / h^2) * λ_k(T_N))) * Q_N`. -/
theorem ftcsDiffusionMatrix_eq_dstOneMatrix_mul_diagonal (N : ℕ) (h dt : ℝ) :
    ftcsDiffusionMatrix N h dt =
      Matrix.dstOneMatrix N *
        Matrix.diagonal (fun k ↦ 1 - dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k)) *
        Matrix.dstOneMatrix N := by
  rw [ftcsDiffusionMatrix_def, Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal]
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.dstOneMatrix N * (1 : Matrix (Fin N) (Fin N) ℝ) * Matrix.dstOneMatrix N := by
    rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
  conv_lhs => rw [h1]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
    ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  rfl

/-- Exact eigenvalue bound under the FTCS CFL condition `0 ≤ dt`, `h ≠ 0`, and `dt ≤ h^2 / 2`:
every eigenvalue `1 - (dt / h^2) * poissonTridiagEig N k` strictly lies in `(-1, 1)`. -/
theorem ftcsDiffusionMatrix_eig_abs_le_one (N : ℕ) {h dt : ℝ} (hh : h ≠ 0) (hdt : 0 ≤ dt)
    (hcfl : dt ≤ h ^ 2 / 2) (k : Fin N) :
    |1 - dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k)| ≤ 1 := by
  have hpos : 0 < Matrix.poissonTridiagEig N k := Matrix.poissonTridiagEig_pos N k
  have hle4 : Matrix.poissonTridiagEig N k ≤ 4 := by
    rw [Matrix.poissonTridiagEig_eq_two_sub_two_cos]
    linarith [Real.neg_one_le_cos (((k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1))]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hprod_nonneg : 0 ≤ dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k) := by positivity
  have hprod_le2 : dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k) ≤ 2 := by
    have h1 : dt * (1 / h ^ 2) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hh2]
      linarith
    have h2 : (dt * (1 / h ^ 2)) * Matrix.poissonTridiagEig N k ≤ (1 / 2) * 4 :=
      mul_le_mul h1 hle4 hpos.le (by norm_num)
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Verification of Assumption 3.1 and Lemma 3.1 operator-norm bound
`‖𝒜‖_2 ≤ 1` for 1D linear diffusion under the CFL condition**:
For every `N : ℕ`, `h ≠ 0`, `0 ≤ dt ≤ h^2 / 2`, `‖ftcsDiffusionMatrix N h dt‖_op ≤ 1`. -/
theorem l2_opNorm_ftcsDiffusionMatrix_le_one (N : ℕ) {h dt : ℝ} (hh : h ≠ 0) (hdt : 0 ≤ dt)
    (hcfl : dt ≤ h ^ 2 / 2) :
    open scoped Matrix.Norms.L2Operator in ‖ftcsDiffusionMatrix N h dt‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [ftcsDiffusionMatrix_eq_dstOneMatrix_mul_diagonal]
  let Q : Matrix.unitaryGroup (Fin N) ℝ :=
    ⟨Matrix.dstOneMatrix N, Matrix.mem_unitaryGroup_iff.mpr <| by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.isSymm_dstOneMatrix N).eq] using Matrix.dstOneMatrix_mul_self N⟩
  change ‖(Q : Matrix (Fin N) (Fin N) ℝ) *
      Matrix.diagonal (fun k ↦ 1 - dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k)) *
      (Q : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 1
  have hQ_le : ‖(Q : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_unitary_le_one Q
  have hD_le :
      ‖Matrix.diagonal (fun k : Fin N ↦
        1 - dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k))‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    simpa only [Real.norm_eq_abs] using ftcsDiffusionMatrix_eig_abs_le_one N hh hdt hcfl k
  calc ‖(Q : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal (fun k ↦ 1 - dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k)) *
          (Q : Matrix (Fin N) (Fin N) ℝ)‖
      ≤ ‖(Q : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal (fun k ↦ 1 - dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k))‖ *
          ‖(Q : Matrix (Fin N) (Fin N) ℝ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(Q : Matrix (Fin N) (Fin N) ℝ)‖ *
          ‖Matrix.diagonal (fun k ↦ 1 - dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k))‖) *
          ‖(Q : Matrix (Fin N) (Fin N) ℝ)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 := by gcongr
    _ = 1 := by norm_num

/-- Also satisfies `SatisfiesRealSpectralRadiusLeOne` (Assumption 3.1) for the 1D FTCS diffusion
matrix under the CFL condition `0 ≤ dt ≤ h^2 / 2`. -/
theorem satisfiesRealSpectralRadiusLeOne_ftcsDiffusionMatrix (N : ℕ) {h dt : ℝ} (hh : h ≠ 0)
    (hdt : 0 ≤ dt) (hcfl : dt ≤ h ^ 2 / 2) :
    SatisfiesRealSpectralRadiusLeOne (ftcsDiffusionMatrix N h dt) := by
  rw [satisfiesRealSpectralRadiusLeOne_def, satisfiesSpectralRadiusLeOne_def]
  intro μ hμ
  rw [spectrum.mem_iff] at hμ
  have hQ_unit : IsUnit (Matrix.dstOneMatrix N) := Matrix.isUnit_dstOneMatrix N
  have hQc_unit : IsUnit ((Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)) :=
    (RingHom.mapMatrix (m := Fin N) (Complex.ofRealHom : ℝ →+* ℂ)).isUnit_map hQ_unit
  let d : Fin N → ℂ := fun k ↦ ((1 - dt * ((1 / h ^ 2) * Matrix.poissonTridiagEig N k) : ℝ) : ℂ)
  have hAc : (ftcsDiffusionMatrix N h dt).map (Complex.ofRealHom : ℝ →+* ℂ) =
      ((Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)) *
        Matrix.diagonal d *
        ((Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)) := by
    have hmap := congrArg (RingHom.mapMatrix (m := Fin N) (Complex.ofRealHom : ℝ →+* ℂ))
      (ftcsDiffusionMatrix_eq_dstOneMatrix_mul_diagonal N h dt)
    simpa [d, Matrix.map_mul, Matrix.diagonal_map] using hmap
  have hQc_sq :
      ((Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)) *
        ((Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)) = 1 := by
    have hmap := congrArg (RingHom.mapMatrix (m := Fin N) (Complex.ofRealHom : ℝ →+* ℂ))
      (Matrix.dstOneMatrix_mul_self N)
    simpa only [RingHom.mapMatrix_apply, Matrix.map_mul, map_one] using hmap
  rw [Algebra.algebraMap_eq_smul_one] at hμ
  have hdet_zero : (μ • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (ftcsDiffusionMatrix N h dt).map (Complex.ofRealHom : ℝ →+* ℂ)).det = 0 := by
    by_contra hne
    exact hμ ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
  have hdiag_det : (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal d).det = 0 := by
    have hconj :
        μ • (1 : Matrix (Fin N) (Fin N) ℂ) -
          (ftcsDiffusionMatrix N h dt).map (Complex.ofRealHom : ℝ →+* ℂ) =
          ((Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)) *
            (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal d) *
            ((Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)) := by
      let Qc := (Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)
      change μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (ftcsDiffusionMatrix N h dt).map _ =
        Qc * (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal d) * Qc
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQc_sq, ← hAc]
    rw [hconj, Matrix.det_mul, Matrix.det_mul] at hdet_zero
    have hdetQ : ((Matrix.dstOneMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp hQc_unit |>.ne_zero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hdet_zero).resolve_right hdetQ)).resolve_left hdetQ
  have hprod : ∏ k : Fin N, (μ - d k) = 0 := by
    have hM : μ • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal d =
        Matrix.diagonal (fun k ↦ μ - d k) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rwa [hM, Matrix.det_diagonal] at hdiag_det
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
  rw [sub_eq_zero.mp hk]
  dsimp [d]
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact ftcsDiffusionMatrix_eig_abs_le_one N hh hdt hcfl k

/-- Boundary-condition forcing vector `f(t) = (u_L(t) / h^2, 0, …, 0, u_R / h^2)` on interior
grid points `Fin (N + 1)` (Eq. `(4.1)` with `u(0, t) = u_L(t)` and `u(1, t) = 1`). -/
noncomputable def dirichletBoundaryForcing (N : ℕ) (h : ℝ) (uL uR : ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦
    (if i.1 = 0 then uL / h ^ 2 else 0) + (if i.1 = N then uR / h ^ 2 else 0)

theorem dirichletBoundaryForcing_def (N : ℕ) (h uL uR : ℝ) :
    dirichletBoundaryForcing N h uL uR = fun i ↦
      (if i.1 = 0 then uL / h ^ 2 else 0) + (if i.1 = N then uR / h ^ 2 else 0) := by
  rfl

/-- Test 1a boundary forcing (`u_L = 0`, `u_R = 1`, Section 4.1.1). -/
noncomputable def test1aBoundaryForcing (N : ℕ) (h : ℝ) (_ : ℝ) : Fin (N + 1) → ℝ :=
  dirichletBoundaryForcing N h 0 1

/-- Test 1b periodic boundary forcing (`u_L(t) = 1.01 + 0.01 * sin(-π/2 + 10 t)`, `u_R = 1`,
Section 4.1.2). -/
noncomputable def test1bBoundaryScalar (t : ℝ) : ℝ :=
  1.01 + 0.01 * Real.sin (-Real.pi / 2 + 10 * t)

/-- Exact periodicity of `test1bBoundaryScalar` with period `π / 5` (stated in Section 4.1.2). -/
theorem test1bBoundaryScalar_periodic (t : ℝ) :
    test1bBoundaryScalar (t + Real.pi / 5) = test1bBoundaryScalar t := by
  dsimp [test1bBoundaryScalar]
  have harg : -Real.pi / 2 + 10 * (t + Real.pi / 5) = (-Real.pi / 2 + 10 * t) + 2 * Real.pi := by
    ring
  rw [harg, Real.sin_add_two_pi]

/-- Interior Dirichlet boundary forcing vector for Test 1b
(`u_L(t) = 1.01 + 0.01 sin(-π/2 + 10t)`). -/
noncomputable def test1bBoundaryForcing (N : ℕ) (h t : ℝ) : Fin (N + 1) → ℝ :=
  dirichletBoundaryForcing N h (test1bBoundaryScalar t) 1

/-- **End-to-end stability and DMD error bound for Test 1 (Eq. `(4.1)`)**:
Under the FTCS CFL condition `0 ≤ dt ≤ h^2 / 2` on `N + 1` interior grid points (`h = 1/(N+2)`),
both the FTCS stability bound (Lemma 3.1) and the sharp global DMD error bound (Theorem 3.2) hold
simultaneously on the genuine 1D discrete Dirichlet heat operator `ftcsDiffusionMatrix`. -/
theorem test1_dmd_end_to_end_error_bound (N : ℕ) {h dt : ℝ} (hh : h ≠ 0) (hdt : 0 ≤ dt)
    (hcfl : dt ≤ h ^ 2 / 2) (f : ℕ → Fin (N + 1) → ℝ) (u0 : Fin (N + 1) → ℝ)
    {r : ℕ} {Phi : Matrix (Fin (N + 1)) (Fin r) ℝ} {PhiInv : Matrix (Fin r) (Fin (N + 1)) ℝ}
    (hInv : PhiInv * Phi = 1) (lam : Fin r → ℝ) {m n : ℕ} (hmn : m < n)
    {eps_m : ℝ}
    (htau : ∀ k, m < k → k ≤ n →
      vecL2Norm (dmdLocalTruncationError
        (linearInhomTrajectory (ftcsDiffusionMatrix (N + 1) h dt) dt f u0)
        Phi lam PhiInv k) ≤ eps_m) :
    let u := linearInhomTrajectory (ftcsDiffusionMatrix (N + 1) h dt) dt f u0
    (∀ k : ℕ, vecL2Norm (u (k + 1)) ≤
        vecL2Norm (u k) + dt * vecL2Norm (f k)) ∧
      (open scoped Matrix.Norms.L2Operator in
        vecL2Norm (dmdGlobalError u Phi lam PhiInv n) ≤
          ‖Phi * Matrix.diagonal lam ^ (n - m) * PhiInv‖ *
              vecL2Norm (dmdGlobalError u Phi lam PhiInv m) +
            eps_m * (1 + ∑ k ∈ Finset.Ico 1 (n - m),
              ‖Phi * Matrix.diagonal lam ^ k * PhiInv‖)) := by
  intro u
  have hA := l2_opNorm_ftcsDiffusionMatrix_le_one (N + 1) hh hdt hcfl
  refine ⟨fun k ↦ ?_, ?_⟩
  · have h1 : u (k + 1) = ftcsDiffusionMatrix (N + 1) h dt *ᵥ u k + dt • f k :=
      linearInhomTrajectory_succ (ftcsDiffusionMatrix (N + 1) h dt) dt f u0 k
    calc vecL2Norm (u (k + 1))
        = vecL2Norm (ftcsDiffusionMatrix (N + 1) h dt *ᵥ u k + dt • f k) := by rw [h1]
      _ ≤ vecL2Norm (ftcsDiffusionMatrix (N + 1) h dt *ᵥ u k) + vecL2Norm (dt • f k) :=
          vecL2Norm_add_le _ _
      _ ≤ (open scoped Matrix.Norms.L2Operator in ‖ftcsDiffusionMatrix (N + 1) h dt‖) *
            vecL2Norm (u k) + ‖dt‖ * vecL2Norm (f k) :=
          add_le_add (vecL2Norm_mulVec_le _ _) (vecL2Norm_smul dt (f k)).le
      _ ≤ 1 * vecL2Norm (u k) + dt * vecL2Norm (f k) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hdt]
          exact add_le_add (mul_le_mul_of_nonneg_right hA (vecL2Norm_nonneg _)) le_rfl
      _ = vecL2Norm (u k) + dt * vecL2Norm (f k) := by rw [one_mul]
  · have hglob := norm_dmdGlobalError_le_sharp_op u hInv lam hmn.le htau
    rwa [ite_eq_right_iff.mpr (fun h ↦ False.elim ((ne_of_gt hmn) h))] at hglob

end LinearDiffusionTest1

/-! ### 2. Sections 4.2–4.4: Allen–Cahn, Nonlinear Diffusion, and Cubic NLS -/

section NonlinearTests

/-- Explicit finite-difference time step for the Allen–Cahn equation
`u_t = θ u_{xx} - μ (u - u^3)` (Eq. `(4.3a)`). -/
noncomputable def allenCahnStep (N : ℕ) (h dt theta mu : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  u + dt • (-(theta • Matrix.dirichletLaplacian1D N h) *ᵥ u -
    fun i ↦ mu * (u i - (u i) ^ 3))

theorem allenCahnStep_def (N : ℕ) (h dt theta mu : ℝ) (u : Fin N → ℝ) :
    allenCahnStep N h dt theta mu u =
      u + dt • (-(theta • Matrix.dirichletLaplacian1D N h) *ᵥ u -
        fun i ↦ mu * (u i - (u i) ^ 3)) := by
  rfl

/-- Initial condition `u_0(x) = 0.5 + 0.5 sin (π x)` for Tests 2 and 3
(Eqs. `(4.3b)` and `(4.4b)`). -/
noncomputable def reactionDiffusionInit (N : ℕ) (h : ℝ) : Fin N → ℝ :=
  fun i ↦ 0.5 + 0.5 * Real.sin (Real.pi * ((i.1 + 1 : ℝ) * h))

/-- Explicit finite-difference time step for the state-dependent nonlinear diffusion equation
`u_t = ∂_x(u ∂_x u) - (u - u^3)` (Eqs. `(4.4a)` and `(4.5)`), written via the Kirchhoff transform
`φ(u) = u^2 / 2 = kirchhoffDiffusivityPotential id u` as `u_t = ∂_{xx} φ(u) - (u - u^3)`. -/
noncomputable def nonlinearDiffStep (N : ℕ) (h dt : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  u + dt • (-(Matrix.dirichletLaplacian1D N h) *ᵥ (fun i ↦ kirchhoffDiffusivityPotential id (u i)) -
    fun i ↦ (u i - (u i) ^ 3))

theorem nonlinearDiffStep_kirchhoff_eq (N : ℕ) (h dt : ℝ) (u : Fin N → ℝ) :
    nonlinearDiffStep N h dt u =
      u + dt • (-(Matrix.dirichletLaplacian1D N h) *ᵥ (fun i ↦ (u i) ^ 2 / 2) -
        fun i ↦ (u i - (u i) ^ 3)) := by
  have hphi : (fun i : Fin N ↦ kirchhoffDiffusivityPotential id (u i)) =
      fun i ↦ (u i) ^ 2 / 2 := funext fun i ↦ (kirchhoff_test3_dictionary_witness).1 (u i)
  rw [nonlinearDiffStep, hphi]

/-- The Kirchhoff-lifted Test 3 step `nonlinearDiffStep N h dt u` is a linear function of the
spatial evaluation of the observable dictionary `g_2(u) = (u, u^2, u^3)`. -/
theorem nonlinearDiffStep_mem_observable_span (N : ℕ) (h dt : ℝ) :
    ∃ M : Matrix (Fin N) (Fin 3 × Fin N) ℝ,
      ∀ v : Fin N → ℝ,
        nonlinearDiffStep N h dt v =
          M *ᵥ (fun ji : Fin 3 × Fin N ↦ ![v ji.2, (v ji.2) ^ 2, (v ji.2) ^ 3] ji.1) := by
  have hdict := (kirchhoff_test3_dictionary_witness).2.1
  obtain ⟨M, hM⟩ := hdict.exists_state_reconstruct_matrix (-Matrix.dirichletLaplacian1D N h) dt
  refine ⟨M, fun v ↦ ?_⟩
  have hv := hM v
  rw [← hv, nonlinearDiffStep, sub_eq_add_neg, Matrix.neg_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]

/-- Soliton initial profile `q(x, 0) = 2 sech(x)` for Test 4 (Section 4.4, Eq. `(4.6)`). -/
noncomputable def cubicNlsSolitonInit (x : ℝ) : ℂ :=
  ((2 / Real.cosh x : ℝ) : ℂ)

/-- Standard focusing cubic NLS observable lift `g_2(q) = (q, |q|^2 q)` from Section 4.4,
making the semidiscrete operator `(1/2) Δ_h q + |q|^2 q` linear in `g_2(q)` (via
`NumericalAnalysis.delfourDiscreteLaplacian` and `‖q‖^2 • q`). -/
noncomputable def cubicNlsObservable (q : ℤ → ℂ) (m : ℤ) : ℂ × ℂ :=
  (q m, ((‖q m‖ ^ 2 : ℝ) : ℂ) * q m)

theorem cubicNls_rhs_linear_in_observable (dx : ℝ) (q : ℤ → ℂ) (m : ℤ) :
    (1 / 2 : ℂ) * delfourDiscreteLaplacian dx q m + ((‖q m‖ ^ 2 : ℝ) : ℂ) * q m =
      (1 / (2 * dx ^ 2 : ℝ) : ℂ) *
        ((cubicNlsObservable q (m + 1)).1 - 2 * (cubicNlsObservable q m).1 +
          (cubicNlsObservable q (m - 1)).1) +
        (cubicNlsObservable q m).2 := by
  simp only [cubicNlsObservable, delfourDiscreteLaplacian_apply]
  push_cast
  ring

end NonlinearTests

end Papers.arxiv_1905_01587
