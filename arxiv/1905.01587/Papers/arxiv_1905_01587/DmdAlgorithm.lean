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

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Dynamic Mode Decomposition Algorithms (State Space and Observable Space)

Formalization of Section 2.1, Algorithm 1, Algorithm 2, and the rank-truncation rule (Eq. `(4.2)`)
of Hannah Lu and Daniel M. Tartakovsky, *Predictive Accuracy of Dynamic Mode Decomposition*
(`arXiv:1905.01587v1`).

## Main declarations

- `Papers.arxiv_1905_01587.snapshotMatrix` and `Papers.arxiv_1905_01587.shiftedSnapshotMatrix`:
  snapshot matrices $\mathbf{X} = [\mathbf{u}^0 \mid \cdots \mid \mathbf{u}^{m-1}]$ and
  $\mathbf{X}' = [\mathbf{u}^1 \mid \cdots \mid \mathbf{u}^m]$ (Eq. `(2.6)` / `(2.14)`).
- `Papers.arxiv_1905_01587.HasDmdFactorization` and `Papers.arxiv_1905_01587.dmdPredict`:
  genuine algebraic data of the DMD factorization (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `σ > 0`,
  `X * V = U * diagonal σ`, `Uᴴ * X = diagonal σ * Vᴴ` for exact or rank-truncated SVD,
  `K̃ = Uᴴ * X' * V * σ⁻¹`, `K̃ * W = W * diagonal lam`, `Φ = X' * V * σ⁻¹ * W`) and the
  iteration-free modal prediction
  $\mathbf{u}_{\mathrm{DMD}}^{n} = \Phi \Lambda^{n} \mathbf{b}$ with
  $\mathbf{b} = \Phi^{\dagger} \mathbf{u}^0$ (Eq. `(2.7)` / `(2.15)`), together with one-step
  recurrence $\mathbf{u}_{\mathrm{DMD}}^{n+1} = \Phi \Lambda \Phi^{\dagger}
  \mathbf{u}_{\mathrm{DMD}}^n$ (Eq. `(3.6)`), exact and rank-truncated Frobenius least-squares
  optimality, and exact modal eigenvector recovery when `X' = K * X`.
- `Papers.arxiv_1905_01587.dmdRankThreshold` and `Papers.arxiv_1905_01587.dmdTruncTol`:
  relative singular value threshold rule $r = \max\{i : \sigma_i > \varepsilon \sigma_1\}$
  (Eq. `(4.2)`) bridged to `Matrix.truncSvdTol` and `Matrix.truncatedSVD`.
- `Papers.arxiv_1905_01587.observableSnapshotMatrix`,
  `Papers.arxiv_1905_01587.shiftedObservableSnapshotMatrix`, and
  `Papers.arxiv_1905_01587.dmdPredictState`: observable-space DMD (Algorithm 2), applying
  Algorithm 1 to observable snapshot matrices $\mathbf{Y}, \mathbf{Y}'$ and mapping back via
  state recovery (Eq. `(2.16)`).
- Non-vacuity and sharpness witnesses: coupled rectangular `3 × 2` (`r = 2`) instantiation
  `Papers.arxiv_1905_01587.hasDmdFactorization_fin_two_witness`, rank-truncated `3 × 2` (`r = 1`)
  instantiation `Papers.arxiv_1905_01587.hasDmdFactorization_trunc_fin_two_witness`, exact `Fin 2`
  prediction `Papers.arxiv_1905_01587.dmd_fin_two_exact_witness`, and rank-`1` truncation witness
  `Papers.arxiv_1905_01587.dmd_rank_threshold_fin_two_witness`.

## Source correspondence

- `DMD_error_analysis.tex` (`arXiv:1905.01587v1`):
  - Eqs. `(2.4)`–`(2.6)`: `Papers.arxiv_1905_01587.linearInhomTrajectory`,
    `Papers.arxiv_1905_01587.linearHomTrajectory`, `Papers.arxiv_1905_01587.snapshotMatrix`,
    `Papers.arxiv_1905_01587.shiftedSnapshotMatrix`.
  - Algorithm 1 & Eq. `(2.7)`:
    `Papers.arxiv_1905_01587.HasDmdFactorization`, `Papers.arxiv_1905_01587.dmdReducedMatrix`,
    `Papers.arxiv_1905_01587.dmdModes`, `Papers.arxiv_1905_01587.dmdInitialAmplitude`,
    `Papers.arxiv_1905_01587.dmdPredict`,
    `Papers.arxiv_1905_01587.dmdPredict_succ_of_leftInverse`,
    `Papers.arxiv_1905_01587.frobenius_norm_dmdApproxOp_mul_sub_le`,
    `Papers.arxiv_1905_01587.frobenius_norm_dmdApproxOp_mul_sub_le_of_proj`,
    `Papers.arxiv_1905_01587.frobenius_norm_dmdReducedMatrix_mul_sub_le`,
    `Papers.arxiv_1905_01587.HasDmdFactorization.mul_modes_eq_of_invariant`,
    `Papers.arxiv_1905_01587.hasDmdFactorization_fin_two_witness`,
    `Papers.arxiv_1905_01587.hasDmdFactorization_trunc_fin_two_witness`.
  - Algorithm 2 & Eqs. `(2.14)`–`(2.16)`:
    `Papers.arxiv_1905_01587.observableSnapshotMatrix`,
    `Papers.arxiv_1905_01587.shiftedObservableSnapshotMatrix`,
    `Papers.arxiv_1905_01587.dmdPredictState`,
    `Papers.arxiv_1905_01587.dmdPredictState_eq_of_exact_linear`.
  - Eq. `(4.2)`: `Papers.arxiv_1905_01587.dmdRankThreshold`,
    `Papers.arxiv_1905_01587.dmdTruncTol`,
    `Papers.arxiv_1905_01587.dmdTruncTol_eq_truncatedSVD`.

## Formalization notes

Algorithms 1 and 2 write `V ∈ ℂ^{r × m}` in Step 1 where `V ∈ ℂ^{m × r}` (so `V^* ∈ ℂ^{r × m}`) is
required for `X ≈ U Σ V^*`, and Algorithm 2 (Steps 2 and 4) prints $\mathbf{X}'$ where the
observable-space shifted snapshot matrix $\mathbf{Y}'$ is intended. Lemma 3.2 is formalized via
one-step Frobenius snapshot residual minimization for both exact compact SVD
(`frobenius_norm_dmdApproxOp_mul_sub_le`) and rank-truncated SVD
(`frobenius_norm_dmdApproxOp_mul_sub_le_of_proj`,
`frobenius_norm_dmdApproxOp_mul_sub_le_truncApprox`,
`frobenius_norm_dmdReducedMatrix_mul_sub_le`). See `README.md` (`## Formalization Notes`) for
details.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_1905_01587

/-! ### 1. Discretized linear trajectories and snapshot matrices (Eqs. 2.4–2.6) -/

section Snapshots

section SnapshotDefs

variable {𝕜 : Type*} {N : ℕ}

/-- Snapshot matrix `X = [u^0 | u^1 | ... | u^{m-1}]` in `Matrix (Fin N) (Fin m) 𝕜`
(Eq. `(2.6)`). -/
def snapshotMatrix (u : ℕ → Fin N → 𝕜) (m : ℕ) : Matrix (Fin N) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ u j.1 i

theorem snapshotMatrix_def (u : ℕ → Fin N → 𝕜) (m : ℕ) :
    snapshotMatrix u m = Matrix.of fun i j ↦ u j.1 i := by
  rfl

@[simp, grind =]
theorem snapshotMatrix_apply (u : ℕ → Fin N → 𝕜) (m : ℕ) (i : Fin N) (j : Fin m) :
    snapshotMatrix u m i j = u j.1 i := by
  rfl

/-- Shifted snapshot matrix `X' = [u^1 | u^2 | ... | u^m]` in `Matrix (Fin N) (Fin m) 𝕜`
(Eq. `(2.6)`). -/
def shiftedSnapshotMatrix (u : ℕ → Fin N → 𝕜) (m : ℕ) : Matrix (Fin N) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ u (j.1 + 1) i

theorem shiftedSnapshotMatrix_def (u : ℕ → Fin N → 𝕜) (m : ℕ) :
    shiftedSnapshotMatrix u m = Matrix.of fun i j ↦ u (j.1 + 1) i := by
  rfl

@[simp, grind =]
theorem shiftedSnapshotMatrix_apply (u : ℕ → Fin N → 𝕜) (m : ℕ) (i : Fin N) (j : Fin m) :
    shiftedSnapshotMatrix u m i j = u (j.1 + 1) i := by
  rfl

end SnapshotDefs

variable {𝕜 : Type*} [Semiring 𝕜] {N : ℕ}

/-- Linear time-stepping trajectory `u^{n+1} = 𝒜 u^n + Δt f^*` (Eq. `(2.4)`). -/
def linearInhomTrajectory (A : Matrix (Fin N) (Fin N) 𝕜) (dt : 𝕜) (fStar : ℕ → Fin N → 𝕜)
    (u0 : Fin N → 𝕜) : ℕ → Fin N → 𝕜
  | 0 => u0
  | n + 1 => A *ᵥ linearInhomTrajectory A dt fStar u0 n + dt • fStar n

theorem linearInhomTrajectory_def (A : Matrix (Fin N) (Fin N) 𝕜) (dt : 𝕜)
    (fStar : ℕ → Fin N → 𝕜) (u0 : Fin N → 𝕜) :
    linearInhomTrajectory A dt fStar u0 = fun n ↦
      Nat.rec u0 (fun k uk ↦ A *ᵥ uk + dt • fStar k) n := by
  ext n k
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hfun : linearInhomTrajectory A dt fStar u0 n =
        Nat.rec (motive := fun _ ↦ Fin N → 𝕜) u0
          (fun k uk ↦ A *ᵥ uk + dt • fStar k) n := funext ih
    simp [linearInhomTrajectory, hfun]

@[simp, grind =]
theorem linearInhomTrajectory_zero (A : Matrix (Fin N) (Fin N) 𝕜) (dt : 𝕜)
    (fStar : ℕ → Fin N → 𝕜) (u0 : Fin N → 𝕜) :
    linearInhomTrajectory A dt fStar u0 0 = u0 := by
  rfl

@[simp, grind =]
theorem linearInhomTrajectory_succ (A : Matrix (Fin N) (Fin N) 𝕜) (dt : 𝕜)
    (fStar : ℕ → Fin N → 𝕜) (u0 : Fin N → 𝕜) (n : ℕ) :
    linearInhomTrajectory A dt fStar u0 (n + 1) =
      A *ᵥ linearInhomTrajectory A dt fStar u0 n + dt • fStar n := by
  rfl

/-- Homogeneous linear iteration `u^{n+1} = K u^n` (Eq. `(2.5)`). -/
def linearHomTrajectory (K : Matrix (Fin N) (Fin N) 𝕜) (u0 : Fin N → 𝕜) : ℕ → Fin N → 𝕜
  | 0 => u0
  | n + 1 => K *ᵥ linearHomTrajectory K u0 n

theorem linearHomTrajectory_def (K : Matrix (Fin N) (Fin N) 𝕜) (u0 : Fin N → 𝕜) :
    linearHomTrajectory K u0 = fun n ↦ (K ^ n) *ᵥ u0 := by
  ext n i
  induction n generalizing i with
  | zero => simp [linearHomTrajectory]
  | succ n ih =>
    have hfun : linearHomTrajectory K u0 n = (K ^ n) *ᵥ u0 := funext ih
    rw [linearHomTrajectory, hfun, Matrix.mulVec_mulVec, pow_succ']

@[simp, grind =]
theorem linearHomTrajectory_zero (K : Matrix (Fin N) (Fin N) 𝕜) (u0 : Fin N → 𝕜) :
    linearHomTrajectory K u0 0 = u0 := by
  rfl

@[simp, grind =]
theorem linearHomTrajectory_succ (K : Matrix (Fin N) (Fin N) 𝕜) (u0 : Fin N → 𝕜) (n : ℕ) :
    linearHomTrajectory K u0 (n + 1) = K *ᵥ linearHomTrajectory K u0 n := by
  rfl

/-- Explicit power formula `linearHomTrajectory K u0 n = (K ^ n) *ᵥ u0`. -/
theorem linearHomTrajectory_eq_pow (K : Matrix (Fin N) (Fin N) 𝕜) (u0 : Fin N → 𝕜) (n : ℕ) :
    linearHomTrajectory K u0 n = (K ^ n) *ᵥ u0 :=
  congrFun (linearHomTrajectory_def K u0) n

/-- When `u` follows `u^{n+1} = K u^n`, the shifted snapshot matrix satisfies `X' = K * X`. -/
theorem shiftedSnapshotMatrix_eq_mul_snapshotMatrix (K : Matrix (Fin N) (Fin N) 𝕜) (u0 : Fin N → 𝕜)
    (m : ℕ) :
    shiftedSnapshotMatrix (linearHomTrajectory K u0) m =
      K * snapshotMatrix (linearHomTrajectory K u0) m := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

end Snapshots

/-! ### 2. Algorithm 1: DMD factorization, modes, and iteration-free prediction -/

section AlgorithmOne

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Low-rank reduced operator `K̃ = Uᴴ * X' * V * (diagonal σ)⁻¹` in Algorithm 1, Step 2. -/
noncomputable def dmdReducedMatrix {N m r : ℕ}
    (U : Matrix (Fin N) (Fin r) 𝕜) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) 𝕜)
    (X' : Matrix (Fin N) (Fin m) 𝕜) : Matrix (Fin r) (Fin r) 𝕜 :=
  Uᴴ * X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜))

theorem dmdReducedMatrix_def {N m r : ℕ}
    (U : Matrix (Fin N) (Fin r) 𝕜) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) 𝕜)
    (X' : Matrix (Fin N) (Fin m) 𝕜) :
    dmdReducedMatrix U σ V X' =
      Uᴴ * X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) := by
  rfl

/-- Exact DMD mode matrix `Φ = X' * V * (diagonal σ)⁻¹ * W` in Algorithm 1, Step 4. -/
noncomputable def dmdModes {N m r : ℕ}
    (X' : Matrix (Fin N) (Fin m) 𝕜) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) 𝕜)
    (W : Matrix (Fin r) (Fin r) 𝕜) : Matrix (Fin N) (Fin r) 𝕜 :=
  X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * W

theorem dmdModes_def {N m r : ℕ}
    (X' : Matrix (Fin N) (Fin m) 𝕜) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) 𝕜)
    (W : Matrix (Fin r) (Fin r) 𝕜) :
    dmdModes X' σ V W =
      X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * W := by
  rfl

/-- Ambient DMD regression matrix `A_DMD = X' * V * (diagonal σ)⁻¹ * Uᴴ` on state space `𝕜^N`. -/
noncomputable def dmdApproxOp {N m r : ℕ}
    (U : Matrix (Fin N) (Fin r) 𝕜) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) 𝕜)
    (X' : Matrix (Fin N) (Fin m) 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * Uᴴ

theorem dmdApproxOp_def {N m r : ℕ}
    (U : Matrix (Fin N) (Fin r) 𝕜) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) 𝕜)
    (X' : Matrix (Fin N) (Fin m) 𝕜) :
    dmdApproxOp U σ V X' =
      X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * Uᴴ := by
  rfl

/-- Modal initial amplitude vector `b = Φ_inv *ᵥ u0` (Eq. `(2.7)`). -/
def dmdInitialAmplitude {N r : ℕ}
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (u0 : Fin N → 𝕜) : Fin r → 𝕜 :=
  PhiInv *ᵥ u0

theorem dmdInitialAmplitude_def {N r : ℕ}
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (u0 : Fin N → 𝕜) :
    dmdInitialAmplitude PhiInv u0 = PhiInv *ᵥ u0 := by
  rfl

/-- Analytic iteration-free DMD prediction `u_DMD^n = Φ * Λ^n * b` where `Λ = diagonal lam`
and `b = Φ_inv *ᵥ u0` (Eq. `(2.7)`). -/
def dmdPredict {N r : ℕ}
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (u0 : Fin N → 𝕜) (n : ℕ) : Fin N → 𝕜 :=
  (Phi * (Matrix.diagonal lam ^ n)) *ᵥ dmdInitialAmplitude PhiInv u0

theorem dmdPredict_def {N r : ℕ}
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (u0 : Fin N → 𝕜) (n : ℕ) :
    dmdPredict Phi lam PhiInv u0 n =
      (Phi * (Matrix.diagonal lam ^ n)) *ᵥ (PhiInv *ᵥ u0) := by
  rfl

@[simp, grind =]
theorem dmdPredict_zero {N r : ℕ}
    (Phi : Matrix (Fin N) (Fin r) 𝕜) (lam : Fin r → 𝕜)
    (PhiInv : Matrix (Fin r) (Fin N) 𝕜) (u0 : Fin N → 𝕜) :
    dmdPredict Phi lam PhiInv u0 0 = (Phi * PhiInv) *ᵥ u0 := by
  simp [dmdPredict_def, Matrix.mulVec_mulVec]

/-- Stepwise recurrence for `dmdPredict` whenever `PhiInv * Phi = 1`:
`u_DMD^{n+1} = (Φ * Λ * Φ_inv) *ᵥ u_DMD^n` (Eq. `(3.6)`). -/
theorem dmdPredict_succ_of_leftInverse {N r : ℕ}
    {Phi : Matrix (Fin N) (Fin r) 𝕜} {PhiInv : Matrix (Fin r) (Fin N) 𝕜}
    (hInv : PhiInv * Phi = 1) (lam : Fin r → 𝕜) (u0 : Fin N → 𝕜) (n : ℕ) :
    dmdPredict Phi lam PhiInv u0 (n + 1) =
      (Phi * Matrix.diagonal lam * PhiInv) *ᵥ dmdPredict Phi lam PhiInv u0 n := by
  rw [dmdPredict_def, dmdPredict_def, pow_succ', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  congr 1
  calc Phi * (Matrix.diagonal lam * Matrix.diagonal lam ^ n) * PhiInv
      = Phi * Matrix.diagonal lam * (1 : Matrix (Fin r) (Fin r) 𝕜) *
          Matrix.diagonal lam ^ n * PhiInv := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (Phi * Matrix.diagonal lam * PhiInv) * (Phi * Matrix.diagonal lam ^ n) * PhiInv := by
        rw [← hInv]; simp only [Matrix.mul_assoc]

/-- Difference-form recurrence `u_DMD^{n+1} = u_DMD^n + B *ᵥ u_DMD^n` with
`B = Φ * Λ * Φ_inv - 1` (Eq. `(3.6)`). -/
theorem dmdPredict_succ_eq_add_B_mulVec {N r : ℕ}
    {Phi : Matrix (Fin N) (Fin r) 𝕜} {PhiInv : Matrix (Fin r) (Fin N) 𝕜}
    (hInv : PhiInv * Phi = 1) (lam : Fin r → 𝕜) (u0 : Fin N → 𝕜) (n : ℕ) :
    let B : Matrix (Fin N) (Fin N) 𝕜 := Phi * Matrix.diagonal lam * PhiInv - 1
    dmdPredict Phi lam PhiInv u0 (n + 1) =
      dmdPredict Phi lam PhiInv u0 n + B *ᵥ dmdPredict Phi lam PhiInv u0 n := by
  dsimp only
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel,
    dmdPredict_succ_of_leftInverse hInv]

/-- Verification predicate for the state-space DMD factorization (Algorithm 1):
orthonormal SVD factors `U, V` (`Uᴴ * U = 1`, `Vᴴ * V = 1`), strictly positive singular values
`σ > 0`, exact or rank-truncated singular-triplet relation linking `X` to `(U, σ, V)`
(`X * V = U * diagonal σ` and `Uᴴ * X = diagonal σ * Vᴴ`, equivalently `(X - U Σ Vᴴ) * V = 0`
and `Uᴴ * (X - U Σ Vᴴ) = 0`), reduced operator `K̃ = dmdReducedMatrix U σ V X'`,
eigendecomposition `K̃ * W = W * diagonal lam`, and DMD modes `Phi = dmdModes X' σ V W`. -/
structure HasDmdFactorization {N m r : ℕ}
    (X X' : Matrix (Fin N) (Fin m) 𝕜)
    (U : Matrix (Fin N) (Fin r) 𝕜)
    (σ : Fin r → ℝ)
    (V : Matrix (Fin m) (Fin r) 𝕜)
    (W : Matrix (Fin r) (Fin r) 𝕜)
    (lam : Fin r → 𝕜)
    (Phi : Matrix (Fin N) (Fin r) 𝕜) : Prop where
  u_orthonormal : Uᴴ * U = 1
  v_orthonormal : Vᴴ * V = 1
  sigma_pos : ∀ k, 0 < σ k
  mul_v : X * V = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜))
  conjTranspose_u_mul : Uᴴ * X = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ
  eig_decomp : dmdReducedMatrix U σ V X' * W = W * Matrix.diagonal lam
  modes_eq : Phi = dmdModes X' σ V W

/-- Construct `HasDmdFactorization` from an exact compact SVD `X = U * diagonal σ * Vᴴ`. -/
theorem HasDmdFactorization.of_exact_svd {N m r : ℕ}
    {X X' : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    {W : Matrix (Fin r) (Fin r) 𝕜} {lam : Fin r → 𝕜} {Phi : Matrix (Fin N) (Fin r) 𝕜}
    (hX : X = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k)
    (heig : dmdReducedMatrix U σ V X' * W = W * Matrix.diagonal lam)
    (hPhi : Phi = dmdModes X' σ V W) :
    HasDmdFactorization X X' U σ V W lam Phi where
  u_orthonormal := hU
  v_orthonormal := hV
  sigma_pos := hσ
  mul_v := by rw [hX, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]
  conjTranspose_u_mul := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  eig_decomp := heig
  modes_eq := hPhi

/-- Construct `HasDmdFactorization` from a rank-truncated SVD decomposition
`X = U * diagonal σ * Vᴴ + R` whose discarded singular subspace `R` is biorthogonal to `(U, V)`
(`Uᴴ * R = 0` and `R * V = 0`). -/
theorem HasDmdFactorization.of_trunc_svd {N m r : ℕ}
    {X X' R : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    {W : Matrix (Fin r) (Fin r) 𝕜} {lam : Fin r → 𝕜} {Phi : Matrix (Fin N) (Fin r) 𝕜}
    (hX : X = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ + R)
    (hUR : Uᴴ * R = 0) (hRV : R * V = 0)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k)
    (heig : dmdReducedMatrix U σ V X' * W = W * Matrix.diagonal lam)
    (hPhi : Phi = dmdModes X' σ V W) :
    HasDmdFactorization X X' U σ V W lam Phi where
  u_orthonormal := hU
  v_orthonormal := hV
  sigma_pos := hσ
  mul_v := by
    rw [hX, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one, hRV, add_zero]
  conjTranspose_u_mul := by
    rw [hX, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, hUR,
      add_zero]
  eig_decomp := heig
  modes_eq := hPhi

/-- When `Uᴴ * U = 1`, `Vᴴ * V = 1`, `σ > 0`, and `X = U * diagonal σ * Vᴴ`, the Moore–Penrose
pseudoinverse of `X` equals `V * diagonal σ⁻¹ * Uᴴ`. -/
theorem pinv_eq_of_exact_svd {N m r : ℕ}
    {X : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    (hX : X = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k) :
    X.pinv = V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * Uᴴ := by
  have h1 := Matrix.truncSvdPinv_eq_of_svd hX hU hV (fun k ↦ (hσ k).le) 0
  have h2 := Matrix.truncSvdPinv_eq_pinv_of_nonpos X (le_refl (0 : ℝ))
  rw [h2] at h1
  rw [h1]
  congr 2
  congr 1
  ext k
  have hpos : 0 < σ k ∧ 0 ≤ σ k := ⟨hσ k, (hσ k).le⟩
  simp [hpos]

/-- Exact algebraic equivalence between `dmdApproxOp U σ V X'` and `X' * X.pinv` whenever
`X = U * diagonal σ * Vᴴ` with orthonormal factors and `σ > 0`. -/
theorem dmdApproxOp_eq_mul_pinv {N m r : ℕ}
    {X X' : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    (hX : X = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k) :
    dmdApproxOp U σ V X' = X' * X.pinv := by
  rw [dmdApproxOp_def, pinv_eq_of_exact_svd hX hU hV hσ]
  simp only [Matrix.mul_assoc]

/-- Exact algebraic equivalence between `dmdApproxOp U σ V X'` and `X' * X.truncSvdPinv tol`
whenever the truncated SVD `X.truncSvdTol tol` equals `U * diagonal σ * Vᴴ`. -/
theorem dmdApproxOp_eq_mul_truncSvdPinv {N m r : ℕ}
    {X X' : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    {tol : ℝ} (hTrunc : X.truncSvdTol tol = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k) :
    dmdApproxOp U σ V X' = X' * X.truncSvdPinv tol := by
  rw [Matrix.truncSvdPinv_eq_pinv_truncSvdTol, dmdApproxOp_eq_mul_pinv hTrunc hU hV hσ]

/-- **DMD projection identity on `U`**:
`Uᴴ * (dmdApproxOp U σ V X') * U = dmdReducedMatrix U σ V X'`. -/
theorem conj_dmdApproxOp_eq_dmdReducedMatrix {N m r : ℕ}
    {U : Matrix (Fin N) (Fin r) 𝕜} (hU : Uᴴ * U = 1)
    (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) 𝕜) (X' : Matrix (Fin N) (Fin m) 𝕜) :
    Uᴴ * dmdApproxOp U σ V X' * U = dmdReducedMatrix U σ V X' := by
  rw [dmdApproxOp_def, dmdReducedMatrix_def]
  simp only [Matrix.mul_assoc]
  rw [hU, Matrix.mul_one]

/-- **Projected eigen-relation for exact DMD modes**:
Unconditionally under `HasDmdFactorization`, `Uᴴ * Φ = W * diagonal lam`. -/
theorem HasDmdFactorization.conjTranspose_mul_modes {N m r : ℕ}
    {X X' : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    {W : Matrix (Fin r) (Fin r) 𝕜} {lam : Fin r → 𝕜} {Phi : Matrix (Fin N) (Fin r) 𝕜}
    (hD : HasDmdFactorization X X' U σ V W lam Phi) :
    Uᴴ * Phi = W * Matrix.diagonal lam := by
  rw [hD.modes_eq, dmdModes_def, ← hD.eig_decomp, dmdReducedMatrix_def]
  simp only [Matrix.mul_assoc]

/-- **Exact DMD eigenvector equation (`K * Φ = Φ * Λ`)** under `HasDmdFactorization`
when `X' = K * X` and `range(K * U) ⊆ range(U)` (`U * Uᴴ * K * U = K * U`):
the DMD modes satisfy `K * Φ = Φ * diagonal lam` (valid for both exact and rank-truncated
SVD factors in `HasDmdFactorization`). -/
theorem HasDmdFactorization.mul_modes_eq_of_invariant {N m r : ℕ}
    {K : Matrix (Fin N) (Fin N) 𝕜} {X X' : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    {W : Matrix (Fin r) (Fin r) 𝕜} {lam : Fin r → 𝕜} {Phi : Matrix (Fin N) (Fin r) 𝕜}
    (hD : HasDmdFactorization X X' U σ V W lam Phi)
    (hX' : X' = K * X)
    (hInv : U * Uᴴ * (K * U) = K * U) :
    K * Phi = Phi * Matrix.diagonal lam := by
  have hdiag_cancel :
      Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (σ i : 𝕜) ≠ 0 := by exact_mod_cast (hD.sigma_pos i).ne'
      simp [hne]
    · simp [hij]
  have hPhi : Phi = K * U * W := by
    rw [hD.modes_eq, dmdModes_def, hX']
    calc
      K * X * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * W
          = K * (X * V) * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * W := by
            simp only [Matrix.mul_assoc]
      _ = K * U * (Matrix.diagonal (fun k ↦ (σ k : 𝕜)) *
            Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜))) * W := by
          rw [hD.mul_v]; simp only [Matrix.mul_assoc]
      _ = K * U * W := by rw [hdiag_cancel, Matrix.mul_one]
  have hKtilde : dmdReducedMatrix U σ V X' = Uᴴ * K * U := by
    rw [dmdReducedMatrix_def, hX']
    calc
      Uᴴ * (K * X) * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜))
          = Uᴴ * K * (X * V) * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) := by
            simp only [Matrix.mul_assoc]
      _ = Uᴴ * K * U * (Matrix.diagonal (fun k ↦ (σ k : 𝕜)) *
            Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜))) := by
          rw [hD.mul_v]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * K * U := by rw [hdiag_cancel, Matrix.mul_one]
  calc
    K * Phi = K * (K * U * W) := by rw [hPhi]
    _ = K * (U * Uᴴ * (K * U)) * W := by rw [hInv]; simp only [Matrix.mul_assoc]
    _ = (K * U) * ((Uᴴ * K * U) * W) := by simp only [Matrix.mul_assoc]
    _ = (K * U) * (W * Matrix.diagonal lam) := by rw [← hKtilde, hD.eig_decomp]
    _ = Phi * Matrix.diagonal lam := by rw [hPhi]; simp only [Matrix.mul_assoc]

/-- Under `Uᴴ * X = diagonal σ * Vᴴ` and `Uᴴ * U = 1`, acting with `dmdApproxOp U σ V X'` on `X`
agrees with acting on the rank-`r` SVD approximation `U * diagonal σ * Vᴴ`. -/
theorem dmdApproxOp_mul_eq_trunc {N m r : ℕ}
    {X X' : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    (hUX : Uᴴ * X = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) :
    dmdApproxOp U σ V X' * X =
      dmdApproxOp U σ V X' * (U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) := by
  rw [dmdApproxOp_def]
  calc
    X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * Uᴴ * X
        = X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * (Uᴴ * X) := by
          simp only [Matrix.mul_assoc]
    _ = X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) *
          ((Uᴴ * U) * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) := by
        rw [hUX, hU, Matrix.one_mul]
    _ = X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : 𝕜)) * Uᴴ *
          (U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) := by
        simp only [Matrix.mul_assoc]

/-- **DMD least-squares optimality on snapshot columns (exact compact SVD)**:
For `X = U * diagonal σ * Vᴴ` with `Uᴴ * U = 1`, `Vᴴ * V = 1`, `σ > 0`, and `X'` arbitrary,
the DMD regression operator `A_DMD = X' * X.pinv = dmdApproxOp U σ V X'` minimizes the
Frobenius snapshot error `‖A * X - X'‖_F ≤ ‖B * X - X'‖_F` over all `B : Matrix (Fin N) (Fin N) 𝕜`.
-/
theorem frobenius_norm_dmdApproxOp_mul_sub_le {N m r : ℕ}
    (X X' : Matrix (Fin N) (Fin m) 𝕜)
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    (hX : X = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k)
    (B : Matrix (Fin N) (Fin N) 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖dmdApproxOp U σ V X' * X - X'‖ ≤ ‖B * X - X'‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hrow_sq (i : Fin N) :
      ∑ j : Fin m, ‖(dmdApproxOp U σ V X' * X - X') i j‖ ^ 2 ≤
        ∑ j : Fin m, ‖(B * X - X') i j‖ ^ 2 := by
    let b_i : EuclideanSpace 𝕜 (Fin m) :=
      (EuclideanSpace.equiv (Fin m) 𝕜).symm (fun j ↦ star (X' i j))
    let x_opt : EuclideanSpace 𝕜 (Fin N) := Xᴴ.pinv.toEuclideanLin b_i
    let x_B : EuclideanSpace 𝕜 (Fin N) :=
      (EuclideanSpace.equiv (Fin N) 𝕜).symm (fun k ↦ star (B i k))
    have hls := Matrix.isLeastSquaresSol_pinv Xᴴ b_i x_B
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hls 2
    have hnorm_opt :
        ‖Xᴴ.toEuclideanLin x_opt - b_i‖ ^ 2 =
          ∑ j : Fin m, ‖(dmdApproxOp U σ V X' * X - X') i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he :
          (Xᴴ.toEuclideanLin x_opt - b_i) j =
            star ((dmdApproxOp U σ V X' * X - X') i j) := by
        simp only [x_opt, b_i, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.sub_apply,
          Matrix.mulVec_mulVec, Matrix.sub_apply]
        rw [dmdApproxOp_eq_mul_pinv hX hU hV hσ, Matrix.pinv_conjTranspose]
        change (∑ l : Fin m, (Xᴴ * X.pinvᴴ) j l * star (X' i l)) - star (X' i j) =
          star ((∑ k : Fin N, (∑ l : Fin m, X' i l * X.pinv l k) * X k j) - X' i j)
        rw [star_sub]
        congr 1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [he, norm_star]
    have hnorm_B :
        ‖Xᴴ.toEuclideanLin x_B - b_i‖ ^ 2 =
          ∑ j : Fin m, ‖(B * X - X') i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : (Xᴴ.toEuclideanLin x_B - b_i) j = star ((B * X - X') i j) := by
        simp only [x_B, b_i, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.sub_apply,
          Matrix.sub_apply]
        change (∑ k : Fin N, Xᴴ j k * star (B i k)) - star (X' i j) =
          star ((∑ k : Fin N, B i k * X k j) - X' i j)
        rw [star_sub]
        congr 1
        simp only [Matrix.conjTranspose_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [he, norm_star]
    rwa [hnorm_opt, hnorm_B] at hsq
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hfrob_sq (M : Matrix (Fin N) (Fin m) 𝕜) :
      ‖M‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin m, ‖M i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  rw [hfrob_sq, hfrob_sq]
  exact Finset.sum_le_sum fun i _ ↦ hrow_sq i

/-- **DMD least-squares optimality on rank-truncated SVD (`r ≤ rank X`)**:
For any rank-`r` SVD factors `(U, σ, V)` satisfying `Uᴴ * X = diagonal σ * Vᴴ` (so `r < rank X`
is allowed), `dmdApproxOp U σ V X'` minimizes the Frobenius error against the rank-`r`
approximant `X_r = U * diagonal σ * Vᴴ` over all `B : Matrix (Fin N) (Fin N) 𝕜`, and satisfies
`‖dmdApproxOp U σ V X' * X - X'‖_F ≤ ‖B * X_r - X'‖_F`. -/
theorem frobenius_norm_dmdApproxOp_mul_sub_le_truncApprox {N m r : ℕ}
    (X X' : Matrix (Fin N) (Fin m) 𝕜)
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    (hUX : Uᴴ * X = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k)
    (B : Matrix (Fin N) (Fin N) 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖dmdApproxOp U σ V X' * X - X'‖ ≤
      ‖B * (U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) - X'‖ := by
  rw [dmdApproxOp_mul_eq_trunc hUX hU]
  exact frobenius_norm_dmdApproxOp_mul_sub_le
    (U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) X' rfl hU hV hσ B

/-- **Rank-truncated DMD optimality over POD-subspace operators (Lemma 3.2, `r ≤ rank X`)**:
Under `Uᴴ * X = diagonal σ * Vᴴ`, `Uᴴ * U = 1`, `Vᴴ * V = 1`, `σ > 0`, `dmdApproxOp U σ V X'`
minimizes the snapshot Frobenius residual `‖B * X - X'‖_F` over every operator
`B : Matrix (Fin N) (Fin N) 𝕜` factoring through the rank-`r` POD subspace (`B * (U * Uᴴ) = B`,
including every `B = U * K_tilde * Uᴴ`). -/
theorem frobenius_norm_dmdApproxOp_mul_sub_le_of_proj {N m r : ℕ}
    (X X' : Matrix (Fin N) (Fin m) 𝕜)
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    (hUX : Uᴴ * X = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k)
    {B : Matrix (Fin N) (Fin N) 𝕜} (hB : B * (U * Uᴴ) = B) :
    open scoped Matrix.Norms.Frobenius in
    ‖dmdApproxOp U σ V X' * X - X'‖ ≤ ‖B * X - X'‖ := by
  have hBX : B * X = B * (U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) := by
    calc
      B * X = B * (U * Uᴴ) * X := by rw [hB]
      _ = B * U * (Uᴴ * X) := by simp only [Matrix.mul_assoc]
      _ = B * (U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) := by
          rw [hUX]; simp only [Matrix.mul_assoc]
  rw [hBX]
  exact frobenius_norm_dmdApproxOp_mul_sub_le_truncApprox X X' hUX hU hV hσ B

/-- **Projected POD-coordinate Frobenius optimality (Lemma 3.2, `r ≤ rank X`)**:
Under `Uᴴ * X = diagonal σ * Vᴴ`, `Vᴴ * V = 1`, `σ > 0`, the reduced `r × r` DMD matrix
`K̃ = dmdReducedMatrix U σ V X'` minimizes `‖B_tilde * (Uᴴ * X) - Uᴴ * X'‖_F` over all
`B_tilde : Matrix (Fin r) (Fin r) 𝕜`. -/
theorem frobenius_norm_dmdReducedMatrix_mul_sub_le {N m r : ℕ}
    (X X' : Matrix (Fin N) (Fin m) 𝕜)
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    (hUX : Uᴴ * X = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 < σ k)
    (B_tilde : Matrix (Fin r) (Fin r) 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖dmdReducedMatrix U σ V X' * (Uᴴ * X) - Uᴴ * X'‖ ≤
      ‖B_tilde * (Uᴴ * X) - Uᴴ * X'‖ := by
  have hred :
      dmdReducedMatrix U σ V X' =
        dmdApproxOp (1 : Matrix (Fin r) (Fin r) 𝕜) σ V (Uᴴ * X') := by
    rw [dmdReducedMatrix_def, dmdApproxOp_def, Matrix.conjTranspose_one, Matrix.mul_one]
  have hUX1 :
      Uᴴ * X =
        (1 : Matrix (Fin r) (Fin r) 𝕜) * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ := by
    rw [Matrix.one_mul, hUX]
  rw [hred]
  exact frobenius_norm_dmdApproxOp_mul_sub_le (Uᴴ * X) (Uᴴ * X') hUX1
    (by simp) hV hσ B_tilde

/-- `HasDmdFactorization` corollary: POD-subspace Frobenius residual optimality (Lemma 3.2)
without re-supplying `(U, σ, V)` SVD hypotheses. -/
theorem HasDmdFactorization.frobenius_norm_dmdApproxOp_mul_sub_le_of_proj {N m r : ℕ}
    {X X' : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    {W : Matrix (Fin r) (Fin r) 𝕜} {lam : Fin r → 𝕜} {Phi : Matrix (Fin N) (Fin r) 𝕜}
    (hD : HasDmdFactorization X X' U σ V W lam Phi)
    {B : Matrix (Fin N) (Fin N) 𝕜} (hB : B * (U * Uᴴ) = B) :
    open scoped Matrix.Norms.Frobenius in
    ‖dmdApproxOp U σ V X' * X - X'‖ ≤ ‖B * X - X'‖ :=
  _root_.Papers.arxiv_1905_01587.frobenius_norm_dmdApproxOp_mul_sub_le_of_proj
    X X' hD.conjTranspose_u_mul hD.u_orthonormal hD.v_orthonormal hD.sigma_pos hB

/-- `HasDmdFactorization` corollary: reduced `r × r` POD-coordinate Frobenius residual optimality
(Lemma 3.2) for both exact and rank-truncated DMD factorizations. -/
theorem HasDmdFactorization.frobenius_norm_dmdReducedMatrix_mul_sub_le {N m r : ℕ}
    {X X' : Matrix (Fin N) (Fin m) 𝕜}
    {U : Matrix (Fin N) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) 𝕜}
    {W : Matrix (Fin r) (Fin r) 𝕜} {lam : Fin r → 𝕜} {Phi : Matrix (Fin N) (Fin r) 𝕜}
    (hD : HasDmdFactorization X X' U σ V W lam Phi)
    (B_tilde : Matrix (Fin r) (Fin r) 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖dmdReducedMatrix U σ V X' * (Uᴴ * X) - Uᴴ * X'‖ ≤
      ‖B_tilde * (Uᴴ * X) - Uᴴ * X'‖ :=
  _root_.Papers.arxiv_1905_01587.frobenius_norm_dmdReducedMatrix_mul_sub_le
    X X' hD.conjTranspose_u_mul hD.v_orthonormal hD.sigma_pos B_tilde

end AlgorithmOne

/-! ### 3. Singular-value rank truncation rule (Eq. 4.2) -/

section RankThreshold

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Relative singular-value rank count `|{k < min(N, m) : σ_k > ε * σ_0}|` corresponding to
`r = max {i : σ_i > ε σ_1}` (1-based) in Eq. `(4.2)`. -/
noncomputable def dmdRankThreshold {N m : ℕ} (X : Matrix (Fin N) (Fin m) 𝕜) (ε : ℝ) : ℕ :=
  (Finset.univ.filter (fun k : Fin (min N m) ↦
    ε * (Matrix.toEuclideanLin X).singularValues 0 <
      (Matrix.toEuclideanLin X).singularValues k.1)).card

theorem dmdRankThreshold_def {N m : ℕ} (X : Matrix (Fin N) (Fin m) 𝕜) (ε : ℝ) :
    dmdRankThreshold X ε =
      (Finset.univ.filter (fun k : Fin (min N m) ↦
        ε * (Matrix.toEuclideanLin X).singularValues 0 <
          (Matrix.toEuclideanLin X).singularValues k.1)).card := by
  rfl

/-- Tolerance cutoff `ε * σ_0(X)` associated with Eq. `(4.2)`. -/
noncomputable def dmdTruncTol {N m : ℕ} (X : Matrix (Fin N) (Fin m) 𝕜) (ε : ℝ) : ℝ :=
  ε * (Matrix.toEuclideanLin X).singularValues 0

theorem dmdTruncTol_def {N m : ℕ} (X : Matrix (Fin N) (Fin m) 𝕜) (ε : ℝ) :
    dmdTruncTol X ε = ε * (Matrix.toEuclideanLin X).singularValues 0 := by
  rfl

/-- When the singular values above `dmdRankThreshold X ε` satisfy a gap `tol ≤ σ_i` for
`i < r` and `σ_r < tol`, `Matrix.truncSvdTol X tol = Matrix.truncatedSVD X r`. -/
theorem dmdTruncTol_eq_truncatedSVD {N m : ℕ} (X : Matrix (Fin N) (Fin m) 𝕜)
    {ε tol : ℝ} (hlo : ∀ i : ℕ, i < dmdRankThreshold X ε →
      tol ≤ (Matrix.toEuclideanLin X).singularValues i)
    (hhi : (Matrix.toEuclideanLin X).singularValues (dmdRankThreshold X ε) < tol) :
    X.truncSvdTol tol = X.truncatedSVD (dmdRankThreshold X ε) :=
  Matrix.truncSvdTol_eq_truncatedSVD X hlo hhi

end RankThreshold

/-! ### 4. Algorithm 2: DMD on observable space (Eqs. 2.13–2.16) -/

section ObservableDmd

/-- Observable snapshot matrix `Y = [g(u^0) | ... | g(u^{m-1})]` (Eq. `(2.14)`). -/
def observableSnapshotMatrix {S 𝕜 : Type*} {p : ℕ} (g : S → Fin p → 𝕜) (u : ℕ → S) (m : ℕ) :
    Matrix (Fin p) (Fin m) 𝕜 :=
  snapshotMatrix (fun k ↦ g (u k)) m

theorem observableSnapshotMatrix_def {S 𝕜 : Type*} {p : ℕ} (g : S → Fin p → 𝕜) (u : ℕ → S)
    (m : ℕ) :
    observableSnapshotMatrix g u m = snapshotMatrix (fun k ↦ g (u k)) m := by
  rfl

@[simp, grind =]
theorem observableSnapshotMatrix_apply {S 𝕜 : Type*} {p : ℕ} (g : S → Fin p → 𝕜) (u : ℕ → S)
    (m : ℕ) (i : Fin p) (j : Fin m) :
    observableSnapshotMatrix g u m i j = g (u j.1) i := by
  rfl

/-- Shifted observable snapshot matrix `Y' = [g(u^1) | ... | g(u^m)]` (Eq. `(2.14)`). -/
def shiftedObservableSnapshotMatrix {S 𝕜 : Type*} {p : ℕ} (g : S → Fin p → 𝕜) (u : ℕ → S)
    (m : ℕ) : Matrix (Fin p) (Fin m) 𝕜 :=
  shiftedSnapshotMatrix (fun k ↦ g (u k)) m

theorem shiftedObservableSnapshotMatrix_def {S 𝕜 : Type*} {p : ℕ} (g : S → Fin p → 𝕜)
    (u : ℕ → S) (m : ℕ) :
    shiftedObservableSnapshotMatrix g u m = shiftedSnapshotMatrix (fun k ↦ g (u k)) m := by
  rfl

@[simp, grind =]
theorem shiftedObservableSnapshotMatrix_apply {S 𝕜 : Type*} {p : ℕ} (g : S → Fin p → 𝕜)
    (u : ℕ → S) (m : ℕ) (i : Fin p) (j : Fin m) :
    shiftedObservableSnapshotMatrix g u m i j = g (u (j.1 + 1)) i := by
  rfl

/-- Observable-space DMD prediction `y_DMD^n` (Eq. `(2.15)`) and lifted state recovery
`u_DMD^n = gInv y_DMD^n` (Eq. `(2.16)`). -/
def dmdPredictState {S 𝕜 : Type*} [RCLike 𝕜] {p r : ℕ} (gInv : (Fin p → 𝕜) → S)
    (Phi : Matrix (Fin p) (Fin r) 𝕜) (lam : Fin r → 𝕜) (PhiInv : Matrix (Fin r) (Fin p) 𝕜)
    (y0 : Fin p → 𝕜) (n : ℕ) : S :=
  gInv (dmdPredict Phi lam PhiInv y0 n)

theorem dmdPredictState_def {S 𝕜 : Type*} [RCLike 𝕜] {p r : ℕ} (gInv : (Fin p → 𝕜) → S)
    (Phi : Matrix (Fin p) (Fin r) 𝕜) (lam : Fin r → 𝕜) (PhiInv : Matrix (Fin r) (Fin p) 𝕜)
    (y0 : Fin p → 𝕜) (n : ℕ) :
    dmdPredictState gInv Phi lam PhiInv y0 n = gInv (dmdPredict Phi lam PhiInv y0 n) := by
  rfl

/-- Exact observable-trajectory recovery theorem for Algorithm 2 when `y^{n+1} = K y^n` and the
DMD matrices `(Phi, lam, PhiInv)` diagonalize `K` (`K = Phi * diagonal lam * PhiInv`)
with `u0` recovered by a left inverse `gInv ∘ g = id`. -/
theorem dmdPredictState_eq_of_exact_linear {S 𝕜 : Type*} [RCLike 𝕜] {p r : ℕ}
    {g : S → Fin p → 𝕜} {gInv : (Fin p → 𝕜) → S} (hg : ∀ x, gInv (g x) = x)
    {K : Matrix (Fin p) (Fin p) 𝕜} {u : ℕ → S} (hu : ∀ n, g (u (n + 1)) = K *ᵥ g (u n))
    {Phi : Matrix (Fin p) (Fin r) 𝕜} {PhiInv : Matrix (Fin r) (Fin p) 𝕜} {lam : Fin r → 𝕜}
    (hK : K = Phi * Matrix.diagonal lam * PhiInv)
    (hInv : PhiInv * Phi = 1) (h0 : (Phi * PhiInv) *ᵥ g (u 0) = g (u 0)) (n : ℕ) :
    dmdPredictState gInv Phi lam PhiInv (g (u 0)) n = u n := by
  have hpred : dmdPredict Phi lam PhiInv (g (u 0)) n = g (u n) := by
    induction n with
    | zero => simpa [dmdPredict_zero] using h0
    | succ n ih =>
      rw [dmdPredict_succ_of_leftInverse hInv, ih, ← hK, hu]
  rw [dmdPredictState_def, hpred, hg]

end ObservableDmd

/-! ### 5. Concrete Fin 2 non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `2 × 2` decaying DMD witness over `ℝ` (`m = 2`, `r = 2`):
for `K = diag(1/2, 1/3)` and `u^0 = (1, 1)`, Algorithm 1 with `Φ = K` and `Φ⁻¹ = K⁻¹`
reconstructs `u^n` identically for all `n : ℕ`. -/
theorem dmd_fin_two_exact_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    let u : ℕ → Fin 2 → ℝ := linearHomTrajectory K ![1, 1]
    ∀ n : ℕ, dmdPredict K ![1 / 2, 1 / 3] (Matrix.diagonal ![2, 3]) (u 0) n = u n := by
  intro K u n
  have hPhiInv : Matrix.diagonal (![2, 3] : Fin 2 → ℝ) * K = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  have hKPhiInv : K * Matrix.diagonal (![2, 3] : Fin 2 → ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  have hu0 : (K * Matrix.diagonal (![2, 3] : Fin 2 → ℝ)) *ᵥ u 0 = u 0 := by
    rw [hKPhiInv, Matrix.one_mulVec]
  induction n with
  | zero => simp [dmdPredict_zero, hu0]
  | succ n ih =>
    rw [dmdPredict_succ_of_leftInverse hPhiInv, ih]
    have hdiag_lam : Matrix.diagonal (![1 / 2, 1 / 3] : Fin 2 → ℝ) = K := rfl
    rw [hdiag_lam, Matrix.mul_assoc, hKPhiInv, Matrix.mul_one]; rfl

/-- Explicit non-degenerate `Fin 3 × Fin 2` (`N = 3`, `m = 2`, `r = 2`, rectangular `U`, orthogonal
rotation `V`, non-diagonal eigenvector matrix `W`, and coupled `K` with a non-trivial invariant
subspace) instantiation of `HasDmdFactorization`, together with `dmdApproxOp_eq_mul_pinv`,
`HasDmdFactorization.mul_modes_eq_of_invariant`, Frobenius optimality
`frobenius_norm_dmdApproxOp_mul_sub_le`, and exact `dmdPredict` trajectory reproduction. -/
theorem hasDmdFactorization_fin_two_witness :
    let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let σ : Fin 2 → ℝ := ![3, 2]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1 / 2, 1 / 4, 1], ![0, 1 / 3, 1], ![0, 0, 1 / 5]]
    let X : Matrix (Fin 3) (Fin 2) ℝ := U * Matrix.diagonal σ * Vᴴ
    let X' : Matrix (Fin 3) (Fin 2) ℝ := K * X
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![0, -2]]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    let Phi : Matrix (Fin 3) (Fin 2) ℝ := dmdModes X' σ V W
    let PhiInv : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 3, 0], ![0, -3 / 2, 0]]
    HasDmdFactorization X X' U σ V W lam Phi ∧
      dmdApproxOp U σ V X' = X' * X.pinv ∧
      K * Phi = Phi * Matrix.diagonal lam ∧
      (open scoped Matrix.Norms.Frobenius in ‖dmdApproxOp U σ V X' * X - X'‖ = 0) ∧
      PhiInv * Phi = 1 ∧
      ∀ n : ℕ, dmdPredict Phi lam PhiInv ![1, 1, 0] n = linearHomTrajectory K ![1, 1, 0] n := by
  intro U σ V K X X' W lam Phi PhiInv
  have hU : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : Vᴴ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hσ : ∀ k : Fin 2, 0 < σ k := fun k ↦ by fin_cases k <;> norm_num [σ]
  have hdiag_cancel :
      Matrix.diagonal (fun k ↦ (σ k : ℝ)) * (Vᴴ * V) *
        Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : ℝ)) = 1 := by
    rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ]
  have hXV : X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : ℝ)) = K * U := by
    calc X' * V * Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : ℝ))
        = K * U * (Matrix.diagonal (fun k ↦ (σ k : ℝ)) * (Vᴴ * V) *
            Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : ℝ))) := by
          simp only [X', X, Matrix.mul_assoc]
      _ = K * U := by rw [hdiag_cancel, Matrix.mul_one]
  have hKtilde : dmdReducedMatrix U σ V X' = Matrix.of ![![1 / 2, 1 / 4], ![0, 1 / 3]] := by
    rw [dmdReducedMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc X' V _]
    erw [hXV]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, K, Matrix.mul_apply, Fin.sum_univ_three]
  have heig : dmdReducedMatrix U σ V X' * W = W * Matrix.diagonal lam := by
    rw [hKtilde]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, lam, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hD : HasDmdFactorization X X' U σ V W lam Phi :=
    HasDmdFactorization.of_exact_svd rfl hU hV hσ heig rfl
  have hUUt : U * Uᴴ = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hInvSub : U * Uᴴ * (K * U) = K * U := by
    rw [hUUt]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, K, Matrix.mul_apply, Fin.sum_univ_three]
  have hPhi_eq : Phi = Matrix.of ![![1 / 2, 1], ![0, -(2 / 3)], ![0, 0]] := by
    rw [show Phi = dmdModes X' σ V W from rfl, dmdModes_def]
    erw [hXV]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, K, W, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPhiInv : PhiInv * Phi = 1 := by
    rw [hPhi_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PhiInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hKPhi_eq : Phi * Matrix.diagonal lam * PhiInv =
      Matrix.of ![![1 / 2, 1 / 4, 0], ![0, 1 / 3, 0], ![0, 0, 0]] := by
    rw [Matrix.mul_assoc, hPhi_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PhiInv, lam, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPhiInv_proj : Phi * PhiInv = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
    rw [hPhi_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PhiInv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨hD, dmdApproxOp_eq_mul_pinv rfl hU hV hσ,
      hD.mul_modes_eq_of_invariant rfl hInvSub, ?_, hPhiInv, fun n ↦ ?_⟩
  · open scoped Matrix.Norms.Frobenius in
    refine le_antisymm ?_ (norm_nonneg _)
    have hopt := frobenius_norm_dmdApproxOp_mul_sub_le X X' rfl hU hV hσ K
    change ‖dmdApproxOp U σ V X' * X - X'‖ ≤ ‖K * X - X'‖ at hopt
    simpa [X'] using hopt
  · have hthird : ∀ k : ℕ, linearHomTrajectory K ![1, 1, 0] k 2 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k hk =>
        rw [linearHomTrajectory_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hk2 : K 2 0 = 0 ∧ K 2 1 = 0 := by simp [K]
        rw [hk2.1, hk2.2, hk]
        norm_num
    induction n with
    | zero =>
      rw [dmdPredict_zero, hPhiInv_proj, linearHomTrajectory_zero]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | succ n ih =>
      rw [dmdPredict_succ_of_leftInverse hPhiInv, ih, hKPhi_eq, linearHomTrajectory_succ]
      ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, hthird n, K]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, hthird n, K]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, hthird n, K]
        norm_num

/-- Non-degenerate **rank-truncated** (`r = 1 < rank X = 2`) `Fin 3 × Fin 2` witness for
`HasDmdFactorization`, `HasDmdFactorization.mul_modes_eq_of_invariant`,
`dmdApproxOp_eq_mul_truncSvdPinv`, and rank-truncated Frobenius optimality
(`frobenius_norm_dmdApproxOp_mul_sub_le_of_proj` and
`frobenius_norm_dmdReducedMatrix_mul_sub_le`). -/
theorem hasDmdFactorization_trunc_fin_two_witness :
    let U : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
    let σ : Fin 1 → ℝ := ![3]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let R : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1], ![0, 0]]
    let X : Matrix (Fin 3) (Fin 2) ℝ := U * Matrix.diagonal σ * Vᴴ + R
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1 / 2, 0, 1], ![0, 1 / 3, 1], ![0, 0, 1 / 5]]
    let X' : Matrix (Fin 3) (Fin 2) ℝ := K * X
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := ![1 / 2]
    let Phi : Matrix (Fin 3) (Fin 1) ℝ := dmdModes X' σ V W
    HasDmdFactorization X X' U σ V W lam Phi ∧
      X ≠ U * Matrix.diagonal σ * Vᴴ ∧
      dmdApproxOp U σ V X' = X' * X.truncSvdPinv 2 ∧
      K * Phi = Phi * Matrix.diagonal lam ∧
      (∀ B : Matrix (Fin 3) (Fin 3) ℝ, B * (U * Uᴴ) = B →
        (open scoped Matrix.Norms.Frobenius in
          ‖dmdApproxOp U σ V X' * X - X'‖ ≤ ‖B * X - X'‖)) ∧
      (∀ B_tilde : Matrix (Fin 1) (Fin 1) ℝ,
        (open scoped Matrix.Norms.Frobenius in
          ‖dmdReducedMatrix U σ V X' * (Uᴴ * X) - Uᴴ * X'‖ ≤
            ‖B_tilde * (Uᴴ * X) - Uᴴ * X'‖)) := by
  intro U σ V R X K X' W lam Phi
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : Vᴴ * V = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ : ∀ k : Fin 1, 0 < σ k := fun k ↦ by fin_cases k; norm_num [σ]
  have hUR : Uᴴ * R = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [U, R, Matrix.mul_apply, Fin.sum_univ_three]
  have hRV : R * V = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hUV_eq : U * Matrix.diagonal σ * Vᴴ = Matrix.of ![![3, 0], ![0, 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, U, V, σ]
  have hX_eq : X = Matrix.of ![![3, 0], ![0, 1], ![0, 0]] := by
    dsimp only [X]
    rw [hUV_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  have hX'_eq : X' = Matrix.of ![![3 / 2, 0], ![0, 1 / 3], ![0, 0]] := by
    dsimp only [X']
    rw [hX_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hKtilde : dmdReducedMatrix U σ V X' = Matrix.of ![![1 / 2]] := by
    rw [dmdReducedMatrix_def, hX'_eq]
    ext i j; fin_cases i; fin_cases j
    simp [U, V, σ, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have heig : dmdReducedMatrix U σ V X' * W = W * Matrix.diagonal lam := by
    rw [hKtilde]
    ext i j; fin_cases i; fin_cases j
    simp [W, lam]
  have hD : HasDmdFactorization X X' U σ V W lam Phi :=
    HasDmdFactorization.of_trunc_svd rfl hUR hRV hU hV hσ heig rfl
  have hne : X ≠ U * Matrix.diagonal σ * Vᴴ := by
    intro heq
    have hR0 : R = 0 := by simpa [X] using heq
    have h11 : R 1 1 = (0 : ℝ) := by rw [hR0]; rfl
    norm_num [R] at h11
  have hTrunc : X.truncSvdTol 2 = U * Matrix.diagonal σ * Vᴴ := by
    let U2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let V2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hU2 : U2ᴴ * U2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U2, Matrix.mul_apply, Fin.sum_univ_three]
    have hV2 : V2ᴴ * V2 = 1 := by simp [V2]
    have hgen (σ2 : Fin 2 → ℝ) (hσeq : σ2 = ![3, 1])
        (hX2 : X = U2 * Matrix.diagonal σ2 * V2ᴴ) (hσ2 : ∀ k, 0 ≤ σ2 k) :
        X.truncSvdTol 2 = U2 * Matrix.diagonal (![3, 0] : Fin 2 → ℝ) * V2ᴴ := by
      rw [Matrix.truncSvdTol_eq_of_svd hX2 hU2 hV2 hσ2 2]
      refine congrArg (fun d ↦ U2 * Matrix.diagonal d * V2ᴴ) ?_
      ext k
      fin_cases k <;> norm_num [hσeq]
    have ht : X.truncSvdTol 2 = U2 * Matrix.diagonal (![3, 0] : Fin 2 → ℝ) * V2ᴴ := by
      refine hgen ![3, 1] rfl ?_ ?_
      · rw [hX_eq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U2, V2, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
      · intro k; fin_cases k <;> norm_num
    rw [ht, hUV_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U2, V2, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  have hUUt : U * Uᴴ = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply]
  have hInvSub : U * Uᴴ * (K * U) = K * U := by
    rw [hUUt]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, K, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨hD, hne, dmdApproxOp_eq_mul_truncSvdPinv hTrunc hU hV hσ,
    hD.mul_modes_eq_of_invariant rfl hInvSub,
    fun B hB ↦ hD.frobenius_norm_dmdApproxOp_mul_sub_le_of_proj hB,
    fun B_tilde ↦ hD.frobenius_norm_dmdReducedMatrix_mul_sub_le B_tilde⟩

/-- Sharpness witness for rank truncation (`r = 1 < N = 2`): truncating the rank-`2` snapshot
matrix `X = diag(2, 1)` at `ε = 3/4` drops the second singular mode (`σ₁ = 1 ≤ (3/4)*2 = 3/2`)
and yields `dmdRankThreshold = 1` with `truncSvdTol (3 / 2) = diag(2, 0)`. -/
theorem dmd_rank_threshold_fin_two_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    X.truncSvdTol (3 / 2) = Matrix.diagonal ![2, 0] ∧
      dmdRankThreshold X (3 / 4) = 1 := by
  intro X
  have hsv0 : (Matrix.toEuclideanLin X).singularValues 0 = 2 := by
    have hnorm : (open scoped Matrix.Norms.L2Operator in ‖X‖) =
        (Matrix.toEuclideanLin X).singularValues 0 :=
      Matrix.l2_opNorm_eq_singularValues_zero X
    have hdiag : (open scoped Matrix.Norms.L2Operator in ‖X‖) = 2 := by
      open scoped Matrix.Norms.L2Operator in
      rw [show X = Matrix.diagonal ![(2 : ℝ), 1] from rfl, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num
      · simpa using norm_le_pi_norm (![(2 : ℝ), 1]) 0
    linarith
  have hsv1_le : (Matrix.toEuclideanLin X).singularValues 1 ≤ 3 / 2 := by
    have hmem : (1 : ℝ) ∈ X.posSingularValueSet := by
      rw [Matrix.posSingularValueSet_diag_two_one_fin_two]
      simp
    obtain ⟨_, i, hi⟩ := hmem
    have hle1 : i ≤ 1 := by
      by_contra hgt
      have hi2 : 2 ≤ i := by omega
      have hz : (Matrix.toEuclideanLin X).singularValues i = 0 := by
        rw [(Matrix.toEuclideanLin X).singularValues_eq_zero_iff_le_finrank_range]
        exact (Submodule.finrank_le _).trans (by simp [finrank_euclideanSpace]; omega)
      linarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · exfalso; linarith
    · linarith
  refine ⟨Matrix.truncSvdTol_diag_two_one_fin_two_mid, ?_⟩
  rw [dmdRankThreshold_def, hsv0]
  let k0 : Fin (min 2 2) := ⟨0, by decide⟩
  have hset :
      Finset.filter (fun k : Fin (min 2 2) ↦ (3 / 4 : ℝ) * 2 <
        (Matrix.toEuclideanLin X).singularValues k.1) Finset.univ = {k0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases k with ⟨kv, hkv⟩
    have hkv2 : kv < 2 := Nat.lt_of_lt_of_le hkv (by decide)
    interval_cases kv
    · constructor
      · intro _; rfl
      · intro _; rw [hsv0]; norm_num
    · constructor
      · intro hk
        have hlt : (3 / 4 : ℝ) * 2 < (Matrix.toEuclideanLin X).singularValues 1 := hk
        linarith
      · intro h01
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h01
        omega
  rw [hset, Finset.card_singleton]

end Witnesses

end Papers.arxiv_1905_01587
