module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orikumhi Igbafe, Jeongwan Kang, Henk
   Wymeersch, Sunwoo Kim, "Location-aware Beam Alignment for mmWave Communications",
   arXiv:1907.02197 (v1), https://arxiv.org/abs/1907.02197. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# System Model, ULA Steering Codebooks, Channel Matrix, and Beamforming Rates

This module formalizes Section II (Signal and Channel Model, Codebook Structure) and the uplink
rate reciprocity from Section III.B.3 of Igbafe, Kang, Wymeersch, and Kim, "Location-aware Beam
Alignment for mmWave Communications" (`arXiv:1907.02197v1`).

## Main declarations

- `Papers.arxiv_1907_02197.steeringVec`: uniform linear array (ULA) half-wavelength steering
  vector `a(θ) ∈ EuclideanSpace ℂ (Fin N)` with unit Euclidean norm for `1 ≤ N`.
- `Papers.arxiv_1907_02197.codebookAngle`: discrete codebook pointing angle
  `arccos (1 - 2 * k / (N - 1))` for `2 ≤ N` and `k : Fin N`.
- `Papers.arxiv_1907_02197.codebook`: receive/transmit ULA beam codebook vectors
  `steeringVec N (codebookAngle N k)`.
- `Papers.arxiv_1907_02197.channelMatrix`: `M`-path downlink mmWave channel matrix
  `H ∈ Matrix (Fin N_r) (Fin N_t) ℂ`.
- `Papers.arxiv_1907_02197.receivedSignal`: downlink scalar measurement `y_{j,k}`.
- `Papers.arxiv_1907_02197.downlinkRate`, `Papers.arxiv_1907_02197.uplinkRate`,
  `Papers.arxiv_1907_02197.exhaustiveMaxRate`: Shannon-Hartley rate expressions and exhaustive
  codebook optimum.

## Source correspondence

- `mainSingleColumn.tex` (`arXiv:1907.02197v1`), Section II:
  - Eq. `(1)` (`mainSingleColumn.tex:706`): `receivedSignal`.
  - Eq. `(2)` (`eq:uplinkchannel`, `mainSingleColumn.tex:720`): `channelMatrix`.
  - Eqs. `(3)`–`(4)` (`eq:UE stering Vector`, `eq:BS stering Vector`,
    `mainSingleColumn.tex:730-731`): `steeringVec`, `norm_steeringVec`.
  - Eqs. `(5)`–`(8)` (`eq:codebookrx`, `eq:codebooktx`, `mainSingleColumn.tex:749-755`):
    `codebookAngle`, `codebook`, `cos_codebookAngle`, `codebookAngle_mem_Icc`,
    `codebookAngle_strictMono`.
  - Eqs. `(9)`–`(10)` (`eq:optimal beams`, `eq:rate`, `mainSingleColumn.tex:767-770`):
    `downlinkRate`, `exhaustiveMaxRate`, `downlinkRate_le_exhaustiveMaxRate`,
    `exists_eq_exhaustiveMaxRate`.
  - Eq. `(32)` (`eq:uplinkrate`, `mainSingleColumn.tex:1188`): `uplinkRate`,
    `uplinkRate_eq_downlinkRate`.

## Formalization notes

No discrepancies in Section II (for `2 ≤ N_t, N_r` and `0 < σ^2`, `0 ≤ E_s`). Note that
`codebook 0` and `codebook (N - 1)` evaluate to the same steering vector at endfire (`θ = 0` and
`θ = π`), which is a physical property of half-wavelength ULAs (`cos 0 = 1`, `cos π = -1`).
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_1907_02197

noncomputable section

/-- Uniform linear array (ULA) half-wavelength steering vector of length `N` at angle `θ`:
entry `k` equals `(√N)⁻¹ * exp (-I * π * k * cos θ)`. -/
def steeringVec (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦
    ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos θ : ℂ))

/-- Definitional formula for `steeringVec`. -/
lemma steeringVec_def (N : ℕ) (θ : ℝ) :
    steeringVec N θ = WithLp.toLp 2 fun k : Fin N ↦
      ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos θ : ℂ)) := by rfl

/-- Entrywise evaluation of `steeringVec`. -/
@[simp, grind =]
theorem steeringVec_apply (N : ℕ) (θ : ℝ) (k : Fin N) :
    (steeringVec N θ).ofLp k =
      ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos θ : ℂ)) := by rfl

/-- Each entry of `steeringVec N θ` has squared modulus `N⁻¹` when `1 ≤ N`. -/
theorem norm_sq_steeringVec_apply {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) (k : Fin N) :
    ‖(steeringVec N θ).ofLp k‖ ^ 2 = (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  rw [steeringVec_apply, norm_mul]
  have hexp :
      ‖Complex.exp (-Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos θ : ℂ))‖ = 1 := by
    have hre :
        (-Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos θ : ℂ)) =
          ((-(Real.pi * (k : ℝ) * Real.cos θ) : ℝ) * Complex.I) := by
      push_cast; ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]
  have hinv : ‖((Real.sqrt N : ℝ)⁻¹ : ℂ)‖ = (Real.sqrt N)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le)]
  rw [hinv, inv_pow, Real.sq_sqrt hNpos.le]

/-- Every steering vector has unit Euclidean norm for `1 ≤ N`. -/
@[simp]
theorem norm_steeringVec {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    ‖steeringVec N θ‖ = 1 := by
  have hsq : ‖steeringVec N θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [norm_sq_steeringVec_apply hN θ]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    exact mul_inv_cancel₀ hN0
  nlinarith [norm_nonneg (steeringVec N θ)]

/-- The inner product of a steering vector with itself equals `1` for `1 ≤ N`. -/
theorem star_steeringVec_dotProduct_self {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    star (steeringVec N θ).ofLp ⬝ᵥ (steeringVec N θ).ofLp = 1 := by
  have hinner : ⟪steeringVec N θ, steeringVec N θ⟫_ℂ =
      (steeringVec N θ).ofLp ⬝ᵥ star (steeringVec N θ).ofLp :=
    EuclideanSpace.inner_eq_star_dotProduct _ _
  have hcomm : star (steeringVec N θ).ofLp ⬝ᵥ (steeringVec N θ).ofLp =
      (steeringVec N θ).ofLp ⬝ᵥ star (steeringVec N θ).ofLp := by
    simp [dotProduct, mul_comm]
  rw [hcomm, ← hinner, inner_self_eq_norm_sq_to_K, norm_steeringVec hN θ]
  simp

/-- Discrete codebook grid angle `arccos (1 - 2 * k / (N - 1))` indexed by `k : Fin N`. -/
def codebookAngle (N : ℕ) (k : Fin N) : ℝ :=
  Real.arccos (1 - 2 * (k : ℝ) / ((N : ℝ) - 1))

/-- Definitional equality for `codebookAngle`. -/
lemma codebookAngle_def (N : ℕ) (k : Fin N) :
    codebookAngle N k = Real.arccos (1 - 2 * (k : ℝ) / ((N : ℝ) - 1)) := by rfl

private lemma gridArg_mem_Icc {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    (1 - 2 * (k : ℝ) / ((N : ℝ) - 1)) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk1 : (k : ℝ) ≤ (N : ℝ) - 1 := by
    have : (k : ℕ) + 1 ≤ N := k.isLt
    have h1 : ((k : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hden : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  constructor
  · have hdiv : 2 * (k : ℝ) / ((N : ℝ) - 1) ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
    linarith
  · rw [sub_le_self_iff]
    positivity

/-- Cosine of the `k`-th codebook angle equals `1 - 2 * k / (N - 1)` for `2 ≤ N`. -/
@[simp]
theorem cos_codebookAngle {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    Real.cos (codebookAngle N k) = 1 - 2 * (k : ℝ) / ((N : ℝ) - 1) := by
  have hmem := gridArg_mem_Icc hN k
  exact Real.cos_arccos hmem.1 hmem.2

/-- Every codebook angle lies in `[0, π]`. -/
theorem codebookAngle_mem_Icc (N : ℕ) (k : Fin N) :
    codebookAngle N k ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- The codebook grid angles are strictly increasing in the beam index `k` for `2 ≤ N`. -/
theorem codebookAngle_strictMono {N : ℕ} (hN : 2 ≤ N) :
    StrictMono (codebookAngle N) := by
  intro j k hjk
  have hden : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlt : 1 - 2 * (k : ℝ) / ((N : ℝ) - 1) < 1 - 2 * (j : ℝ) / ((N : ℝ) - 1) := by
    have hjk' : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    linarith [div_lt_div_of_pos_right (by linarith : 2 * (j : ℝ) < 2 * (k : ℝ)) hden]
  have hmem_k := gridArg_mem_Icc hN k
  have hmem_j := gridArg_mem_Icc hN j
  exact (Real.arccos_lt_arccos hmem_k.1 hlt hmem_j.2)

/-- ULA codebook vector at grid index `k : Fin N`. -/
def codebook (N : ℕ) (k : Fin N) : EuclideanSpace ℂ (Fin N) :=
  steeringVec N (codebookAngle N k)

/-- Definitional formula for `codebook`. -/
lemma codebook_def (N : ℕ) (k : Fin N) :
    codebook N k = steeringVec N (codebookAngle N k) := by rfl

/-- Entrywise evaluation of `codebook`. -/
@[simp]
theorem codebook_apply (N : ℕ) (k i : Fin N) :
    (codebook N k).ofLp i = (steeringVec N (codebookAngle N k)).ofLp i := by rfl

/-- Every codebook beam vector has unit norm when `1 ≤ N`. -/
@[simp]
theorem norm_codebook {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    ‖codebook N k‖ = 1 :=
  norm_steeringVec hN (codebookAngle N k)

/-- Squared norm difference between two unit vectors expands as `2 - 2 * Re (vᴴ a)`. -/
theorem norm_sq_sub_eq_of_norm_one {N : ℕ} {v a : EuclideanSpace ℂ (Fin N)}
    (hv : ‖v‖ = 1) (ha : ‖a‖ = 1) :
    ‖v - a‖ ^ 2 = 2 - 2 * (star v.ofLp ⬝ᵥ a.ofLp).re := by
  have hsub : ‖v - a‖ ^ 2 = ‖v‖ ^ 2 - 2 * (⟪v, a⟫_ℂ).re + ‖a‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) v a
  have hinner : (⟪v, a⟫_ℂ).re = (star v.ofLp ⬝ᵥ a.ofLp).re := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hcomm : a.ofLp ⬝ᵥ star v.ofLp = star v.ofLp ⬝ᵥ a.ofLp := by
      simp [dotProduct, mul_comm]
    rw [hcomm]
  rw [hsub, hv, ha, hinner]
  ring

/-- `M`-path downlink mmWave channel matrix
`H = √(N_t * N_r) ∑_m α_m a_r(θ_m) a_t(φ_m)ᴴ`. -/
def channelMatrix (N_t N_r M : ℕ) (α : Fin M → ℂ) (θ φ : Fin M → ℝ) :
    Matrix (Fin N_r) (Fin N_t) ℂ :=
  ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) •
    ∑ m : Fin M, α m •
      Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp (star (steeringVec N_t (φ m)).ofLp)

/-- Definitional formula for `channelMatrix`. -/
lemma channelMatrix_def (N_t N_r M : ℕ) (α : Fin M → ℂ) (θ φ : Fin M → ℝ) :
    channelMatrix N_t N_r M α θ φ =
      ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) •
        ∑ m : Fin M, α m •
          Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp (star (steeringVec N_t (φ m)).ofLp) := by
  rfl

/-- Entrywise evaluation of `channelMatrix`. -/
@[simp]
theorem channelMatrix_apply (N_t N_r M : ℕ) (α : Fin M → ℂ) (θ φ : Fin M → ℝ)
    (i : Fin N_r) (j : Fin N_t) :
    channelMatrix N_t N_r M α θ φ i j =
      ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ m : Fin M, α m * (steeringVec N_r (θ m)).ofLp i *
          star ((steeringVec N_t (φ m)).ofLp j) := by
  simp [channelMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Quadratic beamforming gain `uᴴ H v` decomposes cleanly over the `M` propagation paths. -/
theorem star_dotProduct_channelMatrix_mulVec (N_t N_r M : ℕ) (α : Fin M → ℂ)
    (θ φ : Fin M → ℝ) (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    star u.ofLp ⬝ᵥ (channelMatrix N_t N_r M α θ φ *ᵥ v.ofLp) =
      ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ m : Fin M, α m *
          (star u.ofLp ⬝ᵥ (steeringVec N_r (θ m)).ofLp) *
          (star (steeringVec N_t (φ m)).ofLp ⬝ᵥ v.ofLp) := by
  rw [channelMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp_rw [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hvmv :
      star u.ofLp ⬝ᵥ
          (Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp
            (star (steeringVec N_t (φ m)).ofLp) *ᵥ v.ofLp) =
        (star u.ofLp ⬝ᵥ (steeringVec N_r (θ m)).ofLp) *
          (star (steeringVec N_t (φ m)).ofLp ⬝ᵥ v.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hvmv, mul_assoc]

/-- Downlink scalar received measurement `y_{j,k} = u_jᴴ H v_k s + u_jᴴ n`. -/
def receivedSignal {N_t N_r : ℕ} (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t))
    (s : ℂ) (n : Fin N_r → ℂ) : ℂ :=
  (star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) * s + star u.ofLp ⬝ᵥ n

/-- Definitional formula for `receivedSignal`. -/
lemma receivedSignal_def {N_t N_r : ℕ} (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t))
    (s : ℂ) (n : Fin N_r → ℂ) :
    receivedSignal H u v s n = (star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) * s + star u.ofLp ⬝ᵥ n := by rfl

/-- Downlink achievable rate `R_d(u, v) = log₂ (1 + E_s ‖uᴴ H v‖² / σ²)`. -/
def downlinkRate {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) : ℝ :=
  Real.logb 2 (1 + E_s * ‖star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)‖ ^ 2 / σ_sq)

/-- Definitional formula for `downlinkRate`. -/
lemma downlinkRate_def {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    downlinkRate E_s σ_sq H u v =
      Real.logb 2 (1 + E_s * ‖star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)‖ ^ 2 / σ_sq) := by rfl

/-- Downlink rate is always nonnegative when `0 ≤ E_s` and `0 < σ_sq`. -/
theorem downlinkRate_nonneg {N_t N_r : ℕ} {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    0 ≤ downlinkRate E_s σ_sq H u v := by
  rw [downlinkRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hsnr : 0 ≤ E_s * ‖star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)‖ ^ 2 / σ_sq := by positivity
  linarith

/-- Downlink rate is strictly monotone in `‖uᴴ H v‖²` for `0 < E_s` and `0 < σ_sq`. -/
theorem downlinkRate_lt_downlinkRate_iff {N_t N_r : ℕ} {E_s σ_sq : ℝ}
    (hE : 0 < E_s) (hσ : 0 < σ_sq) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (u₁ u₂ : EuclideanSpace ℂ (Fin N_r)) (v₁ v₂ : EuclideanSpace ℂ (Fin N_t)) :
    downlinkRate E_s σ_sq H u₁ v₁ < downlinkRate E_s σ_sq H u₂ v₂ ↔
      ‖star u₁.ofLp ⬝ᵥ (H *ᵥ v₁.ofLp)‖ ^ 2 < ‖star u₂.ofLp ⬝ᵥ (H *ᵥ v₂.ofLp)‖ ^ 2 := by
  simp only [downlinkRate_def]
  have h1 : 0 < 1 + E_s * ‖star u₁.ofLp ⬝ᵥ (H *ᵥ v₁.ofLp)‖ ^ 2 / σ_sq := by positivity
  have h2 : 0 < 1 + E_s * ‖star u₂.ofLp ⬝ᵥ (H *ᵥ v₂.ofLp)‖ ^ 2 / σ_sq := by positivity
  rw [Real.logb_lt_logb_iff (by norm_num) h1 h2]
  constructor
  · intro h
    have hdiv : E_s * ‖star u₁.ofLp ⬝ᵥ (H *ᵥ v₁.ofLp)‖ ^ 2 / σ_sq <
        E_s * ‖star u₂.ofLp ⬝ᵥ (H *ᵥ v₂.ofLp)‖ ^ 2 / σ_sq := by linarith
    exact lt_of_mul_lt_mul_left ((div_lt_div_iff_of_pos_right hσ).mp hdiv) hE.le
  · intro h
    have hmul : E_s * ‖star u₁.ofLp ⬝ᵥ (H *ᵥ v₁.ofLp)‖ ^ 2 <
        E_s * ‖star u₂.ofLp ⬝ᵥ (H *ᵥ v₂.ofLp)‖ ^ 2 := mul_lt_mul_of_pos_left h hE
    linarith [(div_lt_div_iff_of_pos_right hσ).mpr hmul]

/-- Uplink rate `R_u(v, u) = log₂ (1 + E_s ‖vᵀ Hᵀ u*‖² / σ²)`. -/
def uplinkRate {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (v : EuclideanSpace ℂ (Fin N_t)) (u : EuclideanSpace ℂ (Fin N_r)) : ℝ :=
  Real.logb 2 (1 + E_s * ‖v.ofLp ⬝ᵥ (Hᵀ *ᵥ star u.ofLp)‖ ^ 2 / σ_sq)

/-- Definitional formula for `uplinkRate`. -/
lemma uplinkRate_def {N_t N_r : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (v : EuclideanSpace ℂ (Fin N_t)) (u : EuclideanSpace ℂ (Fin N_r)) :
    uplinkRate E_s σ_sq H v u =
      Real.logb 2 (1 + E_s * ‖v.ofLp ⬝ᵥ (Hᵀ *ᵥ star u.ofLp)‖ ^ 2 / σ_sq) := by rfl

/-- Uplink-downlink channel reciprocity: `R_u(v, u) = R_d(u, v)`. -/
theorem uplinkRate_eq_downlinkRate {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (v : EuclideanSpace ℂ (Fin N_t)) (u : EuclideanSpace ℂ (Fin N_r)) :
    uplinkRate E_s σ_sq H v u = downlinkRate E_s σ_sq H u v := by
  rw [uplinkRate_def, downlinkRate_def]
  have heq : v.ofLp ⬝ᵥ (Hᵀ *ᵥ star u.ofLp) = star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]

/-- Exhaustive codebook maximum rate `max_{(u, v) ∈ U × V} R_d(u, v)` for `1 ≤ N_t, N_r`. -/
def exhaustiveMaxRate {N_t N_r : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r) (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, hNr⟩, ⟨0, hNt⟩), Finset.mem_univ _⟩
    fun p : Fin N_r × Fin N_t ↦ downlinkRate E_s σ_sq H (codebook N_r p.1) (codebook N_t p.2)

/-- Every codebook beam pair attains at most `exhaustiveMaxRate`. -/
theorem downlinkRate_le_exhaustiveMaxRate {N_t N_r : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r)
    (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ) (j : Fin N_r) (k : Fin N_t) :
    downlinkRate E_s σ_sq H (codebook N_r j) (codebook N_t k) ≤
      exhaustiveMaxRate hNt hNr E_s σ_sq H :=
  Finset.le_sup'
    (fun p : Fin N_r × Fin N_t ↦ downlinkRate E_s σ_sq H (codebook N_r p.1) (codebook N_t p.2))
    (Finset.mem_univ (j, k))

/-- `exhaustiveMaxRate` is attained by some codebook pair `(j, k)`. -/
theorem exists_eq_exhaustiveMaxRate {N_t N_r : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r)
    (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ∃ p : Fin N_r × Fin N_t,
      downlinkRate E_s σ_sq H (codebook N_r p.1) (codebook N_t p.2) =
        exhaustiveMaxRate hNt hNr E_s σ_sq H := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup'
    ⟨(⟨0, hNr⟩, ⟨0, hNt⟩), Finset.mem_univ _⟩
    (fun p : Fin N_r × Fin N_t ↦
      downlinkRate E_s σ_sq H (codebook N_r p.1) (codebook N_t p.2))
  exact ⟨p, hp.symm⟩

end

end Papers.arxiv_1907_02197
