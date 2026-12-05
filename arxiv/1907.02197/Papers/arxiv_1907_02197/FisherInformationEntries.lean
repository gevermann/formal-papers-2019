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

public import Papers.arxiv_1907_02197.FisherInformation

/-!
# Kronecker-Trace Fisher Information Entries and Appendix B Discrepancies

Formalization of the Kronecker-trace Fisher information entry formulas `(48)`–`(53)`
(`eq:firstenteries`–`eq: entries`, `mainSingleColumn.tex:1448-1461`) and Appendix B
(`Proof of the entries`, `mainSingleColumn.tex:1811-2062`) of Igbafe, Kang, Wymeersch, and Kim,
"Location-aware Beam Alignment for mmWave Communications" (`arXiv:1907.02197v1`).

## Main declarations

- Exact `(α_m, α_m)` entry (`(53)`): `fisherEntry_alpha_alpha_eq` (at `scale = s`) and
  `fisherEntry_alpha_alpha_channel_eq` (with `√(N_t N_r)` channel factor from `(2)`).
- Repaired `(48)`–`(52)` Kronecker-trace FIM entries: `fisherEntry_phi_phi_eq`,
  `fisherEntry_phi_theta_eq`, `fisherEntry_phi_alpha_eq`, `fisherEntry_theta_theta_eq`, and
  `fisherEntry_theta_alpha_eq`.
- Literal printed `(48)`–`(52)` expressions (`paperEq48`–`paperEq52`) and unit-norm `3 × 1`
  counterexamples `paper_eq48_literal_false`–`paper_eq52_literal_false`.

## Source correspondence & formalization notes

- Compiled equations `(48)`–`(53)` (`mainSingleColumn.tex:1449-1460`):
  - `(48)`: `J(φ_m, φ_m)` (prints `ã_t ã_tᴴ` instead of `ã_t* ã_tᵀ`;
    `paper_eq48_literal_false`).
  - `(49)`: `J(φ_m, θ_m)` (swaps/drops conjugations and has non-square blocks when `N_t ≠ N_r`;
    `paper_eq49_literal_false`).
  - `(50)`: `J(φ_m, α_m)` (prints `a_t* ã_tᴴ` instead of `a_t* ã_tᵀ`; `paper_eq50_literal_false`).
  - `(51)`: `J(θ_m, θ_m)` (prints `ã_r* ã_rᵀ` instead of `ã_r ã_rᴴ`;
    `paper_eq51_literal_false`).
  - `(52)`: `J(θ_m, α_m)` (prints `a_r ã_rᵀ` instead of `a_r ã_rᴴ`; `paper_eq52_literal_false`).
  - `(53)`: `J(α_m, α_m)` (holds literally at `scale = s`; `fisherEntry_alpha_alpha_eq`).
- Appendix B secondary typos (`mainSingleColumn.tex:1811-2062`): `(72)` (`1844`) writes `ã_tᴴ` for
  `ã_tᵀ`; `(79)`–`(80)` (`1903, 1908`) misplace conjugation on `ã_r`; `(83)` (`1953`) omits `-` on
  `∂²L/(∂φ_m ∂α_m)`; `(92)` (`2028`) writes a stray factor `j` outside `Im{...}`. Both `(48)`–`(53)`
  and Appendix B normalize `m` without `√(N_t N_r)` from `(2)` (which multiplies the FIM by
  `N_t * N_r`, as shown in `fisherEntry_alpha_alpha_channel_eq`).
-/

public section

namespace Papers.arxiv_1907_02197

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix Topology

noncomputable section

private lemma kronSteering_eq_kronVec (N_t N_r : ℕ) (φ θ : ℝ) :
    kronSteering N_t N_r φ θ =
      kronVec (star (steeringVec N_t φ).ofLp) (steeringVec N_r θ).ofLp := by
  funext p; rw [kronSteering_apply, kronVec_apply, Pi.star_apply]

private lemma kronSteeringPhiDeriv_eq_kronVec (N_t N_r : ℕ) (φ θ : ℝ) :
    kronSteeringPhiDeriv N_t N_r φ θ =
      kronVec (star (steeringDerivVec N_t φ)) (steeringVec N_r θ).ofLp := by
  funext p; rw [kronSteeringPhiDeriv_apply, kronVec_apply, Pi.star_apply]

private lemma kronSteeringThetaDeriv_eq_kronVec (N_t N_r : ℕ) (φ θ : ℝ) :
    kronSteeringThetaDeriv N_t N_r φ θ =
      kronVec (star (steeringVec N_t φ).ofLp) (steeringDerivVec N_r θ) := by
  funext p; rw [kronSteeringThetaDeriv_apply, kronVec_apply, Pi.star_apply]

private lemma vecMulVec_kronVec_star {ι₁ ι₂ : Type*} (u₁ v₁ : ι₁ → ℂ) (u₂ v₂ : ι₂ → ℂ) :
    Matrix.vecMulVec (kronVec u₁ u₂) (star (kronVec v₁ v₂)) =
      Matrix.vecMulVec u₁ (star v₁) ⊗ₖ Matrix.vecMulVec u₂ (star v₂) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, kronVec_apply, Matrix.kroneckerMap_apply,
    star_mul']; ring

private lemma star_mulVec_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x y : n → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = ((Aᴴ * A) * Matrix.vecMulVec y (star x)).trace := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, quadForm_eq_trace_mul_vecMulVec]

private lemma star_smul_mulVec_kronVec_dotProduct {N_t N_r P Q : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (c₁ c₂ : ℂ) (u₁ u₂ : Fin N_t → ℂ) (v₁ v₂ : Fin N_r → ℂ) :
    star (c₁ • (measurementDesign U V *ᵥ kronVec u₁ v₁)) ⬝ᵥ
        (c₂ • (measurementDesign U V *ᵥ kronVec u₂ v₂)) =
      (star c₁ * c₂) * (((measurementDesign U V)ᴴ * measurementDesign U V) *
        (Matrix.vecMulVec u₂ (star u₁) ⊗ₖ Matrix.vecMulVec v₂ (star v₁))).trace := by
  rw [dotProduct_smul, smul_eq_mul, star_smul, smul_dotProduct, smul_eq_mul,
    star_mulVec_dotProduct_mulVec, vecMulVec_kronVec_star]; ring

private lemma ofReal_re_star_dotProduct_self {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    ((star x ⬝ᵥ x).re : ℂ) = star x ⬝ᵥ x := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, dotProduct, Complex.im_sum, Pi.star_apply, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact (Finset.sum_eq_zero fun i _ ↦ by ring).symm

private lemma star_mul_self_of_norm_sq {s : ℂ} {E_s : ℝ} (hs : ‖s‖ ^ 2 = E_s) :
    star s * s = (E_s : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]

/-- Repaired Kronecker-trace formula for the `(φ_m, φ_m)` Fisher information entry `(48)`. -/
theorem fisherEntry_phi_phi_eq {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (s : ℂ) {E_s : ℝ} (hs : ‖s‖ ^ 2 = E_s) (σ_sq : ℝ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    (((2 / σ_sq) * (star (obsMeanDerivPhi U V s φ θ α m) ⬝ᵥ
        obsMeanDerivPhi U V s φ θ α m).re : ℝ) : ℂ) =
      (((2 * (α m) ^ 2 * Real.pi ^ 2 * E_s / σ_sq : ℝ) : ℂ)) *
        (((measurementDesign U V)ᴴ * measurementDesign U V) *
          ((((Real.sin (φ m) ^ 2 : ℝ) : ℂ) •
              Matrix.vecMulVec (star (steeringDerivVec N_t (φ m)))
                (steeringDerivVec N_t (φ m))) ⊗ₖ
            Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp
              (star (steeringVec N_r (θ m)).ofLp))).trace := by
  rw [Complex.ofReal_mul, ofReal_re_star_dotProduct_self, obsMeanDerivPhi_def,
    kronSteeringPhiDeriv_eq_kronVec, star_smul_mulVec_kronVec_dotProduct]
  have hc : star (-s * (α m : ℂ) * Complex.I * Real.pi * Real.sin (φ m)) *
      (-s * (α m : ℂ) * Complex.I * Real.pi * Real.sin (φ m)) =
      (E_s : ℂ) * (α m : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 * (Real.sin (φ m) : ℂ) ^ 2 := by
    simp only [map_neg, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.star_def]
    calc _ = (star s * s) * (-(Complex.I ^ 2)) * (α m : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 *
          (Real.sin (φ m) : ℂ) ^ 2 := by ring
      _ = _ := by rw [star_mul_self_of_norm_sq hs, Complex.I_sq]; ring
  rw [hc, star_star, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  push_cast; ring

/-- Repaired Kronecker-trace formula for the `(φ_m, θ_m)` Fisher information entry `(49)`. -/
theorem fisherEntry_phi_theta_eq {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (s : ℂ) {E_s : ℝ} (hs : ‖s‖ ^ 2 = E_s) (σ_sq : ℝ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    (2 / σ_sq) * (star (obsMeanDerivPhi U V s φ θ α m) ⬝ᵥ
        obsMeanDerivTheta U V s φ θ α m).re =
      (-2 * (α m) ^ 2 * Real.pi ^ 2 * E_s / σ_sq) *
        (((measurementDesign U V)ᴴ * measurementDesign U V) *
          ((((Real.sin (φ m) : ℝ) : ℂ) • Matrix.vecMulVec (star (steeringVec N_t (φ m)).ofLp)
              (steeringDerivVec N_t (φ m))) ⊗ₖ
            (((Real.sin (θ m) : ℝ) : ℂ) • Matrix.vecMulVec (steeringDerivVec N_r (θ m))
              (star (steeringVec N_r (θ m)).ofLp)))).trace.re := by
  rw [obsMeanDerivPhi_def, obsMeanDerivTheta_def, kronSteeringPhiDeriv_eq_kronVec,
    kronSteeringThetaDeriv_eq_kronVec, star_smul_mulVec_kronVec_dotProduct]
  have hc : star (-s * (α m : ℂ) * Complex.I * Real.pi * Real.sin (φ m)) *
      (s * (α m : ℂ) * Complex.I * Real.pi * Real.sin (θ m)) =
      ((-(E_s * (α m) ^ 2 * Real.pi ^ 2) : ℝ) : ℂ) *
        ((Real.sin (φ m) : ℂ) * (Real.sin (θ m) : ℂ)) := by
    simp only [map_neg, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.star_def]
    calc _ = (star s * s) * (Complex.I ^ 2) * (α m : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 *
          ((Real.sin (φ m) : ℂ) * (Real.sin (θ m) : ℂ)) := by ring
      _ = _ := by rw [star_mul_self_of_norm_sq hs, Complex.I_sq]; push_cast; ring
  rw [hc, star_star, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  simp only [mul_assoc, Complex.re_ofReal_mul]; ring

/-- Repaired Kronecker-trace formula for the `(φ_m, α_m)` Fisher information entry `(50)`. -/
theorem fisherEntry_phi_alpha_eq {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (s : ℂ) {E_s : ℝ} (hs : ‖s‖ ^ 2 = E_s) (σ_sq : ℝ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    (2 / σ_sq) * (star (obsMeanDerivPhi U V s φ θ α m) ⬝ᵥ
        obsMeanDerivAlpha U V s φ θ m).re =
      (-2 * α m * Real.pi * E_s / σ_sq) *
        (((measurementDesign U V)ᴴ * measurementDesign U V) *
          ((((Real.sin (φ m) : ℝ) : ℂ) • Matrix.vecMulVec (star (steeringVec N_t (φ m)).ofLp)
              (steeringDerivVec N_t (φ m))) ⊗ₖ
            Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp
              (star (steeringVec N_r (θ m)).ofLp))).trace.im := by
  rw [obsMeanDerivPhi_def, obsMeanDerivAlpha_def, kronSteeringPhiDeriv_eq_kronVec,
    kronSteering_eq_kronVec, star_smul_mulVec_kronVec_dotProduct]
  have hc : star (-s * (α m : ℂ) * Complex.I * Real.pi * Real.sin (φ m)) * s =
      ((E_s * α m * Real.pi : ℝ) : ℂ) * (Complex.I * (Real.sin (φ m) : ℂ)) := by
    simp only [map_neg, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.star_def]
    calc _ = (star s * s) * (α m : ℂ) * (Real.pi : ℂ) * (Complex.I * (Real.sin (φ m) : ℂ)) :=
          by ring
      _ = _ := by rw [star_mul_self_of_norm_sq hs]; push_cast; ring
  rw [hc, star_star, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_assoc, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_sub, Complex.mul_im, add_zero]
  ring

/-- Repaired Kronecker-trace formula for the `(θ_m, θ_m)` Fisher information entry `(51)`. -/
theorem fisherEntry_theta_theta_eq {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (s : ℂ) {E_s : ℝ} (hs : ‖s‖ ^ 2 = E_s) (σ_sq : ℝ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    (((2 / σ_sq) * (star (obsMeanDerivTheta U V s φ θ α m) ⬝ᵥ
        obsMeanDerivTheta U V s φ θ α m).re : ℝ) : ℂ) =
      (((2 * (α m) ^ 2 * Real.pi ^ 2 * E_s / σ_sq : ℝ) : ℂ)) *
        (((measurementDesign U V)ᴴ * measurementDesign U V) *
          (Matrix.vecMulVec (star (steeringVec N_t (φ m)).ofLp) (steeringVec N_t (φ m)).ofLp ⊗ₖ
            (((Real.sin (θ m) ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (steeringDerivVec N_r (θ m))
              (star (steeringDerivVec N_r (θ m)))))).trace := by
  rw [Complex.ofReal_mul, ofReal_re_star_dotProduct_self, obsMeanDerivTheta_def,
    kronSteeringThetaDeriv_eq_kronVec, star_smul_mulVec_kronVec_dotProduct]
  have hc : star (s * (α m : ℂ) * Complex.I * Real.pi * Real.sin (θ m)) *
      (s * (α m : ℂ) * Complex.I * Real.pi * Real.sin (θ m)) =
      (E_s : ℂ) * (α m : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 * (Real.sin (θ m) : ℂ) ^ 2 := by
    simp only [map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.star_def]
    calc _ = (star s * s) * (-(Complex.I ^ 2)) * (α m : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 *
          (Real.sin (θ m) : ℂ) ^ 2 := by ring
      _ = _ := by rw [star_mul_self_of_norm_sq hs, Complex.I_sq]; ring
  rw [hc, star_star, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  push_cast; ring

/-- Repaired Kronecker-trace formula for the `(θ_m, α_m)` Fisher information entry `(52)`. -/
theorem fisherEntry_theta_alpha_eq {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (s : ℂ) {E_s : ℝ} (hs : ‖s‖ ^ 2 = E_s) (σ_sq : ℝ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    (2 / σ_sq) * (star (obsMeanDerivTheta U V s φ θ α m) ⬝ᵥ
        obsMeanDerivAlpha U V s φ θ m).re =
      (2 * α m * Real.pi * E_s / σ_sq) *
        (((measurementDesign U V)ᴴ * measurementDesign U V) *
          (Matrix.vecMulVec (star (steeringVec N_t (φ m)).ofLp) (steeringVec N_t (φ m)).ofLp ⊗ₖ
            (((Real.sin (θ m) : ℝ) : ℂ) • Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp
              (star (steeringDerivVec N_r (θ m)))))).trace.im := by
  rw [obsMeanDerivTheta_def, obsMeanDerivAlpha_def, kronSteeringThetaDeriv_eq_kronVec,
    kronSteering_eq_kronVec, star_smul_mulVec_kronVec_dotProduct]
  have hc : star (s * (α m : ℂ) * Complex.I * Real.pi * Real.sin (θ m)) * s =
      ((-(E_s * α m * Real.pi) : ℝ) : ℂ) * (Complex.I * (Real.sin (θ m) : ℂ)) := by
    simp only [map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.star_def]
    calc _ = -(star s * s * (α m : ℂ) * (Real.pi : ℂ)) * (Complex.I * (Real.sin (θ m) : ℂ)) :=
          by ring
      _ = _ := by rw [star_mul_self_of_norm_sq hs]; push_cast; ring
  rw [hc, star_star, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_assoc, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_sub, Complex.mul_im, add_zero]
  ring

/-- Kronecker-trace formula for the `(α_m, α_m)` FIM entry `(53)` when `scale = s` and
`‖s‖² = E_s`. -/
theorem fisherEntry_alpha_alpha_eq {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (s : ℂ) {E_s : ℝ} (hs : ‖s‖ ^ 2 = E_s) (σ_sq : ℝ) (φ θ : Fin M → ℝ) (m : Fin M) :
    (((2 / σ_sq) * (star (obsMeanDerivAlpha U V s φ θ m) ⬝ᵥ
        obsMeanDerivAlpha U V s φ θ m).re : ℝ) : ℂ) =
      (((2 * E_s / σ_sq : ℝ) : ℂ)) *
        (((measurementDesign U V)ᴴ * measurementDesign U V) *
          (Matrix.vecMulVec (star (steeringVec N_t (φ m)).ofLp) (steeringVec N_t (φ m)).ofLp ⊗ₖ
            Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp
              (star (steeringVec N_r (θ m)).ofLp))).trace := by
  rw [Complex.ofReal_mul, ofReal_re_star_dotProduct_self, obsMeanDerivAlpha_def,
    kronSteering_eq_kronVec, star_smul_mulVec_kronVec_dotProduct,
    star_mul_self_of_norm_sq hs, star_star]
  push_cast; ring

/-- Channel-scaled `(α_m, α_m)` FIM entry (`scale = s * √(N_t N_r)` from `(2)`) adding factor
`N_t * N_r`. -/
theorem fisherEntry_alpha_alpha_channel_eq {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (s : ℂ) {E_s : ℝ} (hs : ‖s‖ ^ 2 = E_s) (σ_sq : ℝ) (φ θ : Fin M → ℝ) (m : Fin M) :
    (((2 / σ_sq) *
        (star (obsMeanDerivAlpha U V (s * ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ)) φ θ m) ⬝ᵥ
          obsMeanDerivAlpha U V (s * ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ)) φ θ m).re
        : ℝ) : ℂ) =
      (((2 * E_s * ((N_t * N_r : ℕ) : ℝ) / σ_sq : ℝ) : ℂ)) *
        (((measurementDesign U V)ᴴ * measurementDesign U V) *
          (Matrix.vecMulVec (star (steeringVec N_t (φ m)).ofLp) (steeringVec N_t (φ m)).ofLp ⊗ₖ
            Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp
              (star (steeringVec N_r (θ m)).ofLp))).trace := by
  have hnorm : ‖s * ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ)‖ ^ 2 =
      E_s * ((N_t * N_r : ℕ) : ℝ) := by
    rw [norm_mul, mul_pow, hs, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    fisherEntry_alpha_alpha_eq U V (s * ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ))
      hnorm σ_sq φ θ m

/-- Unrepaired printed `(φ_m, φ_m)` Fisher information entry expression `(48)`. -/
def paperEq48 {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (E_s σ_sq α_m φ_m θ_m : ℝ) : ℂ :=
  (((2 * α_m ^ 2 * Real.pi ^ 2 * E_s / σ_sq : ℝ) : ℂ)) *
    (((measurementDesign U V)ᴴ * measurementDesign U V) *
      ((((Real.sin φ_m ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (steeringDerivVec N_t φ_m) (star (steeringDerivVec N_t φ_m))) ⊗ₖ
        Matrix.vecMulVec (steeringVec N_r θ_m).ofLp (star (steeringVec N_r θ_m).ofLp))).trace

/-- Unrepaired printed `(φ_m, θ_m)` Fisher information entry expression `(49)` when `N_t = N_r = N`.
-/
def paperEq49 {N P Q : ℕ} (U : Matrix (Fin N) (Fin P) ℂ)
    (V : Matrix (Fin N) (Fin Q) ℂ) (E_s σ_sq α_m φ_m θ_m : ℝ) : ℝ :=
  (-2 * α_m ^ 2 * Real.pi ^ 2 * E_s / σ_sq) *
    (((measurementDesign U V)ᴴ * measurementDesign U V) *
      ((((Real.sin φ_m : ℝ) : ℂ) •
          Matrix.vecMulVec (steeringDerivVec N φ_m) (steeringVec N θ_m).ofLp) ⊗ₖ
        (((Real.sin θ_m : ℝ) : ℂ) •
          Matrix.vecMulVec (steeringVec N φ_m).ofLp (steeringDerivVec N θ_m)))).trace.re

/-- Unrepaired printed `(φ_m, α_m)` Fisher information entry expression `(50)`. -/
def paperEq50 {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (E_s σ_sq α_m φ_m θ_m : ℝ) : ℝ :=
  (-2 * α_m * Real.pi * E_s / σ_sq) *
    (((measurementDesign U V)ᴴ * measurementDesign U V) *
      ((((Real.sin φ_m : ℝ) : ℂ) • Matrix.vecMulVec (star (steeringVec N_t φ_m).ofLp)
          (star (steeringDerivVec N_t φ_m))) ⊗ₖ
        Matrix.vecMulVec (steeringVec N_r θ_m).ofLp (star (steeringVec N_r θ_m).ofLp))).trace.im

/-- Unrepaired printed `(θ_m, θ_m)` Fisher information entry expression `(51)`. -/
def paperEq51 {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (E_s σ_sq α_m φ_m θ_m : ℝ) : ℂ :=
  (((2 * α_m ^ 2 * Real.pi ^ 2 * E_s / σ_sq : ℝ) : ℂ)) *
    (((measurementDesign U V)ᴴ * measurementDesign U V) *
      (Matrix.vecMulVec (star (steeringVec N_t φ_m).ofLp) (steeringVec N_t φ_m).ofLp ⊗ₖ
        (((Real.sin θ_m ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (star (steeringDerivVec N_r θ_m))
          (steeringDerivVec N_r θ_m)))).trace

/-- Unrepaired printed `(θ_m, α_m)` Fisher information entry expression `(52)`. -/
def paperEq52 {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (E_s σ_sq α_m φ_m θ_m : ℝ) : ℝ :=
  (2 * α_m * Real.pi * E_s / σ_sq) *
    (((measurementDesign U V)ᴴ * measurementDesign U V) *
      (Matrix.vecMulVec (star (steeringVec N_t φ_m).ofLp) (steeringVec N_t φ_m).ofLp ⊗ₖ
        (((Real.sin θ_m : ℝ) : ℂ) •
          Matrix.vecMulVec (steeringVec N_r θ_m).ofLp (steeringDerivVec N_r θ_m)))).trace.im

private lemma trace_rankOne_kron {N : ℕ} (U V : Matrix (Fin N) (Fin 1) ℂ)
    (x₁ y₁ x₂ y₂ : Fin N → ℂ) :
    (((measurementDesign U V)ᴴ * measurementDesign U V) *
        (Matrix.vecMulVec x₁ y₁ ⊗ₖ Matrix.vecMulVec x₂ y₂)).trace =
      (∑ j : Fin N, V j 0 * x₁ j) * (∑ j : Fin N, star (V j 0) * y₁ j) *
      (∑ i : Fin N, star (U i 0) * x₂ i) * (∑ i : Fin N, U i 0 * y₂ i) := by
  have hvec : Matrix.vecMulVec x₁ y₁ ⊗ₖ Matrix.vecMulVec x₂ y₂ =
      Matrix.vecMulVec (kronVec x₁ x₂) (star (kronVec (star y₁) (star y₂))) := by
    rw [vecMulVec_kronVec_star, star_star, star_star]
  rw [hvec, ← star_mulVec_dotProduct_mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_one, Fin.sum_univ_one, Pi.star_apply]
  have hL : (measurementDesign U V *ᵥ kronVec (star y₁) (star y₂)) (0, 0) =
      (∑ j : Fin N, V j 0 * star (y₁ j)) * (∑ i : Fin N, star (U i 0) * star (y₂ i)) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, measurementDesign_apply,
      kronVec_apply, Pi.star_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hR : (measurementDesign U V *ᵥ kronVec x₁ x₂) (0, 0) =
      (∑ j : Fin N, V j 0 * x₁ j) * (∑ i : Fin N, star (U i 0) * x₂ i) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, measurementDesign_apply,
      kronVec_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hL, hR, star_mul', star_sum, star_sum]
  simp only [star_mul', star_star]; ring

private def vec3 (a b c : ℂ) : Fin 3 → ℂ
  | 0 => a | 1 => b | 2 => c

private lemma star_inv_sqrt (r : ℝ) :
    star ((Real.sqrt r : ℝ)⁻¹ : ℂ) = ((Real.sqrt r : ℝ)⁻¹ : ℂ) := by
  rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]

private lemma steeringVec_three_pi3 :
    (steeringVec 3 (Real.pi / 3)).ofLp =
      ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • vec3 1 (-Complex.I) (-1) := by
  funext k
  have hexp1 : Complex.exp (-Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; simp
  fin_cases k
  · simp [steeringVec_apply, vec3]
  · simp only [steeringVec_apply, Real.cos_pi_div_three, Nat.cast_one, Nat.cast_ofNat, mul_one,
      Pi.smul_apply, smul_eq_mul, vec3]; rw [hexp1]
  · simp only [steeringVec_apply, Real.cos_pi_div_three, Nat.cast_ofNat, Pi.smul_apply,
      smul_eq_mul, vec3]
    rw [show -Complex.I * (Real.pi : ℂ) * 2 * ((1 / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg_pi_mul_I]

private lemma steeringDerivVec_three_pi3 :
    steeringDerivVec 3 (Real.pi / 3) =
      ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • vec3 0 (-Complex.I) (-2) := by
  funext k
  have hexp1 : Complex.exp (-Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; simp
  fin_cases k
  · simp [steeringDerivVec_apply, vec3]
  · simp only [steeringDerivVec_apply, Real.cos_pi_div_three, Nat.cast_one, Nat.cast_ofNat,
      mul_one, Pi.smul_apply, smul_eq_mul, vec3]; rw [hexp1]
  · simp only [steeringDerivVec_apply, Real.cos_pi_div_three, Nat.cast_ofNat, Pi.smul_apply,
      smul_eq_mul, vec3]
    rw [show -Complex.I * (Real.pi : ℂ) * 2 * ((1 / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg_pi_mul_I]; ring

private lemma star_steeringVec_three_pi3 :
    star (steeringVec 3 (Real.pi / 3)).ofLp =
      ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • star (vec3 1 (-Complex.I) (-1)) := by
  rw [steeringVec_three_pi3, star_smul, star_inv_sqrt]

private lemma star_steeringDerivVec_three_pi3 :
    star (steeringDerivVec 3 (Real.pi / 3)) =
      ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • star (vec3 0 (-Complex.I) (-2)) := by
  rw [steeringDerivVec_three_pi3, star_smul, star_inv_sqrt]

private def witnessU (w : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * w i

private lemma witnessU_unit {w : Fin 3 → ℂ} (hw : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 = 2)
    (p : Fin 1) : ∑ i : Fin 3, ‖witnessU w i p‖ ^ 2 = 1 := by
  have h2 : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [witnessU, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, norm_mul, mul_pow, h2]
  linarith

private lemma sqrt2_inv_sq_entries :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
  norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt3_inv_sq : ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) = 1 / 3 := by
  norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma trace_rankOne_kron_witnessU (w x₁ y₁ x₂ y₂ : Fin 3 → ℂ) :
    (((measurementDesign (witnessU w) (witnessU w))ᴴ *
        measurementDesign (witnessU w) (witnessU w)) *
        (Matrix.vecMulVec (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • x₁) (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • y₁) ⊗ₖ
         Matrix.vecMulVec (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • x₂)
           (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • y₂))).trace =
      (1 / 36 : ℂ) *
        (w 0 * x₁ 0 + w 1 * x₁ 1 + w 2 * x₁ 2) *
        (star (w 0) * y₁ 0 + star (w 1) * y₁ 1 + star (w 2) * y₁ 2) *
        (star (w 0) * x₂ 0 + star (w 1) * x₂ 1 + star (w 2) * x₂ 2) *
        (w 0 * y₂ 0 + w 1 * y₂ 1 + w 2 * y₂ 2) := by
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)
  have hsum1 (a : Fin 3 → ℂ) :
      (∑ i : Fin 3, witnessU w i 0 * ((((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • a) i)) =
        c * (w 0 * a 0 + w 1 * a 1 + w 2 * a 2) := by
    simp only [witnessU, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Pi.smul_apply,
      smul_eq_mul, c]; ring
  have hsum2 (a : Fin 3 → ℂ) :
      (∑ i : Fin 3, star (witnessU w i 0) * ((((Real.sqrt 3 : ℝ)⁻¹ : ℂ) • a) i)) =
        c * (star (w 0) * a 0 + star (w 1) * a 1 + star (w 2) * a 2) := by
    simp only [witnessU, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Pi.smul_apply,
      smul_eq_mul, star_mul', star_inv_sqrt, c]; ring
  rw [trace_rankOne_kron, hsum1 x₁, hsum2 y₁, hsum2 x₂, hsum1 y₂]
  have hc4 : c * c * c * c = 1 / 36 := by
    have hc2 : c * c = 1 / 6 := by
      calc c * c = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)) := by dsimp [c]; ring
        _ = 1 / 6 := by rw [sqrt2_inv_sq_entries, sqrt3_inv_sq]; norm_num
    calc c * c * c * c = (c * c) * (c * c) := by ring
      _ = 1 / 36 := by rw [hc2]; norm_num
  have h4 (A B C D : ℂ) : (c * A) * (c * B) * (c * C) * (c * D) =
      (c * c * c * c) * A * B * C * D := by ring
  rw [h4, hc4]

private def u1Vec : Fin 3 → ℂ := vec3 0 1 (-Complex.I)
private def u2Vec : Fin 3 → ℂ := vec3 1 1 0

private lemma u1Vec_norm : ‖u1Vec 0‖ ^ 2 + ‖u1Vec 1‖ ^ 2 + ‖u1Vec 2‖ ^ 2 = 2 := by
  simp [u1Vec, vec3]; norm_num

private lemma u2Vec_norm : ‖u2Vec 0‖ ^ 2 + ‖u2Vec 1‖ ^ 2 + ‖u2Vec 2‖ ^ 2 = 2 := by
  simp [u2Vec, vec3]; norm_num

/-- Refutation of the unrepaired `(φ_m, φ_m)` FIM expression `(48)` (`N_t = N_r = 3, P = Q = 1`).
-/
theorem paper_eq48_literal_false :
    ¬ ∀ (U V : Matrix (Fin 3) (Fin 1) ℂ) (s : ℂ) (E_s σ_sq : ℝ) (φ θ α : Fin 1 → ℝ),
      (∀ p, ∑ i : Fin 3, ‖U i p‖ ^ 2 = 1) → (∀ q, ∑ j : Fin 3, ‖V j q‖ ^ 2 = 1) →
      0 < E_s → 0 < σ_sq → ‖s‖ ^ 2 = E_s →
      paperEq48 U V E_s σ_sq (α 0) (φ 0) (θ 0) = (((2 / σ_sq) *
        (star (obsMeanDerivPhi U V s φ θ α 0) ⬝ᵥ obsMeanDerivPhi U V s φ θ α 0).re : ℝ) : ℂ) := by
  intro h; let U := witnessU u1Vec
  have heq := h U U 1 1 1 ![Real.pi / 3] ![Real.pi / 3] ![1]
    (witnessU_unit u1Vec_norm) (witnessU_unit u1Vec_norm) one_pos one_pos (by simp)
  rw [fisherEntry_phi_phi_eq U U 1 (E_s := 1) (by simp) 1 ![Real.pi / 3] ![Real.pi / 3] ![1] 0]
    at heq
  dsimp only [paperEq48] at heq
  simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.cons_val_zero, Real.sq_sin_pi_div_three, one_pow, mul_one, div_one] at heq
  rw [star_steeringVec_three_pi3, star_steeringDerivVec_three_pi3, steeringVec_three_pi3,
    steeringDerivVec_three_pi3, trace_rankOne_kron_witnessU, trace_rankOne_kron_witnessU] at heq
  simp only [u1Vec, vec3, Pi.star_apply, star_zero, star_one, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_ofNat, neg_neg] at heq
  rw [show (1 / 36 : ℂ) * (0 * 0 + 1 * -Complex.I + -Complex.I * -2) *
      (0 * 0 + 1 * Complex.I + Complex.I * -2) * (0 * 1 + 1 * -Complex.I + Complex.I * -1) *
      (0 * 1 + 1 * Complex.I + -Complex.I * -1) = 1 / 9 by
        apply Complex.ext; · simp; norm_num
        · simp,
    show (1 / 36 : ℂ) * (0 * 0 + 1 * Complex.I + -Complex.I * -2) *
      (0 * 0 + 1 * -Complex.I + Complex.I * -2) * (0 * 1 + 1 * -Complex.I + Complex.I * -1) *
      (0 * 1 + 1 * Complex.I + -Complex.I * -1) = 1 by
        apply Complex.ext; · simp; norm_num
        · simp] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.one_re, Complex.div_ofNat_re, mul_one] at hre
  nlinarith [Real.pi_pos]

/-- Refutation of the unrepaired `(φ_m, θ_m)` FIM expression `(49)` (`N = 3, P = Q = 1`). -/
theorem paper_eq49_literal_false :
    ¬ ∀ (U V : Matrix (Fin 3) (Fin 1) ℂ) (s : ℂ) (E_s σ_sq : ℝ) (φ θ α : Fin 1 → ℝ),
      (∀ p, ∑ i : Fin 3, ‖U i p‖ ^ 2 = 1) → (∀ q, ∑ j : Fin 3, ‖V j q‖ ^ 2 = 1) →
      0 < E_s → 0 < σ_sq → ‖s‖ ^ 2 = E_s →
      paperEq49 U V E_s σ_sq (α 0) (φ 0) (θ 0) = (2 / σ_sq) *
        (star (obsMeanDerivPhi U V s φ θ α 0) ⬝ᵥ obsMeanDerivTheta U V s φ θ α 0).re := by
  intro h; let U := witnessU u1Vec
  have heq := h U U 1 1 1 ![Real.pi / 3] ![Real.pi / 3] ![1]
    (witnessU_unit u1Vec_norm) (witnessU_unit u1Vec_norm) one_pos one_pos (by simp)
  rw [fisherEntry_phi_theta_eq U U 1 (E_s := 1) (by simp) 1 ![Real.pi / 3] ![Real.pi / 3] ![1] 0]
    at heq
  dsimp only [paperEq49] at heq
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Matrix.cons_val_zero, Real.sin_pi_div_three, Complex.re_ofReal_mul, one_pow,
    mul_one, div_one] at heq
  rw [star_steeringVec_three_pi3, steeringVec_three_pi3, steeringDerivVec_three_pi3,
    trace_rankOne_kron_witnessU, trace_rankOne_kron_witnessU] at heq
  simp only [u1Vec, vec3, Pi.star_apply, star_zero, star_one, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg] at heq
  rw [show (1 / 36 : ℂ) * (0 * 0 + 1 * -Complex.I + -Complex.I * -2) *
      (0 * 1 + 1 * -Complex.I + Complex.I * -1) * (0 * 1 + 1 * -Complex.I + Complex.I * -1) *
      (0 * 0 + 1 * -Complex.I + -Complex.I * -2) = 1 / 9 by
        apply Complex.ext; · simp; norm_num
        · simp,
    show (1 / 36 : ℂ) * (0 * 1 + 1 * Complex.I + -Complex.I * -1) *
      (0 * 0 + 1 * -Complex.I + Complex.I * -2) * (0 * 0 + 1 * -Complex.I + Complex.I * -2) *
      (0 * 1 + 1 * Complex.I + -Complex.I * -1) = 1 by
        apply Complex.ext; · simp; norm_num
        · simp] at heq
  simp only [Complex.div_ofNat_re, Complex.one_re] at heq
  nlinarith [Real.pi_pos, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Refutation of the unrepaired `(φ_m, α_m)` FIM expression `(50)` (`N_t = N_r = 3, P = Q = 1`).
-/
theorem paper_eq50_literal_false :
    ¬ ∀ (U V : Matrix (Fin 3) (Fin 1) ℂ) (s : ℂ) (E_s σ_sq : ℝ) (φ θ α : Fin 1 → ℝ),
      (∀ p, ∑ i : Fin 3, ‖U i p‖ ^ 2 = 1) → (∀ q, ∑ j : Fin 3, ‖V j q‖ ^ 2 = 1) →
      0 < E_s → 0 < σ_sq → ‖s‖ ^ 2 = E_s →
      paperEq50 U V E_s σ_sq (α 0) (φ 0) (θ 0) = (2 / σ_sq) *
        (star (obsMeanDerivPhi U V s φ θ α 0) ⬝ᵥ obsMeanDerivAlpha U V s φ θ 0).re := by
  intro h; let U := witnessU u2Vec
  have heq := h U U 1 1 1 ![Real.pi / 3] ![Real.pi / 3] ![1]
    (witnessU_unit u2Vec_norm) (witnessU_unit u2Vec_norm) one_pos one_pos (by simp)
  rw [fisherEntry_phi_alpha_eq U U 1 (E_s := 1) (by simp) 1 ![Real.pi / 3] ![Real.pi / 3] ![1] 0]
    at heq
  dsimp only [paperEq50] at heq
  simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.cons_val_zero, Real.sin_pi_div_three, Complex.im_ofReal_mul, mul_one, div_one] at heq
  rw [star_steeringVec_three_pi3, star_steeringDerivVec_three_pi3, steeringVec_three_pi3,
    steeringDerivVec_three_pi3, trace_rankOne_kron_witnessU, trace_rankOne_kron_witnessU] at heq
  simp only [u2Vec, vec3, Pi.star_apply, star_zero, star_one, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_ofNat, neg_neg] at heq
  rw [show (1 / 36 : ℂ) * (1 * 1 + 1 * Complex.I + 0 * -1) * (1 * 0 + 1 * Complex.I + 0 * -2) *
      (1 * 1 + 1 * -Complex.I + 0 * -1) * (1 * 1 + 1 * Complex.I + 0 * -1) =
      -(1 / 18) + (1 / 18) * Complex.I by apply Complex.ext <;> simp <;> norm_num,
    show (1 / 36 : ℂ) * (1 * 1 + 1 * Complex.I + 0 * -1) * (1 * 0 + 1 * -Complex.I + 0 * -2) *
      (1 * 1 + 1 * -Complex.I + 0 * -1) * (1 * 1 + 1 * Complex.I + 0 * -1) =
      1 / 18 - (1 / 18) * Complex.I by apply Complex.ext <;> simp <;> norm_num] at heq
  norm_num at heq
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [Real.pi_pos]

/-- Refutation of the unrepaired `(θ_m, θ_m)` FIM expression `(51)` (`N_t = N_r = 3, P = Q = 1`).
-/
theorem paper_eq51_literal_false :
    ¬ ∀ (U V : Matrix (Fin 3) (Fin 1) ℂ) (s : ℂ) (E_s σ_sq : ℝ) (φ θ α : Fin 1 → ℝ),
      (∀ p, ∑ i : Fin 3, ‖U i p‖ ^ 2 = 1) → (∀ q, ∑ j : Fin 3, ‖V j q‖ ^ 2 = 1) →
      0 < E_s → 0 < σ_sq → ‖s‖ ^ 2 = E_s →
      paperEq51 U V E_s σ_sq (α 0) (φ 0) (θ 0) = (((2 / σ_sq) *
        (star (obsMeanDerivTheta U V s φ θ α 0) ⬝ᵥ
          obsMeanDerivTheta U V s φ θ α 0).re : ℝ) : ℂ) := by
  intro h; let U := witnessU u1Vec
  have heq := h U U 1 1 1 ![Real.pi / 3] ![Real.pi / 3] ![1]
    (witnessU_unit u1Vec_norm) (witnessU_unit u1Vec_norm) one_pos one_pos (by simp)
  rw [fisherEntry_theta_theta_eq U U 1 (E_s := 1) (by simp) 1 ![Real.pi / 3] ![Real.pi / 3]
    ![1] 0] at heq
  dsimp only [paperEq51] at heq
  simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.cons_val_zero, Real.sq_sin_pi_div_three, one_pow, mul_one, div_one] at heq
  rw [star_steeringVec_three_pi3, star_steeringDerivVec_three_pi3, steeringVec_three_pi3,
    steeringDerivVec_three_pi3, trace_rankOne_kron_witnessU, trace_rankOne_kron_witnessU] at heq
  simp only [u1Vec, vec3, Pi.star_apply, star_zero, star_one, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_ofNat, neg_neg] at heq
  rw [show (1 / 36 : ℂ) * (0 * 1 + 1 * Complex.I + -Complex.I * -1) *
      (0 * 1 + 1 * -Complex.I + Complex.I * -1) * (0 * 0 + 1 * Complex.I + Complex.I * -2) *
      (0 * 0 + 1 * -Complex.I + -Complex.I * -2) = 1 / 9 by
        apply Complex.ext; · simp; norm_num
        · simp,
    show (1 / 36 : ℂ) * (0 * 1 + 1 * Complex.I + -Complex.I * -1) *
      (0 * 1 + 1 * -Complex.I + Complex.I * -1) * (0 * 0 + 1 * -Complex.I + Complex.I * -2) *
      (0 * 0 + 1 * Complex.I + -Complex.I * -2) = 1 by
        apply Complex.ext; · simp; norm_num
        · simp] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.one_re, Complex.div_ofNat_re, mul_one] at hre
  nlinarith [Real.pi_pos]

/-- Refutation of the unrepaired `(θ_m, α_m)` FIM expression `(52)` (`N_t = N_r = 3, P = Q = 1`).
-/
theorem paper_eq52_literal_false :
    ¬ ∀ (U V : Matrix (Fin 3) (Fin 1) ℂ) (s : ℂ) (E_s σ_sq : ℝ) (φ θ α : Fin 1 → ℝ),
      (∀ p, ∑ i : Fin 3, ‖U i p‖ ^ 2 = 1) → (∀ q, ∑ j : Fin 3, ‖V j q‖ ^ 2 = 1) →
      0 < E_s → 0 < σ_sq → ‖s‖ ^ 2 = E_s →
      paperEq52 U V E_s σ_sq (α 0) (φ 0) (θ 0) = (2 / σ_sq) *
        (star (obsMeanDerivTheta U V s φ θ α 0) ⬝ᵥ obsMeanDerivAlpha U V s φ θ 0).re := by
  intro h; let U := witnessU u2Vec
  have heq := h U U 1 1 1 ![Real.pi / 3] ![Real.pi / 3] ![1]
    (witnessU_unit u2Vec_norm) (witnessU_unit u2Vec_norm) one_pos one_pos (by simp)
  rw [fisherEntry_theta_alpha_eq U U 1 (E_s := 1) (by simp) 1 ![Real.pi / 3] ![Real.pi / 3]
    ![1] 0] at heq
  dsimp only [paperEq52] at heq
  simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.cons_val_zero, Real.sin_pi_div_three, Complex.im_ofReal_mul, mul_one, div_one] at heq
  rw [star_steeringVec_three_pi3, star_steeringDerivVec_three_pi3, steeringVec_three_pi3,
    steeringDerivVec_three_pi3, trace_rankOne_kron_witnessU, trace_rankOne_kron_witnessU] at heq
  simp only [u2Vec, vec3, Pi.star_apply, star_zero, star_one, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_ofNat, neg_neg] at heq
  rw [show (1 / 36 : ℂ) * (1 * 1 + 1 * Complex.I + 0 * -1) * (1 * 1 + 1 * -Complex.I + 0 * -1) *
      (1 * 1 + 1 * -Complex.I + 0 * -1) * (1 * 0 + 1 * -Complex.I + 0 * -2) =
      -(1 / 18) - (1 / 18) * Complex.I by apply Complex.ext <;> simp <;> norm_num,
    show (1 / 36 : ℂ) * (1 * 1 + 1 * Complex.I + 0 * -1) * (1 * 1 + 1 * -Complex.I + 0 * -1) *
      (1 * 1 + 1 * -Complex.I + 0 * -1) * (1 * 0 + 1 * Complex.I + 0 * -2) =
      1 / 18 + (1 / 18) * Complex.I by apply Complex.ext <;> simp <;> norm_num] at heq
  norm_num at heq
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [Real.pi_pos]

end

end Papers.arxiv_1907_02197
