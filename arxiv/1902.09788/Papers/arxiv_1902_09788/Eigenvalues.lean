module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernest K. Ryu, Robert Hannah, Wotao Yin,
   "Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry", arXiv:1902.09788v4,
   https://arxiv.org/abs/1902.09788, DOI: https://doi.org/10.1007/s10107-021-01639-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ScaledRelativeGraph.Representations
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Matrix Eigenvalues in the Scaled Relative Graph, Projection Formulas, and `nullClass`

Orthogonal-projection formulas for Scaled Relative Graph (SRG) points, complex eigenvalue
containment in the SRG of real matrices (`n = 1` or `3 ≤ n`), failure at `n = 2`, a `3 × 3`
non-real eigenvalue witness, Stewart's cevian identity in arbitrary real inner product spaces, and
the degenerate SRG-full operator class `nullClass`, proved under standard Lean axioms:

- Orthogonal-projection characterizations of `MonotoneOperator.srgPoint` for `x ≠ y`:
  `srgPoint_re_eq_sign_mul_norm_starProjection`,
  `srgPoint_im_eq_pm_norm_starProjection_orthogonal`, and
  `abs_srgPoint_im_eq_norm_starProjection_orthogonal`.
- Complex spectrum `matrixComplexSpectrum`, characteristic determinant equivalence
  `mem_matrixComplexSpectrum_iff_det_eq_zero`, conjugate symmetry
  `conj_mem_matrixComplexSpectrum_iff`, and induced Euclidean operator `matrixEuclideanOp`.
- Unit-sphere characterization `mem_finiteSRG_ofFun_linearMap_iff` and explicit coordinate formula
  `srgPoint_unit_eq` for SRGs of linear operators.
- Eigenvalue inclusion theorem `matrixComplexSpectrum_subset_finiteSRG` (`n = 1` or `3 ≤ n`) and
  extended-complex form `coe_image_matrixComplexSpectrum_subset_srg`, together with the `n = 2`
  sharpness counterexamples `complex_I_witness_two` and
  `not_matrixComplexSpectrum_subset_finiteSRG_two`, and the `n = 3` non-vacuity witnesses
  `nonreal_eigenvalue_witness_three` and `exists_nonreal_eigenvalue_mem_finiteSRG_three`.
- Stewart's theorem in real inner product spaces: `stewart_cevian_identity` and segment-length
  identity `stewart_length_identity`.
- Degenerate SRG-full class `nullClass` of subsingleton-graph bundled Hilbert operators,
  homogeneous representation `representsClass_nullClass`, SRG-fullness `isSRGFull_nullClass`, empty
  class SRG `classSRG_nullClass`, nonemptiness `nonempty_nullClass`, and effective-domain
  characterization `mem_nullClass_iff_effectiveDomain_eq_empty_or_singleton`.

## Main declarations

- `srgPoint_re_eq_sign_mul_norm_starProjection`,
  `srgPoint_im_eq_pm_norm_starProjection_orthogonal`,
  `abs_srgPoint_im_eq_norm_starProjection_orthogonal`
- `matrixComplexSpectrum`, `conj_mem_matrixComplexSpectrum_iff`,
  `mem_matrixComplexSpectrum_iff_det_eq_zero`, `matrixEuclideanOp`
- `mem_finiteSRG_ofFun_linearMap_iff`, `srgPoint_unit_eq`
- `matrixComplexSpectrum_subset_finiteSRG`, `coe_image_matrixComplexSpectrum_subset_srg`
- `complex_I_witness_two`, `not_matrixComplexSpectrum_subset_finiteSRG_two`,
  `nonreal_eigenvalue_witness_three`, `exists_nonreal_eigenvalue_mem_finiteSRG_three`
- `stewart_cevian_identity`, `stewart_length_identity`
- `nullClass`, `representsClass_nullClass`, `isSRGFull_nullClass`, `classSRG_nullClass`,
  `nonempty_nullClass`, `mem_nullClass_iff_effectiveDomain_eq_empty_or_singleton`

## Source correspondence

Anchored to `arXiv:1902.09788v4` (`main.tex`):
- Section 3.1, Equation (1) (lines 1082–1095):
  `srgPoint_re_eq_sign_mul_norm_starProjection`,
  `srgPoint_im_eq_pm_norm_starProjection_orthogonal`,
  `abs_srgPoint_im_eq_norm_starProjection_orthogonal`.
- Section 3.1, Theorem 3.1 (statement lines 1197–1200 and proof lines 1208–1261):
  `matrixComplexSpectrum`, `matrixEuclideanOp`, `matrixComplexSpectrum_subset_finiteSRG`,
  `coe_image_matrixComplexSpectrum_subset_srg`, `complex_I_witness_two`,
  `not_matrixComplexSpectrum_subset_finiteSRG_two`, `nonreal_eigenvalue_witness_three`,
  `exists_nonreal_eigenvalue_mem_finiteSRG_three`.
- Appendix A.3, degenerate SRG-full class `𝒜_null` (lines 6035–6041):
  `nullClass`, `representsClass_nullClass`, `isSRGFull_nullClass`, `classSRG_nullClass`,
  `nonempty_nullClass`, `mem_nullClass_iff_effectiveDomain_eq_empty_or_singleton`.
- Appendix C, Stewart's theorem (lines 6605–6644):
  `stewart_cevian_identity`, `stewart_length_identity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1902_09788

open ComplexConjugate MonotoneOperator
open scoped InnerProductSpace Real unitInterval

/-! ### Orthogonal-Projection Formulas for SRG Points -/

section ProjectionFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_starProjection_singleton_eq {d : H} (hd : d ≠ 0) (w : H) :
    ‖(ℝ ∙ d).starProjection w‖ = |⟪w, d⟫_ℝ| / ‖d‖ := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  rw [Submodule.starProjection_singleton ℝ w, RCLike.ofReal_real_eq_id, id_eq, norm_smul,
    Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hd_pos), real_inner_comm d w]
  field_simp [hd_pos.ne']

private lemma norm_starProjection_orthogonal_singleton_eq {d : H} (hd : d ≠ 0) (w : H) :
    ‖(ℝ ∙ d)ᗮ.starProjection w‖ = ‖w‖ * Real.sin (zeroedAngle w d) := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hd_sq_ne : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos hd_pos).ne'
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection w (ℝ ∙ d)
  rw [norm_starProjection_singleton_eq hd w, div_pow, sq_abs] at hpyth
  have hsq : ‖(ℝ ∙ d)ᗮ.starProjection w‖ ^ 2 = (‖w‖ * Real.sin (zeroedAngle w d)) ^ 2 := by
    apply mul_left_cancel₀ hd_sq_ne
    have hmul := congrArg (‖d‖ ^ 2 * ·) hpyth
    rw [mul_add, mul_div_cancel₀ _ hd_sq_ne] at hmul
    have h1 : ‖d‖ ^ 2 * ‖(ℝ ∙ d)ᗮ.starProjection w‖ ^ 2 = ‖w‖ ^ 2 * ‖d‖ ^ 2 - ⟪w, d⟫_ℝ ^ 2 := by
      linear_combination -hmul
    rw [h1, ← sq_sin_zeroedAngle w d]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg w) (sin_zeroedAngle_nonneg w d))).mp hsq

/-- Orthogonal-projection formula for the real part of `srgPoint`: for `x ≠ y`,
`(srgPoint u v x y sgn).re` equals `Real.sign ⟪u - v, x - y⟫_ℝ` times
`‖(ℝ ∙ (x - y)).starProjection (u - v)‖ / ‖x - y‖`. -/
theorem srgPoint_re_eq_sign_mul_norm_starProjection (u v : H) {x y : H} (hxy : x ≠ y)
    (sgn : Bool) :
    (srgPoint u v x y sgn).re =
      Real.sign ⟪u - v, x - y⟫_ℝ * (‖(ℝ ∙ (x - y)).starProjection (u - v)‖ / ‖x - y‖) := by
  have hsign_abs : ∀ r : ℝ, Real.sign r * |r| = r := fun r ↦ by
    obtain hn | rfl | hp := lt_trichotomy r 0
    · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
    · simp
    · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]
  calc (srgPoint u v x y sgn).re
      = (Real.sign ⟪u - v, x - y⟫_ℝ * |⟪u - v, x - y⟫_ℝ|) / ‖x - y‖ ^ 2 := by
        rw [srgPoint_re u v hxy sgn, hsign_abs]
    _ = Real.sign ⟪u - v, x - y⟫_ℝ * (|⟪u - v, x - y⟫_ℝ| / ‖x - y‖ / ‖x - y‖) := by
        field_simp [(norm_sub_pos_iff.mpr hxy).ne']
    _ = Real.sign ⟪u - v, x - y⟫_ℝ * (‖(ℝ ∙ (x - y)).starProjection (u - v)‖ / ‖x - y‖) := by
        rw [norm_starProjection_singleton_eq (sub_ne_zero.mpr hxy)]

/-- Orthogonal-projection formula for the imaginary part of `srgPoint`: for `x ≠ y`,
`(srgPoint u v x y sgn).im` equals
`(if sgn then 1 else -1) * (‖(ℝ ∙ (x - y))ᗮ.starProjection (u - v)‖ / ‖x - y‖)`. -/
theorem srgPoint_im_eq_pm_norm_starProjection_orthogonal (u v : H) {x y : H} (hxy : x ≠ y)
    (sgn : Bool) :
    (srgPoint u v x y sgn).im =
      (if sgn then (1 : ℝ) else -1) * (‖(ℝ ∙ (x - y))ᗮ.starProjection (u - v)‖ / ‖x - y‖) := by
  rw [srgPoint_im, norm_starProjection_orthogonal_singleton_eq (sub_ne_zero.mpr hxy) (u - v)]
  ring

/-- Modulus of the imaginary part of `srgPoint` in terms of the orthogonal projection onto
`(ℝ ∙ (x - y))ᗮ` when `x ≠ y`. -/
theorem abs_srgPoint_im_eq_norm_starProjection_orthogonal (u v : H) {x y : H} (hxy : x ≠ y)
    (sgn : Bool) :
    |(srgPoint u v x y sgn).im| = ‖(ℝ ∙ (x - y))ᗮ.starProjection (u - v)‖ / ‖x - y‖ := by
  have hsgn : |if sgn then (1 : ℝ) else -1| = 1 := by cases sgn <;> simp
  rw [srgPoint_im_eq_pm_norm_starProjection_orthogonal u v hxy sgn, abs_mul, hsgn, one_mul,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]

end ProjectionFormula

/-! ### Complex Spectrum and Induced Euclidean Operator -/

section MatrixDefinitions

/-- The complex spectrum `Λ(A) ⊆ ℂ` of a real `n × n` matrix `A`, consisting of all `μ ∈ ℂ`
admitting a nonzero complex eigenvector `v : Fin n → ℂ` with `A *ᵥ v = μ • v`. -/
def matrixComplexSpectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set ℂ :=
  {μ : ℂ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal).mulVec v = μ • v}

/-- Definitional unfolding of `matrixComplexSpectrum`. -/
theorem matrixComplexSpectrum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixComplexSpectrum A =
      {μ : ℂ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal).mulVec v = μ • v} := rfl

/-- Membership characterization for `matrixComplexSpectrum`. -/
@[simp, grind =] theorem mem_matrixComplexSpectrum_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} :
    μ ∈ matrixComplexSpectrum A ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal).mulVec v = μ • v := Iff.rfl

/-- Complex conjugation preserves the complex spectrum of a real matrix. -/
theorem conj_mem_matrixComplexSpectrum_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} :
    conj μ ∈ matrixComplexSpectrum A ↔ μ ∈ matrixComplexSpectrum A := by
  have hconj : ∀ (ν : ℂ), ν ∈ matrixComplexSpectrum A → conj ν ∈ matrixComplexSpectrum A := by
    intro ν hν
    obtain ⟨v, hv_ne, hv⟩ := mem_matrixComplexSpectrum_iff.mp hν
    refine mem_matrixComplexSpectrum_iff.mpr ⟨fun i ↦ conj (v i), ?_, ?_⟩
    · intro h0; exact hv_ne (funext fun i ↦ by simpa using congrArg conj (congrFun h0 i))
    · ext i
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        map_sum, map_mul, Complex.conj_ofReal] using congrArg conj (congrFun hv i)
  exact ⟨fun h ↦ by simpa using hconj (conj μ) h, hconj μ⟩

/-- Characterization of `matrixComplexSpectrum A` as roots of `det (A - μ I) = 0`. -/
theorem mem_matrixComplexSpectrum_iff_det_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} :
    μ ∈ matrixComplexSpectrum A ↔
      (A.map Complex.ofReal - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
  rw [mem_matrixComplexSpectrum_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- The set-valued operator on `EuclideanSpace ℝ (Fin n)` induced by multiplication by `A`. -/
noncomputable def matrixEuclideanOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
  ofFun (fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp))

/-- Definitional unfolding of `matrixEuclideanOp`. -/
theorem matrixEuclideanOp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixEuclideanOp A = ofFun (fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp)) := rfl

/-- Membership characterization for `matrixEuclideanOp`. -/
@[simp, grind =] theorem mem_matrixEuclideanOp_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ matrixEuclideanOp A x ↔ y = WithLp.toLp 2 (A.mulVec x.ofLp) := by
  rw [matrixEuclideanOp_def, mem_ofFun_iff]

private noncomputable def matrixEuclideanLinearMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (A.mulVec x.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      WithLp.ofLp_add, Matrix.mulVec_add]
  map_smul' c x := by apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_smul]

private lemma matrixEuclideanOp_eq_ofFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixEuclideanOp A = ofFun (matrixEuclideanLinearMap A) := rfl

end MatrixDefinitions

/-! ### Sphere Characterization and Coordinate Formula for Linear Operator SRGs -/

section LinearSRG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma srgPoint_smul_smul {c : ℝ} (hc : c ≠ 0) (u x : H) (sgn : Bool) :
    srgPoint (c • u) 0 (c • x) 0 sgn = srgPoint u 0 x 0 sgn := by
  have hnorm : ‖c • u - 0‖ / ‖c • x - 0‖ = ‖u - 0‖ / ‖x - 0‖ := by
    simp only [sub_zero, norm_smul, Real.norm_eq_abs]; field_simp [abs_ne_zero.mpr hc]
  have hang : zeroedAngle (c • u - 0) (c • x - 0) = zeroedAngle (u - 0) (x - 0) := by
    simp only [sub_zero]
    rcases eq_or_ne u 0 with rfl | hu; · simp
    rcases eq_or_ne x 0 with rfl | hx; · simp
    rw [zeroedAngle_of_ne_zero (smul_ne_zero hc hu) (smul_ne_zero hc hx),
      zeroedAngle_of_ne_zero hu hx, InnerProductGeometry.angle_smul_smul hc]
  rw [srgPoint_def, srgPoint_def, hnorm, hang]

/-- Membership in the finite SRG of a linear operator `L : H →ₗ[ℝ] H` reduces to unit vectors. -/
theorem mem_finiteSRG_ofFun_linearMap_iff (L : H →ₗ[ℝ] H) (z : ℂ) :
    z ∈ finiteSRG (ofFun L) ↔
      ∃ x : H, ‖x‖ = 1 ∧ (z = srgPoint (L x) 0 x 0 true ∨ z = srgPoint (L x) 0 x 0 false) := by
  rw [mem_finiteSRG_iff]
  constructor
  · rintro ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩
    rw [mem_ofFun_iff] at hu hv; subst hu; subst hv
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let x₀ : H := ‖x - y‖⁻¹ • (x - y)
    have hx₀ : ‖x₀‖ = 1 := by simp [x₀, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hsrg : srgPoint (L x) (L y) x y sgn = srgPoint (L x₀) 0 x₀ 0 sgn := by
      have h1 : srgPoint (L x) (L y) x y sgn = srgPoint (L (x - y)) 0 (x - y) 0 sgn := by
        rw [srgPoint_def, srgPoint_def, sub_zero, sub_zero, ← L.map_sub]
      rw [h1, show L x₀ = ‖x - y‖⁻¹ • L (x - y) from L.map_smul _ _]
      exact (srgPoint_smul_smul (inv_ne_zero hnorm_pos.ne') (L (x - y)) (x - y) sgn).symm
    refine ⟨x₀, hx₀, ?_⟩
    cases sgn <;> [exact Or.inr hsrg; exact Or.inl hsrg]
  · rintro ⟨x, hx, hz | hz⟩
    · exact ⟨x, 0, L x, L 0, true, mem_ofFun_iff.mpr rfl,
        mem_ofFun_iff.mpr rfl, fun h ↦ by simp [h] at hx, by simpa [L.map_zero] using hz⟩
    · exact ⟨x, 0, L x, L 0, false, mem_ofFun_iff.mpr rfl,
        mem_ofFun_iff.mpr rfl, fun h ↦ by simp [h] at hx, by simpa [L.map_zero] using hz⟩

/-- Explicit coordinate formula for `srgPoint y 0 x 0 true` at any unit vector `x : H`. -/
theorem srgPoint_unit_eq (y : H) {x : H} (hx : ‖x‖ = 1) :
    srgPoint y 0 x 0 true = ⟨⟪y, x⟫_ℝ, Real.sqrt (‖y‖ ^ 2 - ⟪y, x⟫_ℝ ^ 2)⟩ := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hre : (srgPoint y 0 x 0 true).re = ⟪y, x⟫_ℝ := by
    rw [srgPoint_re y 0 hx0 true, sub_zero, sub_zero, hx, one_pow, div_one]
  have him_eq : (srgPoint y 0 x 0 true).im = ‖y‖ * Real.sin (zeroedAngle y x) := by
    rw [srgPoint_im_true, sub_zero, sub_zero, hx, div_one]
  have him_nonneg : 0 ≤ (srgPoint y 0 x 0 true).im := by
    rw [him_eq]; exact mul_nonneg (norm_nonneg y) (sin_zeroedAngle_nonneg y x)
  have him_sq : (srgPoint y 0 x 0 true).im ^ 2 = ‖y‖ ^ 2 - ⟪y, x⟫_ℝ ^ 2 := by
    rw [him_eq, mul_pow]; have hsq := sq_sin_zeroedAngle y x
    rwa [hx, one_pow, mul_one] at hsq
  exact Complex.ext hre (by rw [← him_sq, Real.sqrt_sq him_nonneg])

end LinearSRG

/-! ### Eigenvalue Inclusion in the Scaled Relative Graph -/

section EigenvalueInclusion

private lemma smul_lin_comb {H : Type*} [AddCommGroup H] [Module ℝ H]
    (x y a b c d : ℝ) (f₁ f₂ : H) :
    x • (a • f₁ + b • f₂) + y • (c • f₁ + d • f₂) =
      (x * a + y * c) • f₁ + (x * b + y * d) • f₂ := by
  module

private lemma inner_add_smul_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₁ f₂ : H} (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1)
    (hof : ⟪f₁, f₂⟫_ℝ = 0) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪x₁ • f₁ + y₁ • f₂, x₂ • f₁ + y₂ • f₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  have hof' : ⟪f₂, f₁⟫_ℝ = 0 := by rw [real_inner_comm, hof]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, hf₁, hf₂, one_pow, hof, hof']
  ring

private lemma norm_sq_add_smul_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₁ f₂ : H} (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1)
    (hof : ⟪f₁, f₂⟫_ℝ = 0) (x y : ℝ) : ‖x • f₁ + y • f₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (x • f₁ + y • f₂), inner_add_smul_of_orthonormal hf₁ hf₂ hof]
  ring

private lemma exists_real_eigenvector_of_im_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} {v : Fin n → ℂ} (hv_ne : v ≠ 0)
    (hv : (A.map Complex.ofReal).mulVec v = (r : ℂ) • v) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ A.mulVec u = r • u := by
  have hre : A.mulVec (fun i ↦ (v i).re) = r • (fun i ↦ (v i).re) := by
    ext i; simpa [Matrix.mulVec, dotProduct, Complex.mul_re] using
      congrArg Complex.re (congrFun hv i)
  have him : A.mulVec (fun i ↦ (v i).im) = r • (fun i ↦ (v i).im) := by
    ext i; simpa [Matrix.mulVec, dotProduct, Complex.mul_im] using
      congrArg Complex.im (congrFun hv i)
  by_cases hre0 : (fun i ↦ (v i).re) = 0
  · refine ⟨fun i ↦ (v i).im, fun him0 ↦ hv_ne (funext fun i ↦ Complex.ext ?_ ?_), him⟩
    · simpa using congrFun hre0 i
    · simpa using congrFun him0 i
  · exact ⟨fun i ↦ (v i).re, hre0, hre⟩

private lemma rotate_orthonormal_pair_action {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : H →ₗ[ℝ] H) {f₁ f₂ : H} (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1)
    (hof : ⟪f₁, f₂⟫_ℝ = 0) {a β δ m₁₂ m₂₁ : ℝ} (hβ : 0 < β)
    (hdet_f : (a - δ) * (a + δ) - m₁₂ * m₂₁ = a ^ 2 + β ^ 2)
    (hLf₁ : L f₁ = (a - δ) • f₁ + m₂₁ • f₂) (hLf₂ : L f₂ = m₁₂ • f₁ + (a + δ) • f₂) :
    ∃ (e₁ e₂ : H) (b c : ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧ 0 < b ∧ 0 < c ∧ b * c = β ^ 2 ∧
      L e₁ = a • e₁ - c • e₂ ∧ L e₂ = b • e₁ + a • e₂ := by
  let e₁ : ℝ → H := fun φ ↦ Real.cos φ • f₁ + Real.sin φ • f₂
  let e₂ : ℝ → H := fun φ ↦ -Real.sin φ • f₁ + Real.cos φ • f₂
  have hLe₁ : ∀ φ : ℝ, L (e₁ φ) = (Real.cos φ * (a - δ) + Real.sin φ * m₁₂) • f₁ +
      (Real.cos φ * m₂₁ + Real.sin φ * (a + δ)) • f₂ := fun φ ↦ by
    dsimp [e₁]; rw [L.map_add, L.map_smul, L.map_smul, hLf₁, hLf₂]
    exact smul_lin_comb _ _ _ _ _ _ _ _
  have hLe₂ : ∀ φ : ℝ, L (e₂ φ) = (-Real.sin φ * (a - δ) + Real.cos φ * m₁₂) • f₁ +
      (-Real.sin φ * m₂₁ + Real.cos φ * (a + δ)) • f₂ := fun φ ↦ by
    dsimp [e₂]; rw [L.map_add, L.map_smul, L.map_smul, hLf₁, hLf₂]
    exact smul_lin_comb _ _ _ _ _ _ _ _
  let g : ℝ → ℝ := fun φ ↦ ⟪L (e₁ φ), e₁ φ⟫_ℝ - a
  have hg_eq : g = fun φ ↦ (Real.cos φ * (a - δ) + Real.sin φ * m₁₂) * Real.cos φ +
      (Real.cos φ * m₂₁ + Real.sin φ * (a + δ)) * Real.sin φ - a :=
    funext fun φ ↦ by dsimp [g]; rw [hLe₁ φ, inner_add_smul_of_orthonormal hf₁ hf₂ hof]
  have hg_cont : Continuous g := by rw [hg_eq]; fun_prop
  have hg0 : g 0 = -δ := by simp [hg_eq]
  have hgpi2 : g (Real.pi / 2) = δ := by simp [hg_eq]
  obtain ⟨φ₀, _, hφ₀⟩ : ∃ φ₀ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), g φ₀ = 0 := by
    by_cases hδ : 0 ≤ δ
    · exact intermediate_value_Icc (by positivity) hg_cont.continuousOn
        ⟨by linarith [hg0], by linarith [hgpi2]⟩
    · exact intermediate_value_Icc' (by positivity) hg_cont.continuousOn
        ⟨by linarith [hgpi2], by linarith [hg0]⟩
  let E₁ : H := e₁ φ₀; let E₂ : H := e₂ φ₀
  have hcs : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₀
  have hE₁_norm : ‖E₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_add_smul_of_orthonormal hf₁ hf₂ hof, one_pow]; exact hcs
  have hE₂_norm : ‖E₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_add_smul_of_orthonormal hf₁ hf₂ hof, one_pow]; linarith
  have hE_orth : ⟪E₁, E₂⟫_ℝ = 0 := by
    dsimp [E₁, E₂, e₁, e₂]; rw [inner_add_smul_of_orthonormal hf₁ hf₂ hof]; ring
  have hc₁₁ : ⟪L E₁, E₁⟫_ℝ = (Real.cos φ₀ * (a - δ) + Real.sin φ₀ * m₁₂) * Real.cos φ₀ +
      (Real.cos φ₀ * m₂₁ + Real.sin φ₀ * (a + δ)) * Real.sin φ₀ := by
    rw [hLe₁ φ₀]; exact inner_add_smul_of_orthonormal hf₁ hf₂ hof _ _ _ _
  have hc₁₂ : ⟪L E₁, E₂⟫_ℝ = (Real.cos φ₀ * (a - δ) + Real.sin φ₀ * m₁₂) * (-Real.sin φ₀) +
      (Real.cos φ₀ * m₂₁ + Real.sin φ₀ * (a + δ)) * Real.cos φ₀ := by
    rw [hLe₁ φ₀]; exact inner_add_smul_of_orthonormal hf₁ hf₂ hof _ _ _ _
  have hc₂₁ : ⟪L E₂, E₁⟫_ℝ = (-Real.sin φ₀ * (a - δ) + Real.cos φ₀ * m₁₂) * Real.cos φ₀ +
      (-Real.sin φ₀ * m₂₁ + Real.cos φ₀ * (a + δ)) * Real.sin φ₀ := by
    rw [hLe₂ φ₀]; exact inner_add_smul_of_orthonormal hf₁ hf₂ hof _ _ _ _
  have hc₂₂ : ⟪L E₂, E₂⟫_ℝ = (-Real.sin φ₀ * (a - δ) + Real.cos φ₀ * m₁₂) * (-Real.sin φ₀) +
      (-Real.sin φ₀ * m₂₁ + Real.cos φ₀ * (a + δ)) * Real.cos φ₀ := by
    rw [hLe₂ φ₀]; exact inner_add_smul_of_orthonormal hf₁ hf₂ hof _ _ _ _
  have hspan_id : ∀ x y : ℝ, x • f₁ + y • f₂ =
      (x * Real.cos φ₀ + y * Real.sin φ₀) • E₁ + (x * (-Real.sin φ₀) + y * Real.cos φ₀) • E₂ :=
    fun x y ↦ by
      dsimp [E₁, E₂, e₁, e₂]; rw [smul_lin_comb]
      congr 2 <;> [linear_combination -x * hcs; linear_combination -y * hcs]
  have hLE₁_span : L E₁ = ⟪L E₁, E₁⟫_ℝ • E₁ + ⟪L E₁, E₂⟫_ℝ • E₂ := by
    conv_rhs => rw [hc₁₁, hc₁₂]
    rw [hLe₁ φ₀]; exact hspan_id _ _
  have hLE₂_span : L E₂ = ⟪L E₂, E₁⟫_ℝ • E₁ + ⟪L E₂, E₂⟫_ℝ • E₂ := by
    conv_rhs => rw [hc₂₁, hc₂₂]
    rw [hLe₂ φ₀]; exact hspan_id _ _
  have h11 : ⟪L E₁, E₁⟫_ℝ = a := sub_eq_zero.mp hφ₀
  have h22 : ⟪L E₂, E₂⟫_ℝ = a := by
    have htr : ⟪L E₁, E₁⟫_ℝ + ⟪L E₂, E₂⟫_ℝ = 2 * a := by
      rw [hc₁₁, hc₂₂]; linear_combination (2 * a) * hcs
    linarith
  have hdet : -⟪L E₂, E₁⟫_ℝ * ⟪L E₁, E₂⟫_ℝ = β ^ 2 := by
    have hdet_E : ⟪L E₁, E₁⟫_ℝ * ⟪L E₂, E₂⟫_ℝ - ⟪L E₂, E₁⟫_ℝ * ⟪L E₁, E₂⟫_ℝ =
        ((a - δ) * (a + δ) - m₁₂ * m₂₁) * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) ^ 2 := by
      rw [hc₁₁, hc₂₂, hc₂₁, hc₁₂]; ring
    rw [h11, h22, hcs, one_pow, mul_one, hdet_f] at hdet_E; linarith
  have h21_ne : ⟪L E₂, E₁⟫_ℝ ≠ 0 := fun h ↦ by
    rw [h, neg_zero, zero_mul] at hdet; exact (sq_pos_of_pos hβ).ne' hdet.symm
  rcases lt_or_gt_of_ne h21_ne with hneg | hpos
  · refine ⟨E₁, -E₂, -⟪L E₂, E₁⟫_ℝ, ⟪L E₁, E₂⟫_ℝ, hE₁_norm, by simpa using hE₂_norm,
      by simp [hE_orth], by linarith, by nlinarith [sq_pos_of_pos hβ], hdet, ?_, ?_⟩
    · conv_lhs => rw [hLE₁_span, h11]
      rw [smul_neg, sub_neg_eq_add]
    · rw [L.map_neg]
      conv_lhs => rw [hLE₂_span, h22]
      rw [neg_add_rev, add_comm, neg_smul, smul_neg]
  · refine ⟨E₁, E₂, ⟪L E₂, E₁⟫_ℝ, -⟪L E₁, E₂⟫_ℝ, hE₁_norm, hE₂_norm, hE_orth, hpos,
      by nlinarith [sq_pos_of_pos hβ], by linarith, ?_, ?_⟩
    · conv_lhs => rw [hLE₁_span, h11]
      rw [neg_smul, sub_neg_eq_add]
    · conv_lhs => rw [hLE₂_span, h22]

private lemma orthonormal_pair_from_lin_comb {H : Type*} [AddCommGroup H] [Module ℝ H]
    (L : H →ₗ[ℝ] H) {u w f₁ f₂ : H} {a β r₁ r₂ p : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hf₁ : f₁ = r₁⁻¹ • u) (hf₂ : f₂ = r₂⁻¹ • (w - p • f₁))
    (hu_eq : u = r₁ • f₁) (hw_eq : w = p • f₁ + r₂ • f₂)
    (hLu : L u = a • u - β • w) (hLw : L w = β • u + a • w) :
    let δ := β * p / r₁
    let m₂₁ := -(β * r₂ / r₁)
    let m₁₂ := β * (r₁ ^ 2 + p ^ 2) / (r₁ * r₂)
    L f₁ = (a - δ) • f₁ + m₂₁ • f₂ ∧ L f₂ = m₁₂ • f₁ + (a + δ) • f₂ := by
  intro δ m₂₁ m₁₂
  have hLf₁ : L f₁ = (a - δ) • f₁ + m₂₁ • f₂ := by
    have hc1 : r₁⁻¹ * (a * r₁ - β * p) = a - δ := by dsimp [δ]; field_simp [hr₁]
    have hc2 : r₁⁻¹ * (-β * r₂) = m₂₁ := by dsimp [m₂₁]; field_simp [hr₁]
    have h1 : a • (r₁ • f₁) - β • (p • f₁ + r₂ • f₂) =
        (a * r₁ - β * p) • f₁ + (-β * r₂) • f₂ := by module
    calc L f₁ = r₁⁻¹ • (a • (r₁ • f₁) - β • (p • f₁ + r₂ • f₂)) := by
          conv_lhs => rw [hf₁, L.map_smul, hLu, hu_eq, hw_eq]
      _ = r₁⁻¹ • ((a * r₁ - β * p) • f₁ + (-β * r₂) • f₂) := by rw [h1]
      _ = (r₁⁻¹ * (a * r₁ - β * p)) • f₁ + (r₁⁻¹ * (-β * r₂)) • f₂ := by
          rw [smul_add, smul_smul, smul_smul]
      _ = (a - δ) • f₁ + m₂₁ • f₂ := by rw [hc1, hc2]
  have hLf₂ : L f₂ = m₁₂ • f₁ + (a + δ) • f₂ := by
    have hc1 : r₂⁻¹ * (β * r₁ + a * p - p * (a - δ)) = m₁₂ := by
      dsimp [δ, m₁₂]; field_simp [hr₁, hr₂]; ring
    have hc2 : r₂⁻¹ * (a * r₂ - p * m₂₁) = a + δ := by
      dsimp [δ, m₂₁]; field_simp [hr₁, hr₂]; ring
    have h2 : ∀ x y : ℝ, (β • (r₁ • f₁) + a • (p • f₁ + r₂ • f₂)) - p • (x • f₁ + y • f₂) =
        (β * r₁ + a * p - p * x) • f₁ + (a * r₂ - p * y) • f₂ := fun x y ↦ by module
    calc L f₂ = r₂⁻¹ • ((β • (r₁ • f₁) + a • (p • f₁ + r₂ • f₂)) -
          p • ((a - δ) • f₁ + m₂₁ • f₂)) := by
          conv_lhs => rw [hf₂, L.map_smul, L.map_sub, L.map_smul, hLw, hu_eq, hw_eq, hLf₁]
      _ = r₂⁻¹ • ((β * r₁ + a * p - p * (a - δ)) • f₁ + (a * r₂ - p * m₂₁) • f₂) := by
          rw [h2 (a - δ) m₂₁]
      _ = (r₂⁻¹ * (β * r₁ + a * p - p * (a - δ))) • f₁ + (r₂⁻¹ * (a * r₂ - p * m₂₁)) • f₂ := by
          rw [smul_add, smul_smul, smul_smul]
      _ = m₁₂ • f₁ + (a + δ) • f₂ := by rw [hc1, hc2]
  exact ⟨hLf₁, hLf₂⟩

private lemma exists_orthonormal_pair_action {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : H →ₗ[ℝ] H) {a β : ℝ} (hβ : 0 < β) {u w : H}
    (hne : u ≠ 0 ∨ w ≠ 0) (hLu : L u = a • u - β • w) (hLw : L w = β • u + a • w) :
    ∃ (e₁ e₂ : H) (b c : ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧ 0 < b ∧ 0 < c ∧ b * c = β ^ 2 ∧
      L e₁ = a • e₁ - c • e₂ ∧ L e₂ = b • e₁ + a • e₂ := by
  have hu_ne : u ≠ 0 := by
    rcases hne with hu | hw
    · exact hu
    · intro hu0
      rw [hu0, L.map_zero, smul_zero, zero_sub, eq_comm, neg_eq_zero, smul_eq_zero] at hLu
      exact hw (hLu.resolve_left hβ.ne')
  have hnw : ∀ k : ℝ, w ≠ k • u := fun k hk ↦ by
    have h1 : L u = (a - β * k) • u := by rw [hLu, hk, smul_smul, ← sub_smul]
    have h2 : L w = (β + a * k) • u := by rw [hLw, hk, smul_smul, ← add_smul]
    have h3 : L w = (k * (a - β * k)) • u := by rw [hk, L.map_smul, h1, smul_smul]
    have hcoeff : k * (a - β * k) = β + a * k := sub_eq_zero.mp <|
      (smul_eq_zero.mp (by rw [sub_smul, ← h3, ← h2, sub_self])).resolve_right hu_ne
    linarith [mul_pos hβ (by positivity : 0 < k ^ 2 + 1)]
  let r₁ : ℝ := ‖u‖; have hr₁ : 0 < r₁ := norm_pos_iff.mpr hu_ne
  let f₁ : H := r₁⁻¹ • u
  have hf₁ : ‖f₁‖ = 1 := by simp [f₁, r₁, norm_smul, inv_mul_cancel₀ hr₁.ne']
  let p : ℝ := ⟪w, f₁⟫_ℝ; let w' : H := w - p • f₁
  have hw' : w' ≠ 0 := fun h ↦ hnw (p * r₁⁻¹) (by rw [sub_eq_zero.mp h, smul_smul])
  let r₂ : ℝ := ‖w'‖; have hr₂ : 0 < r₂ := norm_pos_iff.mpr hw'
  let f₂ : H := r₂⁻¹ • w'
  have hf₂ : ‖f₂‖ = 1 := by simp [f₂, r₂, norm_smul, inv_mul_cancel₀ hr₂.ne']
  have hof : ⟪f₁, f₂⟫_ℝ = 0 := by
    have hfw' : ⟪f₁, w'⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hf₁, one_pow, mul_one,
        real_inner_comm, sub_self]
    simp [f₂, inner_smul_right, hfw']
  have hu_eq : u = r₁ • f₁ := by simp [f₁, r₁, smul_smul, mul_inv_cancel₀ hr₁.ne']
  have hw_eq : w = p • f₁ + r₂ • f₂ := by
    have hr₂' : r₂ • f₂ = w' := by simp [f₂, r₂, smul_smul, mul_inv_cancel₀ hr₂.ne']
    rw [hr₂']; dsimp [w']; abel
  obtain ⟨hLf₁, hLf₂⟩ := orthonormal_pair_from_lin_comb L hr₁.ne' hr₂.ne' rfl rfl hu_eq hw_eq hLu
    hLw
  have hdet_f : (a - β * p / r₁) * (a + β * p / r₁) -
      (β * (r₁ ^ 2 + p ^ 2) / (r₁ * r₂)) * (-(β * r₂ / r₁)) = a ^ 2 + β ^ 2 := by
    field_simp [hr₁.ne', hr₂.ne']; ring
  exact rotate_orthonormal_pair_action L hf₁ hf₂ hof hβ hdet_f hLf₁ hLf₂

private lemma srgPoint_linear_circle_formula {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : H →ₗ[ℝ] H) {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (hLe₁ : L e₁ = a • e₁ - c • e₂) (hLe₂ : L e₂ = b • e₁ + a • e₂) (θ : ℝ) :
    ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 ∧
      srgPoint (L (Real.cos θ • e₁ + Real.sin θ • e₂)) 0
          (Real.cos θ • e₁ + Real.sin θ • e₂) 0 true =
        ⟨a + (b - c) / 2 * Real.sin (2 * θ), (b + c - (b - c) * Real.cos (2 * θ)) / 2⟩ := by
  let γ : H := Real.cos θ • e₁ + Real.sin θ • e₂
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hγ_norm : ‖γ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_add_smul_of_orthonormal he₁ he₂ horth, one_pow]; exact hsc
  refine ⟨hγ_norm, ?_⟩
  rw [srgPoint_unit_eq (L γ) hγ_norm]
  have hLγ : L γ =
      (a * Real.cos θ + b * Real.sin θ) • e₁ + (a * Real.sin θ - c * Real.cos θ) • e₂ := by
    dsimp [γ]; rw [L.map_add, L.map_smul, L.map_smul, hLe₁, hLe₂, sub_eq_add_neg, ← neg_smul,
      smul_lin_comb]
    congr 2 <;> ring
  have hinner_raw : ⟪L γ, γ⟫_ℝ = (a * Real.cos θ + b * Real.sin θ) * Real.cos θ +
      (a * Real.sin θ - c * Real.cos θ) * Real.sin θ := by
    rw [hLγ]; exact inner_add_smul_of_orthonormal he₁ he₂ horth _ _ (Real.cos θ) (Real.sin θ)
  have hinner : ⟪L γ, γ⟫_ℝ = a + (b - c) / 2 * Real.sin (2 * θ) := by
    rw [hinner_raw]; linear_combination a * hsc - ((b - c) / 2) * (Real.sin_two_mul θ)
  have hnorm_sq : ‖L γ‖ ^ 2 =
      (a * Real.cos θ + b * Real.sin θ) ^ 2 + (a * Real.sin θ - c * Real.cos θ) ^ 2 := by
    rw [hLγ]; exact norm_sq_add_smul_of_orthonormal he₁ he₂ horth _ _
  have hlag :
      ((a * Real.cos θ + b * Real.sin θ) ^ 2 + (a * Real.sin θ - c * Real.cos θ) ^ 2) *
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
        ((a * Real.cos θ + b * Real.sin θ) * Real.cos θ +
          (a * Real.sin θ - c * Real.cos θ) * Real.sin θ) ^ 2 =
        (b * Real.sin θ ^ 2 + c * Real.cos θ ^ 2) ^ 2 := by ring
  rw [hsc, mul_one] at hlag
  have him_pos : 0 < b * Real.sin θ ^ 2 + c * Real.cos θ ^ 2 := by
    have hmin : min b c ≤ b * Real.sin θ ^ 2 + c * Real.cos θ ^ 2 := by
      nlinarith [min_le_left b c, min_le_right b c, hsc,
        sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
    linarith [lt_min hb hc]
  have hsqrt : Real.sqrt (‖L γ‖ ^ 2 - ⟪L γ, γ⟫_ℝ ^ 2) =
      b * Real.sin θ ^ 2 + c * Real.cos θ ^ 2 := by
    rw [hnorm_sq, hinner_raw, hlag, Real.sqrt_sq him_pos.le]
  have him_trig : b * Real.sin θ ^ 2 + c * Real.cos θ ^ 2 =
      (b + c - (b - c) * Real.cos (2 * θ)) / 2 := by
    rw [Real.cos_two_mul]; linear_combination b * hsc
  rw [hsqrt, him_trig, hinner]

private lemma circle_exp_eq_one_not_lt (d : C(I, ℝ))
    (hd_exp : ∀ t : I, Circle.exp (d t) = 1) : ¬ d 0 < d 1 := by
  intro hlt
  let clamp : ℝ → I := fun t ↦
    ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  let g : ℝ → ℝ := fun t ↦ d (clamp t)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := (d.continuous.comp hc_cont).continuousOn
  have hc0 : clamp 0 = 0 := Subtype.ext (by norm_num [clamp])
  have hc1 : clamp 1 = 1 := Subtype.ext (by norm_num [clamp])
  obtain ⟨k₀, hk₀⟩ := Circle.exp_eq_one.mp (hd_exp 0)
  obtain ⟨k₁, hk₁⟩ := Circle.exp_eq_one.mp (hd_exp 1)
  have hk_lt : k₀ < k₁ := by
    by_contra hle; push Not at hle
    have := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr hle) Real.two_pi_pos.le
    linarith
  have hk_step : (k₀ : ℝ) + 1 ≤ k₁ := by exact_mod_cast (by omega : k₀ + 1 ≤ k₁)
  have hmem : ((k₀ : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Set.Icc (g 0) (g 1) := by
    simp only [g, hc0, hc1]
    exact ⟨by rw [hk₀]; exact mul_le_mul_of_nonneg_right (by linarith) Real.two_pi_pos.le,
      by rw [hk₁]; exact mul_le_mul_of_nonneg_right (by linarith) Real.two_pi_pos.le⟩
  obtain ⟨t, _, hdt⟩ := intermediate_value_Icc zero_le_one hg_cont hmem
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp (hd_exp (clamp t))
  have hdiv : (k : ℝ) = (k₀ : ℝ) + 1 / 2 :=
    mul_right_cancel₀ Real.two_pi_pos.ne' (hk.symm.trans hdt)
  have hR : (2 : ℝ) * (k : ℝ) = 2 * (k₀ : ℝ) + 1 := by linarith
  have hint : (2 * k : ℤ) = 2 * k₀ + 1 := by exact_mod_cast hR
  omega

private lemma circle_exp_eq_one_const_unitInterval (d : C(I, ℝ))
    (hd_exp : ∀ t : I, Circle.exp (d t) = 1) : d 1 = d 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact circle_exp_eq_one_not_lt ⟨fun t ↦ -d t, d.continuous.neg⟩
      (fun t ↦ by simp [Circle.exp_neg, hd_exp t]) (by simp [hlt])
  · exact circle_exp_eq_one_not_lt d hd_exp hgt

private lemma circleLift_sub_eq_of_eq {θ₁ θ₂ : C(I, ℝ)}
    (hexp : ∀ t : I, Circle.exp (θ₁ t) = Circle.exp (θ₂ t)) :
    θ₁ 1 - θ₁ 0 = θ₂ 1 - θ₂ 0 := by
  have heq := circle_exp_eq_one_const_unitInterval
    ⟨fun t ↦ θ₁ t - θ₂ t, θ₁.continuous.sub θ₂.continuous⟩
    fun t ↦ by simp [Circle.exp_sub, hexp t]
  dsimp at heq; linarith

private lemma circleLift_sub_eq_of_loop_homotopy {F : C(I × I, Circle)}
    (hloop : ∀ s : I, F (s, 0) = F (s, 1)) {Θ : C(I × I, ℝ)}
    (hΘ : ∀ p : I × I, Circle.exp (Θ p) = F p) :
    Θ (0, 1) - Θ (0, 0) = Θ (1, 1) - Θ (1, 0) := by
  have heq := circle_exp_eq_one_const_unitInterval
    ⟨fun s ↦ Θ (s, 1) - Θ (s, 0),
      (Θ.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (Θ.continuous.comp (continuous_id.prodMk continuous_const))⟩
    fun s ↦ by simp [Circle.exp_sub, hΘ, hloop s]
  exact heq.symm

private lemma exists_unit_orthogonal_pair {n : ℕ} (hn : 3 ≤ n)
    (e₁ e₂ : EuclideanSpace ℝ (Fin n)) :
    ∃ e₃ : EuclideanSpace ℝ (Fin n), ‖e₃‖ = 1 ∧ ⟪e₁, e₃⟫_ℝ = 0 ∧ ⟪e₂, e₃⟫_ℝ = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ({e₁, e₂} : Set _)
  have hfin_W : Module.finrank ℝ W ≤ 2 := by
    have hle := finrank_span_le_card (R := ℝ) ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin n)))
    have hcard : ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin n))).toFinset.card ≤ 2 := by
      classical
      simpa [Set.toFinset_insert, Set.toFinset_singleton] using
        Finset.card_insert_le e₁ ({e₂} : Finset (EuclideanSpace ℝ (Fin n)))
    exact hle.trans hcard
  have hsum := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  have hpos : 0 < Module.finrank ℝ Wᗮ := by omega
  have hne : Wᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hnv.ne'], ?_, ?_⟩
  · exact (inner_smul_right _ _ _).trans <| by
      rw [Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_insert e₁ {e₂})) hv_mem, mul_zero]
  · exact (inner_smul_right _ _ _).trans <| by
      rw [Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂))) hv_mem, mul_zero]

private noncomputable def unitCircleMap {X : Type*} [TopologicalSpace X] (f : C(X, ℂ))
    (hf : ∀ x : X, f x ≠ 0) : C(X, Circle) where
  toFun x := ⟨f x / (‖f x‖ : ℂ), by
    change f x / (‖f x‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hf x))]⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) fun x ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf x))) _

private lemma unitCircleMap_coe_eq_of_eq {X : Type*} [TopologicalSpace X] {f : C(X, ℂ)}
    (hf : ∀ x : X, f x ≠ 0) {x y : X} (hxy : f x = f y) :
    unitCircleMap f hf x = unitCircleMap f hf y :=
  Subtype.ext (congrArg (fun z : ℂ ↦ z / (‖z‖ : ℂ)) hxy)

private lemma existsUnique_circle_lift_square (F : C(I × I, Circle)) :
    ∃ Θ : C(I × I, ℝ), ∀ p : I × I, Circle.exp (Θ p) = F p := by
  have hcI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have hlpcI : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨Θ, ⟨_, hΘ⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F (0, 0) (Complex.arg (F (0, 0) : ℂ)) (Circle.exp_arg _)
  exact ⟨Θ, fun p ↦ congrFun hΘ p⟩

private lemma winding_homotopy_absurd {r y₀ : ℝ} (hr : r ≠ 0) (hy₀_pos : 0 < y₀)
    (hy₀_lt : y₀ < |r|) {Θ₀ : C(I, ℝ)}
    (hΘ₀ : ∀ t : I, (Circle.exp (Θ₀ t) : ℂ) =
      ⟨r * Real.sin (4 * Real.pi * (t : ℝ)), y₀ - r * Real.cos (4 * Real.pi * (t : ℝ))⟩ /
        (‖(⟨r * Real.sin (4 * Real.pi * (t : ℝ)),
          y₀ - r * Real.cos (4 * Real.pi * (t : ℝ))⟩ : ℂ)‖ : ℂ))
    (hwind : Θ₀ 1 - Θ₀ 0 = 0) : False := by
  let kFun : I × I → ℂ := fun p ↦
    ⟨r * Real.sin (4 * Real.pi * (p.2 : ℝ)),
      (1 - (p.1 : ℝ)) * y₀ - r * Real.cos (4 * Real.pi * (p.2 : ℝ))⟩
  have hk_eq : kFun = fun p ↦ ((r * Real.sin (4 * Real.pi * (p.2 : ℝ)) : ℝ) : ℂ) +
      (((1 - (p.1 : ℝ)) * y₀ - r * Real.cos (4 * Real.pi * (p.2 : ℝ)) : ℝ) : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;>
      (simp only [kFun, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring)
  let K : C(I × I, ℂ) := ⟨kFun, by rw [hk_eq]; fun_prop⟩
  have hK_ne : ∀ p : I × I, K p ≠ 0 := fun p hp ↦ by
    have hre : r * Real.sin (4 * Real.pi * (p.2 : ℝ)) = 0 := congrArg Complex.re hp
    have him : (1 - (p.1 : ℝ)) * y₀ - r * Real.cos (4 * Real.pi * (p.2 : ℝ)) = 0 :=
      congrArg Complex.im hp
    have hsin : Real.sin (4 * Real.pi * (p.2 : ℝ)) = 0 := (mul_eq_zero.mp hre).resolve_left hr
    have hcos_sq : Real.cos (4 * Real.pi * (p.2 : ℝ)) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (4 * Real.pi * (p.2 : ℝ)),
        show Real.sin (4 * Real.pi * (p.2 : ℝ)) ^ 2 = 0 by rw [hsin]; ring]
    have hcos_abs : |Real.cos (4 * Real.pi * (p.2 : ℝ))| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hcos_sq, one_pow]
    have habs_eq : |(1 - (p.1 : ℝ)) * y₀| = |r| := by
      rw [sub_eq_zero.mp him, abs_mul, hcos_abs, mul_one]
    have hle : |(1 - (p.1 : ℝ)) * y₀| ≤ y₀ := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr p.1.2.2), abs_of_pos hy₀_pos]
      exact mul_le_of_le_one_left hy₀_pos.le (by linarith [p.1.2.1])
    linarith
  let F₂ : C(I × I, Circle) := unitCircleMap K hK_ne
  have hF₂_loop : ∀ s : I, F₂ (s, 0) = F₂ (s, 1) := fun s ↦ by
    apply unitCircleMap_coe_eq_of_eq hK_ne
    have h4pi_sin : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, Real.sin_two_mul,
        Real.sin_two_pi, mul_zero, zero_mul]
    have h4pi_cos : Real.cos (4 * Real.pi) = 1 := by
      rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, Real.cos_two_mul,
        Real.cos_two_pi]; norm_num
    apply Complex.ext <;> dsimp [K, kFun] <;>
      simp only [mul_zero, mul_one, Real.sin_zero, Real.cos_zero, h4pi_sin, h4pi_cos]
  obtain ⟨Θ₂, hΘ₂⟩ := existsUnique_circle_lift_square F₂
  have hΘ₂_bot : Θ₂ (0, 1) - Θ₂ (0, 0) = 0 := by
    let θ₁ : C(I, ℝ) :=
      ⟨fun t ↦ Θ₂ (0, t), Θ₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hexp : ∀ t : I, Circle.exp (θ₁ t) = Circle.exp (Θ₀ t) := fun t ↦ by
      dsimp [θ₁]; rw [hΘ₂ (0, t)]; apply Subtype.ext; rw [hΘ₀ t]
      change (K (0, t) : ℂ) / (‖K (0, t)‖ : ℂ) = _
      have hK0 : K (0, t) =
          ⟨r * Real.sin (4 * Real.pi * (t : ℝ)), y₀ - r * Real.cos (4 * Real.pi * (t : ℝ))⟩ := by
        apply Complex.ext <;> simp [K, kFun]
      rw [hK0]
    simpa [θ₁, hwind] using circleLift_sub_eq_of_eq hexp
  have hΘ₂_top_zero : Θ₂ (1, 1) - Θ₂ (1, 0) = 0 := by
    rw [← circleLift_sub_eq_of_loop_homotopy hF₂_loop hΘ₂, hΘ₂_bot]
  let θ₀ : ℝ := if 0 < r then -Real.pi / 2 else Real.pi / 2
  let θ₃ : C(I, ℝ) := ⟨fun t ↦ θ₀ + 4 * Real.pi * (t : ℝ), by fun_prop⟩
  have hdiv_real : ∀ (x y c : ℝ), ((⟨x, y⟩ : ℂ) / (c : ℂ)) = ⟨x / c, y / c⟩ := fun x y c ↦ by
    by_cases hc : c = 0
    · subst hc; apply Complex.ext <;> simp
    · apply Complex.ext <;>
        (simp [Complex.div_re, Complex.div_im, Complex.normSq_ofReal]; field_simp)
  have hexp_top : ∀ t : I, Circle.exp (Θ₂ (1, t)) = Circle.exp (θ₃ t) := fun t ↦ by
    rw [hΘ₂ (1, t)]; apply Subtype.ext
    have hnormK : ‖K (1, t)‖ = |r| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, sq_abs]
      dsimp [K, kFun]; rw [sub_self, zero_mul, zero_sub]
      linear_combination r ^ 2 * (Real.sin_sq_add_cos_sq (4 * Real.pi * (t : ℝ)))
    change (K (1, t) : ℂ) / (‖K (1, t)‖ : ℂ) = (Circle.exp (θ₃ t) : ℂ)
    rw [hnormK, Circle.coe_exp, Complex.exp_mul_I]
    have hK1_eq : K (1, t) =
        ⟨r * Real.sin (4 * Real.pi * (t : ℝ)), -r * Real.cos (4 * Real.pi * (t : ℝ))⟩ := by
      apply Complex.ext
      · dsimp [K, kFun]
      · dsimp [K, kFun]; norm_num
    rw [hK1_eq, hdiv_real]
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · have hθ : θ₃ t = 4 * Real.pi * (t : ℝ) + Real.pi / 2 := by
        simp [θ₃, θ₀, hr_neg.not_gt]; ring
      rw [hθ, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_of_neg hr_neg]
      apply Complex.ext <;>
        (simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
          zero_add, mul_one]; field_simp [hr]; ring)
    · have hθ : θ₃ t = 4 * Real.pi * (t : ℝ) - Real.pi / 2 := by
        simp [θ₃, θ₀, hr_pos]; ring
      rw [hθ, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, abs_of_pos hr_pos]
      apply Complex.ext <;>
        (simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
          zero_add, mul_one]; field_simp [hr]; ring)
  let θ₂_top : C(I, ℝ) :=
    ⟨fun t ↦ Θ₂ (1, t), Θ₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h4pi : Θ₂ (1, 1) - Θ₂ (1, 0) = 4 * Real.pi := by
    simpa [θ₂_top, θ₃] using circleLift_sub_eq_of_eq (θ₁ := θ₂_top) (θ₂ := θ₃) hexp_top
  linarith [Real.pi_pos]

private lemma srg_nonreal_of_three_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : H →ₗ[ℝ] H) (hL_cont : Continuous L) {e₁ e₂ e₃ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (h13 : ⟪e₁, e₃⟫_ℝ = 0) (h23 : ⟪e₂, e₃⟫_ℝ = 0)
    {a b c β : ℝ} (hb : 0 < b) (hc : 0 < c) (hβ : 0 < β) (hbc : b * c = β ^ 2)
    (hLe₁ : L e₁ = a • e₁ - c • e₂) (hLe₂ : L e₂ = b • e₁ + a • e₂) :
    (⟨a, β⟩ : ℂ) ∈ finiteSRG (ofFun L) := by
  by_cases hbeq : b = c
  · subst hbeq; have hbb : b = β := by nlinarith
    have hpt := (srgPoint_linear_circle_formula L hb hb he₁ he₂ h12 hLe₁ hLe₂ 0).2
    simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero, mul_zero,
      sub_self, mul_one] at hpt
    rw [show (b + b - 0) / 2 = b by ring, hbb] at hpt
    exact (mem_finiteSRG_ofFun_linearMap_iff L ⟨a, β⟩).mpr ⟨e₁, he₁, Or.inl hpt.symm⟩
  · by_contra hnot
    let μ : ℂ := ⟨a, β⟩
    have hspec_ne : ∀ x : H, ‖x‖ = 1 → srgPoint (L x) 0 x 0 true ≠ μ :=
      fun x hx heq ↦ hnot ((mem_finiteSRG_ofFun_linearMap_iff L μ).mpr ⟨x, hx, Or.inl heq.symm⟩)
    let zMap : C(H, ℂ) :=
      { toFun := fun x ↦ (⟪L x, x⟫_ℝ : ℂ) +
          (Real.sqrt (‖L x‖ ^ 2 - ⟪L x, x⟫_ℝ ^ 2) : ℂ) * Complex.I
        continuous_toFun := by fun_prop }
    have hzMap_eq : ∀ {x : H}, ‖x‖ = 1 → zMap x = srgPoint (L x) 0 x 0 true :=
      fun hx ↦ by rw [srgPoint_unit_eq (L _) hx]; apply Complex.ext <;> simp [zMap]
    let γ : ℝ → H := fun θ ↦ Real.cos θ • e₁ + Real.sin θ • e₂
    let Hmap : C(I × I, H) :=
      { toFun := fun p ↦ Real.cos (Real.pi / 2 * (p.1 : ℝ)) • γ (2 * Real.pi * (p.2 : ℝ)) +
          Real.sin (Real.pi / 2 * (p.1 : ℝ)) • e₃
        continuous_toFun := by fun_prop }
    have hH_norm : ∀ p : I × I, ‖Hmap p‖ = 1 := fun p ↦ by
      have hγ_norm : ‖γ (2 * Real.pi * (p.2 : ℝ))‖ = 1 :=
        (srgPoint_linear_circle_formula L hb hc he₁ he₂ h12 hLe₁ hLe₂ _).1
      have hγ_orth : ⟪γ (2 * Real.pi * (p.2 : ℝ)), e₃⟫_ℝ = 0 := by
        simp [γ, inner_add_left, inner_smul_left, h13, h23]
      change ‖Real.cos (Real.pi / 2 * (p.1 : ℝ)) • γ (2 * Real.pi * (p.2 : ℝ)) +
          Real.sin (Real.pi / 2 * (p.1 : ℝ)) • e₃‖ = 1
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        norm_sq_add_smul_of_orthonormal hγ_norm he₃ hγ_orth, one_pow]
      exact Real.cos_sq_add_sin_sq _
    let g₁ : C(I × I, ℂ) :=
      { toFun := fun p ↦ zMap (Hmap p) - μ
        continuous_toFun := (zMap.continuous.comp Hmap.continuous).sub continuous_const }
    have hg₁_ne : ∀ p : I × I, g₁ p ≠ 0 := fun p hp ↦
      hspec_ne (Hmap p) (hH_norm p) (by rw [← hzMap_eq (hH_norm p)]; exact sub_eq_zero.mp hp)
    let F₁ : C(I × I, Circle) := unitCircleMap g₁ hg₁_ne
    have hF₁_loop : ∀ s : I, F₁ (s, 0) = F₁ (s, 1) := fun s ↦ by
      apply unitCircleMap_coe_eq_of_eq hg₁_ne
      have hH01 : Hmap (s, 0) = Hmap (s, 1) := by dsimp [Hmap]; simp [γ]
      dsimp [g₁]; rw [hH01]
    obtain ⟨Θ₁, hΘ₁⟩ := existsUnique_circle_lift_square F₁
    have hΘ₁_top : Θ₁ (1, 1) - Θ₁ (1, 0) = 0 := by
      let θ₁ : C(I, ℝ) :=
        ⟨fun t ↦ Θ₁ (1, t), Θ₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
      let θ₂ : C(I, ℝ) := ContinuousMap.const I (Θ₁ (1, 0))
      have hexp : ∀ t : I, Circle.exp (θ₁ t) = Circle.exp (θ₂ t) := fun t ↦ by
        dsimp [θ₁, θ₂]; rw [hΘ₁ (1, t), hΘ₁ (1, 0)]
        apply unitCircleMap_coe_eq_of_eq hg₁_ne
        have hH1 : ∀ u : I, Hmap (1, u) = e₃ := fun u ↦ by simp [Hmap]
        dsimp [g₁]; rw [hH1 t, hH1 0]
      simpa [θ₁, θ₂] using circleLift_sub_eq_of_eq hexp
    have hΘ₁_bot : Θ₁ (0, 1) - Θ₁ (0, 0) = 0 := by
      rw [circleLift_sub_eq_of_loop_homotopy hF₁_loop hΘ₁, hΘ₁_top]
    let r : ℝ := (b - c) / 2; let y₀ : ℝ := (b + c) / 2 - β
    have hr_ne : r ≠ 0 := fun h ↦ hbeq (by dsimp [r] at h; linarith)
    have hy₀_pos : 0 < y₀ := by
      have hdiff : ((b + c) / 2) ^ 2 - β ^ 2 = r ^ 2 := by dsimp [r]; rw [← hbc]; ring
      have hsq : β ^ 2 < ((b + c) / 2) ^ 2 := by linarith [sq_pos_iff.mpr hr_ne]
      have hlt : β < (b + c) / 2 := by nlinarith
      dsimp [y₀]; linarith
    have hy₀_lt : y₀ < |r| := by
      have hdiff : r ^ 2 - y₀ ^ 2 = 2 * β * y₀ := by dsimp [r, y₀]; linear_combination -hbc
      have hsq : y₀ ^ 2 < |r| ^ 2 := by
        rw [sq_abs]; linarith [mul_pos (mul_pos two_pos hβ) hy₀_pos]
      nlinarith [abs_pos.mpr hr_ne]
    let Θ₀ : C(I, ℝ) :=
      ⟨fun t ↦ Θ₁ (0, t), Θ₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
    refine winding_homotopy_absurd hr_ne hy₀_pos hy₀_lt (Θ₀ := Θ₀) (fun t ↦ ?_) hΘ₁_bot
    have hexp := congrArg (Subtype.val : Circle → ℂ) (hΘ₁ (0, t))
    have hg0 : g₁ (0, t) =
        ⟨r * Real.sin (4 * Real.pi * (t : ℝ)), y₀ - r * Real.cos (4 * Real.pi * (t : ℝ))⟩ := by
      have hH0 : Hmap (0, t) = γ (2 * Real.pi * (t : ℝ)) := by simp [Hmap]
      have hform :=
        srgPoint_linear_circle_formula L hb hc he₁ he₂ h12 hLe₁ hLe₂ (2 * Real.pi * (t : ℝ))
      dsimp [g₁]; rw [hzMap_eq (hH_norm (0, t)), hH0, hform.2]
      apply Complex.ext <;> [dsimp [μ, r]; dsimp [μ, r, y₀]] <;>
        rw [show 2 * (2 * Real.pi * (t : ℝ)) = 4 * Real.pi * (t : ℝ) by ring] <;> ring
    change ((Circle.exp (Θ₁ (0, t)) : Circle) : ℂ) = _
    rw [hexp]; change (g₁ (0, t) : ℂ) / (‖g₁ (0, t)‖ : ℂ) = _; rw [hg0]

/-- Eigenvalue inclusion in the Scaled Relative Graph: for any real `n × n` matrix `A` with
`n = 1` or `3 ≤ n`, every complex eigenvalue `μ ∈ matrixComplexSpectrum A` belongs to
`finiteSRG (matrixEuclideanOp A)`. -/
theorem matrixComplexSpectrum_subset_finiteSRG {n : ℕ} (hn : n = 1 ∨ 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixComplexSpectrum A ⊆ finiteSRG (matrixEuclideanOp A) := by
  intro μ hμ; rw [matrixEuclideanOp_eq_ofFun]
  by_cases him : μ.im = 0
  · obtain ⟨v, hv_ne, hv⟩ := mem_matrixComplexSpectrum_iff.mp hμ
    have hμ_coe : μ = (μ.re : ℂ) := Complex.ext rfl him
    rw [hμ_coe] at hv ⊢
    obtain ⟨u₀, hu₀_ne, hu₀⟩ := exists_real_eigenvector_of_im_eq_zero hv_ne hv
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u₀
    have hu_ne : u ≠ 0 := fun h ↦ hu₀_ne (by
      ext i; exact congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h)
    let x : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have hx_norm : ‖x‖ = 1 := by
      simp [x, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hu_ne).ne']
    have hLu : matrixEuclideanLinearMap A u = μ.re • u := by
      apply WithLp.ofLp_injective 2; simpa [matrixEuclideanLinearMap, u] using hu₀
    have hLx : matrixEuclideanLinearMap A x = μ.re • x := by
      rw [show x = ‖u‖⁻¹ • u from rfl, map_smul, hLu, smul_comm]
    have hsrg : srgPoint (matrixEuclideanLinearMap A x) 0 x 0 true = (μ.re : ℂ) := by
      rw [srgPoint_unit_eq (matrixEuclideanLinearMap A x) hx_norm, hLx, inner_smul_left,
        real_inner_self_eq_norm_sq, hx_norm, one_pow, mul_one, conj_trivial, norm_smul,
        Real.norm_eq_abs, hx_norm, mul_one, sq_abs, sub_self, Real.sqrt_zero]
      exact Complex.ext rfl rfl
    exact (mem_finiteSRG_ofFun_linearMap_iff (matrixEuclideanLinearMap A) (μ.re : ℂ)).mpr
      ⟨x, hx_norm, Or.inl hsrg.symm⟩
  · have hn3 : 3 ≤ n := by
      rcases hn with rfl | h3
      · exfalso; obtain ⟨v, hv_ne, hv⟩ := mem_matrixComplexSpectrum_iff.mp hμ
        have hv0 : v 0 ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ by fin_cases i; exact h)
        have h0 := congrFun hv 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
          Pi.smul_apply, smul_eq_mul] at h0
        have hμ_eq : μ = (A 0 0 : ℂ) := mul_right_cancel₀ hv0 (by linear_combination h0.symm)
        exact him (by simp [hμ_eq])
      · exact h3
    suffices hpos : ∀ (ν : ℂ), 0 < ν.im → ν ∈ matrixComplexSpectrum A →
        ν ∈ finiteSRG (ofFun (matrixEuclideanLinearMap A)) by
      rcases lt_or_gt_of_ne him with him_neg | him_pos
      · exact conj_mem_finiteSRG_iff.mp
          (hpos (conj μ) (by simp [him_neg]) (conj_mem_matrixComplexSpectrum_iff.mpr hμ))
      · exact hpos μ him_pos hμ
    intro ν hν_pos hν_spec
    obtain ⟨v, hv_ne, hv⟩ := mem_matrixComplexSpectrum_iff.mp hν_spec
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (v i).re)
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (v i).im)
    have hne_uw : u ≠ 0 ∨ w ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hv_ne; ext i; exact Complex.ext
        (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hboth.1)
        (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hboth.2)
    have hLu : matrixEuclideanLinearMap A u = ν.re • u - ν.im • w := by
      apply WithLp.ofLp_injective 2; ext i
      simpa [matrixEuclideanLinearMap, u, w, Matrix.mulVec, dotProduct, Complex.mul_re] using
        congrArg Complex.re (congrFun hv i)
    have hLw : matrixEuclideanLinearMap A w = ν.im • u + ν.re • w := by
      apply WithLp.ofLp_injective 2; ext i
      simpa [matrixEuclideanLinearMap, u, w, Matrix.mulVec, dotProduct, Complex.mul_im, add_comm]
        using congrArg Complex.im (congrFun hv i)
    obtain ⟨e₁, e₂, b, c, he₁, he₂, h12, hb, hc, hbc, hLe₁, hLe₂⟩ :=
      exists_orthonormal_pair_action (matrixEuclideanLinearMap A) hν_pos hne_uw hLu hLw
    obtain ⟨e₃, he₃, h13, h23⟩ := exists_unit_orthogonal_pair hn3 e₁ e₂
    have hmem := srg_nonreal_of_three_le (matrixEuclideanLinearMap A)
      (matrixEuclideanLinearMap A).continuous_of_finiteDimensional he₁ he₂ he₃ h12 h13 h23
      hb hc hν_pos hbc hLe₁ hLe₂
    rwa [show (⟨ν.re, ν.im⟩ : ℂ) = ν from Complex.ext rfl rfl] at hmem

/-- Extended-complex eigenvalue inclusion in the Scaled Relative Graph: for any real `n × n`
matrix `A` with `n = 1` or `3 ≤ n`, the image of `matrixComplexSpectrum A` in `OnePoint ℂ` is
contained in `srg (matrixEuclideanOp A)`. -/
theorem coe_image_matrixComplexSpectrum_subset_srg {n : ℕ} (hn : n = 1 ∨ 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ((↑) : ℂ → OnePoint ℂ) '' matrixComplexSpectrum A ⊆ srg (matrixEuclideanOp A) := by
  rintro _ ⟨μ, hμ, rfl⟩
  exact coe_mem_srg_iff.mpr (mem_finiteSRG_iff.mp (matrixComplexSpectrum_subset_finiteSRG hn A hμ))

end EigenvalueInclusion

/-! ### Sharpness Counterexample at `n = 2` and `n = 3` Non-Vacuity Witness -/

section Witnesses

/-- Explicit `2 × 2` sharpness counterexample to complex eigenvalue inclusion in the SRG: the
matrix `[[0, 2], [-1/2, 0]]` has eigenvalue `Complex.I`, yet `Complex.I` lies outside its finite
SRG. -/
theorem complex_I_witness_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 2], ![-1 / 2, 0]]
    Complex.I ∈ matrixComplexSpectrum A ∧ Complex.I ∉ finiteSRG (matrixEuclideanOp A) := by
  dsimp only; refine ⟨?_, ?_⟩
  · refine mem_matrixComplexSpectrum_iff.mpr ⟨![2, Complex.I], ?_, ?_⟩
    · intro h0; have h := congrFun h0 0; norm_num at h
    · ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [matrixEuclideanOp_eq_ofFun, mem_finiteSRG_ofFun_linearMap_iff]
    rintro ⟨x, hx_norm, hx_eq⟩
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx_norm
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 2], ![-1 / 2, 0]]
    have hre : ⟪matrixEuclideanLinearMap A₂ x, x⟫_ℝ = 0 := by
      rcases hx_eq with h | h <;>
        have hr := (congrArg Complex.re h).symm <;>
        simpa [A₂, srgPoint_re _ 0 hx0, hx_norm] using hr
    have hnorm : ‖matrixEuclideanLinearMap A₂ x‖ = 1 := by
      rcases hx_eq with h | h <;>
        have hn := (congrArg norm h).symm <;>
        simpa [A₂, norm_srgPoint, hx_norm] using hn
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have hs := EuclideanSpace.real_norm_sq_eq x
      rw [hx_norm, one_pow, Fin.sum_univ_two] at hs; exact hs.symm
    have hinner :
        ⟪matrixEuclideanLinearMap (Matrix.of ![![(0 : ℝ), 2], ![-1 / 2, 0]]) x, x⟫_ℝ =
          (3 / 2 : ℝ) * x 0 * x 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [matrixEuclideanLinearMap, dotProduct, Fin.sum_univ_two]; ring
    have hLx_sq :
        ‖matrixEuclideanLinearMap (Matrix.of ![![(0 : ℝ), 2], ![-1 / 2, 0]]) x‖ ^ 2 =
          4 * x 1 ^ 2 + (1 / 4 : ℝ) * x 0 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [matrixEuclideanLinearMap, dotProduct, Fin.sum_univ_two]; ring
    rw [hnorm, one_pow] at hLx_sq; rw [hinner] at hre
    rcases mul_eq_zero.mp hre with h0 | h1
    · have hx0z : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      rw [hx0z] at hx_sq hLx_sq; linarith
    · rw [h1] at hx_sq hLx_sq; linarith

/-- Sharpness of dimension hypothesis in `matrixComplexSpectrum_subset_finiteSRG`: the inclusion
fails for general `2 × 2` real matrices. -/
theorem not_matrixComplexSpectrum_subset_finiteSRG_two :
    ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      matrixComplexSpectrum A ⊆ finiteSRG (matrixEuclideanOp A) :=
  fun h ↦ complex_I_witness_two.2 (h _ complex_I_witness_two.1)

/-- Explicit `3 × 3` witness with non-real eigenvalue `1 + 2i` belonging to both
`matrixComplexSpectrum` and `finiteSRG`. -/
theorem nonreal_eigenvalue_witness_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(1 : ℝ), 4, 0], ![-1, 1, 0], ![0, 0, 3]]
    1 + 2 * Complex.I ∈ matrixComplexSpectrum A ∧
      1 + 2 * Complex.I ∈ finiteSRG (matrixEuclideanOp A) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 4, 0], ![-1, 1, 0], ![0, 0, 3]]
  have hspec : 1 + 2 * Complex.I ∈ matrixComplexSpectrum A := by
    refine mem_matrixComplexSpectrum_iff.mpr ⟨![2, Complex.I, 0], ?_, ?_⟩
    · intro h0; have h := congrFun h0 0; norm_num at h
    · ext i; fin_cases i
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring_nf
        rw [Complex.I_sq]; ring
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨hspec, matrixComplexSpectrum_subset_finiteSRG (Or.inr le_rfl) A hspec⟩

/-- Non-vacuity witness for `matrixComplexSpectrum_subset_finiteSRG` at `n = 3`: there exists a
real `3 × 3` matrix with a non-real eigenvalue in its finite SRG. -/
theorem exists_nonreal_eigenvalue_mem_finiteSRG_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℂ),
      μ.im ≠ 0 ∧ μ ∈ matrixComplexSpectrum A ∧ μ ∈ finiteSRG (matrixEuclideanOp A) :=
  ⟨Matrix.of ![![(1 : ℝ), 4, 0], ![-1, 1, 0], ![0, 0, 3]], 1 + 2 * Complex.I,
    by simp, nonreal_eigenvalue_witness_three.1, nonreal_eigenvalue_witness_three.2⟩

end Witnesses

/-! ### Stewart's Theorem in Real Inner Product Spaces -/

section Stewart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Stewart's cevian identity** in any real inner product space: for `D = θ • A + (1 - θ) • B`,
`‖C - D‖ ^ 2 = θ * ‖C - A‖ ^ 2 + (1 - θ) * ‖C - B‖ ^ 2 - θ * (1 - θ) * ‖A - B‖ ^ 2`. -/
theorem stewart_cevian_identity (A B C : H) (θ : ℝ) :
    let D := θ • A + (1 - θ) • B
    ‖C - D‖ ^ 2 =
      θ * ‖C - A‖ ^ 2 + (1 - θ) * ‖C - B‖ ^ 2 - θ * (1 - θ) * ‖A - B‖ ^ 2 := by
  dsimp only
  have hCD : C - (θ • A + (1 - θ) • B) = θ • (C - A) + (1 - θ) • (C - B) := by module
  have hAB : A - B = (C - B) - (C - A) := by abel
  have hnorm_AB : ‖A - B‖ ^ 2 = ‖C - B‖ ^ 2 - 2 * ⟪C - A, C - B⟫_ℝ + ‖C - A‖ ^ 2 := by
    rw [hAB, norm_sub_sq_real, real_inner_comm (C - B) (C - A)]
  rw [hCD, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial, hnorm_AB]
  ring

/-- **Stewart's segment-length identity** in any real inner product space: for `θ ∈ [0, 1]` and
`D = θ • A + (1 - θ) • B`,
`‖C - A‖ ^ 2 * ‖D - B‖ + ‖C - B‖ ^ 2 * ‖A - D‖ = ‖A - B‖ * (‖C - D‖ ^ 2 + ‖A - D‖ * ‖D - B‖)`. -/
theorem stewart_length_identity (A B C : H) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let D := θ • A + (1 - θ) • B
    ‖C - A‖ ^ 2 * ‖D - B‖ + ‖C - B‖ ^ 2 * ‖A - D‖ =
      ‖A - B‖ * (‖C - D‖ ^ 2 + ‖A - D‖ * ‖D - B‖) := by
  dsimp only
  have hAD : ‖A - (θ • A + (1 - θ) • B)‖ = (1 - θ) * ‖A - B‖ := by
    rw [show A - (θ • A + (1 - θ) • B) = (1 - θ) • (A - B) from by module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  have hDB : ‖(θ • A + (1 - θ) • B) - B‖ = θ * ‖A - B‖ := by
    rw [show (θ • A + (1 - θ) • B) - B = θ • (A - B) from by module,
      norm_smul, Real.norm_of_nonneg hθ.1]
  have hcev := stewart_cevian_identity A B C θ
  dsimp only at hcev
  rw [hAD, hDB, hcev]
  ring

end Stewart

/-! ### Degenerate SRG-Full Operator Class `𝒜_null` -/

section NullClass

universe u

/-- The degenerate SRG-full operator class `𝒜_null` consisting of bundled Hilbert-space operators
whose graph contains at most one input-output pair. -/
def nullClass : Set HilbertOperator.{u} := {A | (graph A.op).Subsingleton}

/-- Definitional unfolding of `nullClass`. -/
theorem nullClass_def : nullClass.{u} = {A | (graph A.op).Subsingleton} := rfl

/-- Membership characterization for `nullClass`. -/
@[simp, grind =] theorem mem_nullClass_iff {A : HilbertOperator.{u}} :
    A ∈ nullClass.{u} ↔ (graph A.op).Subsingleton := Iff.rfl

/-- Homogeneous representation of `nullClass` by `h(a, b, c) = a + b + |c|`. -/
theorem representsClass_nullClass : RepresentsClass (fun a b c ↦ a + b + |c|) nullClass.{u} :=
  representsClass_iff.mpr fun A ↦ by
    rw [mem_nullClass_iff]
    constructor
    · intro hsub x y u v hu hv
      have heq := hsub (mem_graph_iff (p := (x, u)).mpr hu) (mem_graph_iff (p := (y, v)).mpr hv)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp
    · intro hineq ⟨x, u⟩ hp ⟨y, v⟩ hq
      have h := hineq (mem_graph_iff.mp hp) (mem_graph_iff.mp hq)
      have huv_sq : ‖u - v‖ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖x - y‖, abs_nonneg ⟪u - v, x - y⟫_ℝ]) (sq_nonneg _)
      have hxy_sq : ‖x - y‖ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖u - v‖, abs_nonneg ⟪u - v, x - y⟫_ℝ]) (sq_nonneg _)
      exact Prod.ext (norm_sub_eq_zero_iff.mp (sq_eq_zero_iff.mp hxy_sq))
        (norm_sub_eq_zero_iff.mp (sq_eq_zero_iff.mp huv_sq))

/-- The degenerate operator class `nullClass` is SRG-full. -/
theorem isSRGFull_nullClass : IsSRGFull nullClass.{u} :=
  isSRGFull_of_representsClass
    (isNonnegHomogeneous3_iff.mpr fun θ hθ a b c ↦ by rw [abs_mul, abs_of_nonneg hθ]; ring)
    representsClass_nullClass

/-- The Scaled Relative Graph of `nullClass` is empty. -/
@[simp] theorem classSRG_nullClass : classSRG nullClass.{u} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  obtain ⟨A, hA, hzA⟩ := mem_classSRG_iff.mp hz
  rw [mem_nullClass_iff] at hA
  have hsv : IsAtMostSingleValued A.op := isAtMostSingleValued_iff.mpr fun x u hu v hv ↦
    congrArg Prod.snd (hA (mem_graph_iff (p := (x, u)).mpr hu) (mem_graph_iff (p := (x, v)).mpr hv))
  have hdom : (effectiveDomain A.op).Subsingleton := fun x hx y hy ↦ by
    obtain ⟨u, hu⟩ := mem_effectiveDomain_iff.mp hx
    obtain ⟨v, hv⟩ := mem_effectiveDomain_iff.mp hy
    exact congrArg Prod.fst
      (hA (mem_graph_iff (p := (x, u)).mpr hu) (mem_graph_iff (p := (y, v)).mpr hv))
  rw [srg_eq_empty_iff.mpr ⟨hsv, hdom⟩] at hzA
  exact hzA

/-- Although `classSRG nullClass = ∅`, the operator class `nullClass` itself is nonempty. -/
theorem nonempty_nullClass : (nullClass.{u}).Nonempty :=
  ⟨HilbertOperator.of (fun _ : EuclideanSpace ℝ (ULift.{u} (Fin 2)) ↦ (∅ : Set _)),
    mem_nullClass_iff.mpr fun _ hp ↦ False.elim (mem_graph_iff.mp hp)⟩

/-- An operator belongs to `nullClass` iff either its effective domain is empty or its effective
domain and output set at that point are singletons. -/
theorem mem_nullClass_iff_effectiveDomain_eq_empty_or_singleton {A : HilbertOperator.{u}} :
    A ∈ nullClass.{u} ↔
      effectiveDomain A.op = ∅ ∨ ∃ x y : A.Space, effectiveDomain A.op = {x} ∧ A.op x = {y} := by
  rw [mem_nullClass_iff]
  constructor
  · intro hsub
    rcases (effectiveDomain A.op).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
    · exact Or.inl hempty
    · obtain ⟨y, hy⟩ := mem_effectiveDomain_iff.mp hx
      refine Or.inr ⟨x, y, ?_, ?_⟩
      · ext z; simp only [Set.mem_singleton_iff]
        refine ⟨fun hz ↦ ?_, fun hzx ↦ hzx ▸ hx⟩
        obtain ⟨w, hw⟩ := mem_effectiveDomain_iff.mp hz
        exact congrArg Prod.fst
          (hsub (mem_graph_iff (p := (z, w)).mpr hw) (mem_graph_iff (p := (x, y)).mpr hy))
      · ext w; simp only [Set.mem_singleton_iff]
        exact ⟨fun hw ↦ congrArg Prod.snd
            (hsub (mem_graph_iff (p := (x, w)).mpr hw) (mem_graph_iff (p := (x, y)).mpr hy)),
          fun hwy ↦ hwy ▸ hy⟩
  · rintro (hempty | ⟨x, y, hdom, hAx⟩) ⟨x₁, u₁⟩ hp₁ ⟨x₂, u₂⟩ hp₂
    · have hx₁ : x₁ ∈ effectiveDomain A.op := mem_effectiveDomain_iff.mpr ⟨u₁, mem_graph_iff.mp hp₁⟩
      rw [hempty] at hx₁; exact False.elim hx₁
    · have hu₁ : u₁ ∈ A.op x₁ := mem_graph_iff.mp hp₁
      have hu₂ : u₂ ∈ A.op x₂ := mem_graph_iff.mp hp₂
      have hx₁ : x₁ ∈ effectiveDomain A.op := mem_effectiveDomain_iff.mpr ⟨u₁, hu₁⟩
      have hx₂ : x₂ ∈ effectiveDomain A.op := mem_effectiveDomain_iff.mpr ⟨u₂, hu₂⟩
      rw [hdom, Set.mem_singleton_iff] at hx₁ hx₂; subst hx₁; subst hx₂
      rw [hAx, Set.mem_singleton_iff] at hu₁ hu₂; subst hu₁; subst hu₂; rfl

end NullClass

end Papers.arxiv_1902_09788
