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

import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Non-Vacuity Witness for the Multivariate Cramér–Rao Bound

Constructs a concrete `2 × 2` single-path mmWave array instance (`N_t = N_r = P = Q = 2`, `M = 1`)
with normalized Hadamard beams `U = V` and unit noise variance `σ² = 1` where `beamFisherMatrix`
is strictly symmetric positive definite (`[[4 π², -2 π², 0], [-2 π², 4 π², 0], [0, 0, 8]]`) and
the linear score estimator `T(y) = η + J_θ⁻¹ S(y)` satisfies all regularity, `L²`, unbiasedness,
and sensitivity hypotheses of `cramerRao_obsLikelihoodMeasure` (Section IV.B, `(42)`).
-/

public section

namespace Papers.arxiv_1907_02197

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix Topology

noncomputable section

private lemma dotProduct_fin2_prod (x y : Fin 2 × Fin 2 → ℂ) :
    x ⬝ᵥ y = x (0, 0) * y (0, 0) + x (0, 1) * y (0, 1) +
      x (1, 0) * y (1, 0) + x (1, 1) * y (1, 1) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
  ring

private lemma sqrt2_inv_sq_witness :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
  norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Concrete non-vacuity witness for `cramerRao_obsLikelihoodMeasure`: for a `2 × 2` single-path
mmWave array (`N_t = N_r = P = Q = 2`, `M = 1`, normalized Hadamard beams `U = V`, `σ = 1`,
`φ₀ = θ₀ = π / 2`, `α₀ = 1`), the `3 × 3` Fisher information matrix `beamFisherMatrix` is
strictly symmetric positive definite (`[[4 π², -2 π², 0], [-2 π², 4 π², 0], [0, 0, 8]]`), and the
linear score estimator `T(y) = η + J_θ⁻¹ S(y)` satisfies every measurability, `L²`, second-moment
continuity, unbiasedness, and local sensitivity hypothesis of `cramerRao_obsLikelihoodMeasure`. -/
theorem cramerRao_beamFisherMatrix_posDef_witness :
    let U : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![1, 1; 1, -1]
    let V : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![1, 1; 1, -1]
    let scale : ℂ := ((Real.sqrt ((2 * 2 : ℕ) : ℝ) : ℝ) : ℂ)
    let η : Fin 1 × Fin 3 → ℝ := fun p ↦ if p.2 = 2 then 1 else Real.pi / 2
    ∃ T : (Fin 2 × Fin 2 → ℂ) → (Fin 1 × Fin 3 → ℝ),
      (beamFisherMatrix U V scale (1 ^ 2) η).PosDef ∧
      Measurable T ∧
      (∀ (v : Fin 1 × Fin 3 → ℝ) (a : Fin 1 × Fin 3), ∀ t : ℝ,
        MemLp (fun y ↦ T y a) 2
          (obsLikelihoodMeasure 2 2 (1 ^ 2) (obsMeanParam U V scale (η + t • v)))) ∧
      (∀ (v w : Fin 1 × Fin 3 → ℝ), ContinuousAt
        (fun t : ℝ ↦ ∫ y, (w ⬝ᵥ T y) ^ 2
          ∂obsLikelihoodMeasure 2 2 (1 ^ 2) (obsMeanParam U V scale (η + t • v))) 0) ∧
      (∀ a : Fin 1 × Fin 3,
        ∫ y, T y a ∂obsLikelihoodMeasure 2 2 (1 ^ 2) (obsMeanParam U V scale η) = η a) ∧
      (∀ (v : Fin 1 × Fin 3 → ℝ) (a : Fin 1 × Fin 3),
        HasDerivAt (fun t : ℝ ↦
          ∫ y, T y a ∂obsLikelihoodMeasure 2 2 (1 ^ 2) (obsMeanParam U V scale (η + t • v)))
          (v a) 0) := by
  dsimp only
  let U : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![1, 1; 1, -1]
  let V : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![1, 1; 1, -1]
  let scale : ℂ := ((Real.sqrt ((2 * 2 : ℕ) : ℝ) : ℝ) : ℂ)
  let η : Fin 1 × Fin 3 → ℝ := fun p ↦ if p.2 = 2 then 1 else Real.pi / 2
  have hscale : scale = 2 := by
    dsimp [scale]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsqrt2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 :=
    sqrt2_inv_sq_witness
  have hstar_s2 : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have hsv0 : (steeringVec 2 (Real.pi / 2)).ofLp 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    simp [steeringVec_apply]
  have hsv1 : (steeringVec 2 (Real.pi / 2)).ofLp 1 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    simp [steeringVec_apply]
  have hsd0 : steeringDerivVec 2 (Real.pi / 2) 0 = 0 := by simp [steeringDerivVec_apply]
  have hsd1 : steeringDerivVec 2 (Real.pi / 2) 1 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    simp [steeringDerivVec_apply]
  have hη0 : paramPhi η 0 = Real.pi / 2 := by simp [η]
  have hη1 : paramTheta η 0 = Real.pi / 2 := by simp [η]
  have hη2 : paramAlpha η 0 = 1 := by simp [η]
  have h4 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4 = 1 / 4 := by
    calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4
        = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by ring
      _ = 1 / 4 := by rw [hsqrt2]; norm_num
  have hd0 : obsMeanParamDeriv U V scale η (0, 0) =
      fun q : Fin 2 × Fin 2 ↦
        if q = (0, 0) then -(Complex.I * Real.pi)
        else if q = (1, 0) then Complex.I * Real.pi else 0 := by
    funext q
    rw [obsMeanParamDeriv_zero, obsMeanDerivPhi_apply, hscale, hη0, hη1, hη2]
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [U, V, measurementDesign_apply, kronSteeringPhiDeriv_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        smul_eq_mul, mul_one, mul_neg_one, hsv0, hsv1, hsd0, hsd1, star_neg, hstar_s2, star_zero,
        Real.sin_pi_div_two, Complex.ofReal_one, Prod.mk.injEq, and_self, one_ne_zero,
        zero_ne_one, and_false, false_and, ↓reduceIte]
    · calc _ = -4 * (Complex.I * Real.pi) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4 := by ring
        _ = -(Complex.I * Real.pi) := by rw [h4]; ring
    · ring
    · calc _ = 4 * (Complex.I * Real.pi) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4 := by ring
        _ = Complex.I * Real.pi := by rw [h4]; ring
    · ring
  have hd1 : obsMeanParamDeriv U V scale η (0, 1) =
      fun q : Fin 2 × Fin 2 ↦
        if q = (0, 0) then Complex.I * Real.pi
        else if q = (0, 1) then -(Complex.I * Real.pi) else 0 := by
    funext q
    rw [obsMeanParamDeriv_one, obsMeanDerivTheta_apply, hscale, hη0, hη1, hη2]
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [U, V, measurementDesign_apply, kronSteeringThetaDeriv_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        smul_eq_mul, mul_one, mul_neg_one, hsv0, hsv1, hsd0, hsd1, star_neg, hstar_s2,
        Real.sin_pi_div_two, Complex.ofReal_one, Prod.mk.injEq, and_self, one_ne_zero,
        zero_ne_one, and_false, false_and, ↓reduceIte]
    · calc _ = 4 * (Complex.I * Real.pi) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4 := by ring
        _ = Complex.I * Real.pi := by rw [h4]; ring
    · calc _ = -4 * (Complex.I * Real.pi) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4 := by ring
        _ = -(Complex.I * Real.pi) := by rw [h4]; ring
    · ring
    · ring
  have hd2 : obsMeanParamDeriv U V scale η (0, 2) =
      fun q : Fin 2 × Fin 2 ↦ if q = (0, 0) then 2 else 0 := by
    funext q
    rw [obsMeanParamDeriv_two, obsMeanDerivAlpha_apply, hscale, hη0, hη1]
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [U, V, measurementDesign_apply, kronSteering_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul,
        mul_one, mul_neg_one, hsv0, hsv1, star_neg, hstar_s2, Prod.mk.injEq, and_self, one_ne_zero,
        and_false, false_and, ↓reduceIte]
    · calc _ = 8 * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4 := by ring
        _ = 2 := by rw [h4]; ring
    · ring
    · ring
    · ring
  let Jmat : Matrix (Fin 1 × Fin 3) (Fin 1 × Fin 3) ℝ := fun p q ↦
    match p.2, q.2 with
    | 0, 0 => 4 * Real.pi ^ 2
    | 0, 1 => -(2 * Real.pi ^ 2)
    | 1, 0 => -(2 * Real.pi ^ 2)
    | 1, 1 => 4 * Real.pi ^ 2
    | 2, 2 => 8
    | _, _ => 0
  let Jinv : (Fin 1 × Fin 3) → (Fin 1 × Fin 3) → ℝ := fun p q ↦
    match p.2, q.2 with
    | 0, 0 => (3 * Real.pi ^ 2)⁻¹
    | 0, 1 => (6 * Real.pi ^ 2)⁻¹
    | 1, 0 => (6 * Real.pi ^ 2)⁻¹
    | 1, 1 => (3 * Real.pi ^ 2)⁻¹
    | 2, 2 => (8 : ℝ)⁻¹
    | _, _ => 0
  have hJ : beamFisherMatrix U V scale (1 ^ 2) η = Jmat := by
    ext ⟨m₁, k₁⟩ ⟨m₂, k₂⟩
    have hm₁ : m₁ = 0 := Subsingleton.elim m₁ 0
    have hm₂ : m₂ = 0 := Subsingleton.elim m₂ 0
    have hk₁ : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by fin_cases k₁ <;> simp
    have hk₂ : k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 := by fin_cases k₂ <;> simp
    subst hm₁ hm₂
    rw [beamFisherMatrix_apply, dotProduct_fin2_prod]
    rcases hk₁ with rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl <;>
      simp [Jmat, hd0, hd1, hd2, Complex.mul_re] <;> ring
  have hJ_posDef : (beamFisherMatrix U V scale (1 ^ 2) η).PosDef := by
    rw [hJ, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext ⟨m₁, k₁⟩ ⟨m₂, k₂⟩
      fin_cases m₁; fin_cases m₂; fin_cases k₁ <;> fin_cases k₂ <;> rfl
    · intro x hx
      have hquad : star x ⬝ᵥ (Jmat *ᵥ x) =
          Real.pi ^ 2 * (2 * x (0, 0) - x (0, 1)) ^ 2 +
            3 * Real.pi ^ 2 * x (0, 1) ^ 2 + 8 * x (0, 2) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one,
          Fin.sum_univ_three, Fin.isValue, Jmat, Pi.star_apply, star_trivial]
        ring
      rw [hquad]
      have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have h1 : 0 ≤ Real.pi ^ 2 * (2 * x (0, 0) - x (0, 1)) ^ 2 := by positivity
      have h2 : 0 ≤ 3 * Real.pi ^ 2 * x (0, 1) ^ 2 := by positivity
      have h3 : 0 ≤ 8 * x (0, 2) ^ 2 := by positivity
      by_contra hle
      push Not at hle
      have hz1 : Real.pi ^ 2 * (2 * x (0, 0) - x (0, 1)) ^ 2 = 0 := by linarith
      have hz2 : 3 * Real.pi ^ 2 * x (0, 1) ^ 2 = 0 := by linarith
      have hz3 : 8 * x (0, 2) ^ 2 = 0 := by linarith
      have hx2 : x (0, 2) = 0 := by nlinarith
      have hx1 : x (0, 1) = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (by positivity))
      have hx0 : x (0, 0) = 0 := by
        have hsub : 2 * x (0, 0) - x (0, 1) = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hpi_pos.ne')
        linarith
      apply hx
      ext ⟨m, k⟩
      fin_cases m; fin_cases k <;> simp [hx0, hx1, hx2]
  have hJinv_mul : ∀ a p : Fin 1 × Fin 3,
      ∑ b : Fin 1 × Fin 3, Jinv a b * Jmat b p = if a = p then 1 else 0 := by
    rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩
    have hm₁ : m₁ = 0 := Subsingleton.elim m₁ 0
    have hm₂ : m₂ = 0 := Subsingleton.elim m₂ 0
    have hk₁ : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by fin_cases k₁ <;> simp
    have hk₂ : k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 := by fin_cases k₂ <;> simp
    subst hm₁ hm₂
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rcases hk₁ with rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Jinv, Jmat] <;>
      field_simp [hpi] <;> ring
  let T : (Fin 2 × Fin 2 → ℂ) → (Fin 1 × Fin 3 → ℝ) := fun y a ↦
    η a + ∑ b : Fin 1 × Fin 3, Jinv a b *
      (2 * (star (obsMeanParamDeriv U V scale η b) ⬝ᵥ (y - obsMeanParam U V scale η)).re)
  have hT_meas : Measurable T := by
    rw [measurable_pi_iff]; intro a
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun b _ ↦ ?_)
    refine measurable_const.mul (measurable_const.mul (Complex.continuous_re.measurable.comp ?_))
    refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
    exact measurable_const.mul ((measurable_pi_apply q).sub measurable_const)
  have hscore_lp : ∀ (a : Fin 1 × Fin 3) (m : Fin 2 × Fin 2 → ℂ),
      MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦
          2 * (star (obsMeanParamDeriv U V scale η a) ⬝ᵥ (y - obsMeanParam U V scale η)).re)
        2 (obsLikelihoodMeasure 2 2 (1 ^ 2) m) := fun a m ↦ by
    have hq : ∀ q : Fin 2 × Fin 2,
        MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦
          star (obsMeanParamDeriv U V scale η a q) * (y q - obsMeanParam U V scale η q))
          2 (obsLikelihoodMeasure 2 2 (1 ^ 2) m) := fun q ↦ by
      have hy : MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦ y q) 2
          (obsLikelihoodMeasure 2 2 (1 ^ 2) m) := by
        rw [obsLikelihoodMeasure_def]
        exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m _ q 2 (by simp)
      exact (hy.sub (memLp_const _)).const_mul (star (obsMeanParamDeriv U V scale η a q))
    have hsum : MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦
        ∑ q : Fin 2 × Fin 2,
          star (obsMeanParamDeriv U V scale η a q) * (y q - obsMeanParam U V scale η q))
        2 (obsLikelihoodMeasure 2 2 (1 ^ 2) m) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
      exact ((hq (0, 0)).add (hq (0, 1))).add ((hq (1, 0)).add (hq (1, 1)))
    have hcomp := Complex.reCLM.comp_memLp' hsum
    have heq : (Complex.reCLM ∘ fun y : Fin 2 × Fin 2 → ℂ ↦
        ∑ q : Fin 2 × Fin 2, star (obsMeanParamDeriv U V scale η a q) *
          (y q - obsMeanParam U V scale η q)) =
        fun y ↦ (star (obsMeanParamDeriv U V scale η a) ⬝ᵥ (y - obsMeanParam U V scale η)).re := by
      funext y; simp only [Function.comp_def, Complex.reCLM_apply, dotProduct, Pi.star_apply,
        Pi.sub_apply]
    have hre : MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦
        (star (obsMeanParamDeriv U V scale η a) ⬝ᵥ (y - obsMeanParam U V scale η)).re)
        2 (obsLikelihoodMeasure 2 2 (1 ^ 2) m) := by
      rwa [← heq]
    exact hre.const_mul 2
  have hT_lp : ∀ (v : Fin 1 × Fin 3 → ℝ) (a : Fin 1 × Fin 3) (t : ℝ),
      MemLp (fun y ↦ T y a) 2
        (obsLikelihoodMeasure 2 2 (1 ^ 2) (obsMeanParam U V scale (η + t • v))) := fun v a t ↦ by
    dsimp only [T]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three, Fin.isValue]
    exact (memLp_const (η a)).add
      ((((hscore_lp (0, 0) _).const_mul (Jinv a (0, 0))).add
        ((hscore_lp (0, 1) _).const_mul (Jinv a (0, 1)))).add
        ((hscore_lp (0, 2) _).const_mul (Jinv a (0, 2))))
  have hint_score : ∀ (a : Fin 1 × Fin 3) (m : Fin 2 × Fin 2 → ℂ),
      ∫ y, 2 * (star (obsMeanParamDeriv U V scale η a) ⬝ᵥ (y - obsMeanParam U V scale η)).re
        ∂obsLikelihoodMeasure 2 2 (1 ^ 2) m =
        2 * (star (obsMeanParamDeriv U V scale η a) ⬝ᵥ (m - obsMeanParam U V scale η)).re := by
    intro a m
    let μ := obsLikelihoodMeasure 2 2 (1 ^ 2) m
    have hint_id : Integrable (fun y : Fin 2 × Fin 2 → ℂ ↦ y) μ := by
      dsimp only [μ]
      rw [obsLikelihoodMeasure_def]
      exact (ProbabilityTheory.IsGaussian.memLp_id _ 2 (by simp)).integrable one_le_two
    let L : (Fin 2 × Fin 2 → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ (star (obsMeanParamDeriv U V scale η a) ⬝ᵥ z).re
        map_add' := fun x y ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          have h : ∀ q, (star (obsMeanParamDeriv U V scale η a q) * (r • x q)).re =
              r * (star (obsMeanParamDeriv U V scale η a q) * x q).re := fun q ↦ by
            rw [Complex.real_smul, ← mul_assoc, mul_comm _ (r : ℂ), mul_assoc,
              Complex.re_ofReal_mul]
          simp only [dotProduct, Complex.re_sum, Pi.star_apply, Pi.smul_apply, RingHom.id_apply,
            smul_eq_mul]
          rw [Finset.sum_congr rfl fun q _ ↦ h q, ← Finset.mul_sum] }
    rw [integral_const_mul]
    congr 1
    change ∫ y, L (y - obsMeanParam U V scale η) ∂μ = L (m - obsMeanParam U V scale η)
    rw [L.integral_comp_comm (φ := fun y : Fin 2 × Fin 2 → ℂ ↦ y - obsMeanParam U V scale η)
        (hint_id.sub (integrable_const _)),
      integral_sub hint_id (integrable_const _), integral_id_obsLikelihoodMeasure,
      integral_const, probReal_univ, one_smul]
  have hint_T : ∀ (a : Fin 1 × Fin 3) (m : Fin 2 × Fin 2 → ℂ),
      ∫ y, T y a ∂obsLikelihoodMeasure 2 2 (1 ^ 2) m =
        η a + ∑ b : Fin 1 × Fin 3, Jinv a b *
          (2 * (star (obsMeanParamDeriv U V scale η b) ⬝ᵥ (m - obsMeanParam U V scale η)).re) := by
    intro a m
    let μ := obsLikelihoodMeasure 2 2 (1 ^ 2) m
    have h0 : Integrable (fun y ↦ Jinv a (0, 0) * (2 *
        (star (obsMeanParamDeriv U V scale η (0, 0)) ⬝ᵥ (y - obsMeanParam U V scale η)).re)) μ :=
      ((hscore_lp (0, 0) m).const_mul (Jinv a (0, 0))).integrable one_le_two
    have h1 : Integrable (fun y ↦ Jinv a (0, 1) * (2 *
        (star (obsMeanParamDeriv U V scale η (0, 1)) ⬝ᵥ (y - obsMeanParam U V scale η)).re)) μ :=
      ((hscore_lp (0, 1) m).const_mul (Jinv a (0, 1))).integrable one_le_two
    have h2 : Integrable (fun y ↦ Jinv a (0, 2) * (2 *
        (star (obsMeanParamDeriv U V scale η (0, 2)) ⬝ᵥ (y - obsMeanParam U V scale η)).re)) μ :=
      ((hscore_lp (0, 2) m).const_mul (Jinv a (0, 2))).integrable one_le_two
    have h01 : Integrable (fun y ↦
        Jinv a (0, 0) * (2 *
          (star (obsMeanParamDeriv U V scale η (0, 0)) ⬝ᵥ (y - obsMeanParam U V scale η)).re) +
        Jinv a (0, 1) * (2 *
          (star (obsMeanParamDeriv U V scale η (0, 1)) ⬝ᵥ (y - obsMeanParam U V scale η)).re)) μ :=
      h0.add h1
    have h012 : Integrable (fun y ↦
        (Jinv a (0, 0) * (2 *
          (star (obsMeanParamDeriv U V scale η (0, 0)) ⬝ᵥ (y - obsMeanParam U V scale η)).re) +
        Jinv a (0, 1) * (2 *
          (star (obsMeanParamDeriv U V scale η (0, 1)) ⬝ᵥ (y - obsMeanParam U V scale η)).re)) +
        Jinv a (0, 2) * (2 *
          (star (obsMeanParamDeriv U V scale η (0, 2)) ⬝ᵥ (y - obsMeanParam U V scale η)).re)) μ :=
      h01.add h2
    dsimp only [T]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three, Fin.isValue]
    change ∫ y, η a + ((Jinv a (0, 0) * (2 *
          (star (obsMeanParamDeriv U V scale η (0, 0)) ⬝ᵥ (y - obsMeanParam U V scale η)).re) +
        Jinv a (0, 1) * (2 *
          (star (obsMeanParamDeriv U V scale η (0, 1)) ⬝ᵥ (y - obsMeanParam U V scale η)).re)) +
        Jinv a (0, 2) * (2 *
          (star (obsMeanParamDeriv U V scale η (0, 2)) ⬝ᵥ (y - obsMeanParam U V scale η)).re)) ∂μ =
      _
    rw [integral_add (integrable_const _) h012, integral_add h01 h2,
      integral_add h0 h1, integral_const, probReal_univ, one_smul,
      integral_const_mul (Jinv a (0, 0)), integral_const_mul (Jinv a (0, 1)),
      integral_const_mul (Jinv a (0, 2)), hint_score, hint_score, hint_score]
  have hT_cont : ∀ (v w : Fin 1 × Fin 3 → ℝ), ContinuousAt
      (fun t : ℝ ↦ ∫ y, (w ⬝ᵥ T y) ^ 2
        ∂obsLikelihoodMeasure 2 2 (1 ^ 2) (obsMeanParam U V scale (η + t • v))) 0 := by
    intro v w
    let u_vec : Fin 2 × Fin 2 → ℂ := fun q ↦
      ∑ b : Fin 1 × Fin 3, ((2 * ∑ a : Fin 1 × Fin 3, w a * Jinv a b : ℝ) : ℂ) *
        obsMeanParamDeriv U V scale η b q
    let c₀ : ℝ := w ⬝ᵥ η
    have hTw_eq : ∀ y : Fin 2 × Fin 2 → ℂ,
        w ⬝ᵥ T y = c₀ + (star u_vec ⬝ᵥ (y - obsMeanParam U V scale η)).re := fun y ↦ by
      simp only [T, c₀, dotProduct, mul_add, Finset.sum_add_distrib]
      congr 1
      calc ∑ a : Fin 1 × Fin 3, w a * ∑ b : Fin 1 × Fin 3, Jinv a b *
              (2 * (star (obsMeanParamDeriv U V scale η b) ⬝ᵥ
                (y - obsMeanParam U V scale η)).re)
          = ∑ b : Fin 1 × Fin 3, (2 * ∑ a : Fin 1 × Fin 3, w a * Jinv a b) *
              (star (obsMeanParamDeriv U V scale η b) ⬝ᵥ
                (y - obsMeanParam U V scale η)).re := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (star u_vec ⬝ᵥ (y - obsMeanParam U V scale η)).re := by
            simp only [u_vec, dotProduct, Complex.re_sum, Pi.star_apply, Pi.sub_apply, star_sum,
              star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            rw [mul_assoc, Complex.re_ofReal_mul, Finset.sum_mul]
    have hmoment : ∀ m : Fin 2 × Fin 2 → ℂ,
        (∫ y, (w ⬝ᵥ T y) ^ 2 ∂obsLikelihoodMeasure 2 2 (1 ^ 2) m) =
          (c₀ + (star u_vec ⬝ᵥ (m - obsMeanParam U V scale η)).re) ^ 2 +
            (1 ^ 2 / 2) * (star u_vec ⬝ᵥ u_vec).re := fun m ↦ by
      let μ := obsLikelihoodMeasure 2 2 (1 ^ 2) m
      let b : ℝ := c₀ + (star u_vec ⬝ᵥ (m - obsMeanParam U V scale η)).re
      have hlin_mem : MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦ (star u_vec ⬝ᵥ (y - m)).re) 2 μ := by
        have hq : ∀ q : Fin 2 × Fin 2,
            MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦ star (u_vec q) * (y q - m q)) 2 μ := fun q ↦ by
          have hy : MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦ y q) 2 μ := by
            dsimp only [μ]
            rw [obsLikelihoodMeasure_def]
            exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m _ q 2 (by simp)
          exact (hy.sub (memLp_const _)).const_mul (star (u_vec q))
        have hsum : MemLp (fun y : Fin 2 × Fin 2 → ℂ ↦
            ∑ q : Fin 2 × Fin 2, star (u_vec q) * (y q - m q)) 2 μ := by
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
          exact ((hq (0, 0)).add (hq (0, 1))).add ((hq (1, 0)).add (hq (1, 1)))
        have hcomp := Complex.reCLM.comp_memLp' hsum
        have heq : (Complex.reCLM ∘ fun y : Fin 2 × Fin 2 → ℂ ↦
            ∑ q : Fin 2 × Fin 2, star (u_vec q) * (y q - m q)) =
            fun y ↦ (star u_vec ⬝ᵥ (y - m)).re := by
          funext y; simp only [Function.comp_def, Complex.reCLM_apply, dotProduct, Pi.star_apply,
            Pi.sub_apply]
        rwa [← heq]
      have hint_lin : ∫ y, (star u_vec ⬝ᵥ (y - m)).re ∂μ = 0 := by
        have hint_id : Integrable (fun y : Fin 2 × Fin 2 → ℂ ↦ y) μ := by
          dsimp only [μ]
          rw [obsLikelihoodMeasure_def]
          exact (ProbabilityTheory.IsGaussian.memLp_id _ 2 (by simp)).integrable one_le_two
        let L : (Fin 2 × Fin 2 → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
          { toFun := fun z ↦ (star u_vec ⬝ᵥ z).re
            map_add' := fun x y ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r x ↦ by
              have h : ∀ q, (star (u_vec q) * (r • x q)).re = r * (star (u_vec q) * x q).re :=
                fun q ↦ by
                  rw [Complex.real_smul, ← mul_assoc, mul_comm _ (r : ℂ), mul_assoc,
                    Complex.re_ofReal_mul]
              simp only [dotProduct, Complex.re_sum, Pi.star_apply, Pi.smul_apply,
                RingHom.id_apply, smul_eq_mul]
              rw [Finset.sum_congr rfl fun q _ ↦ h q, ← Finset.mul_sum] }
        change ∫ y, L (y - m) ∂μ = 0
        rw [L.integral_comp_comm (φ := fun y : Fin 2 × Fin 2 → ℂ ↦ y - m)
            (hint_id.sub (integrable_const m)),
          integral_sub hint_id (integrable_const m), integral_id_obsLikelihoodMeasure,
          integral_const, probReal_univ, one_smul, sub_self, map_zero]
      have hexp : (fun y : Fin 2 × Fin 2 → ℂ ↦ (w ⬝ᵥ T y) ^ 2) =
          fun y ↦ b ^ 2 + 2 * b * (star u_vec ⬝ᵥ (y - m)).re +
            (star u_vec ⬝ᵥ (y - m)).re * (star u_vec ⬝ᵥ (y - m)).re := by
        funext y
        have hsub : (star u_vec ⬝ᵥ (y - obsMeanParam U V scale η)).re =
            (star u_vec ⬝ᵥ (m - obsMeanParam U V scale η)).re +
              (star u_vec ⬝ᵥ (y - m)).re := by
          rw [← Complex.add_re, ← dotProduct_add]; congr 2; ext q; simp
        rw [hTw_eq y, hsub]; dsimp [b]; ring
      have hint0 : Integrable (fun _ : Fin 2 × Fin 2 → ℂ ↦ b ^ 2) μ := integrable_const _
      have hint1 : Integrable (fun y : Fin 2 × Fin 2 → ℂ ↦ 2 * b * (star u_vec ⬝ᵥ (y - m)).re) μ :=
        (hlin_mem.integrable one_le_two).const_mul _
      have hint01 : Integrable
          (fun y : Fin 2 × Fin 2 → ℂ ↦ b ^ 2 + 2 * b * (star u_vec ⬝ᵥ (y - m)).re) μ :=
        hint0.add hint1
      have hint2 : Integrable (fun y : Fin 2 × Fin 2 → ℂ ↦
          (star u_vec ⬝ᵥ (y - m)).re * (star u_vec ⬝ᵥ (y - m)).re) μ :=
        hlin_mem.integrable_mul hlin_mem
      rw [hexp, integral_add hint01 hint2, integral_add hint0 hint1,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hint_lin,
        mul_zero, add_zero, integral_re_star_dotProduct_mul_re_star_dotProduct (sq_nonneg 1)]
    simp_rw [hmoment]
    have hmean_cont : ContinuousAt (fun t : ℝ ↦ obsMeanParam U V scale (η + t • v)) 0 :=
      (hasDerivAt_obsMeanParam_line_vec U V scale η v).continuousAt
    have hsum_cont : ContinuousAt
        (fun t : ℝ ↦ (star u_vec ⬝ᵥ (obsMeanParam U V scale (η + t • v) -
          obsMeanParam U V scale η)).re) 0 := by
      refine Complex.continuous_re.continuousAt.comp
        (f := fun t : ℝ ↦ star u_vec ⬝ᵥ (obsMeanParam U V scale (η + t • v) -
          obsMeanParam U V scale η)) ?_
      have hterm_cont : ∀ q : Fin 2 × Fin 2,
          ContinuousAt (fun t : ℝ ↦ star (u_vec q) *
            (obsMeanParam U V scale (η + t • v) q - obsMeanParam U V scale η q)) 0 :=
        fun q ↦ continuousAt_const.mul
          (((continuous_apply q).continuousAt.comp hmean_cont).sub continuousAt_const)
      have hsum : ∀ s : Finset (Fin 2 × Fin 2),
          ContinuousAt (fun t : ℝ ↦ ∑ q ∈ s, star (u_vec q) *
            (obsMeanParam U V scale (η + t • v) q - obsMeanParam U V scale η q)) 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuousAt_const]
        | insert q s hq ih =>
            have hadd : ContinuousAt (fun t : ℝ ↦
                star (u_vec q) *
                  (obsMeanParam U V scale (η + t • v) q - obsMeanParam U V scale η q) +
                  ∑ r ∈ s, star (u_vec r) *
                    (obsMeanParam U V scale (η + t • v) r - obsMeanParam U V scale η r)) 0 :=
              (hterm_cont q).add ih
            simpa only [Finset.sum_insert hq] using hadd
      simpa [dotProduct] using hsum Finset.univ
    exact ((continuousAt_const.add hsum_cont).pow 2).add continuousAt_const
  have hunb_val : ∀ a : Fin 1 × Fin 3,
      ∫ y, T y a ∂obsLikelihoodMeasure 2 2 (1 ^ 2) (obsMeanParam U V scale η) = η a := by
    intro a; rw [hint_T]; simp
  have hunb_deriv : ∀ (v : Fin 1 × Fin 3 → ℝ) (a : Fin 1 × Fin 3),
      HasDerivAt (fun t : ℝ ↦
        ∫ y, T y a ∂obsLikelihoodMeasure 2 2 (1 ^ 2) (obsMeanParam U V scale (η + t • v)))
        (v a) 0 := by
    intro v a
    simp_rw [hint_T]
    have hmean_deriv := hasDerivAt_obsMeanParam_line U V scale η v
    have hb_deriv : ∀ b ∈ (Finset.univ : Finset (Fin 1 × Fin 3)),
        HasDerivAt (fun t : ℝ ↦ Jinv a b *
            (2 * (star (obsMeanParamDeriv U V scale η b) ⬝ᵥ
              (obsMeanParam U V scale (η + t • v) - obsMeanParam U V scale η)).re))
          (Jinv a b * (∑ p : Fin 1 × Fin 3, v p * Jmat b p)) 0 := by
      intro b _
      have hterm_deriv : ∀ q ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
          HasDerivAt (fun t : ℝ ↦ (star (obsMeanParamDeriv U V scale η b q) *
              (obsMeanParam U V scale (η + t • v) q - obsMeanParam U V scale η q)).re)
            (star (obsMeanParamDeriv U V scale η b q) *
              (∑ p : Fin 1 × Fin 3, (v p : ℂ) • obsMeanParamDeriv U V scale η p) q).re 0 := by
        intro q _
        have h1 := ((hmean_deriv q).sub_const (obsMeanParam U V scale η q)).const_mul
          (star (obsMeanParamDeriv U V scale η b q))
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1
      have hsum_deriv := HasDerivAt.fun_sum hterm_deriv
      have hdot_eq :
          (2 * ∑ q : Fin 2 × Fin 2, (star (obsMeanParamDeriv U V scale η b q) *
            (∑ p : Fin 1 × Fin 3, (v p : ℂ) • obsMeanParamDeriv U V scale η p) q).re) =
            ∑ p : Fin 1 × Fin 3, v p * Jmat b p := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : ∀ q : Fin 2 × Fin 2, (star (obsMeanParamDeriv U V scale η b q) *
            ∑ p : Fin 1 × Fin 3, (v p : ℂ) * obsMeanParamDeriv U V scale η p q).re =
            ∑ p : Fin 1 × Fin 3, v p * (star (obsMeanParamDeriv U V scale η b q) *
              obsMeanParamDeriv U V scale η p q).re := fun q ↦ by
          rw [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← mul_assoc, mul_comm _ (v p : ℂ), mul_assoc, Complex.re_ofReal_mul]
        simp_rw [h1]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hJbp : 2 * (star (obsMeanParamDeriv U V scale η b) ⬝ᵥ
            obsMeanParamDeriv U V scale η p).re = Jmat b p := by
          have hij := congrFun (congrFun hJ b) p
          simpa [beamFisherMatrix_apply] using hij
        rw [← Finset.mul_sum, ← hJbp, dotProduct, Complex.re_sum]
        simp only [Pi.star_apply]
        ring
      have hfull := (hsum_deriv.const_mul 2).const_mul (Jinv a b)
      refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp only [dotProduct, Complex.re_sum, Pi.star_apply, Pi.sub_apply]
      · rw [hdot_eq]
    have htotal := (HasDerivAt.fun_sum hb_deriv).const_add (η a)
    refine htotal.congr_deriv ?_
    calc ∑ b : Fin 1 × Fin 3, Jinv a b * ∑ p : Fin 1 × Fin 3, v p * Jmat b p
        = ∑ p : Fin 1 × Fin 3, v p * ∑ b : Fin 1 × Fin 3, Jinv a b * Jmat b p := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          refine Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _
      _ = ∑ p : Fin 1 × Fin 3, if a = p then v p else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hJinv_mul a p]
          split_ifs <;> ring
      _ = v a := by
          rw [Finset.sum_ite_eq Finset.univ a v]
          simp
  exact ⟨T, hJ_posDef, hT_meas, hT_lp, hT_cont, hunb_val, hunb_deriv⟩

end

end Papers.arxiv_1907_02197
