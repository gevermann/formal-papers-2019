module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.GeronimusTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complex-Measure Geronimus Instantiations and General Christoffel–Geronimus Formulas

Complex Cauchy-integral instantiations for simple Geronimus transformations and general multi-root
Christoffel–Geronimus formulas in Section 6.4 (Propositions 40, 42–46) of Manuel Mañas's lecture
notes *"Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`,
`paper.tex:1699-1858`):
1. Complex-measure forms and simple Cauchy instantiations (`complexMeasureForm`,
   `geronimusComplexMeasureForm`, `simpleGeronimus_secondKindComplex*`, `_complexMeasure_*`).
2. Quotient polynomials, residue basis, and `\mathcal{W}` (`geronimusQuotientPoly`,
   `geronimusResiduePoly`, `geronimusWMatrix`, `_transpose`, `_antiLowerTriangular`,
   `geronimusWMatrix_singleton_revRows_upperTriangular`).
3. General Christoffel–Geronimus formulas (`generalGeronimus_cdKernelX`,
   `_residue_splitting`, `geronimusJetMatrix`, `geronimusBordered*`, `generalGeronimus_formulas`).
4. Analytic complex Cauchy-jet verification (`rootOrderPair`, `complexCauchyJet`,
   `complexCauchyJet_eq_iteratedDeriv`, `complexMeasure_generalGeronimus_formulas`).

## Main declarations

* `Papers.arxiv_1907_04280.complexMeasureForm`,
  `Papers.arxiv_1907_04280.geronimusComplexMeasureForm`,
  `Papers.arxiv_1907_04280.simpleGeronimus_secondKindComplex₁`,
  `Papers.arxiv_1907_04280.simpleGeronimus_secondKindComplex₂`,
  `Papers.arxiv_1907_04280.simpleGeronimus_complexMeasure_formulas`
* `Papers.arxiv_1907_04280.geronimusQuotientPoly`,
  `Papers.arxiv_1907_04280.geronimusResiduePoly`,
  `Papers.arxiv_1907_04280.geronimusWMatrix`,
  `Papers.arxiv_1907_04280.geronimusWMatrix_transpose`,
  `Papers.arxiv_1907_04280.geronimusWMatrix_antiLowerTriangular`,
  `Papers.arxiv_1907_04280.geronimusWMatrix_singleton_revRows_upperTriangular`
* `Papers.arxiv_1907_04280.generalGeronimus_cdKernelX`,
  `Papers.arxiv_1907_04280.generalGeronimus_residue_splitting`,
  `Papers.arxiv_1907_04280.generalGeronimus_formulas`
* `Papers.arxiv_1907_04280.complexCauchyJet_eq_iteratedDeriv`,
  `Papers.arxiv_1907_04280.complexMeasure_generalGeronimus_formulas`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Section 6.4 (Propositions 40, 42–46, `paper.tex:1699-1858`).

## Formalization notes

* `paper.tex:1852-1853` (Section 6.4, Proposition 46):
  $W(y) \boldsymbol{\mathcal{J}}_{K_{n-1}^{(pc)}}(y)$ denotes
  $W_G(y) \boldsymbol{\mathcal{J}}_{K_{n-1}^{(\mathrm{mix})}(\cdot, y)}(y)$ (`mixedCdKernel`).
* `paper.tex:1857` (Section 6.4, Proposition 46): the per-root ordering of $(\xi)_x$ is not fixed
  in `paper.tex`; `geronimusWMatrix` orders derivatives increasingly (`0, ..., m - 1`) per root
  (symmetric and block anti-lower-triangular), while reversing rows per root (decreasing pole
  order) yields the upper-triangular Toeplitz form referenced at `paper.tex:1857`
  (`geronimusWMatrix_singleton_revRows_upperTriangular`).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Complex-Measure Geronimus Forms and Simple Cauchy-Integral Instantiations -/

section ComplexSimpleGeronimus

private lemma integrable_of_continuousOn_Icc_complex {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc (-R) R)) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Integrable.of_bound (((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hf.aestronglyMeasurable measurableSet_Icc)).congr (by
      filter_upwards [ae_iff.mpr hsupp] with x hx; exact Set.indicator_of_mem hx f))
    C (by filter_upwards [ae_iff.mpr hsupp] with x hx; exact hC x hx)

private lemma integrable_poly_mul_Icc_complex {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc (-R) R))
    (P : ℂ[X]) : Integrable (fun x : ℝ ↦ P.eval (x : ℂ) * w x) μ :=
  integrable_of_continuousOn_Icc_complex hsupp
    ((P.continuous.comp Complex.continuous_ofReal).continuousOn.mul hw)

private lemma ne_of_nodalPoly_singleton {R : ℝ} {a : ℂ}
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly [(a, 1)]).eval (x : ℂ) ≠ 0) :
    ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ a := fun x hx ↦ sub_ne_zero.mp (by simpa using hroots x hx)

private lemma continuousOn_inv_sub_Icc {R : ℝ} {w : ℂ} (hw : ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ w) :
    ContinuousOn (fun x : ℝ ↦ (w - (x : ℂ))⁻¹) (Set.Icc (-R) R) :=
  (continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀ fun _ hx ↦
    sub_ne_zero.mpr (hw _ hx).symm

private lemma continuousOn_sub_inv_Icc {R : ℝ} {a : ℂ} (ha : ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ a) :
    ContinuousOn (fun x : ℝ ↦ ((x : ℂ) - a)⁻¹) (Set.Icc (-R) R) :=
  (Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀ fun _ hx ↦
    sub_ne_zero.mpr (ha _ hx)

private def complexWeightPlusForm (μ : Measure ℝ) (w : ℝ → ℂ)
    (hw : ∀ P Q : ℂ[X], Integrable (fun x : ℝ ↦ P.eval (x : ℂ) * Q.eval (x : ℂ) * w x) μ)
    (rest : ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun P Q ↦ (∫ x : ℝ, P.eval (x : ℂ) * Q.eval (x : ℂ) * w x ∂μ) + rest P Q)
    (fun P₁ P₂ Q ↦ by
      simp_rw [eval_add, add_mul]
      rw [integral_add (hw P₁ Q) (hw P₂ Q), map_add, LinearMap.add_apply]; ring)
    (fun c P Q ↦ by
      simp_rw [map_smul, LinearMap.smul_apply, smul_eq_C_mul, eval_mul, eval_C, mul_assoc,
        integral_const_mul, smul_eq_mul]; ring)
    (fun P Q₁ Q₂ ↦ by
      simp_rw [eval_add, mul_add, add_mul]; rw [integral_add (hw P Q₁) (hw P Q₂), map_add]; ring)
    (fun c P Q ↦ by
      simp_rw [map_smul, smul_eq_C_mul, eval_mul, eval_C, mul_left_comm (P.eval _), mul_assoc,
        integral_const_mul, smul_eq_mul]; ring)

private def jetPairingForm {K : Type*} [CommRing K] (r : RootMultData K)
    (ξ : K[X] →ₗ[K] Fin (totalMult r) → K) : K[X] →ₗ[K] K[X] →ₗ[K] K :=
  LinearMap.mk₂ K (fun P Q ↦ ∑ j : Fin (totalMult r), ξ P j * jetVec r Q j)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, add_mul, sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
    (fun _ _ _ ↦ by simp only [jetVec_add, Pi.add_apply, mul_add, sum_add_distrib])
    (fun _ _ _ ↦ by simp only [jetVec_smul, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm])

private def complexIntFunctional (μ : Measure ℝ) (w : ℝ → ℂ)
    (hw : ∀ P : ℂ[X], Integrable (fun x : ℝ ↦ P.eval (x : ℂ) * w x) μ)
    (extra : ℂ[X] →ₗ[ℂ] ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun P := (∫ x : ℝ, P.eval (x : ℂ) * w x ∂μ) + extra P
  map_add' P₁ P₂ := by
    simp_rw [eval_add, add_mul]; rw [integral_add (hw P₁) (hw P₂), map_add]; ring
  map_smul' c P := by
    simp_rw [map_smul, smul_eq_C_mul, eval_mul, eval_C, mul_assoc, integral_const_mul,
      RingHom.id_apply, smul_eq_mul]; ring

/-- Complex bilinear form induced by a finite real Borel measure `μ` supported on `[-R, R]`:
`⟨P, Q⟩_μ = ∫ P(x) Q(x) dμ(x)`. -/
def complexMeasureForm (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) : ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ :=
  complexWeightPlusForm μ (fun _ ↦ 1) (fun P Q ↦ by
    simpa [eval_mul] using
      integrable_poly_mul_Icc_complex hsupp (continuousOn_const (c := (1 : ℂ))) (P * Q)) 0

@[simp] theorem complexMeasureForm_apply (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (P Q : ℂ[X]) :
    complexMeasureForm μ hsupp P Q = ∫ x : ℝ, P.eval (x : ℂ) * Q.eval (x : ℂ) ∂μ := by
  dsimp only [complexMeasureForm, complexWeightPlusForm]
  simp only [LinearMap.mk₂_apply, mul_one, LinearMap.zero_apply, add_zero]

/-- Complex non-Hankel Geronimus transformation of a compactly supported real Borel measure `μ`
with Dirac jet functional `ξ : ℂ[X] →ₗ[ℂ] Fin (totalMult r) → ℂ`. -/
def geronimusComplexMeasureForm (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℂ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval (x : ℂ) ≠ 0)
    (ξ : ℂ[X] →ₗ[ℂ] Fin (totalMult r) → ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ :=
  complexWeightPlusForm μ (fun x : ℝ ↦ ((nodalPoly r).eval (x : ℂ))⁻¹) (fun P Q ↦ by
    simpa [eval_mul, mul_assoc] using integrable_poly_mul_Icc_complex hsupp
      ((nodalPoly r).continuous.comp Complex.continuous_ofReal |>.continuousOn.inv₀ hroots)
      (P * Q)) (jetPairingForm r ξ)

@[simp] theorem geronimusComplexMeasureForm_apply (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℂ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval (x : ℂ) ≠ 0)
    (ξ : ℂ[X] →ₗ[ℂ] Fin (totalMult r) → ℂ) (P Q : ℂ[X]) :
    geronimusComplexMeasureForm μ hsupp r hroots ξ P Q =
      (∫ x : ℝ, P.eval (x : ℂ) * Q.eval (x : ℂ) * ((nodalPoly r).eval (x : ℂ))⁻¹ ∂μ) +
        ∑ j : Fin (totalMult r), ξ P j * jetVec r Q j := by
  dsimp only [geronimusComplexMeasureForm, complexWeightPlusForm, jetPairingForm]
  simp only [LinearMap.mk₂_apply]

theorem geronimusComplexMeasureForm_isGeronimus (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℂ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval (x : ℂ) ≠ 0)
    (ξ : ℂ[X] →ₗ[ℂ] Fin (totalMult r) → ℂ) :
    IsGeronimusTransform (nodalPoly r) (complexMeasureForm μ hsupp)
      (geronimusComplexMeasureForm μ hsupp r hroots ξ) := by
  rw [isGeronimusTransform_iff]; intro P Q
  rw [geronimusComplexMeasureForm_apply, complexMeasureForm_apply,
    show jetVec r (Q * nodalPoly r) = 0 by rw [mul_comm]; exact jetVec_nodalPoly_mul_eq_zero r Q]
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  refine integral_congr_ae ?_; filter_upwards [ae_iff.mpr hsupp] with x hx
  rw [eval_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ (hroots x hx), mul_one]

private lemma sum_singleton_jet {α : Type*} [AddCommMonoid α] (a : ℂ)
    (f : Fin (totalMult [(a, 1)]) → α) : (∑ j, f j) = f ⟨0, by simp⟩ := by
  refine Finset.sum_eq_single (⟨0, by simp⟩ : Fin (totalMult [(a, 1)]))
    (fun j _ h ↦ absurd (Fin.ext ?_) h) (fun h ↦ absurd (mem_univ _) h)
  have := j.isLt; simp only [totalMult_cons, totalMult_nil, add_zero] at this; dsimp only; omega

private lemma jetVec_singleton_zero (a : ℂ) (f : ℂ[X]) :
    jetVec [(a, 1)] f ⟨0, by simp⟩ = f.eval a := by
  rw [jetVec_cons, Function.comp_apply, Function.comp_apply, show Fin.cast (totalMult_cons a 1 [])
    ⟨0, by simp⟩ = finSumFinEquiv (Sum.inl (0 : Fin 1)) from Fin.ext rfl,
    Equiv.symm_apply_apply, Sum.elim_inl, Fin.val_zero, Polynomial.hasseDeriv_zero']

private lemma isGeronimus_singleton {a : ℂ} {B B_check : ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ}
    (hG : IsGeronimusTransform (nodalPoly [(a, 1)]) B B_check) :
    IsGeronimusTransform (X - C a) B B_check := by simpa using hG

/-- Pairing identity `B_check P 1 = -(∫ P(x) (a - x)⁻¹ ∂μ - ξ P 0)` for the complex measure
Geronimus form (`paper.tex:1741-1742`). -/
theorem simpleGeronimus_complexMeasure_pair (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (a : ℂ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly [(a, 1)]).eval (x : ℂ) ≠ 0)
    (ξ : ℂ[X] →ₗ[ℂ] Fin (totalMult [(a, 1)]) → ℂ) (P : ℂ[X]) :
    geronimusComplexMeasureForm μ hsupp [(a, 1)] hroots ξ P 1 =
      -((∫ x : ℝ, P.eval (x : ℂ) * (a - (x : ℂ))⁻¹ ∂μ) - ξ P ⟨0, by simp⟩) := by
  rw [geronimusComplexMeasureForm_apply, sum_singleton_jet, jetVec_singleton_zero, eval_one,
    mul_one, neg_sub, sub_eq_add_neg, add_comm (ξ _ _), ← integral_neg]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [eval_one, mul_one, show (nodalPoly [(a, 1)]).eval (x : ℂ) = -(a - (x : ℂ))
    by simp, inv_neg, mul_neg]

section SimpleComplexMeasures

variable (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (a : ℂ)
  (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly [(a, 1)]).eval (x : ℂ) ≠ 0)
  (ξ : ℂ[X] →ₗ[ℂ] Fin (totalMult [(a, 1)]) → ℂ) (d : GaussBorelData (complexMeasureForm μ hsupp))
  (d_check : GaussBorelData (geronimusComplexMeasureForm μ hsupp [(a, 1)] hroots ξ))

/-- Regularized complex second-kind identity (`paper.tex:1755-1761`) for
`geronimusComplexMeasureForm`, holding for ALL `z` outside `[-R, R]`, including `z = a`. -/
theorem simpleGeronimus_secondKindComplex₁_reg (k : ℕ) {z : ℂ}
    (hz : ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ z) :
    (z - a) * (∫ x : ℝ, (poly₁ d_check k).eval (x : ℂ) * ((x : ℂ) - a)⁻¹ *
        (z - (x : ℂ))⁻¹ ∂μ) - (if k = 0 then d_check.H 0 else 0) =
      ∑ m ∈ range (k + 1), geronimusConnector (X - C a) d d_check k m *
        (secondKindComplex₁ (poly₁ d) μ m z - ξ (poly₁ d m) ⟨0, by simp⟩) := by
  have ha := ne_of_nodalPoly_singleton hroots
  have hw₂ := continuousOn_inv_sub_Icc hz; have hw₃ := continuousOn_sub_inv_Icc ha
  let φ_check := complexIntFunctional μ (fun x : ℝ ↦ ((x : ℂ) - a)⁻¹ * (z - (x : ℂ))⁻¹)
    (integrable_poly_mul_Icc_complex hsupp (hw₃.mul hw₂)) 0
  let φ := complexIntFunctional μ (fun x : ℝ ↦ (z - (x : ℂ))⁻¹)
    (integrable_poly_mul_Icc_complex hsupp hw₂) (-(LinearMap.proj ⟨0, by simp⟩ ∘ₗ ξ))
  have hpair : ∀ P : ℂ[X], (z - a) * φ_check P - φ P =
      geronimusComplexMeasureForm μ hsupp [(a, 1)] hroots ξ P 1 := fun P ↦ by
    simp only [φ_check, φ, complexIntFunctional, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, add_zero, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, geronimusComplexMeasureForm_apply, sum_singleton_jet,
      jetVec_singleton_zero, eval_one, mul_one]
    rw [sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_left_inj, ← sub_eq_add_neg,
      ← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae ?_; filter_upwards [ae_iff.mpr hsupp] with x hx
      simp only [nodalPoly_cons, nodalPoly_nil, pow_one, mul_one, eval_sub, eval_X, eval_C]
      field_simp [sub_ne_zero.mpr (ha x hx), sub_ne_zero.mpr (hz x hx).symm]; ring
    · exact (integrable_poly_mul_Icc_complex hsupp (hw₃.mul hw₂) P).const_mul _
    · exact integrable_poly_mul_Icc_complex hsupp hw₂ P
  simpa only [φ_check, φ, complexIntFunctional, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, add_zero, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, ← sub_eq_add_neg, mul_assoc, secondKindComplex₁_def] using
    simpleGeronimus_secondKind₁_of_pairing a d d_check φ φ_check z hpair k

/-- Complex second-kind relation (`paper.tex:1702`) for `geronimusComplexMeasureForm` at `z ≠ a`
outside `[-R, R]`. -/
theorem simpleGeronimus_secondKindComplex₁ (k : ℕ) {z : ℂ} (hza : z ≠ a)
    (hz : ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ z) :
    (z - a) * ((∫ x : ℝ, (poly₁ d_check k).eval (x : ℂ) * ((x : ℂ) - a)⁻¹ *
        (z - (x : ℂ))⁻¹ ∂μ) + ξ (poly₁ d_check k) ⟨0, by simp⟩ * (z - a)⁻¹) -
        (if k = 0 then d_check.H 0 else 0) =
      ∑ m ∈ range (k + 1),
        geronimusConnector (X - C a) d d_check k m * secondKindComplex₁ (poly₁ d) μ m z := by
  have hξ : ξ (poly₁ d_check k) ⟨0, by simp⟩ = ∑ m ∈ range (k + 1),
      geronimusConnector (X - C a) d d_check k m * ξ (poly₁ d m) ⟨0, by simp⟩ := by
    rw [generalGeronimusConnector_poly₁ (X - C a) d d_check k, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun m _ ↦ by rw [← smul_eq_C_mul, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, mul_left_comm (z - a), mul_inv_cancel₀ (sub_ne_zero.mpr hza), mul_one,
    add_sub_right_comm, simpleGeronimus_secondKindComplex₁_reg μ hsupp a hroots ξ d d_check k hz,
    hξ, ← sum_add_distrib]; exact sum_congr rfl fun m _ ↦ by ring

/-- Complex second-kind relation (`paper.tex:1708`) for `secondKindComplex₂`. -/
theorem simpleGeronimus_secondKindComplex₂ (n : ℕ) {z : ℂ}
    (hz : ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ z) (c_ξ : ℂ) :
    (d_check.H n)⁻¹ * ((∫ x : ℝ, (z - (x : ℂ))⁻¹ * (poly₂ d_check n).eval (x : ℂ) *
        ((x : ℂ) - a)⁻¹ ∂μ) + c_ξ * (poly₂ d_check n).eval a) +
      ((d_check.H (n + 1))⁻¹ * geronimusConnector (X - C a) d d_check (n + 1) n) *
        ((∫ x : ℝ, (z - (x : ℂ))⁻¹ * (poly₂ d_check (n + 1)).eval (x : ℂ) *
          ((x : ℂ) - a)⁻¹ ∂μ) + c_ξ * (poly₂ d_check (n + 1)).eval a) =
      (d.H n)⁻¹ * secondKindComplex₂ (poly₂ d) μ n z := by
  have ha := ne_of_nodalPoly_singleton hroots; have hw₂ := continuousOn_inv_sub_Icc hz
  let ψ_check := complexIntFunctional μ (fun x : ℝ ↦ (z - (x : ℂ))⁻¹ * ((x : ℂ) - a)⁻¹)
    (integrable_poly_mul_Icc_complex hsupp (hw₂.mul (continuousOn_sub_inv_Icc ha)))
    (c_ξ • Polynomial.leval a)
  let ψ := complexIntFunctional μ (fun x : ℝ ↦ (z - (x : ℂ))⁻¹)
    (integrable_poly_mul_Icc_complex hsupp hw₂) 0
  have hpair : ∀ Q : ℂ[X], ψ_check (Q * (X - C a)) = ψ Q := fun Q ↦ by
    simp only [ψ_check, ψ, complexIntFunctional, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Polynomial.leval_apply, eval_mul, eval_sub, eval_X, eval_C, sub_self,
      mul_zero, smul_eq_mul, LinearMap.zero_apply, add_zero]
    refine integral_congr_ae ?_; filter_upwards [ae_iff.mpr hsupp] with x hx
    field_simp [sub_ne_zero.mpr (ha x hx)]
  have h := simpleGeronimus_secondKind₂_of_pairing (isGeronimus_singleton
    (geronimusComplexMeasureForm_isGeronimus μ hsupp _ hroots ξ)) d d_check ψ ψ_check hpair n
  simp only [ψ_check, ψ, complexIntFunctional, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, Polynomial.leval_apply, smul_eq_mul, LinearMap.zero_apply,
    add_zero] at h
  simp_rw [← mul_assoc, mul_comm ((_ : ℂ[X]).eval _) (z - (_ : ℂ))⁻¹] at h
  rw [secondKindComplex₂_def]; exact h

/-- Instantiation of `simpleGeronimus_mixedCdKernel` for `geronimusComplexMeasureForm` at `z ≠ a`
outside `[-R, R]`. -/
theorem simpleGeronimus_complexMeasure_mixedCdKernel {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hza : z ≠ a)
    (hz : ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ z) (y : ℂ) :
    let C₁ : ℕ → ℂ → ℂ := fun k w ↦ secondKindComplex₁ (poly₁ d) μ k w
    let C₁_check : ℕ → ℂ → ℂ := fun k w ↦
      (∫ x : ℝ, (poly₁ d_check k).eval (x : ℂ) * ((x : ℂ) - a)⁻¹ * (w - (x : ℂ))⁻¹ ∂μ) +
        ξ (poly₁ d_check k) ⟨0, by simp⟩ * (w - a)⁻¹
    (z - a) * mixedCdKernel d_check C₁_check (n - 1) z y =
      (y - a) * mixedCdKernel d C₁ (n - 1) z y -
        (poly₂ d_check n).eval y * (d_check.H n)⁻¹ *
          geronimusConnector (X - C a) d d_check n (n - 1) * C₁ (n - 1) z + 1 :=
  simpleGeronimus_mixedCdKernel (isGeronimus_singleton
    (geronimusComplexMeasureForm_isGeronimus μ hsupp [(a, 1)] hroots ξ)) d d_check _ _ z y
    (fun k ↦ simpleGeronimus_secondKindComplex₁ μ hsupp a hroots ξ d d_check k hza hz) hn

/-- Complete complex-measure instantiation of all simple Geronimus formulas
(`paper.tex:1741-1742, 1767-1774, 1812, 1826`) on `geronimusComplexMeasureForm`. -/
theorem simpleGeronimus_complexMeasure_formulas {n : ℕ} (hn : 1 ≤ n) (x y : ℂ) :
    let C₁ : ℕ → ℂ → ℂ := fun k z ↦ secondKindComplex₁ (poly₁ d) μ k z
    let ξ₀ : ℂ[X] →ₗ[ℂ] ℂ := LinearMap.proj ⟨0, by simp⟩ ∘ₗ ξ
    d_check.H 0 = -(C₁ 0 a - ξ₀ 1) ∧
    geronimusConnector (X - C a) d d_check n (n - 1) =
      -(C₁ n a - ξ₀ (poly₁ d n)) / (C₁ (n - 1) a - ξ₀ (poly₁ d (n - 1))) ∧
    (poly₁ d_check n).eval x =
      quasiDetLast !![C₁ (n - 1) a - ξ₀ (poly₁ d (n - 1)), (poly₁ d (n - 1)).eval x;
        C₁ n a - ξ₀ (poly₁ d n), (poly₁ d n).eval x] ∧
    d_check.H n =
      quasiDetLast !![C₁ (n - 1) a - ξ₀ (poly₁ d (n - 1)), d.H (n - 1);
        C₁ n a - ξ₀ (poly₁ d n), 0] ∧
    (poly₂ d_check n).eval y =
      -quasiDetLast !![C₁ (n - 1) a - ξ₀ (poly₁ d (n - 1)), d.H (n - 1);
        (y - a) * (mixedCdKernel d C₁ (n - 1) a y - ξ₀ (cdKernelX d (n - 1) y)) + 1, 0] := by
  let ξ₀ : ℂ[X] →ₗ[ℂ] ℂ := LinearMap.proj ⟨0, by simp⟩ ∘ₗ ξ
  have hG := isGeronimus_singleton (geronimusComplexMeasureForm_isGeronimus μ hsupp _ hroots ξ)
  let C₁ : ℕ → ℂ → ℂ := fun k z ↦ secondKindComplex₁ (poly₁ d) μ k z
  have hpair (k : ℕ) : geronimusComplexMeasureForm μ hsupp [(a, 1)] hroots ξ (poly₁ d k) 1 =
      -(C₁ k a - ξ₀ (poly₁ d k)) := by
    dsimp only [C₁]; rw [secondKindComplex₁_def]; exact simpleGeronimus_complexMeasure_pair ..
  obtain ⟨_, hH0, hω⟩ := simpleGeronimus_connector_coeff hG d d_check C₁ ξ₀ hpair
  obtain ⟨hP₁, hHn⟩ := simpleGeronimus_quasiDet_poly₁_H hG d d_check C₁ ξ₀ hpair hn x
  exact ⟨hH0, by simpa only [show n - 1 + 1 = n by omega] using hω (n - 1), hP₁, hHn,
    simpleGeronimus_quasiDet_poly₂ hG d d_check C₁ ξ₀ hpair hn y⟩

end SimpleComplexMeasures

end ComplexSimpleGeronimus

/-! ### 2. Quotient Polynomials, Residue Basis, and the Symmetric Jet Matrix `\mathcal{W}` -/

section ResidueAndWMatrix

variable {K : Type*}

/-- Bivariate divided-difference polynomial `\mathcal{V}(X, y) = (W_G(X) - W_G(y)) / (X - y)`
(`paper.tex:1853, 1857`). -/
def geronimusQuotientPoly [CommRing K] (W_G : K[X]) (y : K) : K[X] :=
  (W_G - C (W_G.eval y)) /ₘ (X - C y)

theorem geronimusQuotientPoly_def [CommRing K] (W_G : K[X]) (y : K) :
    geronimusQuotientPoly W_G y = (W_G - C (W_G.eval y)) /ₘ (X - C y) := by rfl

theorem X_sub_C_mul_geronimusQuotientPoly [CommRing K] (W_G : K[X]) (y : K) :
    (X - C y) * geronimusQuotientPoly W_G y = W_G - C (W_G.eval y) := by
  have h := modByMonic_add_div (W_G - C (W_G.eval y)) (X - C y)
  rwa [modByMonic_X_sub_C_eq_C_eval, eval_sub, eval_C, sub_self, map_zero, zero_add] at h

theorem natDegree_geronimusQuotientPoly_lt [CommRing K] [Nontrivial K] {W_G : K[X]}
    (hW : 0 < W_G.natDegree) (y : K) : (geronimusQuotientPoly W_G y).natDegree < W_G.natDegree := by
  have hdeg : (W_G - C (W_G.eval y)).natDegree = W_G.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by simpa using hW)
  rw [geronimusQuotientPoly_def, natDegree_divByMonic _ (monic_X_sub_C y), natDegree_X_sub_C, hdeg]
  omega

/-- Hermite partial-fraction residue polynomial basis `W_G /ₘ (X - q_i)^{l + 1}` indexed by
`Fin (totalMult r)` recursively along `r : RootMultData K`. -/
def geronimusResiduePoly [CommRing K] : (r : RootMultData K) → Fin (totalMult r) → K[X]
  | [] => Fin.elim0 ∘ Fin.cast totalMult_nil
  | (a, m) :: rest =>
    Sum.elim (fun l : Fin m ↦ (X - C a) ^ (m - 1 - l.val) * nodalPoly rest)
      (fun k ↦ (X - C a) ^ m * geronimusResiduePoly rest k) ∘
      finSumFinEquiv.symm ∘ Fin.cast (totalMult_cons a m rest)

theorem geronimusResiduePoly_cons [CommRing K] (a : K) (m : ℕ) (rest : RootMultData K) :
    geronimusResiduePoly ((a, m) :: rest) =
      Sum.elim (fun l : Fin m ↦ (X - C a) ^ (m - 1 - l.val) * nodalPoly rest)
        (fun k ↦ (X - C a) ^ m * geronimusResiduePoly rest k) ∘
        finSumFinEquiv.symm ∘ Fin.cast (totalMult_cons a m rest) := by rfl

theorem monic_geronimusResiduePoly [CommRing K] (r : RootMultData K) (j : Fin (totalMult r)) :
    (geronimusResiduePoly r j).Monic := by
  induction r with
  | nil => exact Fin.elim0 (Fin.cast totalMult_nil j)
  | cons p rest ih =>
    rcases p with ⟨a, m⟩; rw [geronimusResiduePoly_cons, Function.comp_apply, Function.comp_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) j) with
    | inl l => exact ((monic_X_sub_C a).pow _).mul (monic_nodalPoly rest)
    | inr k => exact ((monic_X_sub_C a).pow m).mul (ih k)

theorem natDegree_geronimusResiduePoly_lt [CommRing K] [Nontrivial K] (r : RootMultData K)
    (j : Fin (totalMult r)) : (geronimusResiduePoly r j).natDegree < totalMult r := by
  induction r with
  | nil => exact Fin.elim0 (Fin.cast totalMult_nil j)
  | cons p rest ih =>
    rcases p with ⟨a, m⟩; rw [geronimusResiduePoly_cons, Function.comp_apply, Function.comp_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) j) with
    | inl l =>
      simp only [Sum.elim_inl, totalMult_cons]; have := l.isLt
      rw [Monic.natDegree_mul ((monic_X_sub_C a).pow _) (monic_nodalPoly rest),
        Monic.natDegree_pow (monic_X_sub_C a), natDegree_X_sub_C, mul_one, natDegree_nodalPoly]
      omega
    | inr k =>
      simp only [Sum.elim_inr, totalMult_cons]; have := ih k
      rw [Monic.natDegree_mul ((monic_X_sub_C a).pow m) (monic_geronimusResiduePoly rest k),
        Monic.natDegree_pow (monic_X_sub_C a), natDegree_X_sub_C, mul_one]; omega

private lemma hasseDeriv_X_sub_C_eval [CommRing K] (a : K) : ∀ k : ℕ,
    (Polynomial.hasseDeriv k (X - C a)).eval a = if k = 1 then 1 else 0
  | 0 | 1 => by simp
  | k + 2 => by simp [Polynomial.hasseDeriv_X (k + 2) (by omega),
      Polynomial.hasseDeriv_C (k := k + 2) a (by omega)]

private lemma hasseDeriv_X_sub_C_pow_eval [CommRing K] (a : K) (d u : ℕ) :
    (Polynomial.hasseDeriv u ((X - C a) ^ d)).eval a = if u = d then 1 else 0 := by
  induction d generalizing u with
  | zero => rcases u with _ | u; · simp
            · rw [pow_zero, ← Polynomial.C_1,
                Polynomial.hasseDeriv_C (k := u + 1) 1 (by omega), eval_zero]; simp
  | succ d ih =>
    rcases u with _ | u; · simp
    · rw [pow_succ, Polynomial.hasseDeriv_mul, ← coe_evalRingHom, map_sum,
        sum_eq_single (u, 1) (fun ij hij hne ↦ by
          rw [mem_antidiagonal] at hij; rw [coe_evalRingHom, eval_mul, hasseDeriv_X_sub_C_eval,
            ite_eq_right_iff.mpr fun h ↦ False.elim (hne (Prod.ext (by omega) h)), mul_zero])
          (by simp), coe_evalRingHom, eval_mul, ih u, hasseDeriv_X_sub_C_eval]; simp

private lemma hasseDeriv_C_mul_X_sub_C_pow_eval [CommRing K] (a c : K) (t u : ℕ) :
    (Polynomial.hasseDeriv u (C c * (X - C a) ^ t)).eval a = if u = t then c else 0 := by
  rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul, eval_mul, eval_C,
    hasseDeriv_X_sub_C_pow_eval]; split_ifs <;> simp

private lemma hasseDeriv_X_sub_C_pow_mul_eval [CommRing K] (a : K) (d u : ℕ) (g : K[X]) :
    (Polynomial.hasseDeriv u ((X - C a) ^ d * g)).eval a =
      if d ≤ u then (Polynomial.hasseDeriv (u - d) g).eval a else 0 := by
  rw [Polynomial.hasseDeriv_mul, ← coe_evalRingHom, map_sum]
  split_ifs with hdu
  · rw [sum_eq_single (d, u - d) (fun ij hij hne ↦ by
        rw [mem_antidiagonal] at hij; rw [coe_evalRingHom, eval_mul, hasseDeriv_X_sub_C_pow_eval,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne (Prod.ext h (by omega)))), zero_mul])
      (by simp [Nat.add_sub_of_le hdu]), coe_evalRingHom, eval_mul, hasseDeriv_X_sub_C_pow_eval]
    simp
  · exact sum_eq_zero fun ij hij ↦ by
      rw [mem_antidiagonal] at hij; rw [coe_evalRingHom, eval_mul, hasseDeriv_X_sub_C_pow_eval,
        ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]

private lemma hasseDeriv_X_sub_C_pow_mul_eval_of_lt [CommRing K] (a : K) {m j : ℕ}
    (hjm : j < m) (g : K[X]) : (Polynomial.hasseDeriv j ((X - C a) ^ m * g)).eval a = 0 := by
  rw [hasseDeriv_X_sub_C_pow_mul_eval, ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma X_sub_C_mul_tele [CommRing K] (a y : K) (m : ℕ) :
    (X - C y) * (∑ t ∈ range m, C ((y - a) ^ (m - 1 - t)) * (X - C a) ^ t) =
      (X - C a) ^ m - C ((y - a) ^ m) := by
  have hsub : X - C y = (X - C a) - C (y - a) := by rw [map_sub]; ring
  rw [mul_sum, sum_congr rfl fun t ht ↦ show (X - C y) * (C ((y - a) ^ (m - 1 - t)) *
        (X - C a) ^ t) = C ((y - a) ^ (m - (t + 1))) * (X - C a) ^ (t + 1) -
        C ((y - a) ^ (m - t)) * (X - C a) ^ t from by
      rw [mem_range] at ht; rw [hsub, show m - (t + 1) = m - 1 - t by omega,
        show m - t = m - 1 - t + 1 by omega, pow_succ, pow_succ', map_mul]; ring,
    sum_range_sub (fun k ↦ C ((y - a) ^ (m - k)) * (X - C a) ^ k) m]; simp

/-- Exact Taylor/jet identity (`paper.tex:1853`):
`\mathcal{J}_r[\mathcal{V}(\cdot, y)]_j = E_j(y)` for all `r : RootMultData K` and `y : K`. -/
theorem jetVec_geronimusQuotientPoly_eq_eval_residuePoly [CommRing K] (r : RootMultData K)
    (y : K) (j : Fin (totalMult r)) :
    jetVec r (geronimusQuotientPoly (nodalPoly r) y) j = (geronimusResiduePoly r j).eval y := by
  induction r with
  | nil => exact Fin.elim0 (Fin.cast totalMult_nil j)
  | cons p rest ih =>
    rcases p with ⟨a, m⟩; let R := nodalPoly rest; have hreg := (monic_X_sub_C y).isRegular.left
    rw [jetVec_cons, geronimusResiduePoly_cons]; simp only [Function.comp_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) j) with
    | inl l =>
      have hid₁ : geronimusQuotientPoly (nodalPoly ((a, m) :: rest)) y =
          (∑ t ∈ range m, C ((y - a) ^ (m - 1 - t) * R.eval y) * (X - C a) ^ t) +
            (X - C a) ^ m * geronimusQuotientPoly R y := hreg <| by
        dsimp only; rw [X_sub_C_mul_geronimusQuotientPoly, nodalPoly_cons, eval_mul, eval_pow,
          eval_sub, eval_X, eval_C, mul_add, mul_left_comm (X - C y),
          X_sub_C_mul_geronimusQuotientPoly, mul_sum]
        simp_rw [map_mul, mul_assoc, mul_left_comm _ (C (R.eval y)), ← mul_sum]
        rw [X_sub_C_mul_tele]; dsimp only [R]; ring
      rw [Sum.elim_inl, hid₁, map_add, eval_add, hasseDeriv_X_sub_C_pow_mul_eval_of_lt a l.isLt,
        add_zero, map_sum, ← coe_evalRingHom, map_sum, sum_eq_single l.val (fun t _ htl ↦ by
            rw [coe_evalRingHom, hasseDeriv_C_mul_X_sub_C_pow_eval,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (htl h.symm))]) (by simp [l.isLt]),
        coe_evalRingHom, hasseDeriv_C_mul_X_sub_C_pow_eval,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; simp [R]
    | inr k =>
      have hid₂ : geronimusQuotientPoly (nodalPoly ((a, m) :: rest)) y =
          (∑ t ∈ range m, C ((y - a) ^ (m - 1 - t)) * (X - C a) ^ t) * R +
            C ((y - a) ^ m) * geronimusQuotientPoly R y := hreg <| by
        dsimp only; rw [X_sub_C_mul_geronimusQuotientPoly, nodalPoly_cons, eval_mul, eval_pow,
          eval_sub, eval_X, eval_C, mul_add, ← mul_assoc, X_sub_C_mul_tele,
          mul_left_comm (X - C y), X_sub_C_mul_geronimusQuotientPoly]; dsimp only [R]
        rw [map_mul]; ring
      rw [Sum.elim_inr, hid₂, jetVec_add, Pi.add_apply, mul_comm _ R,
        jetVec_nodalPoly_mul_eq_zero rest, Pi.zero_apply, zero_add, ← smul_eq_C_mul, jetVec_smul,
        Pi.smul_apply, smul_eq_mul, ih k]; simp

/-- The `N × N` Geronimus jet matrix `\mathcal{W}_{i, j} = \mathcal{J}_r[E_i]_j`
(`paper.tex:1838-1857`). -/
def geronimusWMatrix [CommRing K] (r : RootMultData K) :
    Matrix (Fin (totalMult r)) (Fin (totalMult r)) K :=
  fun i j ↦ jetVec r (geronimusResiduePoly r i) j

@[simp] theorem geronimusWMatrix_apply [CommRing K] (r : RootMultData K)
    (i j : Fin (totalMult r)) :
    geronimusWMatrix r i j = jetVec r (geronimusResiduePoly r i) j := by rfl

private lemma geronimusWMatrix_with_transpose [CommRing K] (P : K[X]) (r : RootMultData K)
    (i j : Fin (totalMult r)) :
    jetVec r (P * geronimusResiduePoly r i) j = jetVec r (P * geronimusResiduePoly r j) i := by
  induction r generalizing P with
  | nil => exact Fin.elim0 (Fin.cast totalMult_nil i)
  | cons p rest ih =>
    rcases p with ⟨a, m⟩
    rw [geronimusResiduePoly_cons, jetVec_cons, jetVec_cons]; simp only [Function.comp_apply]
    rcases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) i) with l₁ | k₁ <;>
      rcases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) j) with l₂ | k₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [mul_left_comm P _ (nodalPoly rest), mul_left_comm P _ (nodalPoly rest),
        hasseDeriv_X_sub_C_pow_mul_eval, hasseDeriv_X_sub_C_pow_mul_eval]
      split_ifs <;> first | (congr 3; omega) | omega | rfl
    · rw [← mul_assoc, mul_comm _ (nodalPoly rest), jetVec_nodalPoly_mul_eq_zero rest,
        Pi.zero_apply, mul_left_comm P ((X - C a) ^ m),
        hasseDeriv_X_sub_C_pow_mul_eval_of_lt a l₁.isLt]
    · rw [mul_left_comm P ((X - C a) ^ m), hasseDeriv_X_sub_C_pow_mul_eval_of_lt a l₂.isLt,
        ← mul_assoc, mul_comm _ (nodalPoly rest), jetVec_nodalPoly_mul_eq_zero rest, Pi.zero_apply]
    · rw [← mul_assoc, ← mul_assoc]; exact ih _ k₁ k₂

/-- Symmetry `\mathcal{W}^\top = \mathcal{W}` for ALL `r : RootMultData K` without `Nodup`. -/
theorem geronimusWMatrix_transpose [CommRing K] (r : RootMultData K) :
    (geronimusWMatrix r)ᵀ = geronimusWMatrix r := by
  ext i j; change jetVec r (geronimusResiduePoly r j) i = jetVec r (geronimusResiduePoly r i) j
  simpa using (geronimusWMatrix_with_transpose (1 : K[X]) r i j).symm

/-- Explicit anti-diagonal formula for a single root `(a, m)`:
`geronimusWMatrix [(a, m)] i j = if i.val + j.val = m - 1 then 1 else 0`. -/
theorem geronimusWMatrix_singleton [CommRing K] (a : K) (m : ℕ) (i j : Fin (totalMult [(a, m)])) :
    geronimusWMatrix [(a, m)] i j = if i.val + j.val = m - 1 then 1 else 0 := by
  rw [geronimusWMatrix_apply, geronimusResiduePoly_cons, jetVec_cons]
  have hcast (idx : Fin (totalMult [(a, m)])) : finSumFinEquiv.symm
      (Fin.cast (totalMult_cons a m []) idx) = Sum.inl (Fin.cast (by simp) idx) :=
    finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; ext; rfl)
  simp only [Function.comp_apply, hcast, Sum.elim_inl, Fin.val_cast, nodalPoly_nil, mul_one,
    hasseDeriv_X_sub_C_pow_eval]
  have hi := i.isLt; have hj := j.isLt
  simp only [totalMult_cons, totalMult_nil, add_zero] at hi hj; split_ifs <;> first | rfl | omega

/-- For a single root `(a, m)`, `geronimusWMatrix [(a, m)]` is anti-lower-triangular (`1` on
`i + j = m - 1`, `0` elsewhere) under increasing per-root derivative order `0, ..., m - 1`. -/
theorem geronimusWMatrix_antiLowerTriangular [CommRing K] (a : K) (m : ℕ)
    (i j : Fin (totalMult [(a, m)])) :
    (i.val + j.val < m - 1 → geronimusWMatrix [(a, m)] i j = 0) ∧
    (i.val + j.val = m - 1 → geronimusWMatrix [(a, m)] i j = 1) := by
  rw [geronimusWMatrix_singleton]; exact ⟨fun h ↦ by simp [Nat.ne_of_lt h], fun h ↦ by simp [h]⟩

/-- Reversing the per-root row order (decreasing pole order `m - 1, ..., 0`) turns the single-root
jet block `geronimusWMatrix [(a, m)]` into an upper-triangular (indeed identity) matrix, matching
the upper-triangular convention referenced at `paper.tex:1857`. -/
theorem geronimusWMatrix_singleton_revRows_upperTriangular [CommRing K] (a : K) (m : ℕ)
    (i j : Fin (totalMult [(a, m)])) (hij : j < i) :
    geronimusWMatrix [(a, m)] i.rev j = 0 := by
  rw [geronimusWMatrix_singleton]
  have hi := i.isLt
  have hj := j.isLt
  have hlt : j.val < i.val := hij
  simp only [totalMult_cons, totalMult_nil, add_zero] at hi hj
  rw [Fin.val_rev]
  simp only [totalMult_cons, totalMult_nil, add_zero]
  exact ite_eq_right (by omega)

end ResidueAndWMatrix

/-! ### 3. General Christoffel–Geronimus Formulas (`paper.tex:1834-1858`) -/

section GeneralGeronimus

variable {K : Type*} [Field K]

private lemma sum_range_sum_range_eq_sum_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) :
    ∀ n : ℕ, (∑ m ∈ range (n + 1), ∑ k ∈ range (m + 1), f k m) =
      ∑ k ∈ range (n + 1), ∑ m ∈ Ico k (n + 1), f k m
  | 0 => by simp
  | m + 1 => by
    conv_lhs => rw [sum_range_succ]; arg 2; rw [sum_range_succ]
    rw [sum_range_sum_range_eq_sum_Ico f m]; conv_rhs => rw [sum_range_succ]
    rw [← add_assoc, Nat.Ico_succ_singleton, sum_singleton, ← sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun k hk ↦ by
      rw [mem_range] at hk; rw [sum_Ico_succ_top (by omega : k ≤ m + 1)])

/-- Polynomial CD kernel expansion for a general `W_G` of degree `N`, `0 < N ≤ n`. -/
theorem generalGeronimus_cdKernelX {W_G : K[X]} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform W_G B B_check) (d : GaussBorelData B)
    (d_check : GaussBorelData B_check) {n : ℕ} (hNn : W_G.natDegree ≤ n) (hN : 0 < W_G.natDegree)
    (y : K) :
    cdKernelX d_check (n - 1) y = W_G.eval y • cdKernelX d (n - 1) y -
      ∑ l : Fin W_G.natDegree, (∑ k ∈ Ico n (n + W_G.natDegree), (d_check.H k)⁻¹ *
        geronimusConnector W_G d d_check k (n - W_G.natDegree + l.val) *
        (poly₂ d_check k).eval y) • poly₁ d (n - W_G.natDegree + l.val) := by
  let N := W_G.natDegree; let ω := geronimusConnector W_G d d_check
  obtain ⟨n₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, cdKernelX_def]
  have h1 : ∑ k ∈ range (n₀ + 1), C ((poly₂ d_check k).eval y * (d_check.H k)⁻¹) *
      poly₁ d_check k = ∑ m ∈ range (n₀ + 1), (∑ k ∈ Ico m (n₀ + 1), (d_check.H k)⁻¹ * ω k m *
        (poly₂ d_check k).eval y) • poly₁ d m := by
    refine (sum_congr rfl fun k _ ↦ ?_).trans ((sum_range_sum_range_eq_sum_Ico (fun m k ↦
      C ((d_check.H k)⁻¹ * ω k m * (poly₂ d_check k).eval y) * poly₁ d m) n₀).trans
      (sum_congr rfl fun m _ ↦ by simp only [Finset.sum_smul, smul_eq_C_mul]))
    rw [generalGeronimusConnector_poly₁ W_G d d_check k, mul_sum]
    exact sum_congr rfl fun m _ ↦ by dsimp only [ω]; rw [← mul_assoc, ← map_mul]; congr 1; ring
  have hterm (m : ℕ) (hm : m ∈ range (n₀ + 1)) :
      (∑ k ∈ Ico m (n₀ + 1), (d_check.H k)⁻¹ * ω k m * (poly₂ d_check k).eval y) • poly₁ d m =
      (W_G.eval y * ((d.H m)⁻¹ * (poly₂ d m).eval y)) • poly₁ d m -
        if n₀ + 1 - N ≤ m then (∑ k ∈ Ico (n₀ + 1) (n₀ + 1 + N),
          (d_check.H k)⁻¹ * ω k m * (poly₂ d_check k).eval y) • poly₁ d m else 0 := by
    rw [mem_range] at hm
    let S (k : ℕ) : K := (d_check.H k)⁻¹ * ω k m * (poly₂ d_check k).eval y
    have hfull (b : ℕ) (hb : m + N + 1 ≤ b) : (∑ k ∈ Ico m b, S k) =
        W_G.eval y * ((d.H m)⁻¹ * (poly₂ d m).eval y) := by
      rw [← generalGeronimusConnector_poly₂ hG d d_check m y,
        ← sum_subset (Ico_subset_Ico_right hb)]
      exact fun k hk hkn ↦ by
        simp only [mem_Ico] at hk hkn; dsimp only [S, ω]
        rw [geronimusConnector_of_gt_natDegree hG d d_check (by dsimp [N] at hkn ⊢; omega),
          mul_zero, zero_mul]
    split_ifs with hmN
    · have hext := hfull (n₀ + 1 + N) (by dsimp [N]; omega)
      rw [← Ico_union_Ico_eq_Ico (by omega : m ≤ n₀ + 1) (by omega), sum_union
        (disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_Ico] at h1 h2; omega)] at hext
      rw [eq_sub_of_add_eq hext, sub_smul]
    · rw [sub_zero, hfull (n₀ + 1) (by dsimp [N] at hmN ⊢; omega)]
  rw [h1, sum_congr rfl hterm, sum_sub_distrib]; congr 1
  · rw [cdKernelX_def, smul_sum]; exact sum_congr rfl fun _ _ ↦ by
      rw [← smul_eq_C_mul, smul_smul]; congr 1; ring
  · rw [Finset.sum_ite, sum_const_zero, add_zero, show (range (n₀ + 1)).filter (n₀ + 1 - N ≤ ·) =
        Ico (n₀ + 1 - N) (n₀ + 1) by ext; simp; omega, sum_Ico_eq_sum_range,
      show n₀ + 1 - (n₀ + 1 - N) = N by dsimp [N] at *; omega, ← Fin.sum_univ_eq_sum_range]

private lemma sum_fin_natDegree_B_check {r : RootMultData K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (ξ : K[X] →ₗ[K] Fin (totalMult r) → K)
    (jetC₁ : ℕ → Fin (totalMult r) → K) (hjetC₁ : ∀ m j,
      B_check (poly₁ d m) (geronimusResiduePoly r j) =
        -(jetC₁ m j - (ξ (poly₁ d m) ᵥ* geronimusWMatrix r) j))
    (hW : (nodalPoly r).natDegree = totalMult r) (n : ℕ) (j : Fin (totalMult r)) (c : ℕ → K) :
    (∑ l : Fin (nodalPoly r).natDegree, B_check (c l.val • poly₁ d (n - (nodalPoly r).natDegree +
      l.val)) (geronimusResiduePoly r j)) = -∑ l : Fin (totalMult r), c l.val * (jetC₁
        (n - totalMult r + l.val) j - (ξ (poly₁ d (n - totalMult r + l.val)) ᵥ*
          geronimusWMatrix r) j) := by
  rw [← sum_neg_distrib]; refine Finset.sum_equiv (finCongr hW) (by simp) fun l _ ↦ ?_
  simp only [finCongr_apply, Fin.val_cast, map_smul, LinearMap.smul_apply, smul_eq_mul, hjetC₁,
    hW]; ring

section GeronimusMatrices

variable (r : RootMultData K) {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
  (ξ : K[X] →ₗ[K] Fin (totalMult r) → K) (jetC₁ : ℕ → Fin (totalMult r) → K)

/-- The `N × N` Geronimus jet matrix with `(k, j)` entry
`jetC₁ (n - N + k) j - (ξ (poly₁ d (n - N + k)) ᵥ* geronimusWMatrix r) j`
(`paper.tex:1837-1848`). -/
def geronimusJetMatrix (n : ℕ) : Matrix (Fin (totalMult r)) (Fin (totalMult r)) K := fun k j ↦
  jetC₁ (n - totalMult r + k.val) j -
    (ξ (poly₁ d (n - totalMult r + k.val)) ᵥ* geronimusWMatrix r) j

@[simp] theorem geronimusJetMatrix_apply (n : ℕ) (k j : Fin (totalMult r)) :
    geronimusJetMatrix r d ξ jetC₁ n k j = jetC₁ (n - totalMult r + k.val) j -
      (ξ (poly₁ d (n - totalMult r + k.val)) ᵥ* geronimusWMatrix r) j := by rfl

/-- Bordered `(N + 1) × (N + 1)` matrix for `\check{P}_{1, n}(x)` (`paper.tex:1837-1840`). -/
def geronimusBorderedPoly₁ (n : ℕ) (x : K) :
    Matrix (Fin (totalMult r + 1)) (Fin (totalMult r + 1)) K :=
  borderedMatrix (geronimusJetMatrix r d ξ jetC₁ n)
    (fun k ↦ (poly₁ d (n - totalMult r + k.val)).eval x)
    (fun j ↦ jetC₁ n j - (ξ (poly₁ d n) ᵥ* geronimusWMatrix r) j) ((poly₁ d n).eval x)

theorem geronimusBorderedPoly₁_def (n : ℕ) (x : K) :
    geronimusBorderedPoly₁ r d ξ jetC₁ n x = borderedMatrix (geronimusJetMatrix r d ξ jetC₁ n)
      (fun k ↦ (poly₁ d (n - totalMult r + k.val)).eval x)
      (fun j ↦ jetC₁ n j - (ξ (poly₁ d n) ᵥ* geronimusWMatrix r) j) ((poly₁ d n).eval x) := by rfl

/-- Bordered `(N + 1) × (N + 1)` matrix for `\check{H}_n` (`paper.tex:1844-1848`). -/
def geronimusBorderedNorm (n : ℕ) (hN : 0 < totalMult r) :
    Matrix (Fin (totalMult r + 1)) (Fin (totalMult r + 1)) K :=
  borderedMatrix (geronimusJetMatrix r d ξ jetC₁ n) (Pi.single ⟨0, hN⟩ (d.H (n - totalMult r)))
    (fun j ↦ jetC₁ n j - (ξ (poly₁ d n) ᵥ* geronimusWMatrix r) j) 0

theorem geronimusBorderedNorm_def (n : ℕ) (hN : 0 < totalMult r) :
    geronimusBorderedNorm r d ξ jetC₁ n hN = borderedMatrix (geronimusJetMatrix r d ξ jetC₁ n)
      (Pi.single ⟨0, hN⟩ (d.H (n - totalMult r)))
      (fun j ↦ jetC₁ n j - (ξ (poly₁ d n) ᵥ* geronimusWMatrix r) j) 0 := by rfl

/-- Bordered `(N + 1) × (N + 1)` matrix for `\check{P}_{2, n}(y)` (`paper.tex:1851-1855`). -/
def geronimusBorderedPoly₂ (jetKmix : K → Fin (totalMult r) → K) (n : ℕ)
    (hN : 0 < totalMult r) (y : K) : Matrix (Fin (totalMult r + 1)) (Fin (totalMult r + 1)) K :=
  borderedMatrix (geronimusJetMatrix r d ξ jetC₁ n) (Pi.single ⟨0, hN⟩ (d.H (n - totalMult r)))
    (fun j ↦ (nodalPoly r).eval y * (jetKmix y j - (ξ (cdKernelX d (n - 1) y) ᵥ*
      geronimusWMatrix r) j) + jetVec r (geronimusQuotientPoly (nodalPoly r) y) j) 0

theorem geronimusBorderedPoly₂_def (jetKmix : K → Fin (totalMult r) → K) (n : ℕ)
    (hN : 0 < totalMult r) (y : K) :
    geronimusBorderedPoly₂ r d ξ jetC₁ jetKmix n hN y = borderedMatrix (geronimusJetMatrix r d ξ
      jetC₁ n) (Pi.single ⟨0, hN⟩ (d.H (n - totalMult r))) (fun j ↦ (nodalPoly r).eval y *
      (jetKmix y j - (ξ (cdKernelX d (n - 1) y) ᵥ* geronimusWMatrix r) j) +
      jetVec r (geronimusQuotientPoly (nodalPoly r) y) j) 0 := by rfl

end GeronimusMatrices

private lemma quasiDetLast_bordered_of_row_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) K}
    (hM : IsUnit M) (v row col : Fin N → K) (corner : K)
    (hrow : ∀ j : Fin N, (∑ k : Fin N, v k * M k j) = row j) :
    quasiDetLast (borderedMatrix M col row corner) = corner - ∑ k : Fin N, v k * col k := by
  rw [quasiDetLast_def, borderedMatrix_submatrix_castSucc]
  simp only [borderedMatrix_last_last, borderedMatrix_last_castSucc, borderedMatrix_castSucc_last]
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hrow_inv (j : Fin N) : (∑ i : Fin N, row i * M⁻¹ i j) = v j := by
    simp_rw [← hrow, sum_mul]; rw [sum_comm]; trans ∑ k : Fin N, v k * (M * M⁻¹) k j
    · exact sum_congr rfl fun k _ ↦ by simp only [Matrix.mul_apply, mul_sum, mul_assoc]
    · simp [hMinv, Matrix.one_apply]
  rw [show ∑ i : Fin N, ∑ j : Fin N, row i * M⁻¹ i j * col j = ∑ j : Fin N, v j * col j by
    rw [sum_comm]; exact sum_congr rfl fun j _ ↦ by rw [← sum_mul, hrow_inv]]

section GeneralFormulas

variable (r : RootMultData K) {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
  (hG : IsGeronimusTransform (nodalPoly r) B B_check) (d : GaussBorelData B)
  (d_check : GaussBorelData B_check) {n : ℕ} (hNn : totalMult r ≤ n) (hN : 0 < totalMult r)
  (ξ : K[X] →ₗ[K] Fin (totalMult r) → K) (jetC₁ : ℕ → Fin (totalMult r) → K)
  (jetKmix : K → Fin (totalMult r) → K)
include hG hNn hN

/-- **General Geronimus residue splitting**: derives both the row-`n` connector linear system and
the `cdKernelX` residue equation from non-circular pairing hypotheses `hjetC₁` and `hjetKmix`. -/
theorem generalGeronimus_residue_splitting (y : K)
    (hjetC₁ : ∀ m j, B_check (poly₁ d m) (geronimusResiduePoly r j) =
      -(jetC₁ m j - (ξ (poly₁ d m) ᵥ* geronimusWMatrix r) j))
    (hjetKmix : ∀ j, jetKmix y j = ∑ k ∈ range n, (poly₂ d k).eval y * (d.H k)⁻¹ * jetC₁ k j) :
    (∀ j : Fin (totalMult r), (∑ k : Fin (totalMult r), geronimusConnector (nodalPoly r) d d_check
        n (n - totalMult r + k.val) * (jetC₁ (n - totalMult r + k.val) j -
          (ξ (poly₁ d (n - totalMult r + k.val)) ᵥ* geronimusWMatrix r) j)) +
        (jetC₁ n j - (ξ (poly₁ d n) ᵥ* geronimusWMatrix r) j) = 0) ∧
    (∀ j : Fin (totalMult r), ∑ l : Fin (totalMult r), (∑ k ∈ Ico n (n + totalMult r),
        (d_check.H k)⁻¹ * geronimusConnector (nodalPoly r) d d_check k (n - totalMult r + l.val) *
          (poly₂ d_check k).eval y) * (jetC₁ (n - totalMult r + l.val) j -
            (ξ (poly₁ d (n - totalMult r + l.val)) ᵥ* geronimusWMatrix r) j) =
        (nodalPoly r).eval y * (jetKmix y j -
          (ξ (cdKernelX d (n - 1) y) ᵥ* geronimusWMatrix r) j) +
          jetVec r (geronimusQuotientPoly (nodalPoly r) y) j) := by
  let N := totalMult r; let W_G := nodalPoly r
  have hW_deg : W_G.natDegree = N := natDegree_nodalPoly r
  have horth_lt (Q : K[X]) (hQ : Q.natDegree < n) : B_check (poly₁ d_check n) Q = 0 := by
    rw [Q.as_sum_range, map_sum]; refine sum_eq_zero fun m hm ↦ ?_; rw [mem_range] at hm
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      orthogonality_poly₁_monomial d_check (by omega)]; simp [show m ≠ n by omega]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hc := congrArg (fun P ↦ B_check P (geronimusResiduePoly r j))
      (generalGeronimusConnector_poly₁_of_le hG d d_check (n := n) (hW_deg ▸ hNn))
    rw [horth_lt _ ((natDegree_geronimusResiduePoly_lt r j).trans_le hNn), map_add,
      LinearMap.add_apply, map_sum, LinearMap.sum_apply, hjetC₁ n j] at hc
    simp_rw [← smul_eq_C_mul] at hc
    rw [sum_fin_natDegree_B_check d ξ jetC₁ hjetC₁ hW_deg n j
      (fun k ↦ geronimusConnector W_G d d_check n (n - W_G.natDegree + k)), hW_deg] at hc
    simpa [W_G, N, neg_zero, neg_add_rev, neg_neg, add_comm] using (congrArg Neg.neg hc).symm
  · have hproj : B_check (cdKernelX d_check (n - 1) y) (geronimusResiduePoly r j) =
        (geronimusResiduePoly r j).eval y := by
      have hdeg := natDegree_geronimusResiduePoly_lt r j
      conv_lhs => rw [(geronimusResiduePoly r j).as_sum_range, map_sum]
      conv_rhs => rw [(geronimusResiduePoly r j).as_sum_range, ← coe_evalRingHom, map_sum]
      refine sum_congr rfl fun m hm ↦ ?_; rw [mem_range] at hm
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul,
        cdKernel_proj_monomial_right d_check (n - 1) m (by omega) y]; simp [coe_evalRingHom]
    have hcd := congrArg (fun P ↦ B_check P (geronimusResiduePoly r j))
      (generalGeronimus_cdKernelX hG d d_check (n := n) (hW_deg ▸ hNn) (hW_deg ▸ hN) y)
    have hKmix : B_check (cdKernelX d (n - 1) y) (geronimusResiduePoly r j) =
        -(jetKmix y j - (ξ (cdKernelX d (n - 1) y) ᵥ* geronimusWMatrix r) j) := by
      have hsplit : n - 1 + 1 = n := by omega
      rw [cdKernelX_def, hsplit, map_sum, LinearMap.sum_apply, hjetKmix j, map_sum]
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, sum_mul]
      rw [Finset.sum_comm, ← sum_sub_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun k _ ↦ by
        simp_rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          mul_assoc, ← mul_sum]
        rw [hjetC₁ k j]; simp only [Matrix.vecMul, dotProduct]; ring
    rw [hproj, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum,
      LinearMap.sum_apply, ← jetVec_geronimusQuotientPoly_eq_eval_residuePoly r y j, hKmix,
      sum_fin_natDegree_B_check d ξ jetC₁ hjetC₁ hW_deg n j (fun l ↦
        ∑ k ∈ Ico n (n + W_G.natDegree), (d_check.H k)⁻¹ *
          geronimusConnector W_G d d_check k (n - W_G.natDegree + l) * (poly₂ d_check k).eval y),
      hW_deg] at hcd
    exact eq_of_sub_eq_zero (by linear_combination -hcd)

/-- **General Christoffel–Geronimus bordered quasi-determinant formulas from splitting**
(`paper.tex:1837-1855`). -/
theorem generalGeronimus_formulas_of_splitting (x y : K)
    (hsplit₁ : ∀ j : Fin (totalMult r), (∑ k : Fin (totalMult r), geronimusConnector (nodalPoly r)
        d d_check n (n - totalMult r + k.val) * (jetC₁ (n - totalMult r + k.val) j -
          (ξ (poly₁ d (n - totalMult r + k.val)) ᵥ* geronimusWMatrix r) j)) +
        (jetC₁ n j - (ξ (poly₁ d n) ᵥ* geronimusWMatrix r) j) = 0)
    (hsplit₂ : ∀ j : Fin (totalMult r), ∑ l : Fin (totalMult r), (∑ k ∈ Ico n (n + totalMult r),
        (d_check.H k)⁻¹ * geronimusConnector (nodalPoly r) d d_check k (n - totalMult r + l.val) *
          (poly₂ d_check k).eval y) * (jetC₁ (n - totalMult r + l.val) j -
            (ξ (poly₁ d (n - totalMult r + l.val)) ᵥ* geronimusWMatrix r) j) =
        (nodalPoly r).eval y * (jetKmix y j -
          (ξ (cdKernelX d (n - 1) y) ᵥ* geronimusWMatrix r) j) +
          jetVec r (geronimusQuotientPoly (nodalPoly r) y) j)
    (hM : IsUnit (geronimusJetMatrix r d ξ jetC₁ n)) :
    (poly₁ d_check n).eval x = quasiDetLast (geronimusBorderedPoly₁ r d ξ jetC₁ n x) ∧
    d_check.H n = quasiDetLast (geronimusBorderedNorm r d ξ jetC₁ n hN) ∧
    (poly₂ d_check n).eval y =
      -quasiDetLast (geronimusBorderedPoly₂ r d ξ jetC₁ jetKmix n hN y) := by
  let v₁ (k : Fin (totalMult r)) : K :=
    -geronimusConnector (nodalPoly r) d d_check n (n - totalMult r + k.val)
  have hv₁ (j : Fin (totalMult r)) : (∑ k : Fin (totalMult r), v₁ k *
      geronimusJetMatrix r d ξ jetC₁ n k j) =
      jetC₁ n j - (ξ (poly₁ d n) ᵥ* geronimusWMatrix r) j := by
    simp only [v₁, geronimusJetMatrix_apply, neg_mul, sum_neg_distrib]
    exact (eq_neg_of_add_eq_zero_right (hsplit₁ j)).symm
  have hW_deg : (nodalPoly r).natDegree = totalMult r := natDegree_nodalPoly r
  have hb := (generalGeronimusConnector_banded (monic_nodalPoly r) hG d d_check).2.2.2 n
    (hW_deg ▸ hNn); rw [hW_deg] at hb
  refine ⟨?_, ?_, ?_⟩
  · rw [geronimusBorderedPoly₁_def, quasiDetLast_bordered_of_row_eq hM v₁ _ _ _ hv₁]
    have hconn := congrArg (Polynomial.eval x)
      (generalGeronimusConnector_poly₁_of_le hG d d_check (n := n) (hW_deg ▸ hNn))
    rw [eval_add, ← coe_evalRingHom, map_sum] at hconn; simp only [coe_evalRingHom] at hconn
    rw [hconn, add_comm, sub_eq_add_neg]; congr 1; rw [← sum_neg_distrib]
    exact Finset.sum_equiv (finCongr hW_deg) (by simp) fun k _ ↦ by
      simp only [finCongr_apply, Fin.val_cast, v₁, neg_mul, neg_neg, hW_deg, eval_mul, eval_C]
  · rw [geronimusBorderedNorm_def, quasiDetLast_bordered_of_row_eq hM v₁ _ _ _ hv₁]
    simp [v₁, Pi.single_apply, hb, d.hH (n - totalMult r)]
  · rw [geronimusBorderedPoly₂_def, quasiDetLast_bordered_of_row_eq hM _ _ _ _ hsplit₂]
    simp only [Pi.single_apply, zero_sub, neg_neg, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ite_true, Nat.add_zero]
    rw [sum_eq_single n (fun k hk hkn ↦ by
        rw [mem_Ico] at hk; rw [geronimusConnector_of_gt_natDegree hG d d_check
          (by rw [hW_deg]; omega), mul_zero, zero_mul])
      (fun h ↦ absurd (mem_Ico.mpr ⟨le_rfl, by omega⟩) h), hb]
    field_simp [d_check.hH n, d.hH (n - totalMult r)]

/-- **General Christoffel–Geronimus formulas (`paper.tex:1837-1855`)** for arbitrary root
multiplicity data `r : RootMultData K` (`0 < totalMult r ≤ n`), derived directly from the
non-circular pairing and mixed-kernel hypotheses `hjetC₁` and `hjetKmix`. -/
theorem generalGeronimus_formulas (x y : K)
    (hjetC₁ : ∀ m j, B_check (poly₁ d m) (geronimusResiduePoly r j) =
      -(jetC₁ m j - (ξ (poly₁ d m) ᵥ* geronimusWMatrix r) j))
    (hjetKmix : ∀ j, jetKmix y j = ∑ k ∈ range n, (poly₂ d k).eval y * (d.H k)⁻¹ * jetC₁ k j)
    (hM : IsUnit (geronimusJetMatrix r d ξ jetC₁ n)) :
    (poly₁ d_check n).eval x = quasiDetLast (geronimusBorderedPoly₁ r d ξ jetC₁ n x) ∧
    d_check.H n = quasiDetLast (geronimusBorderedNorm r d ξ jetC₁ n hN) ∧
    (poly₂ d_check n).eval y =
      -quasiDetLast (geronimusBorderedPoly₂ r d ξ jetC₁ jetKmix n hN y) :=
  let ⟨hsplit₁, hsplit₂⟩ :=
    generalGeronimus_residue_splitting r hG d d_check hNn hN ξ jetC₁ jetKmix y hjetC₁ hjetKmix
  generalGeronimus_formulas_of_splitting r hG d d_check hNn hN ξ jetC₁ jetKmix x y
    hsplit₁ hsplit₂ hM

end GeneralFormulas

end GeneralGeronimus

/-! ### 4. Analytic Complex Cauchy-Jet Verification -/

section ComplexGeneralGeronimus

/-- Extracts the `(root, order)` pair `(q_i, l)` corresponding to index `j : Fin (totalMult r)`. -/
def rootOrderPair {K : Type*} : (r : RootMultData K) → Fin (totalMult r) → K × ℕ
  | [] => Fin.elim0 ∘ Fin.cast totalMult_nil
  | (a, m) :: rest =>
    Sum.elim (fun l : Fin m ↦ (a, l.val)) (rootOrderPair rest) ∘
      finSumFinEquiv.symm ∘ Fin.cast (totalMult_cons a m rest)

theorem rootOrderPair_cons {K : Type*} (a : K) (m : ℕ) (rest : RootMultData K) :
    rootOrderPair ((a, m) :: rest) =
      Sum.elim (fun l : Fin m ↦ (a, l.val)) (rootOrderPair rest) ∘
        finSumFinEquiv.symm ∘ Fin.cast (totalMult_cons a m rest) := by rfl

private lemma rootOrderPair_fst_ne_of_nodalPoly {R : ℝ} (r : RootMultData ℂ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval (x : ℂ) ≠ 0) (j : Fin (totalMult r)) :
    ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ (rootOrderPair r j).1 := by
  induction r with
  | nil => exact Fin.elim0 (Fin.cast totalMult_nil j)
  | cons p rest ih =>
    rcases p with ⟨a, m⟩; rw [rootOrderPair_cons, Function.comp_apply, Function.comp_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) j) with
    | inl l => exact fun x hx hxa ↦ hroots x hx (by
        simp only [Sum.elim_inl] at hxa
        rw [nodalPoly_cons, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hxa, sub_self,
          zero_pow (by have := l.isLt; omega), zero_mul])
    | inr k => exact ih (fun x hx ↦ right_ne_zero_of_mul
        (by simpa only [nodalPoly_cons, eval_mul] using hroots x hx)) k

/-- Taylor jet of the Cauchy integral `(l!)⁻¹ d^l/dz^l ∫ P(x) (z - x)⁻¹ dμ(x)` at the
roots and multiplicities of `r`: `j ↦ -∫ P(x) (x - q_i)⁻¹ ^ (l + 1) dμ(x)`. -/
def complexCauchyJet (μ : Measure ℝ) (r : RootMultData ℂ) (P : ℂ[X])
    (j : Fin (totalMult r)) : ℂ :=
  -∫ x : ℝ, P.eval (x : ℂ) * ((x : ℂ) - (rootOrderPair r j).1)⁻¹ ^
    ((rootOrderPair r j).2 + 1) ∂μ

theorem complexCauchyJet_def (μ : Measure ℝ) (r : RootMultData ℂ) (P : ℂ[X])
    (j : Fin (totalMult r)) : complexCauchyJet μ r P j = -∫ x : ℝ, P.eval (x : ℂ) *
      ((x : ℂ) - (rootOrderPair r j).1)⁻¹ ^ ((rootOrderPair r j).2 + 1) ∂μ := by rfl

theorem complexCauchyJet_add (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℂ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval (x : ℂ) ≠ 0) (P₁ P₂ : ℂ[X]) :
    complexCauchyJet μ r (P₁ + P₂) = complexCauchyJet μ r P₁ + complexCauchyJet μ r P₂ := by
  ext j; rw [Pi.add_apply, complexCauchyJet_def, complexCauchyJet_def, complexCauchyJet_def]
  have hw : ContinuousOn (fun x : ℝ ↦ ((x : ℂ) - (rootOrderPair r j).1)⁻¹ ^
      ((rootOrderPair r j).2 + 1)) (Set.Icc (-R) R) :=
    (continuousOn_sub_inv_Icc (rootOrderPair_fst_ne_of_nodalPoly r hroots j)).pow _
  simp_rw [eval_add, add_mul]; rw [integral_add (integrable_poly_mul_Icc_complex hsupp hw P₁)
    (integrable_poly_mul_Icc_complex hsupp hw P₂)]; ring

theorem complexCauchyJet_smul (μ : Measure ℝ) (r : RootMultData ℂ) (c : ℂ) (P : ℂ[X]) :
    complexCauchyJet μ r (c • P) = c • complexCauchyJet μ r P := by
  ext j; rw [Pi.smul_apply, smul_eq_mul, complexCauchyJet_def, complexCauchyJet_def]
  simp_rw [smul_eq_C_mul, eval_mul, eval_C, mul_assoc]; rw [integral_const_mul]; ring

private lemma complexCauchyJet_sum {ι : Type*} (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℂ) (hroots : ∀ x ∈ Set.Icc (-R) R,
      (nodalPoly r).eval (x : ℂ) ≠ 0) (s : Finset ι) (f : ι → ℂ[X]) :
    complexCauchyJet μ r (∑ i ∈ s, f i) = ∑ i ∈ s, complexCauchyJet μ r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext j; simp [complexCauchyJet_def]
  | insert _ _ ha ih =>
    rw [sum_insert ha, sum_insert ha, complexCauchyJet_add μ hsupp r hroots, ih]

private lemma iteratedDeriv_complexCauchy (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {a : ℂ} (ha : ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ a)
    (P : ℂ[X]) (l : ℕ) :
    iteratedDeriv l (fun z : ℂ ↦ ∫ x : ℝ, P.eval (x : ℂ) * (z - (x : ℂ))⁻¹ ∂μ) a =
      (-1 : ℂ) ^ l * (l.factorial : ℂ) *
        ∫ x : ℝ, P.eval (x : ℂ) * (a - (x : ℂ))⁻¹ ^ (l + 1) ∂μ := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Measure.measure_univ_eq_zero.mp (by rwa [← (Set.eq_univ_iff_forall.mpr fun _ h ↦ by
      linarith [h.1, h.2] : (Set.Icc (-R) R)ᶜ = Set.univ)])]
  · obtain ⟨x₀, hx₀, hx₀_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
      ⟨0, by linarith, hR⟩ (continuous_norm.comp
        ((continuous_const (y := a)).sub Complex.continuous_ofReal)).continuousOn
    let δ : ℝ := ‖a - (x₀ : ℂ)‖ / 2
    have hδ_pos : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ha x₀ hx₀).symm))
    have hball_lb : ∀ z ∈ Metric.ball a δ, ∀ x ∈ Set.Icc (-R) R, δ < ‖z - (x : ℂ)‖ :=
      fun z hz x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz
        have htri := norm_add_le (a - z) (z - (x : ℂ)); rw [sub_add_sub_cancel] at htri
        have hmin : ‖a - (x₀ : ℂ)‖ ≤ ‖a - (x : ℂ)‖ := hx₀_min hx; dsimp only [δ] at hz ⊢; linarith
    have hball_ne : ∀ z ∈ Metric.ball a δ, ∀ x ∈ Set.Icc (-R) R, (x : ℂ) ≠ z := fun z hz x hx ↦
      (sub_ne_zero.mp (norm_pos_iff.mp (lt_trans hδ_pos (hball_lb z hz x hx)))).symm
    obtain ⟨C_P, hC_P⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (P.continuous.comp Complex.continuous_ofReal).continuousOn
    have hstep (k : ℕ) (z₀ : ℂ) (hz₀ : z₀ ∈ Metric.ball a δ) :
        HasDerivAt (fun z : ℂ ↦ ∫ x : ℝ, P.eval (x : ℂ) * (z - (x : ℂ))⁻¹ ^ (k + 1) ∂μ)
          (-((k + 1 : ℂ)) * ∫ x : ℝ, P.eval (x : ℂ) * (z₀ - (x : ℂ))⁻¹ ^ (k + 2) ∂μ) z₀ := by
      let F : ℂ → ℝ → ℂ := fun z x ↦ P.eval (x : ℂ) * (z - (x : ℂ))⁻¹ ^ (k + 1)
      let F' : ℂ → ℝ → ℂ :=
        fun z x ↦ -((k + 1 : ℂ) * (P.eval (x : ℂ) * (z - (x : ℂ))⁻¹ ^ (k + 2)))
      have hw (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball a δ) :
          Integrable (fun x : ℝ ↦ P.eval (x : ℂ) * (z - (x : ℂ))⁻¹ ^ n) μ :=
        integrable_poly_mul_Icc_complex hsupp ((continuousOn_inv_sub_Icc (hball_ne z hz)).pow n) P
      have hnh := Metric.isOpen_ball.mem_nhds hz₀
      convert (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hnh
        (Filter.Eventually.mono hnh fun z hz ↦ (hw (k + 1) z hz).aestronglyMeasurable)
        (hw (k + 1) z₀ hz₀) (((hw (k + 2) z₀ hz₀).const_mul (k + 1 : ℂ)).neg.aestronglyMeasurable)
        (by filter_upwards [ae_iff.mpr hsupp] with x hx z hz
            have hinv := norm_inv (z - (x : ℂ)) ▸ inv_anti₀ hδ_pos (le_of_lt (hball_lb z hz x hx))
            dsimp only [F']; rw [norm_neg, norm_mul, norm_mul, norm_pow, ← mul_assoc,
              show ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) by exact_mod_cast Complex.norm_natCast (k + 1)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left ((hC_P x hx).trans (le_max_left _ _))
              (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hinv (k + 2))
              (pow_nonneg (norm_nonneg _) _) (by positivity))
        (integrable_const ((k + 1 : ℝ) * max C_P 0 * δ⁻¹ ^ (k + 2)))
        (by filter_upwards [ae_iff.mpr hsupp] with x hx z hz
            have hzx := sub_ne_zero.mpr (hball_ne z hz x hx).symm
            have h1 : HasDerivAt (fun w : ℂ ↦ (w - (x : ℂ))⁻¹) (-1 / (z - (x : ℂ)) ^ 2) z :=
              ((hasDerivAt_id z).sub_const (x : ℂ)).inv hzx
            convert (h1.pow (k + 1)).const_mul (P.eval (x : ℂ)) using 1; dsimp only [F']
            simp only [Nat.add_sub_cancel, inv_pow, pow_add, Nat.cast_add, Nat.cast_one]
            field_simp [hzx])).2 using 1
      dsimp only [F']; rw [integral_neg, integral_const_mul]; ring
    suffices ∀ k : ℕ, ∀ z ∈ Metric.ball a δ, iteratedDeriv k
        (fun w : ℂ ↦ ∫ x : ℝ, P.eval (x : ℂ) * (w - (x : ℂ))⁻¹ ∂μ) z = (-1 : ℂ) ^ k *
          (k.factorial : ℂ) * ∫ x : ℝ, P.eval (x : ℂ) * (z - (x : ℂ))⁻¹ ^ (k + 1) ∂μ from
      this l a (Metric.mem_ball_self hδ_pos)
    intro k; induction k with
    | zero => intro z _; simp
    | succ k ih => intro z hz; rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
        (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz) ih), ((hstep k z hz).const_mul
        ((-1 : ℂ) ^ k * (k.factorial : ℂ))).deriv, Nat.factorial_succ, Nat.cast_mul,
        pow_succ (-1 : ℂ) k, Nat.cast_add, Nat.cast_one]; ring

/-- **Analytic Cauchy-jet coincidence**: `complexCauchyJet μ r P j` equals `(l!)⁻¹` times the
`l`-th complex derivative at `q_i` of `z ↦ ∫ P(x) (z - x)⁻¹ dμ(x)`. -/
theorem complexCauchyJet_eq_iteratedDeriv (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℂ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval (x : ℂ) ≠ 0) (P : ℂ[X])
    (j : Fin (totalMult r)) :
    let p := rootOrderPair r j
    complexCauchyJet μ r P j = ((p.2.factorial : ℂ)⁻¹) *
      iteratedDeriv p.2 (fun z : ℂ ↦ ∫ x : ℝ, P.eval (x : ℂ) * (z - (x : ℂ))⁻¹ ∂μ) p.1 := by
  set p := rootOrderPair r j; dsimp only
  rw [complexCauchyJet_def,
    iteratedDeriv_complexCauchy μ hsupp (rootOrderPair_fst_ne_of_nodalPoly r hroots j) P,
    ← mul_assoc, mul_left_comm (p.2.factorial : ℂ)⁻¹ _, mul_assoc ((-1 : ℂ) ^ p.2),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul,
    ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  have hsign : (-1 : ℂ) ^ p.2 * (-1 : ℂ) ^ (p.2 + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; simp
  rw [show p.1 - (x : ℂ) = -((x : ℂ) - p.1) by ring, inv_neg, neg_pow]
  linear_combination (P.eval (x : ℂ) * ((x : ℂ) - p.1)⁻¹ ^ (p.2 + 1)) * (-hsign)

private lemma integral_mul_geronimusResiduePoly_div_nodalPoly (μ : Measure ℝ) {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℂ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval (x : ℂ) ≠ 0) (P : ℂ[X])
    (j : Fin (totalMult r)) :
    (∫ x : ℝ, P.eval (x : ℂ) * (geronimusResiduePoly r j).eval (x : ℂ) *
        ((nodalPoly r).eval (x : ℂ))⁻¹ ∂μ) = -(complexCauchyJet μ r P j) := by
  rw [complexCauchyJet_def, neg_neg]
  refine integral_congr_ae ?_; filter_upwards [ae_iff.mpr hsupp] with x hx
  induction r with
  | nil => exact Fin.elim0 (Fin.cast totalMult_nil j)
  | cons p rest ih =>
    rcases p with ⟨a, m⟩; have hr := hroots x hx
    rw [nodalPoly_cons, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hr
    rw [geronimusResiduePoly_cons, rootOrderPair_cons]; simp only [Function.comp_apply]
    cases finSumFinEquiv.symm (Fin.cast (totalMult_cons a m rest) j) with
    | inl l =>
      simp only [Sum.elim_inl, nodalPoly_cons, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
        inv_pow]
      have hxa : (x : ℂ) - a ≠ 0 :=
        fun h0 ↦ hr (by rw [h0, zero_pow (by have := l.isLt; omega), zero_mul])
      rw [show ((x : ℂ) - a) ^ m = ((x : ℂ) - a) ^ (m - 1 - l.val) * ((x : ℂ) - a) ^ (l.val + 1)
        by rw [← pow_add, show (m - 1 - l.val) + (l.val + 1) = m by have := l.isLt; omega]]
      field_simp [hxa, right_ne_zero_of_mul hr]
    | inr k =>
      simp only [Sum.elim_inr, nodalPoly_cons, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      rw [← ih (fun y hy ↦ right_ne_zero_of_mul
        (by simpa only [nodalPoly_cons, eval_mul] using hroots y hy)) k]
      field_simp [left_ne_zero_of_mul hr, right_ne_zero_of_mul hr]

section ComplexGeneralFormulas

variable (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
  (r : RootMultData ℂ) (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval (x : ℂ) ≠ 0)
  (ξ : ℂ[X] →ₗ[ℂ] Fin (totalMult r) → ℂ) (d : GaussBorelData (complexMeasureForm μ hsupp))

/-- Verification of the general Geronimus splitting hypotheses `hjetC₁` and `hjetKmix` for
`geronimusComplexMeasureForm` and `complexCauchyJet` (`1 ≤ n`). -/
theorem complexMeasure_geronimus_splitting {n : ℕ} (hn : 1 ≤ n) (y : ℂ) :
    (∀ m j,
      geronimusComplexMeasureForm μ hsupp r hroots ξ (poly₁ d m) (geronimusResiduePoly r j) =
        -(complexCauchyJet μ r (poly₁ d m) j - (ξ (poly₁ d m) ᵥ* geronimusWMatrix r) j)) ∧
    (∀ j, complexCauchyJet μ r (cdKernelX d (n - 1) y) j =
      ∑ k ∈ range n, (poly₂ d k).eval y * (d.H k)⁻¹ * complexCauchyJet μ r (poly₁ d k) j) := by
  refine ⟨fun m j ↦ ?_, fun j ↦ ?_⟩
  · rw [geronimusComplexMeasureForm_apply,
      integral_mul_geronimusResiduePoly_div_nodalPoly μ hsupp r hroots (poly₁ d m) j]
    simp only [Matrix.vecMul, dotProduct, ← geronimusWMatrix_apply,
      ← Matrix.transpose_apply (geronimusWMatrix r) _ j, geronimusWMatrix_transpose r]; ring
  · rw [cdKernelX_def, complexCauchyJet_sum μ hsupp r hroots, Finset.sum_apply,
      show n - 1 + 1 = n by omega]
    exact sum_congr rfl fun k _ ↦ by
      rw [← smul_eq_C_mul, complexCauchyJet_smul, Pi.smul_apply, smul_eq_mul]

/-- **Complete complex-measure general Christoffel–Geronimus formulas (`paper.tex:1837-1855`)**
on `geronimusComplexMeasureForm` using `complexCauchyJet` (matching `iteratedDeriv` via
`complexCauchyJet_eq_iteratedDeriv`) and `geronimusWMatrix`. -/
theorem complexMeasure_generalGeronimus_formulas
    (d_check : GaussBorelData (geronimusComplexMeasureForm μ hsupp r hroots ξ))
    {n : ℕ} (hNn : totalMult r ≤ n) (hN : 0 < totalMult r) (x y : ℂ)
    (hM : IsUnit (geronimusJetMatrix r d ξ (fun m j ↦ complexCauchyJet μ r (poly₁ d m) j) n)) :
    (poly₁ d_check n).eval x = quasiDetLast (geronimusBorderedPoly₁ r d ξ
      (fun m j ↦ complexCauchyJet μ r (poly₁ d m) j) n x) ∧
    d_check.H n = quasiDetLast (geronimusBorderedNorm r d ξ
      (fun m j ↦ complexCauchyJet μ r (poly₁ d m) j) n hN) ∧
    (poly₂ d_check n).eval y = -quasiDetLast (geronimusBorderedPoly₂ r d ξ
      (fun m j ↦ complexCauchyJet μ r (poly₁ d m) j)
      (fun w j ↦ complexCauchyJet μ r (cdKernelX d (n - 1) w) j) n hN y) :=
  have ⟨hjetC₁, hjetKmix⟩ :=
    complexMeasure_geronimus_splitting μ hsupp r hroots ξ d (hN.trans_le hNn) y
  generalGeronimus_formulas r (geronimusComplexMeasureForm_isGeronimus μ hsupp r hroots ξ)
    d d_check hNn hN ξ (fun m j ↦ complexCauchyJet μ r (poly₁ d m) j)
    (fun w j ↦ complexCauchyJet μ r (cdKernelX d (n - 1) w) j) x y hjetC₁ hjetKmix hM

end ComplexGeneralFormulas

end ComplexGeneralGeronimus

end Papers.arxiv_1907_04280
