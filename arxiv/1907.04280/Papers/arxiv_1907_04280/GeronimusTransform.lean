module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.ChristoffelGeneral
public import Papers.arxiv_1907_04280.QuasiDetAndSpectral
public import Mathlib.Algebra.Polynomial.Div

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Polynomial

/-!
# Geronimus Transformations, Connectors, and Simple Christoffel–Geronimus Formulas

Formalization of the Geronimus and linear spectral bilinear form framework in Section 6.2
(Propositions 31, 33–34) and the simple Christoffel–Geronimus transformation formulas in
Section 6.4 (Propositions 40–45) of Manuel Mañas's lecture notes *"Revisiting Biorthogonal
Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`,
`paper.tex:1417-1435, 1456-1480, 1675-1831`):

1. **Geronimus bilinear forms, Gram matrices, and Dirac mass construction**:
   `IsGeronimusTransform`, `geronimus_gramMatrix_eq`, `geronimusForm`, `simpleGeronimusForm`,
   `geronimusMeasureBilinearForm`, `hankelGeronimusMeasureForm`, and
   `hankelLinearSpectralMeasureForm`.
2. **Geronimus connectors and polynomial connection formulas**:
   `geronimusConnector`, `geronimusConnector_eq_right`, `generalGeronimusConnector_banded`,
   `simpleGeronimusConnector_bidiagonal`, `generalGeronimusConnector_poly₁`,
   `simpleGeronimusConnector_poly₁`, `generalGeronimusConnector_poly₂`, and
   `simpleGeronimusConnector_poly₂`.
3. **Simple Geronimus second-kind relations, quasi-determinants, CD kernels, and `\check{P}_2`**:
   algebraic pairing and formal Laurent second-kind identities, connector coefficients,
   quasi-determinants for `\check{P}_{1, n}` and `\check{H}_n`, CD and mixed CD kernel shifts,
   and formulas for `\check{P}_{2, n}`. (Complex Cauchy-integral instantiations and general
   multi-root Christoffel–Geronimus formulas from `paper.tex:1834-1858` are in
   `GeronimusGeneral.lean`.)

## Main declarations

* `Papers.arxiv_1907_04280.IsGeronimusTransform`,
  `Papers.arxiv_1907_04280.geronimus_gramMatrix_eq`,
  `Papers.arxiv_1907_04280.geronimusForm`,
  `Papers.arxiv_1907_04280.simpleGeronimusForm`,
  `Papers.arxiv_1907_04280.geronimusMeasureBilinearForm`,
  `Papers.arxiv_1907_04280.hankelGeronimusMeasureForm`,
  `Papers.arxiv_1907_04280.hankelLinearSpectralMeasureForm`
* `Papers.arxiv_1907_04280.geronimusConnector`,
  `Papers.arxiv_1907_04280.generalGeronimusConnector_banded`,
  `Papers.arxiv_1907_04280.simpleGeronimusConnector_bidiagonal`,
  `Papers.arxiv_1907_04280.generalGeronimusConnector_poly₁`,
  `Papers.arxiv_1907_04280.generalGeronimusConnector_poly₂`
* `Papers.arxiv_1907_04280.simpleGeronimus_secondKindSeries₁`,
  `Papers.arxiv_1907_04280.simpleGeronimus_secondKindSeries₂`,
  `Papers.arxiv_1907_04280.simpleGeronimus_connector_coeff`,
  `Papers.arxiv_1907_04280.simpleGeronimus_quasiDet_poly₁_H`,
  `Papers.arxiv_1907_04280.simpleGeronimus_cdKernel`,
  `Papers.arxiv_1907_04280.simpleGeronimus_mixedCdKernel`,
  `Papers.arxiv_1907_04280.simpleGeronimus_poly₂`,
  `Papers.arxiv_1907_04280.simpleGeronimus_quasiDet_poly₂`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Sections 6.2 and 6.4 (Propositions 31, 33–34, 40–45,
  `paper.tex:1417-1435, 1456-1480, 1675-1831`).

## Formalization notes

* `paper.tex:1475` (Section 6.2, Proposition 34) writes $W_G(x) \delta^{(l)}(x - q_i)$ in the
  linear spectral transformation of a measure; the repaired Dirac factor is
  $W_C(x) \delta^{(l)}(x - q_i)$ (since $W_G(x) \delta^{(l)}(x - q_i) = 0$ for $0 \le l < n_i$).
* `paper.tex:1678` (Section 6.4) writes $\hat{G}(\Lambda^\top - a) = G$ for
  $\check{G}(\Lambda^\top - a) = G$.
* `paper.tex:1772` (Section 6.4, Proposition 42) writes $H_n$ in the top-right entry of the
  bordered matrix for $\check{H}_n$; the valid entry is $H_{n-1}$.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Geronimus Bilinear Forms, Gram Matrices, and Dirac Mass Construction -/

section GeronimusForms

variable {K : Type*}

/-- A pair `(B, B_check)` is a *Geronimus transformation* with polynomial `W_G : K[X]` when
`B_check P (Q * W_G) = B P Q` for all `P, Q : K[X]`, i.e., `IsLinearSpectralTransform 1 W_G`. -/
def IsGeronimusTransform [CommSemiring K] (W_G : K[X])
    (B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K) : Prop :=
  IsLinearSpectralTransform 1 W_G B B_check

theorem isGeronimusTransform_iff [CommSemiring K] (W_G : K[X])
    (B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K) :
    IsGeronimusTransform W_G B B_check ↔
      ∀ P Q : K[X], B_check P (Q * W_G) = B P Q := by
  rw [IsGeronimusTransform, isLinearSpectralTransform_iff]
  simp only [mul_one]

private lemma infPolyShift_one [Semiring K] :
    infPolyShift (1 : K[X]) = (Matrix.infOne : ℕ → ℕ → K) := by
  ext i j
  rw [infPolyShift_apply, natDegree_one, range_one, sum_singleton, coeff_one, ite_eq_left rfl,
    one_mul, Matrix.infShiftPow_apply, Nat.add_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Geronimus Gram matrix identity (`paper.tex:1433`)**: `\check{G} W_G(Λᵀ) = G`. -/
theorem geronimus_gramMatrix_eq [CommSemiring K] {W_G : K[X]}
    {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K} (h : IsGeronimusTransform W_G B B_check) :
    Matrix.infMul (gramMatrix B_check) (infPolyShift W_G)ᵀ = gramMatrix B := by
  have hls := linearSpectral_gramMatrix_eq h
  rwa [infPolyShift_one, Matrix.infOne_infMul] at hls

/-- General algebraic Geronimus bilinear form on `K[X]` for `W_G : K[X]`, constructed via
Euclidean division by `W_G`: `P, Q ↦ B P (Q /ₘ W_G) + c_rem P (Q %ₘ W_G)`. -/
def geronimusForm [CommRing K] (W_G : K[X])
    (B c_rem : K[X] →ₗ[K] K[X] →ₗ[K] K) : K[X] →ₗ[K] K[X] →ₗ[K] K where
  toFun P :=
    { toFun := fun Q ↦ B P (Q /ₘ W_G) + c_rem P (Q %ₘ W_G)
      map_add' := fun Q₁ Q₂ ↦ by rw [add_divByMonic, add_modByMonic, map_add, map_add]; ring
      map_smul' := fun c Q ↦ by
        rw [smul_divByMonic, smul_modByMonic, map_smul, map_smul, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' P₁ P₂ := LinearMap.ext fun Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; ring
  map_smul' c P := LinearMap.ext fun Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      map_smul, smul_eq_mul]; ring

@[simp] theorem geronimusForm_apply [CommRing K] (W_G : K[X])
    (B c_rem : K[X] →ₗ[K] K[X] →ₗ[K] K) (P Q : K[X]) :
    geronimusForm W_G B c_rem P Q = B P (Q /ₘ W_G) + c_rem P (Q %ₘ W_G) := by
  rfl

theorem geronimusForm_isGeronimus [CommRing K] {W_G : K[X]} (hW : W_G.Monic)
    (B c_rem : K[X] →ₗ[K] K[X] →ₗ[K] K) :
    IsGeronimusTransform W_G B (geronimusForm W_G B c_rem) := by
  rw [isGeronimusTransform_iff]; intro P Q
  rw [geronimusForm_apply, mul_comm Q W_G, mul_divByMonic_cancel_left Q hW,
    (modByMonic_eq_zero_iff_dvd hW).mpr (dvd_mul_right W_G Q), map_zero, add_zero]

/-- Any Geronimus transformation for a monic polynomial `W_G` coincides with
`geronimusForm W_G B c_rem` whenever `c_rem` agrees with `B_check` on remainders of degree
strictly below `W_G.degree`. -/
theorem isGeronimusTransform_eq_geronimusForm [CommRing K] {W_G : K[X]} (hW : W_G.Monic)
    {B B_check c_rem : K[X] →ₗ[K] K[X] →ₗ[K] K} (h : IsGeronimusTransform W_G B B_check)
    (hc : ∀ P R : K[X], R.degree < W_G.degree → c_rem P R = B_check P R) :
    B_check = geronimusForm W_G B c_rem := by
  refine LinearMap.ext fun P ↦ LinearMap.ext fun Q ↦ ?_
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  · rw [geronimusForm_apply, hc P (Q %ₘ W_G) (degree_modByMonic_lt Q hW)]
    have hdecomp : (Q %ₘ W_G) + (Q /ₘ W_G) * W_G = Q := by
      rw [mul_comm (Q /ₘ W_G) W_G, modByMonic_add_div Q W_G]
    conv_lhs => rw [← hdecomp]
    rw [map_add, (isGeronimusTransform_iff W_G B B_check).mp h P (Q /ₘ W_G)]; ring

/-- Simple algebraic Geronimus bilinear form for `W_G = X - C a`:
`P, Q ↦ B P ((Q - C (Q.eval a)) /ₘ (X - C a)) + c₀ P * Q.eval a`. -/
def simpleGeronimusForm [CommRing K] (a : K) (B : K[X] →ₗ[K] K[X] →ₗ[K] K)
    (c₀ : K[X] →ₗ[K] K) : K[X] →ₗ[K] K[X] →ₗ[K] K where
  toFun P :=
    { toFun := fun Q ↦ B P ((Q - C (Q.eval a)) /ₘ (X - C a)) + c₀ P * Q.eval a
      map_add' := fun Q₁ Q₂ ↦ by
        have hsub : (Q₁ + Q₂) - C ((Q₁ + Q₂).eval a) =
            (Q₁ - C (Q₁.eval a)) + (Q₂ - C (Q₂.eval a)) := by rw [eval_add, map_add]; ring
        rw [hsub, add_divByMonic, map_add, eval_add]; ring
      map_smul' := fun c Q ↦ by
        have hsmul : c • Q - C ((c • Q).eval a) = c • (Q - C (Q.eval a)) := by
          rw [smul_eq_C_mul, eval_mul, eval_C, map_mul, smul_sub, smul_eq_C_mul, smul_eq_C_mul]
        rw [hsmul, smul_divByMonic, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_C_mul,
          eval_mul, eval_C]; ring }
  map_add' P₁ P₂ := LinearMap.ext fun Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; ring
  map_smul' c P := LinearMap.ext fun Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      map_smul, smul_eq_mul]; ring

@[simp] theorem simpleGeronimusForm_apply [CommRing K] (a : K)
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (c₀ : K[X] →ₗ[K] K) (P Q : K[X]) :
    simpleGeronimusForm a B c₀ P Q =
      B P ((Q - C (Q.eval a)) /ₘ (X - C a)) + c₀ P * Q.eval a := by
  rfl

theorem simpleGeronimusForm_apply_one [CommRing K] (a : K)
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (c₀ : K[X] →ₗ[K] K) (P : K[X]) :
    simpleGeronimusForm a B c₀ P 1 = c₀ P := by simp [simpleGeronimusForm_apply]

theorem simpleGeronimusForm_isGeronimus [CommRing K] (a : K)
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (c₀ : K[X] →ₗ[K] K) :
    IsGeronimusTransform (X - C a) B (simpleGeronimusForm a B c₀) := by
  rw [isGeronimusTransform_iff]; intro P Q
  rw [simpleGeronimusForm_apply, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
    map_zero, sub_zero, mul_zero, add_zero, mul_comm Q (X - C a),
    mul_divByMonic_cancel_left Q (monic_X_sub_C a)]

theorem isGeronimusTransform_X_sub_C_eq [CommRing K] {a : K}
    {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (h : IsGeronimusTransform (X - C a) B B_check) (P Q : K[X]) :
    B_check P Q = simpleGeronimusForm a B (B_check.flip 1) P Q := by
  have hdiv := modByMonic_add_div Q (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at hdiv
  have hQ_sub : Q - C (Q.eval a) = (X - C a) * (Q /ₘ (X - C a)) :=
    (eq_sub_of_add_eq' hdiv).symm
  have hdiv_eq : (Q - C (Q.eval a)) /ₘ (X - C a) = Q /ₘ (X - C a) := by
    rw [hQ_sub, mul_divByMonic_cancel_left _ (monic_X_sub_C a)]
  have hdecomp : Q.eval a • (1 : K[X]) + (Q /ₘ (X - C a)) * (X - C a) = Q := by
    rw [mul_comm (X - C a)] at hdiv; simpa [smul_eq_C_mul] using hdiv
  rw [simpleGeronimusForm_apply, hdiv_eq]
  conv_lhs => rw [← hdecomp]
  rw [map_add, map_smul, smul_eq_mul, (isGeronimusTransform_iff _ _ _).mp h P (Q /ₘ (X - C a))]
  simp only [LinearMap.flip_apply]; ring

private lemma integrable_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc (-R) R)) : Integrable f μ := by
  have hind : AEStronglyMeasurable ((Set.Icc (-R) R).indicator f) μ :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hf.aestronglyMeasurable measurableSet_Icc)
  have hae : (Set.Icc (-R) R).indicator f =ᵐ[μ] f := by
    filter_upwards [ae_iff.mpr hsupp] with x hx; exact Set.indicator_of_mem hx f
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Integrable.of_bound (hind.congr hae) C ?_
  filter_upwards [ae_iff.mpr hsupp] with x hx; exact hC x hx

private lemma integrable_poly_div_Icc_real {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (W : ℝ[X])
    (hW : ∀ x ∈ Set.Icc (-R) R, W.eval x ≠ 0) (P Q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x * Q.eval x * (W.eval x)⁻¹) μ :=
  integrable_of_continuousOn_Icc hsupp <|
    (P.continuous.mul Q.continuous).continuousOn.mul
      (W.continuous.continuousOn.inv₀ fun x hx ↦ hW x hx)

private def realWeightPlusForm (μ : Measure ℝ) (w : ℝ → ℝ)
    (hw : ∀ P Q : ℝ[X], Integrable (fun x : ℝ ↦ P.eval x * Q.eval x * w x) μ)
    (rest : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun P :=
    { toFun := fun Q ↦ (∫ x : ℝ, P.eval x * Q.eval x * w x ∂μ) + rest P Q
      map_add' := fun Q₁ Q₂ ↦ by
        have h : (fun x : ℝ ↦ P.eval x * (Q₁ + Q₂).eval x * w x) =
            fun x ↦ P.eval x * Q₁.eval x * w x + P.eval x * Q₂.eval x * w x := by
          ext x; rw [eval_add]; ring
        rw [h, integral_add (hw P Q₁) (hw P Q₂), map_add]; ring
      map_smul' := fun c Q ↦ by
        have h : (fun x : ℝ ↦ P.eval x * (c • Q).eval x * w x) =
            fun x ↦ c * (P.eval x * Q.eval x * w x) := by
          ext x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
        rw [h, integral_const_mul, RingHom.id_apply, map_smul, smul_eq_mul]; ring }
  map_add' P₁ P₂ := LinearMap.ext fun Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    have h : (fun x : ℝ ↦ (P₁ + P₂).eval x * Q.eval x * w x) =
        fun x ↦ P₁.eval x * Q.eval x * w x + P₂.eval x * Q.eval x * w x := by
      ext x; rw [eval_add]; ring
    rw [h, integral_add (hw P₁ Q) (hw P₂ Q)]; ring
  map_smul' c P := LinearMap.ext fun Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, map_smul,
      smul_eq_mul]
    have h : (fun x : ℝ ↦ (c • P).eval x * Q.eval x * w x) =
        fun x ↦ c * (P.eval x * Q.eval x * w x) := by
      ext x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
    rw [h, integral_const_mul]; ring

private def jetFunctional (r : RootMultData ℝ) (ξ_vec : Fin (totalMult r) → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∑ j : Fin (totalMult r), ξ_vec j * jetVec r f j
  map_add' f g := by simp only [jetVec_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [jetVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

private def scaledEvalPairing (q c_dirac : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun P :=
    { toFun := fun Q ↦ c_dirac * (P.eval q * Q.eval q)
      map_add' := fun Q₁ Q₂ ↦ by rw [eval_add]; ring
      map_smul' := fun c Q ↦ by
        rw [smul_eq_C_mul, eval_mul, eval_C, RingHom.id_apply, smul_eq_mul]; ring }
  map_add' P₁ P₂ := LinearMap.ext fun Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, eval_add]; ring
  map_smul' c P := LinearMap.ext fun Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_C_mul, eval_mul, eval_C, smul_eq_mul]; ring

/-- Real measure-induced simple Geronimus bilinear form (`paper.tex:1462`):
`⟨P, Q⟩_{\check{μ}} = ∫ P(x) Q(x) (x - q)⁻¹ dμ(x) + c_dirac * P(q) Q(q)`. -/
def geronimusMeasureBilinearForm (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (q : ℝ) (hq : q ∉ Set.Icc (-R) R) (c_dirac : ℝ) :
    ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  realWeightPlusForm μ (fun x : ℝ ↦ (x - q)⁻¹) (fun P Q ↦ by
    have hsub : (fun x : ℝ ↦ P.eval x * Q.eval x * (x - q)⁻¹) =
        fun x : ℝ ↦ P.eval x * Q.eval x * ((X - C q).eval x)⁻¹ := by ext x; simp
    rw [hsub]
    exact integrable_poly_div_Icc_real hsupp (X - C q)
      (fun x hx ↦ by rw [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr fun h ↦ hq (h ▸ hx))
      P Q)
    (scaledEvalPairing q c_dirac)

@[simp] theorem geronimusMeasureBilinearForm_apply (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (q : ℝ) (hq : q ∉ Set.Icc (-R) R)
    (c_dirac : ℝ) (P Q : ℝ[X]) :
    geronimusMeasureBilinearForm μ hsupp q hq c_dirac P Q =
      (∫ x : ℝ, P.eval x * Q.eval x * (x - q)⁻¹ ∂μ) + c_dirac * (P.eval q * Q.eval q) := by
  dsimp only [geronimusMeasureBilinearForm, realWeightPlusForm, scaledEvalPairing]
  rfl

theorem geronimusMeasureBilinearForm_isGeronimus (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (q : ℝ) (hq : q ∉ Set.Icc (-R) R) (c_dirac : ℝ) :
    IsGeronimusTransform (X - C q) (measureBilinearForm μ hμ)
      (geronimusMeasureBilinearForm μ hsupp q hq c_dirac) := by
  rw [isGeronimusTransform_iff]; intro P Q
  rw [geronimusMeasureBilinearForm_apply, measureBilinearForm_apply, eval_mul, eval_sub, eval_X,
    eval_C, sub_self, mul_zero, mul_zero, mul_zero, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hsupp] with x hx
  have hxq : x - q ≠ 0 := sub_ne_zero.mpr fun h ↦ hq (h ▸ hx)
  rw [eval_mul, eval_sub, eval_X, eval_C, mul_assoc, mul_assoc, mul_inv_cancel₀ hxq, mul_one]

theorem geronimusMeasureBilinearForm_eq_simpleGeronimusForm (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (q : ℝ) (hq : q ∉ Set.Icc (-R) R) (c_dirac : ℝ) (P Q : ℝ[X]) :
    geronimusMeasureBilinearForm μ hsupp q hq c_dirac P Q =
      simpleGeronimusForm q (measureBilinearForm μ hμ)
        ((geronimusMeasureBilinearForm μ hsupp q hq c_dirac).flip 1) P Q :=
  isGeronimusTransform_X_sub_C_eq
    (geronimusMeasureBilinearForm_isGeronimus μ hsupp hμ q hq c_dirac) P Q

/-- Hankel multi-root Geronimus transformation of a compactly supported Borel measure `μ`
(`paper.tex:1462`): `∫ P(x) Q(x) W_G(x)⁻¹ dμ(x) + ∑_j ξ_j * jetVec r (P * Q) j`. -/
def hankelGeronimusMeasureForm (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℝ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval x ≠ 0)
    (ξ_vec : Fin (totalMult r) → ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  realWeightPlusForm μ (fun x : ℝ ↦ ((nodalPoly r).eval x)⁻¹)
    (integrable_poly_div_Icc_real hsupp (nodalPoly r) hroots)
    (linearFunctionalBilinearForm (jetFunctional r ξ_vec))

@[simp] theorem hankelGeronimusMeasureForm_apply (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℝ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval x ≠ 0)
    (ξ_vec : Fin (totalMult r) → ℝ) (P Q : ℝ[X]) :
    hankelGeronimusMeasureForm μ hsupp r hroots ξ_vec P Q =
      (∫ x : ℝ, P.eval x * Q.eval x * ((nodalPoly r).eval x)⁻¹ ∂μ) +
        ∑ j : Fin (totalMult r), ξ_vec j * jetVec r (P * Q) j := by
  dsimp only [hankelGeronimusMeasureForm, realWeightPlusForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [linearFunctionalBilinearForm_apply]; rfl

theorem hankelGeronimusMeasureForm_isGeronimus (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (r : RootMultData ℝ) (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval x ≠ 0)
    (ξ_vec : Fin (totalMult r) → ℝ) :
    IsGeronimusTransform (nodalPoly r) (measureBilinearForm μ hμ)
      (hankelGeronimusMeasureForm μ hsupp r hroots ξ_vec) := by
  rw [isGeronimusTransform_iff]; intro P Q
  rw [hankelGeronimusMeasureForm_apply, measureBilinearForm_apply]
  have hjet : jetVec r (P * (Q * nodalPoly r)) = 0 := by
    rw [show P * (Q * nodalPoly r) = nodalPoly r * (P * Q) by ring]
    exact jetVec_nodalPoly_mul_eq_zero r (P * Q)
  simp only [hjet, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hsupp] with x hx
  rw [eval_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ (hroots x hx), mul_one]

/-- Repaired Hankel linear spectral transformation (`paper.tex:1474-1475`):
`W_C(x) dμ(x) / W_G(x) + ∑_{i, l} (-1)^l (ξ_{i,l}/l!) W_C(x) δ^{(l)}(x - q_i)`. -/
def hankelLinearSpectralMeasureForm (W_C : ℝ[X]) (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℝ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval x ≠ 0)
    (ξ_vec : Fin (totalMult r) → ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  christoffelBilinearForm W_C (hankelGeronimusMeasureForm μ hsupp r hroots ξ_vec)

@[simp] theorem hankelLinearSpectralMeasureForm_apply (W_C : ℝ[X]) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (r : RootMultData ℝ)
    (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval x ≠ 0)
    (ξ_vec : Fin (totalMult r) → ℝ) (P Q : ℝ[X]) :
    hankelLinearSpectralMeasureForm W_C μ hsupp r hroots ξ_vec P Q =
      (∫ x : ℝ, P.eval x * W_C.eval x * Q.eval x * ((nodalPoly r).eval x)⁻¹ ∂μ) +
        ∑ j : Fin (totalMult r), ξ_vec j * jetVec r (P * W_C * Q) j := by
  dsimp only [hankelLinearSpectralMeasureForm]
  rw [christoffelBilinearForm_apply, hankelGeronimusMeasureForm_apply]; simp only [eval_mul]

theorem hankelLinearSpectralMeasureForm_isLinearSpectral (W_C : ℝ[X]) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (r : RootMultData ℝ) (hroots : ∀ x ∈ Set.Icc (-R) R, (nodalPoly r).eval x ≠ 0)
    (ξ_vec : Fin (totalMult r) → ℝ) :
    IsLinearSpectralTransform W_C (nodalPoly r) (measureBilinearForm μ hμ)
      (hankelLinearSpectralMeasureForm W_C μ hsupp r hroots ξ_vec) := by
  rw [isLinearSpectralTransform_iff]; intro P Q
  dsimp only [hankelLinearSpectralMeasureForm]; rw [christoffelBilinearForm_apply]
  exact (isGeronimusTransform_iff (nodalPoly r) _ _).mp
    (hankelGeronimusMeasureForm_isGeronimus μ hsupp hμ r hroots ξ_vec) (P * W_C) Q

/-- Shows why `paper.tex:1475`'s factor `W_G(x)` annihilates all Dirac mass terms identically. -/
theorem hankelLinearSpectral_W_G_dirac_vanishes (r : RootMultData ℝ)
    (ξ_vec : Fin (totalMult r) → ℝ) (P Q : ℝ[X]) :
    ∑ j : Fin (totalMult r), ξ_vec j * jetVec r (P * nodalPoly r * Q) j = 0 := by
  have hjet : jetVec r (P * nodalPoly r * Q) = 0 := by
    rw [show P * nodalPoly r * Q = nodalPoly r * (P * Q) by ring]
    exact jetVec_nodalPoly_mul_eq_zero r (P * Q)
  simp [hjet]

end GeronimusForms

/-! ### 2. Geronimus Connectors and Polynomial Connection Formulas -/

section GeronimusConnector

variable {K : Type*} [Field K]

private lemma infPolyShift_transpose_isInfColBounded (W : K[X]) :
    Matrix.IsInfColBounded ((infPolyShift W : ℕ → ℕ → K)ᵀ) :=
  fun j ↦ ⟨j + W.natDegree + 1, fun _ hi ↦ infPolyShift_of_lt W hi⟩

private lemma infDiag_mul_infDiag_inv (H : ℕ → K) (hH : ∀ k, H k ≠ 0) :
    Matrix.infMul (Matrix.infDiag H) (Matrix.infDiag fun k ↦ (H k)⁻¹) = Matrix.infOne := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hH i)]
  · simp [hij]

private lemma infDiag_inv_mul_infDiag (H : ℕ → K) (hH : ∀ k, H k ≠ 0) :
    Matrix.infMul (Matrix.infDiag fun k ↦ (H k)⁻¹) (Matrix.infDiag H) = Matrix.infOne := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (hH i)]
  · simp [hij]

/-- The *Geronimus connector* `ω = \check{S}_1 S_1^{-1}` (`paper.tex:1679`). -/
def geronimusConnector (_W_G : K[X]) {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) : ℕ → ℕ → K :=
  Matrix.infMul d_check.S₁ (Matrix.infLowerInv d.S₁)

theorem geronimusConnector_def (W_G : K[X]) {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) :
    geronimusConnector W_G d d_check = Matrix.infMul d_check.S₁ (Matrix.infLowerInv d.S₁) := by
  rfl

theorem geronimusConnector_isUnitLower (W_G : K[X]) {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) :
    Matrix.IsInfUnitLowerTriangular (geronimusConnector W_G d d_check) := by
  rw [geronimusConnector_def]; exact d_check.hS₁.infMul d.hS₁.infLowerInv

/-- **Right-factor representation of the Geronimus connector (`paper.tex:1681`)**:
`ω = \check{H} \check{S}_2^{-\top} W_G(\Lambda^\top) S_2^\top H^{-1}`. -/
theorem geronimusConnector_eq_right {W_G : K[X]} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform W_G B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) :
    geronimusConnector W_G d d_check =
      Matrix.infMul
        (Matrix.infMul (Matrix.infDiag d_check.H)
          (Matrix.infMul
            (Matrix.infMul (Matrix.infUpperInv (d_check.S₂ : Matrix ℕ ℕ K)ᵀ)
              (infPolyShift W_G)ᵀ)
            (d.S₂ : Matrix ℕ ℕ K)ᵀ))
        (Matrix.infDiag fun k ↦ (d.H k)⁻¹) := by
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  let S₂cT : ℕ → ℕ → K := (d_check.S₂ : Matrix ℕ ℕ K)ᵀ
  let WT : ℕ → ℕ → K := (infPolyShift W_G : Matrix ℕ ℕ K)ᵀ
  have hS₂T : Matrix.IsInfUnitUpperTriangular S₂T := ⟨fun i j hij ↦ d.hS₂.1 j i hij, d.hS₂.2⟩
  have hWT_col : Matrix.IsInfColBounded WT := infPolyShift_transpose_isInfColBounded W_G
  have hUcheck_col := (Matrix.infUpperInv_isInfUpperTriangular S₂cT).isInfColBounded
  have hU_col := (Matrix.infUpperInv_isInfUpperTriangular S₂T).isInfColBounded
  have hLcheck_row := (Matrix.infLowerInv_isInfLowerTriangular d_check.S₁).isInfRowBounded
  have hL_row := (Matrix.infLowerInv_isInfLowerTriangular d.S₁).isInfRowBounded
  have hGmat := congrArg (Matrix.infMul d_check.S₁) (geronimus_gramMatrix_eq hG)
  rw [d_check.hfac, d.hfac] at hGmat
  change Matrix.infMul d_check.S₁ (Matrix.infMul (Matrix.infMul (Matrix.infMul
      (Matrix.infLowerInv d_check.S₁) (Matrix.infDiag d_check.H))
      (Matrix.infUpperInv S₂cT)) WT) =
    Matrix.infMul d_check.S₁ (Matrix.infMul (Matrix.infMul
      (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H)) (Matrix.infUpperInv S₂T)) at hGmat
  rw [Matrix.infMul_assoc_of_row_col_bounded
      (hLcheck_row.infMul (Matrix.isInfDiag_isInfLowerTriangular d_check.H).isInfRowBounded)
      _ hWT_col,
    ← Matrix.infMul_assoc_of_row_col_bounded d_check.hS₁.1.isInfRowBounded _
      (hUcheck_col.infMul hWT_col),
    ← Matrix.infMul_assoc_of_row_bounded d_check.hS₁.1.isInfRowBounded hLcheck_row _,
    Matrix.infMul_infLowerInv d_check.hS₁.1 (fun i ↦ by rw [d_check.hS₁.2]; exact one_ne_zero),
    Matrix.infOne_infMul,
    ← Matrix.infMul_assoc_of_row_col_bounded d_check.hS₁.1.isInfRowBounded _ hU_col,
    ← Matrix.infMul_assoc_of_row_bounded d_check.hS₁.1.isInfRowBounded hL_row _,
    ← geronimusConnector_def W_G d d_check,
    Matrix.infMul_assoc_of_row_col_bounded
      (geronimusConnector_isUnitLower W_G d d_check).1.isInfRowBounded _ hU_col] at hGmat
  have hstep := congrArg
    (fun M ↦ Matrix.infMul (Matrix.infMul M S₂T) (Matrix.infDiag fun k ↦ (d.H k)⁻¹)) hGmat
  rw [Matrix.infMul_assoc_of_col_bounded _ (hUcheck_col.infMul hWT_col) hS₂T.1.isInfColBounded,
    Matrix.infMul_assoc_of_col_bounded (geronimusConnector W_G d d_check)
      ((Matrix.isInfDiag_isInfUpperTriangular d.H).infMul
        (Matrix.infUpperInv_isInfUpperTriangular S₂T)).isInfColBounded hS₂T.1.isInfColBounded,
    Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag d.H) hU_col hS₂T.1.isInfColBounded,
    Matrix.infUpperInv_infMul hS₂T.1 (fun i ↦ by rw [hS₂T.2]; exact one_ne_zero),
    Matrix.infMul_infOne, Matrix.infMul_assoc_of_col_bounded (geronimusConnector W_G d d_check)
      (Matrix.isInfDiag_isInfUpperTriangular d.H).isInfColBounded
      (Matrix.isInfDiag_isInfUpperTriangular _).isInfColBounded,
    infDiag_mul_infDiag_inv d.H d.hH, Matrix.infMul_infOne] at hstep
  exact hstep.symm

theorem geronimusConnector_of_gt_natDegree {W_G : K[X]} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform W_G B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    {i j : ℕ} (hij : j + W_G.natDegree < i) :
    geronimusConnector W_G d d_check i j = 0 := by
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  let S₂cT : ℕ → ℕ → K := (d_check.S₂ : Matrix ℕ ℕ K)ᵀ
  let WT : ℕ → ℕ → K := (infPolyShift W_G : Matrix ℕ ℕ K)ᵀ
  have hS₂T : Matrix.IsInfUnitUpperTriangular S₂T := ⟨fun a b hab ↦ d.hS₂.1 b a hab, d.hS₂.2⟩
  have hUinv := Matrix.infUpperInv_isInfUpperTriangular S₂cT
  rw [geronimusConnector_eq_right hG d d_check, Matrix.infMul_infDiag, Matrix.infDiag_infMul]
  change d_check.H i * Matrix.infMul (Matrix.infMul (Matrix.infUpperInv S₂cT) WT) S₂T i j *
      (d.H j)⁻¹ = 0
  rw [Matrix.infMul_eq_sum_of_upper _ hS₂T.1]
  have hmid : ∀ l ∈ range (j + 1), Matrix.infMul (Matrix.infUpperInv S₂cT) WT i l = 0 := by
    intro l hl; rw [mem_range] at hl
    have hcol : ∀ k : ℕ, l + W_G.natDegree + 1 ≤ k → WT k l = 0 :=
      fun _ hk ↦ infPolyShift_of_lt W_G hk
    rw [Matrix.infMul_eq_sum_range_of_col_bound (M := l + W_G.natDegree + 1) hcol]
    exact sum_eq_zero fun k hk ↦ by
      rw [mem_range] at hk; rw [hUinv i k (by omega), zero_mul]
  rw [sum_eq_zero fun l hl ↦ by rw [hmid l hl, zero_mul], mul_zero, zero_mul]

/-- **General Geronimus connector bandedness**: for monic `W_G` of degree `N`,
`ω = geronimusConnector W_G d d_check` is unit lower banded of bandwidth `N` with outermost
subdiagonal `ω n (n - N) = \check{H}_n / H_{n - N}` for `N ≤ n`. -/
theorem generalGeronimusConnector_banded {W_G : K[X]} (hW : W_G.Monic)
    {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K} (hG : IsGeronimusTransform W_G B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) :
    (∀ i : ℕ, geronimusConnector W_G d d_check i i = 1) ∧
    (∀ i j : ℕ, i < j → geronimusConnector W_G d d_check i j = 0) ∧
    (∀ i j : ℕ, j + W_G.natDegree < i → geronimusConnector W_G d d_check i j = 0) ∧
    (∀ n : ℕ, W_G.natDegree ≤ n →
      geronimusConnector W_G d d_check n (n - W_G.natDegree) =
        d_check.H n / d.H (n - W_G.natDegree)) := by
  have hunit := geronimusConnector_isUnitLower W_G d d_check
  refine ⟨hunit.2, hunit.1, fun i j hij ↦ geronimusConnector_of_gt_natDegree hG d d_check hij,
    fun n hn ↦ ?_⟩
  let N := W_G.natDegree; let j := n - N
  have hjn : j + N = n := Nat.sub_add_cancel hn
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  let S₂cT : ℕ → ℕ → K := (d_check.S₂ : Matrix ℕ ℕ K)ᵀ
  let WT : ℕ → ℕ → K := (infPolyShift W_G : Matrix ℕ ℕ K)ᵀ
  have hS₂T : Matrix.IsInfUnitUpperTriangular S₂T := ⟨fun a b hab ↦ d.hS₂.1 b a hab, d.hS₂.2⟩
  have hUinv : Matrix.IsInfUnitUpperTriangular (Matrix.infUpperInv S₂cT) :=
    (show Matrix.IsInfUnitUpperTriangular S₂cT from
      ⟨fun a b hab ↦ d_check.hS₂.1 b a hab, d_check.hS₂.2⟩).infUpperInv
  rw [geronimusConnector_eq_right hG d d_check, Matrix.infMul_infDiag, Matrix.infDiag_infMul]
  change d_check.H n * Matrix.infMul (Matrix.infMul (Matrix.infUpperInv S₂cT) WT) S₂T n j *
      (d.H j)⁻¹ = d_check.H n / d.H j
  rw [Matrix.infMul_eq_sum_of_upper _ hS₂T.1, sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · have hcol_j : ∀ k : ℕ, n + 1 ≤ k → WT k j = 0 :=
      fun _ hk ↦ infPolyShift_of_lt W_G (by dsimp only [j, N] at hjn ⊢; omega)
    rw [hS₂T.2 j, mul_one, Matrix.infMul_eq_sum_range_of_col_bound (M := n + 1) hcol_j,
      sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · have hW_top : WT n j = 1 := by
        change infPolyShift W_G j n = 1
        have hW_coeff : W_G.coeff N = 1 := hW.coeff_natDegree
        rw [infPolyShift_apply, sum_eq_single_of_mem N (mem_range.mpr (by omega))]
        · simp [Matrix.infShiftPow_apply, hjn, hW_coeff]
        · intro k _ hkN; simp [Matrix.infShiftPow_apply, show j + k ≠ n by omega]
      rw [hUinv.2 n, one_mul, hW_top, mul_one, div_eq_mul_inv]
    · intro k hk hkn; rw [mem_range] at hk; rw [hUinv.1 n k (by omega), zero_mul]
  · intro l hl hlj; rw [mem_range] at hl
    have hcol_l : ∀ k : ℕ, l + N + 1 ≤ k → WT k l = 0 :=
      fun _ hk ↦ infPolyShift_of_lt W_G hk
    rw [Matrix.infMul_eq_sum_range_of_col_bound (M := l + N + 1) hcol_l,
      sum_eq_zero fun k hk ↦ by rw [mem_range] at hk; rw [hUinv.1 n k (by omega), zero_mul],
      zero_mul]

/-- **Simple Geronimus connector bidiagonal structure (`paper.tex:1688-1696`)**: for `W_G = X - a`,
`ω` is unit lower bidiagonal with subdiagonal `ω (n + 1) n = \check{H}_{n + 1} / H_n`. -/
theorem simpleGeronimusConnector_bidiagonal {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) :
    (∀ i : ℕ, geronimusConnector (X - C a) d d_check i i = 1) ∧
    (∀ i j : ℕ, i < j → geronimusConnector (X - C a) d d_check i j = 0) ∧
    (∀ i j : ℕ, j + 1 < i → geronimusConnector (X - C a) d d_check i j = 0) ∧
    (∀ n : ℕ, geronimusConnector (X - C a) d d_check (n + 1) n =
      d_check.H (n + 1) / d.H n) := by
  have hb := generalGeronimusConnector_banded (monic_X_sub_C a) hG d d_check
  rw [natDegree_X_sub_C] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2.1, fun n ↦ by simpa using hb.2.2.2 (n + 1) (by omega)⟩

/-- General `poly₁` expansion `\check{P}_{1, k} = ∑_{m=0}^k ω_{k, m} P_{1, m}`. -/
theorem generalGeronimusConnector_poly₁ (W_G : K[X]) {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) (k : ℕ) :
    poly₁ d_check k =
      ∑ m ∈ range (k + 1), C (geronimusConnector W_G d d_check k m) * poly₁ d m := by
  have hmul : Matrix.infMul (geronimusConnector W_G d d_check) d.S₁ = d_check.S₁ := by
    rw [geronimusConnector_def,
      Matrix.infMul_assoc_of_row_bounded d_check.hS₁.1.isInfRowBounded
        d.hS₁.infLowerInv.1.isInfRowBounded d.S₁,
      Matrix.infLowerInv_infMul d.hS₁.1 (fun i ↦ by rw [d.hS₁.2]; exact one_ne_zero),
      Matrix.infMul_infOne]
  ext r; conv_lhs => rw [← lcoeff_apply]
  conv_rhs => rw [← lcoeff_apply, map_sum]
  by_cases hrk : r ≤ k
  · rw [lcoeff_apply, coeff_poly₁_of_le d_check hrk, ← hmul,
      Matrix.infMul_eq_sum_of_lower (geronimusConnector_isUnitLower W_G d d_check).1]
    refine sum_congr rfl fun m hm ↦ ?_; rw [mem_range] at hm
    simp only [lcoeff_apply, coeff_C_mul]; congr 1
    by_cases hrm : r ≤ m
    · exact (coeff_poly₁_of_le d hrm).symm
    · rw [coeff_poly₁_of_gt d (by omega), d.hS₁.1 m r (by omega)]
  · rw [lcoeff_apply, coeff_poly₁_of_gt d_check (by omega)]
    exact (sum_eq_zero fun m hm ↦ by
      rw [mem_range] at hm
      rw [lcoeff_apply, coeff_C_mul, coeff_poly₁_of_gt d (by omega), mul_zero]).symm

theorem generalGeronimusConnector_poly₁_of_le {W_G : K[X]} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform W_G B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    {n : ℕ} (hn : W_G.natDegree ≤ n) :
    poly₁ d_check n =
      (∑ k : Fin W_G.natDegree,
        C (geronimusConnector W_G d d_check n (n - W_G.natDegree + k.val)) *
          poly₁ d (n - W_G.natDegree + k.val)) + poly₁ d n := by
  let N := W_G.natDegree
  rw [generalGeronimusConnector_poly₁ W_G d d_check n, sum_range_succ,
    (geronimusConnector_isUnitLower W_G d d_check).2 n, map_one, one_mul,
    range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le (n - N)) (by omega : n - N ≤ n),
    sum_union (disjoint_left.mpr fun m hm1 hm2 ↦ by simp only [mem_Ico] at hm1 hm2; omega)]
  have hzero : ∑ m ∈ Ico 0 (n - N), C (geronimusConnector W_G d d_check n m) * poly₁ d m = 0 :=
    sum_eq_zero fun m hm ↦ by
      rw [mem_Ico] at hm
      rw [geronimusConnector_of_gt_natDegree hG d d_check (by dsimp [N] at hm; omega),
        map_zero, zero_mul]
  rw [hzero, zero_add]; congr 1
  rw [sum_Ico_eq_sum_range, show n - (n - N) = N by omega]; dsimp only [N]
  rw [← Fin.sum_univ_eq_sum_range]

/-- **Simple Geronimus `poly₁` connection formula (`paper.tex:1685`)**:
`\check{P}_{1, 0} = P_{1, 0}` and `\check{P}_{1, n + 1} = ω_{n + 1, n} P_{1, n} + P_{1, n + 1}`. -/
theorem simpleGeronimusConnector_poly₁ {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) :
    poly₁ d_check 0 = poly₁ d 0 ∧
    ∀ n : ℕ, poly₁ d_check (n + 1) =
      C (geronimusConnector (X - C a) d d_check (n + 1) n) * poly₁ d n + poly₁ d (n + 1) := by
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [generalGeronimusConnector_poly₁ (X - C a) d d_check 0, range_one, sum_singleton,
      (geronimusConnector_isUnitLower (X - C a) d d_check).2 0, map_one, one_mul]
  · have h := generalGeronimusConnector_poly₁_of_le hG d d_check (n := n + 1)
      (by rw [natDegree_X_sub_C]; omega)
    rw [natDegree_X_sub_C] at h; simpa [Fin.sum_univ_one] using h

/-- Polynomial version of the general Geronimus `poly₂` connection formula:
`∑_{k=n}^{n + deg W_G} \check{H}_k^{-1} ω_{k, n} \check{P}_{2, k} = W_G H_n^{-1} P_{2, n}`. -/
theorem generalGeronimusConnector_poly₂_poly {W_G : K[X]}
    {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K} (hG : IsGeronimusTransform W_G B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) (n : ℕ) :
    ∑ k ∈ Ico n (n + W_G.natDegree + 1),
      C ((d_check.H k)⁻¹ * geronimusConnector W_G d d_check k n) * poly₂ d_check k =
      W_G * (C (d.H n)⁻¹ * poly₂ d n) := by
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  let S₂cT : ℕ → ℕ → K := (d_check.S₂ : Matrix ℕ ℕ K)ᵀ
  let WT : ℕ → ℕ → K := (infPolyShift W_G : Matrix ℕ ℕ K)ᵀ
  have hS₂cT : Matrix.IsInfUnitUpperTriangular S₂cT :=
    ⟨fun i j hij ↦ d_check.hS₂.1 j i hij, d_check.hS₂.2⟩
  have hS₂T : Matrix.IsInfUnitUpperTriangular S₂T := ⟨fun i j hij ↦ d.hS₂.1 j i hij, d.hS₂.2⟩
  have hWT_col : Matrix.IsInfColBounded WT := infPolyShift_transpose_isInfColBounded W_G
  let Dinv_ω : ℕ → ℕ → K :=
    Matrix.infMul (Matrix.infDiag fun k ↦ (d_check.H k)⁻¹) (geronimusConnector W_G d d_check)
  have hDinv_col : Matrix.IsInfColBounded Dinv_ω := fun j ↦
    ⟨j + W_G.natDegree + 1, fun k hk ↦ by
      dsimp only [Dinv_ω]; rw [Matrix.infDiag_infMul,
        geronimusConnector_of_gt_natDegree hG d d_check (by omega), mul_zero]⟩
  have hstep1 : Matrix.infMul Dinv_ω (Matrix.infDiag d.H) =
      Matrix.infMul (Matrix.infMul (Matrix.infUpperInv S₂cT) WT) S₂T := by
    dsimp only [Dinv_ω]
    rw [geronimusConnector_eq_right hG d d_check,
      ← Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag fun k ↦ (d_check.H k)⁻¹)
        ((Matrix.isInfDiag_isInfUpperTriangular d_check.H).isInfColBounded.infMul
          (((Matrix.infUpperInv_isInfUpperTriangular S₂cT).isInfColBounded.infMul
            hWT_col).infMul hS₂T.1.isInfColBounded))
        (Matrix.isInfDiag_isInfUpperTriangular _).isInfColBounded,
      ← Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag fun k ↦ (d_check.H k)⁻¹)
        (Matrix.isInfDiag_isInfUpperTriangular d_check.H).isInfColBounded
        (((Matrix.infUpperInv_isInfUpperTriangular S₂cT).isInfColBounded.infMul hWT_col).infMul
          hS₂T.1.isInfColBounded),
      infDiag_inv_mul_infDiag d_check.H d_check.hH, Matrix.infOne_infMul,
      Matrix.infMul_assoc_of_col_bounded _
        (Matrix.isInfDiag_isInfUpperTriangular _).isInfColBounded
        (Matrix.isInfDiag_isInfUpperTriangular _).isInfColBounded,
      infDiag_inv_mul_infDiag d.H d.hH, Matrix.infMul_infOne]
  have hstep2 := congrArg (Matrix.infMul S₂cT) hstep1
  rw [← Matrix.infMul_assoc_of_col_bounded S₂cT
        ((Matrix.infUpperInv_isInfUpperTriangular S₂cT).isInfColBounded.infMul hWT_col)
        hS₂T.1.isInfColBounded,
      ← Matrix.infMul_assoc_of_col_bounded S₂cT
        (Matrix.infUpperInv_isInfUpperTriangular S₂cT).isInfColBounded hWT_col,
      Matrix.infMul_infUpperInv hS₂cT.1 (fun i ↦ by rw [hS₂cT.2]; exact one_ne_zero),
      Matrix.infOne_infMul] at hstep2
  ext r; conv_lhs => rw [← lcoeff_apply, map_sum]
  have hr_lhs : ∑ k ∈ Ico n (n + W_G.natDegree + 1),
      lcoeff K r (C ((d_check.H k)⁻¹ * geronimusConnector W_G d d_check k n) * poly₂ d_check k) =
      Matrix.infMul S₂cT Dinv_ω r n := by
    have hDinv_lt : ∀ k : ℕ, k < n → Dinv_ω k n = 0 := fun k hk ↦ by
      dsimp only [Dinv_ω]
      rw [Matrix.infDiag_infMul, (geronimusConnector_isUnitLower W_G d d_check).1 k n hk, mul_zero]
    have hDinv_gt : ∀ k : ℕ, n + W_G.natDegree + 1 ≤ k → Dinv_ω k n = 0 := fun k hk ↦ by
      dsimp only [Dinv_ω]
      rw [Matrix.infDiag_infMul, geronimusConnector_of_gt_natDegree hG d d_check (by omega),
        mul_zero]
    rw [Matrix.infMul_eq_sum_range_of_col_bound hDinv_gt, range_eq_Ico,
      ← Ico_union_Ico_eq_Ico (Nat.zero_le n) (by omega : n ≤ n + W_G.natDegree + 1),
      sum_union (disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [mem_Ico] at hk1 hk2; omega)]
    have hpre : ∑ k ∈ Ico 0 n, S₂cT r k * Dinv_ω k n = 0 :=
      sum_eq_zero fun k hk ↦ by rw [hDinv_lt k (mem_Ico.mp hk).2, mul_zero]
    rw [hpre, zero_add]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [lcoeff_apply, coeff_C_mul]
    have hS : S₂cT r k = (poly₂ d_check k).coeff r := by
      by_cases hrk : r ≤ k
      · exact (coeff_poly₂_of_le d_check hrk).symm
      · rw [coeff_poly₂_of_gt d_check (by omega)]; exact d_check.hS₂.1 k r (by omega)
    dsimp only [Dinv_ω]; rw [Matrix.infDiag_infMul, hS]; ring
  have hr_entry : Matrix.infMul S₂cT Dinv_ω r n * d.H n = Matrix.infMul WT S₂T r n := by
    have h := congrFun (congrFun hstep2 r) n
    rwa [← Matrix.infMul_assoc_of_col_bounded S₂cT hDinv_col
        (Matrix.isInfDiag_isInfUpperTriangular d.H).isInfColBounded,
      Matrix.infMul_infDiag] at h
  have hr_rhs : (W_G * (C (d.H n)⁻¹ * poly₂ d n)).coeff r =
      Matrix.infMul WT S₂T r n * (d.H n)⁻¹ := by
    rw [mul_left_comm, coeff_C_mul, mul_comm (d.H n)⁻¹, mul_comm W_G (poly₂ d n)]; congr 1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (poly₂ d n).coeff a * W_G.coeff b), Nat.succ_eq_add_one,
      Matrix.infMul_eq_sum_of_upper _ hS₂T.1,
      ← sum_subset (range_mono (Nat.succ_le_succ (min_le_left r n))),
      ← sum_subset (range_mono (Nat.succ_le_succ (min_le_right r n)))]
    · refine sum_congr rfl fun l hl ↦ ?_; rw [mem_range] at hl
      have hlr : l ≤ r := by omega
      change (poly₂ d n).coeff l * W_G.coeff (r - l) = infPolyShift W_G l r * d.S₂ n l
      rw [coeff_poly₂_of_le d (by omega), mul_comm]; congr 1; rw [infPolyShift_apply]
      by_cases hrld : r - l ≤ W_G.natDegree
      · rw [sum_eq_single_of_mem (r - l) (mem_range.mpr (by omega))]
        · simp [Matrix.infShiftPow_apply, Nat.add_sub_of_le hlr]
        · intro k _ hk; simp [Matrix.infShiftPow_apply, show l + k ≠ r by omega]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), sum_eq_zero]
        intro k hk; rw [mem_range] at hk
        simp [Matrix.infShiftPow_apply, show l + k ≠ r by omega]
    · intro l hl hlm; rw [mem_range] at hl hlm
      change infPolyShift W_G l r * d.S₂ n l = 0
      rw [infPolyShift_isInfUpperTriangular W_G l r (by omega), zero_mul]
    · intro l hl hlm; rw [mem_range] at hl hlm; rw [coeff_poly₂_of_gt d (by omega), zero_mul]
  rw [hr_lhs, hr_rhs, ← hr_entry, mul_assoc, mul_inv_cancel₀ (d.hH n), mul_one]

/-- **General Geronimus `poly₂` connection formula**:
`∑_{k=n}^{n + deg W_G} \check{H}_k^{-1} ω_{k, n} \check{P}_{2, k}(y)
= W_G(y) H_n^{-1} P_{2, n}(y)`. -/
theorem generalGeronimusConnector_poly₂ {W_G : K[X]}
    {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K} (hG : IsGeronimusTransform W_G B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) (n : ℕ) (y : K) :
    ∑ k ∈ Ico n (n + W_G.natDegree + 1),
      (d_check.H k)⁻¹ * geronimusConnector W_G d d_check k n * (poly₂ d_check k).eval y =
      W_G.eval y * ((d.H n)⁻¹ * (poly₂ d n).eval y) := by
  have h := congrArg (Polynomial.eval y) (generalGeronimusConnector_poly₂_poly hG d d_check n)
  rw [← coe_evalRingHom, map_sum, map_mul, map_mul, coe_evalRingHom, eval_C] at h
  simpa only [coe_evalRingHom, eval_mul, eval_C, mul_assoc] using h

/-- **Simple Geronimus `poly₂` connection formula (`paper.tex:1686, 1801`)**:
`\check{H}_n^{-1} \check{P}_{2, n}(y) + \check{H}_{n+1}^{-1} ω_{n+1, n} \check{P}_{2, n+1}(y)
= (y - a) H_n^{-1} P_{2, n}(y)`. -/
theorem simpleGeronimusConnector_poly₂ {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) (n : ℕ) (y : K) :
    (d_check.H n)⁻¹ * (poly₂ d_check n).eval y +
      ((d_check.H (n + 1))⁻¹ * geronimusConnector (X - C a) d d_check (n + 1) n) *
        (poly₂ d_check (n + 1)).eval y =
      (y - a) * ((d.H n)⁻¹ * (poly₂ d n).eval y) := by
  have h := generalGeronimusConnector_poly₂ hG d d_check n y
  rwa [natDegree_X_sub_C, sum_Ico_succ_top (by omega : n ≤ n + 1), Nat.Ico_succ_singleton,
    sum_singleton, (geronimusConnector_isUnitLower (X - C a) d d_check).2 n, mul_one,
    eval_sub, eval_X, eval_C] at h

end GeronimusConnector

/-! ### 3. Simple Geronimus Second-Kind Relations, Quasi-Determinants, and CD Kernels -/

section SimpleGeronimus

variable {K : Type*} [Field K]

private lemma poly₁_zero {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    poly₁ d 0 = 1 := by
  rw [poly₁_def, range_one, sum_singleton, d.hS₁.2 0, map_one, pow_zero, mul_one]

private lemma poly₂_zero {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    poly₂ d 0 = 1 := by
  rw [poly₂_def, range_one, sum_singleton, d.hS₂.2 0, map_one, pow_zero, mul_one]

/-- Abstract pairing form of the simple Geronimus relation for the first second-kind functions
(`paper.tex:1702`): `(x - a) \check{C}_{1, k}(x) - δ_{k, 0} \check{H}_0 = (ω C_1(x))_k`. -/
theorem simpleGeronimus_secondKind₁_of_pairing (a : K) {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    (φ φ_check : K[X] →ₗ[K] K) (x : K)
    (hpair : ∀ P : K[X], (x - a) * φ_check P - φ P = B_check P 1) (k : ℕ) :
    (x - a) * φ_check (poly₁ d_check k) - (if k = 0 then d_check.H 0 else 0) =
      ∑ m ∈ range (k + 1), geronimusConnector (X - C a) d d_check k m * φ (poly₁ d m) := by
  have h1 : B_check (poly₁ d_check k) 1 = if k = 0 then d_check.H 0 else 0 := by
    have ho := orthogonality_poly₁_monomial d_check (Nat.zero_le k)
    rw [pow_zero] at ho; rw [ho]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  have hφ : φ (poly₁ d_check k) =
      ∑ m ∈ range (k + 1), geronimusConnector (X - C a) d d_check k m * φ (poly₁ d m) := by
    rw [generalGeronimusConnector_poly₁ (X - C a) d d_check k, map_sum]
    exact sum_congr rfl fun m _ ↦ by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [← h1, ← hpair (poly₁ d_check k), hφ]; ring

/-- Abstract pairing form of the simple Geronimus relation for the second second-kind functions
(`paper.tex:1708`): `\check{C}_{2, n} \check{H}_n⁻¹ + ... = C_{2, n} H_n⁻¹`. -/
theorem simpleGeronimus_secondKind₂_of_pairing {a : K}
    {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K} (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    (ψ ψ_check : K[X] →ₗ[K] K)
    (hpair : ∀ Q : K[X], ψ_check (Q * (X - C a)) = ψ Q) (n : ℕ) :
    (d_check.H n)⁻¹ * ψ_check (poly₂ d_check n) +
      ((d_check.H (n + 1))⁻¹ * geronimusConnector (X - C a) d d_check (n + 1) n) *
        ψ_check (poly₂ d_check (n + 1)) =
      (d.H n)⁻¹ * ψ (poly₂ d n) := by
  have hc := generalGeronimusConnector_poly₂_poly hG d d_check n
  rw [natDegree_X_sub_C, sum_Ico_succ_top (by omega : n ≤ n + 1), Nat.Ico_succ_singleton,
    sum_singleton, (geronimusConnector_isUnitLower (X - C a) d d_check).2 n, mul_one] at hc
  have hψ := congrArg ψ_check hc
  simp only [map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul] at hψ
  rwa [mul_comm (X - C a), hpair ((d.H n)⁻¹ • poly₂ d n), map_smul, smul_eq_mul] at hψ

/-- Formal Laurent coefficient version of `paper.tex:1702` for `secondKindSeries₁`. -/
theorem simpleGeronimus_secondKindSeries₁ {a : K}
    {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K} (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) (k l : ℕ) :
    secondKindSeries₁ d_check k 0 = (if k = 0 then d_check.H 0 else 0) ∧
    secondKindSeries₁ d_check k (l + 1) - a * secondKindSeries₁ d_check k l =
      ∑ m ∈ range (k + 1),
        geronimusConnector (X - C a) d d_check k m * secondKindSeries₁ d m l := by
  refine ⟨?_, ?_⟩
  · rw [secondKindSeries₁_apply, pow_zero]
    have ho := orthogonality_poly₁_monomial d_check (Nat.zero_le k)
    rw [pow_zero] at ho; rw [ho]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  · simp only [secondKindSeries₁_apply]
    have hX : X ^ (l + 1) - a • X ^ l = X ^ l * (X - C a) := by
      rw [pow_succ, smul_eq_C_mul, mul_sub]; ring
    rw [← smul_eq_mul, ← map_smul (B_check (poly₁ d_check k)),
      ← map_sub (B_check (poly₁ d_check k)), hX,
      (isGeronimusTransform_iff (X - C a) B B_check).mp hG (poly₁ d_check k) (X ^ l),
      generalGeronimusConnector_poly₁ (X - C a) d d_check k, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Formal Laurent coefficient version of `paper.tex:1708` for `secondKindSeries₂`. -/
theorem simpleGeronimus_secondKindSeries₂ {a : K}
    {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K} (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check) (n l : ℕ) :
    (d_check.H n)⁻¹ * secondKindSeries₂ d_check n l +
      ((d_check.H (n + 1))⁻¹ * geronimusConnector (X - C a) d d_check (n + 1) n) *
        secondKindSeries₂ d_check (n + 1) l =
      (d.H n)⁻¹ * secondKindSeries₂ d n l := by
  simp only [secondKindSeries₂_apply]
  exact simpleGeronimus_secondKind₂_of_pairing hG d d_check (B (X ^ l)) (B_check (X ^ l))
    (fun Q ↦ (isGeronimusTransform_iff (X - C a) B B_check).mp hG (X ^ l) Q) n

/-- **Simple Geronimus connector coefficients (`paper.tex:1741-1742`)**:
under `B_check (poly₁ d k) 1 = -(C₁ k a - ξ (poly₁ d k))`, we have `C₁ k a - ξ (poly₁ d k) ≠ 0`,
`\check{H}_0 = -(C₁ 0 a - ξ 1)`, and
`ω (n + 1) n = -(C₁ (n + 1) a - ξ (poly₁ d (n + 1))) / (C₁ n a - ξ (poly₁ d n))`. -/
theorem simpleGeronimus_connector_coeff {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    (C₁ : ℕ → K → K) (ξ : K[X] →ₗ[K] K)
    (hpair : ∀ k : ℕ, B_check (poly₁ d k) 1 = -(C₁ k a - ξ (poly₁ d k))) :
    (∀ k : ℕ, C₁ k a - ξ (poly₁ d k) ≠ 0) ∧
    d_check.H 0 = -(C₁ 0 a - ξ 1) ∧
    ∀ n : ℕ, geronimusConnector (X - C a) d d_check (n + 1) n =
      -(C₁ (n + 1) a - ξ (poly₁ d (n + 1))) / (C₁ n a - ξ (poly₁ d n)) := by
  have hbidiag := simpleGeronimusConnector_bidiagonal hG d d_check
  have hconn := simpleGeronimusConnector_poly₁ hG d d_check
  have hH0 : d_check.H 0 = -(C₁ 0 a - ξ 1) := by
    have h0 := orthogonality_poly₁_monomial d_check (le_refl 0)
    rw [pow_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hconn.1] at h0
    rw [← h0, hpair 0, poly₁_zero]
  have hrel : ∀ n : ℕ,
      geronimusConnector (X - C a) d d_check (n + 1) n * (-(C₁ n a - ξ (poly₁ d n))) +
        (-(C₁ (n + 1) a - ξ (poly₁ d (n + 1)))) = 0 := fun n ↦ by
    have ho := orthogonality_poly₁_monomial d_check (Nat.zero_le (n + 1))
    rwa [pow_zero, ite_eq_right_iff.mpr (fun h ↦ by omega), hconn.2 n, map_add,
      LinearMap.add_apply, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hpair n, hpair (n + 1)] at ho
  have hne : ∀ k : ℕ, C₁ k a - ξ (poly₁ d k) ≠ 0 := by
    intro k; induction k with
    | zero => intro h0; apply d_check.hH 0; rw [hH0, ← poly₁_zero d, h0, neg_zero]
    | succ n ih =>
      have hw : geronimusConnector (X - C a) d d_check (n + 1) n ≠ 0 := by
        rw [hbidiag.2.2.2 n]; exact div_ne_zero (d_check.hH (n + 1)) (d.hH n)
      have hsucc := hrel n
      intro h0; rw [h0, neg_zero, add_zero, mul_eq_zero, neg_eq_zero] at hsucc
      exact hsucc.elim hw ih
  refine ⟨hne, hH0, fun n ↦ ?_⟩
  rw [eq_div_iff (hne n)]; linear_combination -(hrel n)

/-- **Simple Geronimus quasi-determinant formulas for `\check{P}_{1, n}` and `\check{H}_n`**
(`paper.tex:1767-1774`, repairing `1772` top-right entry `H_n` → `H_{n - 1}`). -/
theorem simpleGeronimus_quasiDet_poly₁_H {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    (C₁ : ℕ → K → K) (ξ : K[X] →ₗ[K] K)
    (hpair : ∀ k : ℕ, B_check (poly₁ d k) 1 = -(C₁ k a - ξ (poly₁ d k)))
    {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (poly₁ d_check n).eval x =
      quasiDetLast !![C₁ (n - 1) a - ξ (poly₁ d (n - 1)), (poly₁ d (n - 1)).eval x;
        C₁ n a - ξ (poly₁ d n), (poly₁ d n).eval x] ∧
    d_check.H n =
      quasiDetLast !![C₁ (n - 1) a - ξ (poly₁ d (n - 1)), d.H (n - 1);
        C₁ n a - ξ (poly₁ d n), 0] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨_, _, hw⟩ := simpleGeronimus_connector_coeff hG d d_check C₁ ξ hpair
  have hbidiag := simpleGeronimusConnector_bidiagonal hG d d_check
  have hconn := simpleGeronimusConnector_poly₁ hG d d_check
  simp only [Nat.succ_sub_one, quasiDetLast_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_⟩
  · have hev := congrArg (Polynomial.eval x) (hconn.2 m)
    rw [eval_add, eval_mul, eval_C, hw m] at hev; rw [hev]; ring
  · have hH := hbidiag.2.2.2 m; rw [hw m, eq_div_iff (d.hH m)] at hH; linear_combination -hH

/-- Polynomial CD kernel shift for simple Geronimus (`paper.tex:1788-1790`): for `1 ≤ n`,
`\check{K}_{n - 1}(\cdot, y)
= (y - a) K_{n - 1}(\cdot, y) - \check{P}_{2, n}(y) \check{H}_n⁻¹ ω_{n, n - 1} P_{1, n - 1}`. -/
theorem simpleGeronimus_cdKernelX {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    {n : ℕ} (hn : 1 ≤ n) (y : K) :
    cdKernelX d_check (n - 1) y =
      (y - a) • cdKernelX d (n - 1) y -
        ((poly₂ d_check n).eval y * (d_check.H n)⁻¹ *
          geronimusConnector (X - C a) d d_check n (n - 1)) • poly₁ d (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  have hconn := simpleGeronimusConnector_poly₁ hG d d_check
  have hpoly₂ := simpleGeronimusConnector_poly₂ hG d d_check
  suffices h : ∀ k : ℕ,
      cdKernelX d_check k y +
        ((poly₂ d_check (k + 1)).eval y * (d_check.H (k + 1))⁻¹ *
          geronimusConnector (X - C a) d d_check (k + 1) k) • poly₁ d k =
        (y - a) • cdKernelX d k y from eq_sub_of_add_eq (h m)
  intro k; induction k with
  | zero =>
    rw [cdKernelX_def, cdKernelX_def, range_one, sum_singleton, sum_singleton, hconn.1,
      ← smul_eq_C_mul, ← smul_eq_C_mul, ← add_smul, smul_smul]
    congr 1; linear_combination hpoly₂ 0 y
  | succ k ih =>
    rw [cdKernelX_def, sum_range_succ, ← cdKernelX_def, hconn.2 k, mul_add, ← mul_assoc,
      ← map_mul, ← smul_eq_C_mul, ← smul_eq_C_mul]
    have hcd : cdKernelX d (k + 1) y = cdKernelX d k y +
        ((poly₂ d (k + 1)).eval y * (d.H (k + 1))⁻¹) • poly₁ d (k + 1) := by
      rw [cdKernelX_def, sum_range_succ, ← cdKernelX_def, ← smul_eq_C_mul]
    rw [hcd, smul_add, smul_smul]
    have hcoeff : (poly₂ d_check (k + 1)).eval y * (d_check.H (k + 1))⁻¹ +
        (poly₂ d_check (k + 1 + 1)).eval y * (d_check.H (k + 1 + 1))⁻¹ *
          geronimusConnector (X - C a) d d_check (k + 1 + 1) (k + 1) =
        (y - a) * ((poly₂ d (k + 1)).eval y * (d.H (k + 1))⁻¹) := by
      linear_combination hpoly₂ (k + 1) y
    rw [← hcoeff, add_smul, ← ih]; module

/-- **Simple Geronimus Christoffel–Darboux kernel formula (`paper.tex:1788-1790`)**. -/
theorem simpleGeronimus_cdKernel {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    {n : ℕ} (hn : 1 ≤ n) (x y : K) :
    cdKernel d_check (n - 1) x y =
      (y - a) * cdKernel d (n - 1) x y -
        (poly₂ d_check n).eval y * (d_check.H n)⁻¹ *
          geronimusConnector (X - C a) d d_check n (n - 1) * (poly₁ d (n - 1)).eval x := by
  have hev := congrArg (Polynomial.eval x) (simpleGeronimus_cdKernelX hG d d_check hn y)
  simpa [eval_sub, eval_smul, smul_eq_mul, mul_assoc] using hev

/-- **Simple Geronimus mixed Christoffel–Darboux kernel formula (`paper.tex:1794`)**. -/
theorem simpleGeronimus_mixedCdKernel {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    (C₁ C₁_check : ℕ → K → K) (x y : K)
    (hC₁ : ∀ k : ℕ, (x - a) * C₁_check k x - (if k = 0 then d_check.H 0 else 0) =
      ∑ m ∈ range (k + 1), geronimusConnector (X - C a) d d_check k m * C₁ m x)
    {n : ℕ} (hn : 1 ≤ n) :
    (x - a) * mixedCdKernel d_check C₁_check (n - 1) x y =
      (y - a) * mixedCdKernel d C₁ (n - 1) x y -
        (poly₂ d_check n).eval y * (d_check.H n)⁻¹ *
          geronimusConnector (X - C a) d d_check n (n - 1) * C₁ (n - 1) x + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  have hbidiag := simpleGeronimusConnector_bidiagonal hG d d_check
  have hpoly₂ := simpleGeronimusConnector_poly₂ hG d d_check
  have h0 : (x - a) * C₁_check 0 x = d_check.H 0 + C₁ 0 x := by
    have h := hC₁ 0
    rw [range_one, sum_singleton, hbidiag.1 0, one_mul,
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at h
    exact eq_add_of_sub_eq' h
  have hsucc : ∀ k : ℕ, (x - a) * C₁_check (k + 1) x =
      geronimusConnector (X - C a) d d_check (k + 1) k * C₁ k x + C₁ (k + 1) x := fun k ↦ by
    have h := hC₁ (k + 1)
    rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne (Nat.succ_ne_zero k)), sub_zero,
      sum_range_succ, sum_range_succ, hbidiag.1 (k + 1), one_mul,
      sum_eq_zero (fun j hj ↦ by
        rw [mem_range] at hj; rw [hbidiag.2.2.1 (k + 1) j (by omega), zero_mul]), zero_add] at h
    exact h
  suffices h : ∀ k : ℕ,
      (x - a) * mixedCdKernel d_check C₁_check k x y +
        (poly₂ d_check (k + 1)).eval y * (d_check.H (k + 1))⁻¹ *
          geronimusConnector (X - C a) d d_check (k + 1) k * C₁ k x =
        (y - a) * mixedCdKernel d C₁ k x y + 1 from by linear_combination h m
  intro k; induction k with
  | zero =>
    rw [mixedCdKernel_def, mixedCdKernel_def, range_one, sum_singleton, sum_singleton,
      mul_left_comm (x - a), h0, mul_add]
    have hdiag : (poly₂ d_check 0).eval y * (d_check.H 0)⁻¹ * d_check.H 0 = 1 := by
      rw [poly₂_zero, eval_one, one_mul, inv_mul_cancel₀ (d_check.hH 0)]
    linear_combination hdiag + C₁ 0 x * hpoly₂ 0 y
  | succ k ih =>
    rw [mixedCdKernel_def, sum_range_succ, ← mixedCdKernel_def, mul_add,
      mul_left_comm (x - a), hsucc k]
    have hm : mixedCdKernel d C₁ (k + 1) x y = mixedCdKernel d C₁ k x y +
        (poly₂ d (k + 1)).eval y * (d.H (k + 1))⁻¹ * C₁ (k + 1) x := by
      rw [mixedCdKernel_def, sum_range_succ, ← mixedCdKernel_def]
    rw [hm]; linear_combination ih + C₁ (k + 1) x * hpoly₂ (k + 1) y

/-- **Simple Geronimus formula for `\check{P}_{2, n}(y)` (`paper.tex:1812`)**. -/
theorem simpleGeronimus_poly₂ {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    (C₁ : ℕ → K → K) (ξ : K[X] →ₗ[K] K)
    (hpair : ∀ k : ℕ, B_check (poly₁ d k) 1 = -(C₁ k a - ξ (poly₁ d k)))
    {n : ℕ} (hn : 1 ≤ n) (y : K) :
    (poly₂ d_check n).eval y =
      d.H (n - 1) *
        ((y - a) * (mixedCdKernel d C₁ (n - 1) a y - ξ (cdKernelX d (n - 1) y)) + 1) /
        (C₁ (n - 1) a - ξ (poly₁ d (n - 1))) := by
  have hproj : B_check (cdKernelX d_check (n - 1) y) 1 = 1 := by
    simpa using cdKernel_proj_monomial_right d_check (n - 1) 0 (Nat.zero_le _) y
  have hcd := congrArg (fun P ↦ B_check P 1) (simpleGeronimus_cdKernelX hG d d_check hn y)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hproj, hpair (n - 1)] at hcd
  have hcd_lhs : B_check (cdKernelX d (n - 1) y) 1 =
      -(mixedCdKernel d C₁ (n - 1) a y - ξ (cdKernelX d (n - 1) y)) := by
    rw [cdKernelX_def, map_sum, LinearMap.sum_apply, map_sum, mixedCdKernel_def]
    have hsum_eq : ∑ k ∈ range (n - 1 + 1),
          (B_check (C ((poly₂ d k).eval y * (d.H k)⁻¹) * poly₁ d k)) 1 =
        ∑ k ∈ range (n - 1 + 1),
          ((poly₂ d k).eval y * (d.H k)⁻¹ * (ξ (poly₁ d k) - C₁ k a)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, hpair k]; ring
    have hξ_eq : ∑ k ∈ range (n - 1 + 1), ξ (C ((poly₂ d k).eval y * (d.H k)⁻¹) * poly₁ d k) =
        ∑ k ∈ range (n - 1 + 1), (poly₂ d k).eval y * (d.H k)⁻¹ * ξ (poly₁ d k) := by
      refine sum_congr rfl fun k _ ↦ ?_; rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [hsum_eq, hξ_eq, ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hbidiag := (simpleGeronimusConnector_bidiagonal hG d d_check).2.2.2 (n - 1)
  rw [show n - 1 + 1 = n by omega] at hbidiag
  have hcomb : (d_check.H n)⁻¹ * geronimusConnector (X - C a) d d_check n (n - 1) =
      (d.H (n - 1))⁻¹ := by
    rw [hbidiag, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (d_check.hH n), one_mul]
  rw [hcd_lhs, mul_assoc ((poly₂ d_check n).eval y), hcomb] at hcd
  obtain ⟨hne, _, _⟩ := simpleGeronimus_connector_coeff hG d d_check C₁ ξ hpair
  have hden := hne (n - 1)
  have hdH := d.hH (n - 1)
  field_simp [hden, hdH] at hcd ⊢; linear_combination -hcd

/-- **Quasi-determinant formula for `\check{P}_{2, n}(y)` (`paper.tex:1826`)**. -/
theorem simpleGeronimus_quasiDet_poly₂ {a : K} {B B_check : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsGeronimusTransform (X - C a) B B_check)
    (d : GaussBorelData B) (d_check : GaussBorelData B_check)
    (C₁ : ℕ → K → K) (ξ : K[X] →ₗ[K] K)
    (hpair : ∀ k : ℕ, B_check (poly₁ d k) 1 = -(C₁ k a - ξ (poly₁ d k)))
    {n : ℕ} (hn : 1 ≤ n) (y : K) :
    (poly₂ d_check n).eval y =
      -quasiDetLast !![C₁ (n - 1) a - ξ (poly₁ d (n - 1)), d.H (n - 1);
        (y - a) * (mixedCdKernel d C₁ (n - 1) a y - ξ (cdKernelX d (n - 1) y)) + 1, 0] := by
  rw [simpleGeronimus_poly₂ hG d d_check C₁ ξ hpair hn y, quasiDetLast_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end SimpleGeronimus

end Papers.arxiv_1907_04280
