module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Ssekajja, "On contact screen
   conformal null submanifolds", arXiv:1911.02956v1, https://arxiv.org/abs/1911.02956. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1911_02956.NullCurvature
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Screen Locally Conformal Coisotropic Null Submanifolds and Semi-Euclidean Example 3.2

Formalizes in Lean with standard axioms the Duggal–Sahin theory of screen locally conformal
coisotropic `r`-null submanifolds of arbitrary semi-Riemannian manifolds (`Definition 3.1`), the
integrability of any locally screen conformal screen distribution (`Theorem 5.2.3` of
Duggal–Sahin), and the explicit coisotropic `2`-null submanifold of `(ℝ⁵₂, ḡ)` (`Example 3.2`)
whose conformal factor `φ₁` is an arbitrary smooth function and `φ₂ = -1 / (2 x₃²)`.

## Main declarations

- `Papers.arxiv_1911_02956.CoisotropicNullRigging.IsScreenLocallyConformalWith`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.IsScreenLocallyConformal`: Definition 3.1
  (`h^*_i(X, P Y) = φ_i h^l_i(X, Y)`).
- `CoisotropicNullRigging.IsScreenLocallyConformal.isInvolutiveDistribution_screen`,
  `CoisotropicNullRigging.IsScreenLocallyConformal.forall_exists_integralManifold_screen`:
  Duggal–Sahin screen integrability theorem and Frobenius integral-manifold existence.
- `Papers.arxiv_1911_02956.semiEuclideanR5_2`,
  `Papers.arxiv_1911_02956.signature_semiEuclideanR5_2`,
  `Papers.arxiv_1911_02956.leviCivitaConnection_semiEuclideanR5_2_eq_fderiv`: the semi-Euclidean
  metric `-dx₁² - dx₂² + dx₃² + dx₄² + dx₅²` of signature `(3, 2)` on `ℝ⁵` and its flat
  Levi-Civita connection.
- `Papers.arxiv_1911_02956.Example32Domain`, `Papers.arxiv_1911_02956.example32Map`,
  `Papers.arxiv_1911_02956.example32X`, `Papers.arxiv_1911_02956.example32Xi`,
  `Papers.arxiv_1911_02956.example32N`, `Papers.arxiv_1911_02956.example32Screen`,
  `Papers.arxiv_1911_02956.example32Rigging`: the open 3-manifold, immersion, frame fields, and
  coisotropic `2`-null rigging of Example 3.2.
- `Papers.arxiv_1911_02956.example32_covBar_ξ1_X`,
  `Papers.arxiv_1911_02956.example32_covBar_ξ2_X`,
  `Papers.arxiv_1911_02956.example32_covBar_ξ1_ξ2`,
  `Papers.arxiv_1911_02956.example32_covBar_X_X`,
  `Papers.arxiv_1911_02956.example32_inducedConnection_X_X`,
  `Papers.arxiv_1911_02956.example32_screenSecondFundForm_zero`,
  `Papers.arxiv_1911_02956.example32_nullSecondFundForm_zero`,
  `Papers.arxiv_1911_02956.example32_nullSecondFundForm_one_X_X`,
  `Papers.arxiv_1911_02956.example32_screenSecondFundForm_one_X_X`,
  `Papers.arxiv_1911_02956.isScreenLocallyConformalWith_example32`,
  `Papers.arxiv_1911_02956.isScreenLocallyConformal_example32`: all Gauss–Weingarten identities
  and screen conformality of Example 3.2.

## Source correspondence

- `main.tex`, Section 3, lines 169–183:
  - Definition 3.1 (Eq. (3.1), lines 169–177):
    `IsScreenLocallyConformalWith`, `IsScreenLocallyConformal`,
    `isScreenLocallyConformalWith_iff_contMDiffOn_vectorField`.
  - Duggal–Sahin Theorem 5.2.3 (line 178):
    `IsScreenLocallyConformal.isInvolutiveDistribution_screen`,
    `IsScreenLocallyConformal.forall_exists_integralManifold_screen`.
  - Example 3.2 (lines 179–183): `semiEuclideanR5_2` through `isScreenLocallyConformal_example32`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Definition 3.1 and Duggal–Sahin Screen Integrability -/

namespace CoisotropicNullRigging

section ScreenLocallyConformal

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentMLSC (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x
local instance instIsNormableSpaceTangentNLSC (y : N) : IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y

variable {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {r : ℕ}
  (R : CoisotropicNullRigging (I := I) (M := M) gBar r)

/-- Screen locally conformal coisotropic `r`-null submanifold `(M, g, S(TM))` of `(N, ḡ)` with
smooth conformal factor functions `φ : Fin r → M → ℝ`, requiring
`h^*_i(u, P v) = φ_i(x) h^l_i(u, v)` for all `i`, `x`, and `u, v ∈ T_x M`. -/
def IsScreenLocallyConformalWith (φ : Fin r → M → ℝ) : Prop :=
  (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
    ∀ (i : Fin r) (x : M) (u v : TangentSpace I x),
      R.screenSecondFundForm i x u (R.screenProj x v) = φ i x * R.nullSecondFundForm i x u v

omit [FiniteDimensional ℝ EM] in
theorem isScreenLocallyConformalWith_def (φ : Fin r → M → ℝ) :
    R.IsScreenLocallyConformalWith φ =
      ((∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
        ∀ (i : Fin r) (x : M) (u v : TangentSpace I x),
          R.screenSecondFundForm i x u (R.screenProj x v) =
            φ i x * R.nullSecondFundForm i x u v) := by rfl

omit [FiniteDimensional ℝ EM] in
@[simp, grind =] theorem isScreenLocallyConformalWith_iff (φ : Fin r → M → ℝ) :
    R.IsScreenLocallyConformalWith φ ↔
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
        ∀ (i : Fin r) (x : M) (u v : TangentSpace I x),
          R.screenSecondFundForm i x u (R.screenProj x v) =
            φ i x * R.nullSecondFundForm i x u v := by rfl

/-- `R` is screen locally conformal if there exist smooth conformal factors `φ_1, …, φ_r`
satisfying `R.IsScreenLocallyConformalWith φ`. -/
def IsScreenLocallyConformal : Prop :=
  ∃ φ : Fin r → M → ℝ, R.IsScreenLocallyConformalWith φ

omit [FiniteDimensional ℝ EM] in
theorem isScreenLocallyConformal_def :
    R.IsScreenLocallyConformal = ∃ φ : Fin r → M → ℝ, R.IsScreenLocallyConformalWith φ := by rfl

omit [FiniteDimensional ℝ EM] in
@[simp, grind =] theorem isScreenLocallyConformal_iff :
    R.IsScreenLocallyConformal ↔ ∃ φ : Fin r → M → ℝ, R.IsScreenLocallyConformalWith φ := by rfl

omit [FiniteDimensional ℝ EM] in
/-- Smoothness of each conformal factor `φ_i` under `IsScreenLocallyConformalWith`. -/
theorem IsScreenLocallyConformalWith.contMDiff {R : CoisotropicNullRigging (I := I) (M := M) gBar r}
    {φ : Fin r → M → ℝ} (h : R.IsScreenLocallyConformalWith φ) (i : Fin r) :
    ContMDiff I 𝓘(ℝ) ∞ (φ i) :=
  h.1 i

omit [FiniteDimensional ℝ EM] in
/-- Conformal relation `h^*_i(u, P v) = φ_i(x) h^l_i(u, v)` under `IsScreenLocallyConformalWith`.
-/
theorem IsScreenLocallyConformalWith.screenSecondFundForm_screenProj_eq
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} {φ : Fin r → M → ℝ}
    (h : R.IsScreenLocallyConformalWith φ) (i : Fin r) (x : M) (u v : TangentSpace I x) :
    R.screenSecondFundForm i x u (R.screenProj x v) = φ i x * R.nullSecondFundForm i x u v :=
  h.2 i x u v

omit [FiniteDimensional ℝ EM] in
/-- Unprojected form `h^*_i(u, v) = φ_i(x) h^l_i(u, v)` on all `u, v ∈ T_x M`, deduced using
`h^*_i(u, P v) = h^*_i(u, v)`. -/
theorem IsScreenLocallyConformalWith.screenSecondFundForm_eq
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} {φ : Fin r → M → ℝ}
    (h : R.IsScreenLocallyConformalWith φ) (i : Fin r) (x : M) (u v : TangentSpace I x) :
    R.screenSecondFundForm i x u v = φ i x * R.nullSecondFundForm i x u v := by
  rw [← R.screenSecondFundForm_screenProj_right i x u v, h.2 i x u v]

omit [FiniteDimensional ℝ EM] in
/-- Vanishing `φ_i(x) h^l_i(u, ξ_j(x)) = 0` on radical frame vectors under
`IsScreenLocallyConformalWith`. -/
theorem IsScreenLocallyConformalWith.mul_nullSecondFundForm_ξ_eq_zero
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} {φ : Fin r → M → ℝ}
    (h : R.IsScreenLocallyConformalWith φ) (i j : Fin r) (x : M) (u : TangentSpace I x) :
    φ i x * R.nullSecondFundForm i x u (R.ξ j x) = 0 := by
  rw [← h.screenSecondFundForm_eq, R.screenSecondFundForm_ξ_right]

/-- Full symmetry `h^*_i(u, v) = h^*_i(v, u)` on `T_x M` for a screen locally conformal rigging. -/
theorem IsScreenLocallyConformalWith.screenSecondFundForm_comm
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} {φ : Fin r → M → ℝ}
    (h : R.IsScreenLocallyConformalWith φ) (i : Fin r) (x : M) (u v : TangentSpace I x) :
    R.screenSecondFundForm i x u v = R.screenSecondFundForm i x v u := by
  rw [h.screenSecondFundForm_eq, h.screenSecondFundForm_eq, R.nullSecondFundForm_comm]

omit [FiniteDimensional ℝ EM] in
/-- Packaging `φ` into `IsScreenLocallyConformal`. -/
theorem IsScreenLocallyConformalWith.isScreenLocallyConformal
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} {φ : Fin r → M → ℝ}
    (h : R.IsScreenLocallyConformalWith φ) : R.IsScreenLocallyConformal :=
  ⟨φ, h⟩

omit [FiniteDimensional ℝ EM] in
/-- Equivalence between the pointwise definition of `IsScreenLocallyConformalWith` and the smooth
vector-field equation `h^*_i(X, P Y) = φ_i h^l_i(X, Y)` on open subsets of `M`. -/
theorem isScreenLocallyConformalWith_iff_contMDiffOn_vectorField (φ : Fin r → M → ℝ) :
    R.IsScreenLocallyConformalWith φ ↔
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
        ∀ (U : Set M), IsOpen U → ∀ (X Y : Π y : M, TangentSpace I y),
          CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → ∀ (i : Fin r), ∀ x ∈ U,
            R.screenSecondFundForm i x (X x) (R.screenProj x (Y x)) =
              φ i x * R.nullSecondFundForm i x (X x) (Y x) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine ⟨fun ⟨hφ, h⟩ ↦ ⟨hφ, fun _ _ X Y _ _ i x _ ↦ h i x (X x) (Y x)⟩, fun ⟨hφ, h⟩ ↦ ⟨hφ, ?_⟩⟩
  intro i x u v
  let e := trivializationAt EM (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let X : Π y : M, TangentSpace I y := fun y ↦ e.symm y (e.continuousLinearMapAt ℝ x u)
  let Y : Π y : M, TangentSpace I y := fun y ↦ e.symm y (e.continuousLinearMapAt ℝ x v)
  have hXx : X x = u := by
    dsimp only [X]
    rw [← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt hx]
  have hYx : Y x = v := by
    dsimp only [Y]
    rw [← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt hx]
  simpa [hXx, hYx] using h e.baseSet e.open_baseSet X Y
    (TauCeti.Manifold.contMDiffOn_symm_baseSet (e := e) _)
    (TauCeti.Manifold.contMDiffOn_symm_baseSet (e := e) _) i x hx

/-- If a coisotropic `r`-null submanifold `(M, g, S(TM))` satisfies
`R.IsScreenLocallyConformalWith φ`, then its screen distribution `S(TM)` is involutive. -/
theorem IsScreenLocallyConformalWith.isInvolutiveDistribution_screen
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} {φ : Fin r → M → ℝ}
    (h : R.IsScreenLocallyConformalWith φ) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    TauCeti.IsInvolutiveDistribution I R.screen := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact R.isInvolutiveDistribution_screen_iff_screenSecondFundForm_symm.mpr
    fun i x u _ v _ ↦ h.screenSecondFundForm_comm i x u v

/-- Every screen locally conformal coisotropic null submanifold has an involutive screen
distribution `S(TM)`. -/
theorem IsScreenLocallyConformal.isInvolutiveDistribution_screen
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} (h : R.IsScreenLocallyConformal) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    TauCeti.IsInvolutiveDistribution I R.screen := by
  obtain ⟨_, hφ⟩ := h
  exact hφ.isInvolutiveDistribution_screen

/-- On a screen locally conformal coisotropic null submanifold, every null shape operator `A_{N_i}`
is `g`-self-adjoint on `S(TM)`. -/
theorem IsScreenLocallyConformal.nullShapeOp_symm_on_screen
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} (h : R.IsScreenLocallyConformal)
    (i : Fin r) (x : M) {u v : TangentSpace I x} (hu : u ∈ R.screen x) (hv : v ∈ R.screen x) :
    inducedMetricCLM gBar R.f x (R.nullShapeOp i x u) v =
      inducedMetricCLM gBar R.f x u (R.nullShapeOp i x v) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact R.isInvolutiveDistribution_screen_iff_nullShapeOp_symm.mp
    h.isInvolutiveDistribution_screen i x u hu v hv

/-- Frobenius integral-manifold existence for screen locally conformal coisotropic null
submanifolds: on a boundaryless manifold `M`, every point lies on a smooth integral manifold of
`S(TM)`. -/
theorem IsScreenLocallyConformal.forall_exists_integralManifold_screen [I.Boundaryless]
    {R : CoisotropicNullRigging (I := I) (M := M) gBar r} (h : R.IsScreenLocallyConformal) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ∀ x : M, ∃ N : TauCeti.IntegralManifold.{_, 0} (I := I) ∞ R.screen (Module.finrank ℝ EM - r),
      x ∈ Set.range N.map := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact R.forall_exists_integralManifold_screen_iff.mpr h.isInvolutiveDistribution_screen

end ScreenLocallyConformal

end CoisotropicNullRigging

/-! ### 2. Semi-Euclidean Space `(ℝ⁵₂, ḡ)` of Signature `(-, -, +, +, +)` -/

section SemiEuclideanR5_2

local notation:max "E3" => EuclideanSpace ℝ (Fin 3)
local notation:max "E5" => EuclideanSpace ℝ (Fin 5)

private def coord3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
private def basis3 (i : Fin 3) : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i
private def basis5 (i : Fin 5) : E5 := EuclideanSpace.basisFun (Fin 5) ℝ i

@[simp] private lemma coord3_apply (i : Fin 3) (u : E3) : coord3 i u = u i := rfl

@[simp] private lemma basis3_apply (i j : Fin 3) : basis3 i j = if j = i then 1 else 0 := by
  simp [basis3]

@[simp] private lemma basis5_apply (i j : Fin 5) : basis5 i j = if j = i then 1 else 0 := by
  simp [basis5]

private def ofTang5 {y : E5} (v : TangentSpace (𝓡 5) y) : E5 := v

@[simp] private lemma ofTang5_zero {y : E5} : ofTang5 (0 : TangentSpace (𝓡 5) y) = 0 := rfl
@[simp] private lemma ofTang5_add {y : E5} (u v : TangentSpace (𝓡 5) y) :
    ofTang5 (u + v) = ofTang5 u + ofTang5 v := rfl
@[simp] private lemma ofTang5_sub {y : E5} (u v : TangentSpace (𝓡 5) y) :
    ofTang5 (u - v) = ofTang5 u - ofTang5 v := rfl
@[simp] private lemma ofTang5_neg {y : E5} (u : TangentSpace (𝓡 5) y) :
    ofTang5 (-u) = -ofTang5 u := rfl
@[simp] private lemma ofTang5_smul {y : E5} (r : ℝ) (u : TangentSpace (𝓡 5) y) :
    ofTang5 (r • u) = r • ofTang5 u := rfl

private lemma tang5_ext {y : E5} {u v : TangentSpace (𝓡 5) y}
    (h : ∀ i : Fin 5, ofTang5 u i = ofTang5 v i) : u = v := by
  change (ofTang5 u : E5) = ofTang5 v
  ext i
  exact h i

/-- Causal sign vector `![-1, -1, 1, 1, 1]` on `Fin 5` for `ℝ⁵₂`. -/
def semiEuclideanR5_2Sign : Fin 5 → ℝ := ![-1, -1, 1, 1, 1]

/-- Constant continuous bilinear form `-dx₀² - dx₁² + dx₂² + dx₃² + dx₄²` on `ℝ⁵`. -/
def semiEuclideanR5_2CLM : E5 →L[ℝ] E5 →L[ℝ] ℝ :=
  ∑ i : Fin 5, semiEuclideanR5_2Sign i •
    ((EuclideanSpace.proj i : E5 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj i : E5 →L[ℝ] ℝ))

theorem semiEuclideanR5_2CLM_apply (v w : E5) :
    semiEuclideanR5_2CLM v w = -v 0 * w 0 - v 1 * w 1 + v 2 * w 2 + v 3 * w 3 + v 4 * w 4 := by
  have hp (i : Fin 5) (z : E5) : (EuclideanSpace.proj i : E5 →L[ℝ] ℝ) z = z i := rfl
  simp only [semiEuclideanR5_2CLM, Fin.sum_univ_five, semiEuclideanR5_2Sign,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hp, smul_eq_mul]
  ring

private lemma semiEuclideanR5_2CLM_basis (i j : Fin 5) :
    semiEuclideanR5_2CLM (basis5 i) (basis5 j) =
      if i = j then semiEuclideanR5_2Sign i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [semiEuclideanR5_2CLM_apply, semiEuclideanR5_2Sign]

private lemma semiEuclideanR5_2CLM_isSymm : semiEuclideanR5_2CLM.toBilinForm.IsSymm :=
  ⟨fun v w ↦ by
    change semiEuclideanR5_2CLM v w = semiEuclideanR5_2CLM w v
    rw [semiEuclideanR5_2CLM_apply, semiEuclideanR5_2CLM_apply]
    ring⟩

private lemma semiEuclideanR5_2CLM_nondegenerate :
    semiEuclideanR5_2CLM.toBilinForm.Nondegenerate := by
  have hL : ∀ v : E5, (∀ w : E5, semiEuclideanR5_2CLM v w = 0) → v = 0 := fun v hv ↦ by
    have h0 : v 0 = 0 := by
      have h := hv (basis5 0); simp [semiEuclideanR5_2CLM_apply] at h; linarith
    have h1 : v 1 = 0 := by
      have h := hv (basis5 1); simp [semiEuclideanR5_2CLM_apply] at h; linarith
    have h2 : v 2 = 0 := by
      have h := hv (basis5 2); simp [semiEuclideanR5_2CLM_apply] at h; linarith
    have h3 : v 3 = 0 := by
      have h := hv (basis5 3); simp [semiEuclideanR5_2CLM_apply] at h; linarith
    have h4 : v 4 = 0 := by
      have h := hv (basis5 4); simp [semiEuclideanR5_2CLM_apply] at h; linarith
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4]
  refine ⟨hL, fun w hw ↦ hL w fun v ↦ ?_⟩
  have hv : semiEuclideanR5_2CLM v w = 0 := hw v
  rw [semiEuclideanR5_2CLM_apply] at hv ⊢
  linarith

/-- The semi-Euclidean metric `ḡ = -dx₁² - dx₂² + dx₃² + dx₄² + dx₅²` of signature
`(-, -, +, +, +)` on `EuclideanSpace ℝ (Fin 5)`. -/
def semiEuclideanR5_2 : ContMDiffNondegenerateMetric (I := 𝓡 5) (M := E5) where
  toContMDiffSection :=
    ⟨fun _ ↦ semiEuclideanR5_2CLM, by
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 5) (M := E5)
        (V := TangentSpace (𝓡 5)) (W := fun y ↦ TangentSpace (𝓡 5) y →L[ℝ] ℝ)
        (fun _ ↦ semiEuclideanR5_2CLM)).2 fun X hX ↦ ?_
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 5) (M := E5)
        (V := TangentSpace (𝓡 5)) (W := Bundle.Trivial E5 ℝ)
        (fun y ↦ semiEuclideanR5_2CLM (X y))).2 fun Y hY ↦ ?_
      let X' : E5 → E5 := X
      let Y' : E5 → E5 := Y
      have hX' : ContDiff ℝ ∞ X' := contMDiff_vectorSpace_iff_contDiff.mp hX
      have hY' : ContDiff ℝ ∞ Y' := contMDiff_vectorSpace_iff_contDiff.mp hY
      have hf : ContDiff ℝ ∞ (fun y : E5 ↦ semiEuclideanR5_2CLM (X' y) (Y' y)) :=
        (semiEuclideanR5_2CLM.contDiff.comp hX').clm_apply hY'
      intro x; rw [contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_id, (contMDiff_iff_contDiff.mpr hf).contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)⟩
      dsimp only
      rw [Bundle.Trivial.eq_trivialization E5 ℝ (trivializationAt ℝ (Bundle.Trivial E5 ℝ) _)]
      rfl⟩
  symm _ := semiEuclideanR5_2CLM_isSymm
  nondegenerate _ := semiEuclideanR5_2CLM_nondegenerate

/-- Pointwise evaluation of `semiEuclideanR5_2` via `semiEuclideanR5_2CLM`
(`-v₀ w₀ - v₁ w₁ + v₂ w₂ + v₃ w₃ + v₄ w₄`). -/
@[simp, grind =] theorem semiEuclideanR5_2_apply (y : E5) (v w : TangentSpace (𝓡 5) y) :
    semiEuclideanR5_2 y v w = semiEuclideanR5_2CLM v w := by rfl

/-- `semiEuclideanR5_2` has semi-Riemannian signature `(3, 2)` (`(-, -, +, +, +)`) at every point
of `ℝ⁵`. -/
theorem signature_semiEuclideanR5_2 (y : E5) :
    semiEuclideanR5_2.signature y = (3, 2) := by
  let B := semiEuclideanR5_2CLM.toBilinForm
  let posIdx : Fin 3 → Fin 5 := ![2, 3, 4]
  let negIdx : Fin 2 → Fin 5 := ![0, 1]
  have horth_p : B.iIsOrtho (fun a : Fin 3 ↦ basis5 (posIdx a)) :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun a b hab ↦ by
      change semiEuclideanR5_2CLM (basis5 (posIdx a)) (basis5 (posIdx b)) = 0
      fin_cases a <;> fin_cases b <;> simp_all [posIdx, semiEuclideanR5_2CLM_basis]
  have horth_n : B.iIsOrtho (fun a : Fin 2 ↦ basis5 (negIdx a)) :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun a b hab ↦ by
      change semiEuclideanR5_2CLM (basis5 (negIdx a)) (basis5 (negIdx b)) = 0
      fin_cases a <;> fin_cases b <;> simp_all [negIdx, semiEuclideanR5_2CLM_basis]
  have hle_p : Fintype.card (Fin 3) ≤ sigPos B.toQuadraticMap :=
    LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B horth_p fun a ↦ by
      change 0 < semiEuclideanR5_2CLM (basis5 (posIdx a)) (basis5 (posIdx a))
      fin_cases a <;> simp [posIdx, semiEuclideanR5_2CLM_basis, semiEuclideanR5_2Sign]
  have hle_n : Fintype.card (Fin 2) ≤ sigNeg B.toQuadraticMap :=
    LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B horth_n fun a ↦ by
      change semiEuclideanR5_2CLM (basis5 (negIdx a)) (basis5 (negIdx a)) < 0
      fin_cases a <;> simp [negIdx, semiEuclideanR5_2CLM_basis, semiEuclideanR5_2Sign]
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
    (semiEuclideanR5_2CLM_nondegenerate.toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp semiEuclideanR5_2CLM_isSymm))
  change sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = Module.finrank ℝ E5 at hsum
  rw [finrank_euclideanSpace, Fintype.card_fin] at hsum
  rw [Fintype.card_fin] at hle_p hle_n
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; change sigPos B.toQuadraticMap = 3; omega
  · rw [ContMDiffNondegenerateMetric.signature_snd]; change sigNeg B.toQuadraticMap = 2; omega

private def flatConnectionR5 :
    CovariantDerivative (𝓡 5) E5 (fun y : E5 ↦ TangentSpace (𝓡 5) y) where
  toFun Y y := fderiv ℝ (Y : E5 → E5) y
  isCovariantDerivativeOnUniv :=
    { add := fun {Y Z y} hY hZ _ ↦ by
        have hdY : DifferentiableAt ℝ (Y : E5 → E5) y :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
        have hdZ : DifferentiableAt ℝ (Z : E5 → E5) y :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ
        exact fderiv_add hdY hdZ
      leibniz := fun {Y φ y} hY hφ _ ↦ by
        let Y' : E5 → E5 := Y
        have hdY : DifferentiableAt ℝ Y' y :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
        have hdφ : DifferentiableAt ℝ φ y := mdifferentiableAt_iff_differentiableAt.mp hφ
        refine ContinuousLinearMap.ext fun u ↦ ?_
        have hsm := congrArg (fun L : E5 →L[ℝ] E5 ↦ L u)
          (hdφ.hasFDerivAt.smul hdY.hasFDerivAt).fderiv
        change fderiv ℝ (fun z : E5 ↦ φ z • Y' z) y u =
          φ y • fderiv ℝ Y' y u + mvfderiv (𝓡 5) φ y u • Y' y
        rw [TauCeti.mvfderiv_eq_fderiv_apply]
        exact hsm }

private lemma isLeviCivitaConnection_flatConnectionR5 :
    semiEuclideanR5_2.IsLeviCivitaConnection flatConnectionR5 where
  isMetricCompatible := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro y Y Z hY hZ v
    have hdY : DifferentiableAt ℝ (Y : E5 → E5) y :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
    have hdZ : DifferentiableAt ℝ (Z : E5 → E5) y :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ
    have hfd : HasFDerivAt (fun z : E5 ↦ semiEuclideanR5_2CLM (Y z) (Z z))
        ((semiEuclideanR5_2CLM (Y y)).comp (fderiv ℝ (Z : E5 → E5) y) +
          (semiEuclideanR5_2CLM.flip (Z y)).comp (fderiv ℝ (Y : E5 → E5) y)) y :=
      (semiEuclideanR5_2CLM.hasFDerivAt.comp y hdY.hasFDerivAt).clm_apply hdZ.hasFDerivAt
    rw [show (fun z ↦ semiEuclideanR5_2 z (Y z) (Z z)) =
        fun z ↦ semiEuclideanR5_2CLM (Y z) (Z z) from rfl,
      TauCeti.mvfderiv_eq_fderiv_apply, hfd.fderiv]
    change semiEuclideanR5_2CLM (Y y) (fderiv ℝ (Z : E5 → E5) y v) +
        semiEuclideanR5_2CLM (fderiv ℝ (Y : E5 → E5) y v) (Z y) =
      semiEuclideanR5_2CLM (fderiv ℝ (Y : E5 → E5) y v) (Z y) +
        semiEuclideanR5_2CLM (Y y) (fderiv ℝ (Z : E5 → E5) y v)
    ring
  torsion := by
    refine flatConnectionR5.torsion_eq_zero_iff.mpr fun {X Y y} _ _ ↦ ?_
    rw [congrFun VectorField.mlieBracket_eq_lieBracket y]
    rfl

/-- **Flatness of the Levi-Civita connection of `semiEuclideanR5_2`**: for every differentiable
vector field `Y` at `y ∈ ℝ⁵`, `∇̄_u Y = fderiv ℝ Y y u`. -/
theorem leviCivitaConnection_semiEuclideanR5_2_eq_fderiv
    {Y : Π y : E5, TangentSpace (𝓡 5) y} {y : E5} (hY : MDiffAt (T% Y) y)
    (u : TangentSpace (𝓡 5) y) :
    semiEuclideanR5_2.leviCivitaConnection Y y u = fderiv ℝ (Y : E5 → E5) y u :=
  semiEuclideanR5_2.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    isLeviCivitaConnection_flatConnectionR5 hY u

private lemma pullback_leviCivitaConnection_semiEuclideanR5_2_apply
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    (f : C^∞⟮I, M; 𝓡 5, E5⟯) (s : Π x : M, PullbackAmbientTangent (I := I) (J := 𝓡 5) f x)
    (x : M) (u : TangentSpace I x) :
    ((semiEuclideanR5_2.leviCivitaConnection.pullback I f) s x u : E5) =
      mvfderiv I (fun y ↦ (s y : E5)) x u := by
  let e := trivializationAt E5 (TangentSpace (𝓡 5)) (f x)
  have hbase (z : E5) : z ∈ e.baseSet := by simp [e, TangentBundle.trivializationAt_baseSet]
  rw [CovariantDerivative.pullback_def]
  have hchr : TauCeti.Manifold.christoffelForm (Module.finBasis ℝ E5)
      (semiEuclideanR5_2.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet))
      (f x) (s x) = 0 := by
    rw [TauCeti.Manifold.christoffelForm_apply (Module.finBasis ℝ E5) _ (hbase (f x)) (s x)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let C : Π z : E5, TangentSpace (𝓡 5) z := fun _ ↦ Module.finBasis ℝ E5 i
    have hfr : e.localFrame (Module.finBasis ℝ E5) i = C := by
      funext z
      rw [e.localFrame_apply_of_mem_baseSet (Module.finBasis ℝ E5) (hbase z),
        TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_model_space]
      rfl
    have hconst_mdiff : MDiffAt (T% C) (f x) :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const _)
    have h0 : semiEuclideanR5_2.leviCivitaConnection (e.localFrame (Module.finBasis ℝ E5) i)
        (f x) = 0 := by
      ext w
      rw [hfr, leviCivitaConnection_semiEuclideanR5_2_eq_fderiv hconst_mdiff w]
      change fderiv ℝ (Function.const E5 (Module.finBasis ℝ E5 i)) (f x) w = 0
      rw [fderiv_const]
      rfl
    rw [h0, smul_zero]
  have hclm : (fun y ↦ e.continuousLinearMapAt ℝ (f y) (s y)) = fun y ↦ (s y : E5) := by
    funext y
    let v : TangentSpace (𝓡 5) (f y) := s y
    change e.continuousLinearMapAt ℝ (f y) v = v
    rw [e.continuousLinearMapAt_apply_of_mem ℝ (hbase (f y)) v]
    simp [e]
    rfl
  have hsymm (v : E5) : (e.symmL ℝ (f x) v : E5) = v := by
    rw [TangentBundle.symmL_model_space]
    rfl
  rw [hchr, ContinuousLinearMap.zero_comp, add_zero, hclm]
  exact hsymm _

/-! ### 3. Example 3.2: Coisotropic `2`-Null Submanifold of `(ℝ⁵₂, ḡ)` -/

/-- Canonical coordinate basis vector `∂_{x_{i+1}}|_y` in `TangentSpace (𝓡 5) y`. -/
@[expose] def r5Partial (i : Fin 5) {y : E5} : TangentSpace (𝓡 5) y :=
  EuclideanSpace.basisFun (Fin 5) ℝ i

@[simp] private lemma ofTang5_r5Partial (i : Fin 5) {y : E5} :
    ofTang5 (r5Partial (y := y) i) = basis5 i := rfl

/-- Open parameter domain `{(x₁, x₃, x₅) ∈ ℝ³ | x₃ > 0 ∧ x₅ > 0}` of Example 3.2. -/
def Example32Domain : TopologicalSpace.Opens E3 :=
  ⟨{u | 0 < u 1 ∧ 0 < u 2},
    (isOpen_lt continuous_const (coord3 1).continuous).inter
      (isOpen_lt continuous_const (coord3 2).continuous)⟩

@[simp, grind =] theorem mem_example32Domain_iff (u : E3) :
    u ∈ Example32Domain ↔ 0 < u 1 ∧ 0 < u 2 := Iff.rfl

private def ofTang3 {p : Example32Domain} (u : TangentSpace (𝓡 3) p) : E3 := u

@[simp] private lemma ofTang3_zero {p : Example32Domain} :
    ofTang3 (0 : TangentSpace (𝓡 3) p) = 0 := rfl
@[simp] private lemma ofTang3_add {p : Example32Domain} (u v : TangentSpace (𝓡 3) p) :
    ofTang3 (u + v) = ofTang3 u + ofTang3 v := rfl
@[simp] private lemma ofTang3_sub {p : Example32Domain} (u v : TangentSpace (𝓡 3) p) :
    ofTang3 (u - v) = ofTang3 u - ofTang3 v := rfl
@[simp] private lemma ofTang3_neg {p : Example32Domain} (u : TangentSpace (𝓡 3) p) :
    ofTang3 (-u) = -ofTang3 u := rfl
@[simp] private lemma ofTang3_smul {p : Example32Domain} (r : ℝ) (u : TangentSpace (𝓡 3) p) :
    ofTang3 (r • u) = r • ofTang3 u := rfl

private lemma tang3_ext {p : Example32Domain} {u v : TangentSpace (𝓡 3) p}
    (h : ∀ i : Fin 3, ofTang3 u i = ofTang3 v i) : u = v := by
  change (ofTang3 u : E3) = ofTang3 v
  ext i
  exact h i

/-- Explicit point `(0, 1, 1) ∈ Example32Domain`. -/
def example32Basepoint : Example32Domain :=
  ⟨WithLp.toLp 2 ![0, 1, 1], by simp⟩

/-- `Example32Domain` is nonempty. -/
instance instNonemptyExample32Domain : Nonempty Example32Domain :=
  ⟨example32Basepoint⟩

theorem example32_x3_pos (p : Example32Domain) : 0 < p.1 1 := p.2.1
theorem example32_x5_pos (p : Example32Domain) : 0 < p.1 2 := p.2.2

private lemma example32_radicand_pos (p : Example32Domain) :
    0 < (p.1 1) ^ 2 + (p.1 2) ^ 2 :=
  add_pos (sq_pos_of_pos p.2.1) (sq_pos_of_pos p.2.2)

/-- Radial coordinate `x₂(p) = √(x₃² + x₅²)` on `Example32Domain`. -/
@[expose] def example32X2 (p : Example32Domain) : ℝ :=
  Real.sqrt ((p.1 1) ^ 2 + (p.1 2) ^ 2)

theorem example32X2_pos (p : Example32Domain) : 0 < example32X2 p :=
  Real.sqrt_pos.mpr (example32_radicand_pos p)

theorem example32X2_ne_zero (p : Example32Domain) : example32X2 p ≠ 0 :=
  (example32X2_pos p).ne'

@[simp, grind =] theorem example32X2_sq (p : Example32Domain) :
    example32X2 p ^ 2 = (p.1 1) ^ 2 + (p.1 2) ^ 2 :=
  Real.sq_sqrt (example32_radicand_pos p).le

private def example32RawMap (u : E3) : E5 :=
  WithLp.toLp 2 ![u 0, Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2), u 1, u 0, u 2]

private lemma example32RawMap_eq_sum (u : E3) :
    example32RawMap u =
      u 0 • basis5 0 + Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2) • basis5 1 +
        u 1 • basis5 2 + u 0 • basis5 3 + u 2 • basis5 4 := by
  ext i
  fin_cases i <;> simp [example32RawMap]

private lemma contDiffOn_sqrt_rad :
    ContDiffOn ℝ ∞ (fun u : E3 ↦ Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2)) Example32Domain := by
  have hrad : ContDiff ℝ ∞ (fun u : E3 ↦ (coord3 1 u) ^ 2 + (coord3 2 u) ^ 2) :=
    ((coord3 1).contDiff.pow 2).add ((coord3 2).contDiff.pow 2)
  exact ContDiffOn.sqrt hrad.contDiffOn fun u hu ↦
    (add_pos (sq_pos_of_pos hu.1) (sq_pos_of_pos hu.2)).ne'

private lemma contDiffOn_example32RawMap :
    ContDiffOn ℝ ∞ example32RawMap Example32Domain := by
  have heq : example32RawMap = fun u : E3 ↦
      coord3 0 u • basis5 0 + Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2) • basis5 1 +
        coord3 1 u • basis5 2 + coord3 0 u • basis5 3 + coord3 2 u • basis5 4 :=
    funext example32RawMap_eq_sum
  rw [heq]
  exact (((((coord3 0).contDiff.contDiffOn.smul contDiffOn_const).add
    (contDiffOn_sqrt_rad.smul contDiffOn_const)).add
    ((coord3 1).contDiff.contDiffOn.smul contDiffOn_const)).add
    ((coord3 0).contDiff.contDiffOn.smul contDiffOn_const)).add
    ((coord3 2).contDiff.contDiffOn.smul contDiffOn_const)

/-- Smooth immersion `(x₁, x₃, x₅) ↦ (x₁, √(x₃² + x₅²), x₃, x₁, x₅)` of `Example32Domain` into
`ℝ⁵₂` (`main.tex` line 181). -/
def example32Map : C^∞⟮𝓡 3, Example32Domain; 𝓡 5, E5⟯ :=
  ⟨fun p ↦ example32RawMap p.1,
    (contMDiffOn_iff_contDiffOn.mpr contDiffOn_example32RawMap).comp_contMDiff
      contMDiff_subtype_val fun p ↦ p.2⟩

@[simp, grind =] theorem example32Map_apply (p : Example32Domain) :
    example32Map p =
      WithLp.toLp 2 ![p.1 0, Real.sqrt ((p.1 1) ^ 2 + (p.1 2) ^ 2), p.1 1, p.1 0, p.1 2] := by
  rfl

private def sqrtRadFDeriv (p : Example32Domain) : E3 →L[ℝ] ℝ :=
  (p.1 1 / example32X2 p) • coord3 1 + (p.1 2 / example32X2 p) • coord3 2

private lemma hasFDerivAt_sqrt_rad (p : Example32Domain) :
    HasFDerivAt (fun u : E3 ↦ Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2)) (sqrtRadFDeriv p) p.1 := by
  have h1 := ((coord3 1).hasFDerivAt (x := p.1)).pow 2
  have h2 := ((coord3 2).hasFDerivAt (x := p.1)).pow 2
  refine ((h1.add h2).sqrt (example32_radicand_pos p).ne').congr_fderiv ?_
  ext v
  simp only [sqrtRadFDeriv, Pi.add_apply, add_apply, smul_apply, coord3_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, example32X2]
  ring

private def example32DFLinear (p : Example32Domain) : E3 →L[ℝ] E5 :=
  (coord3 0).smulRight (basis5 0) + (sqrtRadFDeriv p).smulRight (basis5 1) +
    (coord3 1).smulRight (basis5 2) + (coord3 0).smulRight (basis5 3) +
    (coord3 2).smulRight (basis5 4)

private lemma hasFDerivAt_example32RawMap (p : Example32Domain) :
    HasFDerivAt example32RawMap (example32DFLinear p) p.1 := by
  rw [funext example32RawMap_eq_sum]
  exact (((((coord3 0).hasFDerivAt.smul_const _).add
    ((hasFDerivAt_sqrt_rad p).smul_const _)).add
    ((coord3 1).hasFDerivAt.smul_const _)).add
    ((coord3 0).hasFDerivAt.smul_const _)).add
    ((coord3 2).hasFDerivAt.smul_const _)

private lemma mfderiv_example32Map_eq (p : Example32Domain) (v : TangentSpace (𝓡 3) p) :
    ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map p v) = example32DFLinear p (ofTang3 v) := by
  have hcomp : (example32Map : Example32Domain → E5) =
      example32RawMap ∘ (Subtype.val : Example32Domain → E3) := rfl
  change ofTang5 (mfderiv (𝓡 3) (𝓡 5) (example32Map : Example32Domain → E5) p v) = _
  rw [hcomp, TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  change ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32RawMap p.1 (ofTang3 v)) = _
  rw [mfderiv_eq_fderiv, (hasFDerivAt_example32RawMap p).fderiv]
  rfl

/-- `example32Map` is a `C^∞` immersion. -/
theorem isImmersion_example32Map :
    Manifold.IsImmersion (𝓡 3) (𝓡 5) ∞ example32Map := by
  refine example32Map.contMDiff.isImmersion_of_injective_mfderiv (by simp) fun p u v huv ↦ ?_
  have h : example32DFLinear p (ofTang3 u) = example32DFLinear p (ofTang3 v) := by
    rw [← mfderiv_example32Map_eq, ← mfderiv_example32Map_eq, huv]
  have h0 := congrArg (fun w : E5 ↦ w 0) h
  have h2 := congrArg (fun w : E5 ↦ w 2) h
  have h4 := congrArg (fun w : E5 ↦ w 4) h
  simp only [example32DFLinear, add_apply, ContinuousLinearMap.smulRight_apply, coord3_apply,
    PiLp.add_apply, PiLp.smul_apply, basis5_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 h2 h4
  refine tang3_ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h2
  · exact h4

private lemma contMDiff_open_section {V : Π p : Example32Domain, TangentSpace (𝓡 3) p}
    (hV : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun p ↦ ofTang3 (V p))) :
    CMDiff ∞ (T% V) := by
  intro p
  let e := trivializationAt E3 (TangentSpace (𝓡 3) : Example32Domain → Type _) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  rw [e.contMDiffAt_iff (IB := 𝓡 3) (e.mem_source.mpr hp)]
  refine ⟨contMDiffAt_id, (hV p).congr_of_eventuallyEq ?_⟩
  filter_upwards [e.open_baseSet.mem_nhds hp,
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓡 3) p] with q hq_mem hq
  have h1 := hq (e.continuousLinearMapAt ℝ q (V q))
  rw [e.symmL_continuousLinearMapAt hq_mem (V q)] at h1
  have hsymm_amb (z : E3) :
      ((trivializationAt E3 (TangentSpace (𝓡 3)) p.1).symmL ℝ q.1 z : E3) = z := by
    rw [TangentBundle.symmL_model_space]
    rfl
  have hclm := e.continuousLinearMapAt_apply_of_mem ℝ hq_mem (V q)
  change e.continuousLinearMapAt ℝ q (V q) = (e ⟨q, V q⟩).2 at hclm
  rw [← hclm]
  exact (hsymm_amb _).symm.trans (by simpa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    ofTang3] using h1.symm)

private lemma contMDiff_pullback_r5
    {s : Π p : Example32Domain, PullbackAmbientTangent (I := 𝓡 3) (J := 𝓡 5) example32Map p}
    (hs : ContMDiff (𝓡 3) (𝓡 5) ∞ (fun p ↦ (s p : E5))) :
    ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 5)) ∞
      (fun p ↦ TotalSpace.mk' E5
        (E := PullbackAmbientTangent (I := 𝓡 3) (J := 𝓡 5) example32Map) p (s p)) := by
  intro p
  let eN := trivializationAt E5 (TangentSpace (𝓡 5)) (example32Map p)
  have hp : p ∈ (eN.pullback example32Map).baseSet :=
    show example32Map p ∈ eN.baseSet from
      FiberBundle.mem_baseSet_trivializationAt E5 (TangentSpace (𝓡 5)) (example32Map p)
  rw [(eN.pullback example32Map).contMDiffAt_iff (IB := 𝓡 3)
    ((eN.pullback example32Map).mem_source.mpr hp)]
  refine ⟨contMDiffAt_id, (hs p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)⟩
  let v : TangentSpace (𝓡 5) (example32Map q) := s q
  change (eN ⟨example32Map q, v⟩).2 = v
  simp [eN]
  rfl

/-- Screen spanning vector field `X(p) = x₂ ∂_{x₅}` on `Example32Domain`, pushing forward to
`x₅ ∂₂ + x₂ ∂₅` (`main.tex` line 181). -/
def example32X (p : Example32Domain) : TangentSpace (𝓡 3) p :=
  example32X2 p • basis3 2

/-- Radical frame `{ξ₁, ξ₂}` on `Example32Domain`: `ξ₁ = ∂_{x₁}` (pushing forward to `∂₁ + ∂₄`)
and `ξ₂ = x₃ ∂_{x₃} + x₅ ∂_{x₅}` (pushing forward to `x₂ ∂₂ + x₃ ∂₃ + x₅ ∂₅`). -/
def example32Xi : Fin 2 → Π p : Example32Domain, TangentSpace (𝓡 3) p
  | 0, _ => basis3 0
  | 1, p => p.1 1 • basis3 1 + p.1 2 • basis3 2

/-- Null transversal frame `{N₁, N₂}` along `example32Map`:
`N₁ = (1/2)(-∂₁ + ∂₄)` and `N₂ = (1 / (2 x₃²))(-x₂ ∂₂ + x₃ ∂₃ - x₅ ∂₅)` (`main.tex` line 181). -/
def example32N : Fin 2 → Π p : Example32Domain, TangentSpace (𝓡 5) (example32Map p)
  | 0, _ => (1 / 2 : ℝ) • (-r5Partial 0 + r5Partial 3)
  | 1, p => (1 / (2 * (p.1 1) ^ 2)) •
      (-example32X2 p • r5Partial 1 + p.1 1 • r5Partial 2 - p.1 2 • r5Partial 4)

/-- Screen distribution `S(TM) = Span{X}` of Example 3.2. -/
def example32Screen (p : Example32Domain) : Submodule ℝ (TangentSpace (𝓡 3) p) :=
  ℝ ∙ example32X p

@[simp] private lemma ofTang3_example32X (p : Example32Domain) :
    ofTang3 (example32X p) = example32X2 p • basis3 2 := rfl

@[simp] private lemma ofTang3_example32Xi_zero (p : Example32Domain) :
    ofTang3 (example32Xi 0 p) = basis3 0 := rfl

@[simp] private lemma ofTang3_example32Xi_one (p : Example32Domain) :
    ofTang3 (example32Xi 1 p) = p.1 1 • basis3 1 + p.1 2 • basis3 2 := rfl

@[simp] private lemma ofTang5_example32N_zero (p : Example32Domain) :
    ofTang5 (example32N 0 p) = (1 / 2 : ℝ) • (-basis5 0 + basis5 3) := rfl

@[simp] private lemma ofTang5_example32N_one (p : Example32Domain) :
    ofTang5 (example32N 1 p) = (1 / (2 * (p.1 1) ^ 2)) •
      (-example32X2 p • basis5 1 + p.1 1 • basis5 2 - p.1 2 • basis5 4) := rfl

/-- Pushforward identity `df(X) = x₅ ∂₂ + x₂ ∂₅` (`main.tex` line 181). -/
theorem mfderiv_example32Map_example32X (p : Example32Domain) :
    mfderiv (𝓡 3) (𝓡 5) example32Map p (example32X p) =
      p.1 2 • r5Partial 1 + example32X2 p • r5Partial 4 := by
  have hx2 := example32X2_ne_zero p
  refine tang5_ext fun i ↦ ?_
  rw [mfderiv_example32Map_eq]
  fin_cases i <;>
    simp [example32DFLinear, sqrtRadFDeriv, mul_div_cancel₀ _ hx2]

/-- Pushforward identity `df(ξ₁) = ∂₁ + ∂₄` (`main.tex` line 181). -/
theorem mfderiv_example32Map_example32Xi_zero (p : Example32Domain) :
    mfderiv (𝓡 3) (𝓡 5) example32Map p (example32Xi 0 p) = r5Partial 0 + r5Partial 3 := by
  refine tang5_ext fun i ↦ ?_
  rw [mfderiv_example32Map_eq]
  fin_cases i <;> simp [example32DFLinear, sqrtRadFDeriv]

/-- Pushforward identity `df(ξ₂) = x₂ ∂₂ + x₃ ∂₃ + x₅ ∂₅` (`main.tex` line 181). -/
theorem mfderiv_example32Map_example32Xi_one (p : Example32Domain) :
    mfderiv (𝓡 3) (𝓡 5) example32Map p (example32Xi 1 p) =
      example32X2 p • r5Partial 1 + p.1 1 • r5Partial 2 + p.1 2 • r5Partial 4 := by
  have hx2 := example32X2_ne_zero p
  have hrad : p.1 1 / example32X2 p * p.1 1 + p.1 2 / example32X2 p * p.1 2 = example32X2 p := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← example32X2_sq,
      sq, mul_div_cancel_right₀ _ hx2]
  refine tang5_ext fun i ↦ ?_
  rw [mfderiv_example32Map_eq]
  fin_cases i <;> simp [example32DFLinear, sqrtRadFDeriv, hrad]

private lemma contMDiff_coord_open (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : Example32Domain ↦ p.1 i) :=
  (contMDiff_iff_contDiff.mpr (coord3 i).contDiff).comp contMDiff_subtype_val

private lemma contMDiff_example32X2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ example32X2 :=
  (contMDiffOn_iff_contDiffOn.mpr contDiffOn_sqrt_rad).comp_contMDiff contMDiff_subtype_val
    fun p ↦ p.2

private lemma contMDiff_inv_two_x3_sq :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : Example32Domain ↦ 1 / (2 * (p.1 1) ^ 2)) := by
  have hcd : ContDiffOn ℝ ∞ (fun u : E3 ↦ 1 / (2 * (coord3 1 u) ^ 2)) Example32Domain :=
    contDiffOn_const.div (contDiffOn_const.mul ((coord3 1).contDiff.pow 2).contDiffOn)
      fun u hu ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hu.1.ne')
  exact (contMDiffOn_iff_contDiffOn.mpr hcd).comp_contMDiff contMDiff_subtype_val fun p ↦ p.2

private lemma contMDiff_neg_inv_two_x3_sq :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : Example32Domain ↦ -1 / (2 * (p.1 1) ^ 2)) := by
  have hcd : ContDiffOn ℝ ∞ (fun u : E3 ↦ -1 / (2 * (coord3 1 u) ^ 2)) Example32Domain :=
    contDiffOn_const.div (contDiffOn_const.mul ((coord3 1).contDiff.pow 2).contDiffOn)
      fun u hu ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hu.1.ne')
  exact (contMDiffOn_iff_contDiffOn.mpr hcd).comp_contMDiff contMDiff_subtype_val fun p ↦ p.2

/-- Smoothness (`C^∞`) of `example32X`. -/
theorem contMDiff_example32X : CMDiff ∞ (T% example32X) :=
  contMDiff_open_section (contMDiff_example32X2.smul contMDiff_const)

/-- Smoothness (`C^∞`) of `example32Xi i`. -/
theorem contMDiff_example32Xi (i : Fin 2) : CMDiff ∞ (T% (example32Xi i)) := by
  fin_cases i
  · exact contMDiff_open_section (V := example32Xi 0) contMDiff_const
  · exact contMDiff_open_section (V := example32Xi 1)
      (((contMDiff_coord_open 1).smul contMDiff_const).add
        ((contMDiff_coord_open 2).smul contMDiff_const))

/-- Smoothness (`C^∞`) of the null transversal sections `example32N i` in the pullback bundle. -/
theorem contMDiff_example32N (i : Fin 2) :
    ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 5)) ∞
      (fun p ↦ TotalSpace.mk' E5
        (E := PullbackAmbientTangent (I := 𝓡 3) (J := 𝓡 5) example32Map) p (example32N i p)) := by
  fin_cases i
  · exact contMDiff_pullback_r5 (s := example32N 0)
      (contMDiff_const (c := (1 / 2 : ℝ) • (-basis5 0 + basis5 3)))
  · refine contMDiff_pullback_r5 (s := example32N 1) (contMDiff_inv_two_x3_sq.smul ?_)
    exact (((contMDiff_example32X2.neg).smul contMDiff_const).add
      ((contMDiff_coord_open 1).smul contMDiff_const)).sub
      ((contMDiff_coord_open 2).smul contMDiff_const)

private lemma example32_decomp (p : Example32Domain) (v : TangentSpace (𝓡 3) p) :
    v = ofTang3 v 0 • example32Xi 0 p +
      (ofTang3 v 1 / p.1 1) • example32Xi 1 p +
      ((ofTang3 v 2 - (ofTang3 v 1 / p.1 1) * p.1 2) / example32X2 p) • example32X p := by
  have hx3 : p.1 1 ≠ 0 := (example32_x3_pos p).ne'
  have hx2 : example32X2 p ≠ 0 := example32X2_ne_zero p
  refine tang3_ext fun i ↦ ?_
  fin_cases i
  · simp
  · simp [div_mul_cancel₀ _ hx3]
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
    simp only [Fin.isValue, ofTang3_add, ofTang3_smul, ofTang3_example32Xi_zero,
      ofTang3_example32Xi_one, ofTang3_example32X, PiLp.add_apply, PiLp.smul_apply,
      basis3_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [div_mul_cancel₀ _ hx2]
    ring

private lemma inducedMetric_example32_X_X (p : Example32Domain) :
    inducedMetricCLM semiEuclideanR5_2 example32Map p (example32X p) (example32X p) =
      (p.1 1) ^ 2 := by
  rw [inducedMetricCLM_apply, mfderiv_example32Map_example32X, semiEuclideanR5_2_apply]
  change semiEuclideanR5_2CLM (ofTang5 (p.1 2 • r5Partial 1 + example32X2 p • r5Partial 4))
    (ofTang5 (p.1 2 • r5Partial 1 + example32X2 p • r5Partial 4)) = (p.1 1) ^ 2
  rw [semiEuclideanR5_2CLM_apply]
  simp only [ofTang5_add, ofTang5_smul, ofTang5_r5Partial, PiLp.add_apply, PiLp.smul_apply,
    basis5_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  have hsq := example32X2_sq p
  nlinarith

private lemma example32Xi_mem_radical (i : Fin 2) (p : Example32Domain) :
    example32Xi i p ∈ radicalSubspace semiEuclideanR5_2 example32Map p := by
  rw [mem_radicalSubspace_iff]
  intro v
  rw [inducedMetricCLM_apply, semiEuclideanR5_2_apply]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [mfderiv_example32Map_example32Xi_zero]
    change semiEuclideanR5_2CLM (ofTang5 (r5Partial 0 + r5Partial 3))
      (ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map p v)) = 0
    rw [mfderiv_example32Map_eq, semiEuclideanR5_2CLM_apply]
    simp [example32DFLinear, sqrtRadFDeriv]
  · simp only [Fin.mk_one]
    rw [mfderiv_example32Map_example32Xi_one]
    change semiEuclideanR5_2CLM
      (ofTang5 (example32X2 p • r5Partial 1 + p.1 1 • r5Partial 2 + p.1 2 • r5Partial 4))
      (ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map p v)) = 0
    rw [mfderiv_example32Map_eq, semiEuclideanR5_2CLM_apply]
    have hx2 := example32X2_ne_zero p
    simp only [ofTang5_add, ofTang5_smul, ofTang5_r5Partial, example32DFLinear, sqrtRadFDeriv,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coord3_apply, PiLp.add_apply,
      PiLp.smul_apply, basis5_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
    field_simp [hx2]
    ring

/-- `{ξ₁(p), ξ₂(p)}` spans the `2`-dimensional radical subspace `Rad T_p M` in Example 3.2. -/
theorem span_example32Xi (p : Example32Domain) :
    Submodule.span ℝ (Set.range (example32Xi · p)) =
      radicalSubspace semiEuclideanR5_2 example32Map p := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ example32Xi_mem_radical i p) ?_
  intro v hv
  have hv_pair := (mem_radicalSubspace_iff semiEuclideanR5_2 example32Map p v).mp hv (example32X p)
  rw [example32_decomp p v] at hv_pair ⊢
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (example32Xi_mem_radical 0 p),
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (example32Xi_mem_radical 1 p),
    inducedMetric_example32_X_X, mul_zero, add_zero, zero_add] at hv_pair
  have hc0 : (ofTang3 v 2 - (ofTang3 v 1 / p.1 1) * p.1 2) / example32X2 p = 0 :=
    (mul_eq_zero.mp hv_pair).resolve_right (pow_ne_zero 2 (example32_x3_pos p).ne')
  rw [hc0, zero_smul, add_zero]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Direct-sum decomposition `T_p M = Rad T_p M ⊕ S(T_p M)` in Example 3.2. -/
theorem isCompl_example32Screen (p : Example32Domain) :
    IsCompl (radicalSubspace semiEuclideanR5_2 example32Map p) (example32Screen p) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro v ⟨hv_rad, hv_scr⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_scr
    have h0 := (mem_radicalSubspace_iff semiEuclideanR5_2 example32Map p _).mp hv_rad
      (example32X p)
    rw [map_smul, smul_apply, smul_eq_mul, inducedMetric_example32_X_X] at h0
    rw [(mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (example32_x3_pos p).ne'), zero_smul]
    exact Submodule.zero_mem ⊥
  · rw [eq_top_iff]
    intro v _
    rw [example32_decomp p v]
    exact Submodule.add_mem_sup
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (example32Xi_mem_radical 0 p))
        (Submodule.smul_mem _ _ (example32Xi_mem_radical 1 p)))
      (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)

/-- Bundled coisotropic `2`-null rigging `(M, g, S(TM), {ξ₁, ξ₂, N₁, N₂})` of **Example 3.2**
(`main.tex`, lines 179–183). -/
@[expose] def example32Rigging :
    CoisotropicNullRigging (I := 𝓡 3) (M := Example32Domain) (J := 𝓡 5) (N := E5)
      semiEuclideanR5_2 2 where
  hr := by decide
  hr_lt := by simp [finrank_euclideanSpace]
  hdim := by simp [finrank_euclideanSpace]
  f := example32Map
  isImmersion := isImmersion_example32Map
  screen := example32Screen
  ξ := example32Xi
  contMDiff_ξ := contMDiff_example32Xi
  N := example32N
  contMDiff_N := contMDiff_example32N
  span_ξ := span_example32Xi
  isCompl_screen := isCompl_example32Screen
  metric_ξ_N i j p := by
    have hx3 : p.1 1 ≠ 0 := (example32_x3_pos p).ne'
    have hsq := example32X2_sq p
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq]
    · rw [mfderiv_example32Map_example32Xi_zero, semiEuclideanR5_2_apply]
      change semiEuclideanR5_2CLM (ofTang5 _) (ofTang5 _) = 1
      rw [semiEuclideanR5_2CLM_apply]; simp; norm_num
    · rw [mfderiv_example32Map_example32Xi_zero, semiEuclideanR5_2_apply]
      change semiEuclideanR5_2CLM (ofTang5 _) (ofTang5 _) = 0
      rw [semiEuclideanR5_2CLM_apply]; simp
    · rw [mfderiv_example32Map_example32Xi_one, semiEuclideanR5_2_apply]
      change semiEuclideanR5_2CLM (ofTang5 _) (ofTang5 _) = 0
      rw [semiEuclideanR5_2CLM_apply]; simp
    · rw [mfderiv_example32Map_example32Xi_one, semiEuclideanR5_2_apply]
      change semiEuclideanR5_2CLM (ofTang5 _) (ofTang5 _) = 1
      rw [semiEuclideanR5_2CLM_apply]
      simp only [ofTang5_add, ofTang5_sub, ofTang5_smul, ofTang5_r5Partial,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, basis5_apply, ↓reduceIte, Fin.isValue,
        Fin.reduceEq, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      field_simp [hx3]
      nlinarith
  metric_N_N i j p := by
    have hx3 : p.1 1 ≠ 0 := (example32_x3_pos p).ne'
    have hsq := example32X2_sq p
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, semiEuclideanR5_2_apply]
    · change semiEuclideanR5_2CLM (ofTang5 (example32N 0 p)) (ofTang5 (example32N 0 p)) = 0
      rw [semiEuclideanR5_2CLM_apply]; simp
    · change semiEuclideanR5_2CLM (ofTang5 (example32N 0 p)) (ofTang5 (example32N 1 p)) = 0
      rw [semiEuclideanR5_2CLM_apply]; simp
    · change semiEuclideanR5_2CLM (ofTang5 (example32N 1 p)) (ofTang5 (example32N 0 p)) = 0
      rw [semiEuclideanR5_2CLM_apply]; simp
    · change semiEuclideanR5_2CLM (ofTang5 (example32N 1 p)) (ofTang5 (example32N 1 p)) = 0
      rw [semiEuclideanR5_2CLM_apply]
      simp only [ofTang5_example32N_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        basis5_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add, sub_zero]
      field_simp [hx3]
      nlinarith
  ortho_screen_N i p u hu := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, mfderiv_example32Map_example32X,
      semiEuclideanR5_2_apply]
    suffices h0 :
        semiEuclideanR5_2CLM (ofTang5 (p.1 2 • r5Partial 1 + example32X2 p • r5Partial 4))
          (ofTang5 (example32N i p)) = 0 by
      change c * semiEuclideanR5_2CLM
        (ofTang5 (p.1 2 • r5Partial 1 + example32X2 p • r5Partial 4))
        (ofTang5 (example32N i p)) = 0
      rw [h0, mul_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, semiEuclideanR5_2CLM_apply]
    · simp
    · simp only [ofTang5_add, ofTang5_smul, ofTang5_r5Partial, ofTang5_example32N_one,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, basis5_apply, ↓reduceIte, Fin.isValue,
        Fin.reduceEq, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero]
      ring

/-! ### 4. Gauss–Weingarten Computations and Screen Conformality of Example 3.2 -/

/-- Pullback-bundle view of the pushforward of a tangent vector field along `example32Map`. -/
@[expose] def example32Push (V : Π p : Example32Domain, TangentSpace (𝓡 3) p)
    (p : Example32Domain) : PullbackAmbientTangent (I := 𝓡 3) (J := 𝓡 5) example32Rigging.f p :=
  mfderiv (𝓡 3) (𝓡 5) example32Map p (V p)

private lemma example32_covBar_eq_fderiv
    {G : E3 → E5}
    {s : Π p : Example32Domain, PullbackAmbientTangent (I := 𝓡 3) (J := 𝓡 5) example32Rigging.f p}
    {p : Example32Domain} (hG : DifferentiableAt ℝ G p.1) (hs : ∀ q, (s q : E5) = G q.1)
    (u : TangentSpace (𝓡 3) p) :
    ((example32Rigging.covBar s p u : TangentSpace (𝓡 5) (example32Map p)) : E5) =
      fderiv ℝ G p.1 (ofTang3 u) := by
  have hfun : (fun q : Example32Domain ↦ (s q : E5)) =
      G ∘ (Subtype.val : Example32Domain → E3) := funext hs
  rw [CoisotropicNullRigging.covBar_def]
  exact (pullback_leviCivitaConnection_semiEuclideanR5_2_apply example32Rigging.f s p u).trans <|
    by
      rw [hfun,
        TauCeti.mvfderiv_comp_apply_of_differentiableAt hG
          ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero p) u,
        TauCeti.Manifold.mvfderiv_subtype_val_apply]
      rfl

private def rawPushX (u : E3) : E5 :=
  u 2 • basis5 1 + Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2) • basis5 4

private def rawPushXi1 (u : E3) : E5 :=
  Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2) • basis5 1 + u 1 • basis5 2 + u 2 • basis5 4

private lemma hasFDerivAt_rawPushX (p : Example32Domain) :
    HasFDerivAt rawPushX
      ((coord3 2).smulRight (basis5 1) + (sqrtRadFDeriv p).smulRight (basis5 4)) p.1 :=
  ((coord3 2).hasFDerivAt.smul_const _).add ((hasFDerivAt_sqrt_rad p).smul_const _)

private lemma hasFDerivAt_rawPushXi1 (p : Example32Domain) :
    HasFDerivAt rawPushXi1
      ((sqrtRadFDeriv p).smulRight (basis5 1) +
        (coord3 1).smulRight (basis5 2) + (coord3 2).smulRight (basis5 4)) p.1 :=
  (((hasFDerivAt_sqrt_rad p).smul_const _).add ((coord3 1).hasFDerivAt.smul_const _)).add
    ((coord3 2).hasFDerivAt.smul_const _)

private lemma covBar_pushX_apply (p : Example32Domain) (u : TangentSpace (𝓡 3) p) :
    ofTang5 (example32Rigging.covBar (example32Push example32X) p u :
      TangentSpace (𝓡 5) (example32Map p)) =
      ofTang3 u 2 • basis5 1 +
        (p.1 1 / example32X2 p * ofTang3 u 1 + p.1 2 / example32X2 p * ofTang3 u 2) •
          basis5 4 := by
  change ((example32Rigging.covBar (example32Push example32X) p u :
    TangentSpace (𝓡 5) (example32Map p)) : E5) = _
  rw [example32_covBar_eq_fderiv (hasFDerivAt_rawPushX p).differentiableAt
    (fun q ↦ by
      change ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map q (example32X q)) = rawPushX q.1
      rw [mfderiv_example32Map_example32X]; rfl) u,
    (hasFDerivAt_rawPushX p).fderiv]
  simp [sqrtRadFDeriv, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl

private lemma covBar_pushXi0_apply (p : Example32Domain) (u : TangentSpace (𝓡 3) p) :
    (example32Rigging.covBar (example32Push (example32Xi 0)) p u :
      TangentSpace (𝓡 5) (example32Map p)) = 0 := by
  have h := example32_covBar_eq_fderiv (s := example32Push (example32Xi 0))
    (G := Function.const E3 (basis5 0 + basis5 3)) (differentiableAt_const _)
    (fun q ↦ by
      change ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map q (example32Xi 0 q)) = basis5 0 + basis5 3
      rw [mfderiv_example32Map_example32Xi_zero]; rfl) u
  rw [fderiv_const, Pi.zero_apply, zero_apply] at h
  exact tang5_ext fun i ↦ congrArg (fun w : E5 ↦ w i) h

private lemma covBar_pushXi1_apply (p : Example32Domain) (u : TangentSpace (𝓡 3) p) :
    ofTang5 (example32Rigging.covBar (example32Push (example32Xi 1)) p u :
      TangentSpace (𝓡 5) (example32Map p)) =
      (p.1 1 / example32X2 p * ofTang3 u 1 + p.1 2 / example32X2 p * ofTang3 u 2) • basis5 1 +
        ofTang3 u 1 • basis5 2 + ofTang3 u 2 • basis5 4 := by
  change ((example32Rigging.covBar (example32Push (example32Xi 1)) p u :
    TangentSpace (𝓡 5) (example32Map p)) : E5) = _
  rw [example32_covBar_eq_fderiv (hasFDerivAt_rawPushXi1 p).differentiableAt
    (fun q ↦ by
      change ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map q (example32Xi 1 q)) = rawPushXi1 q.1
      rw [mfderiv_example32Map_example32Xi_one]; rfl) u,
    (hasFDerivAt_rawPushXi1 p).fderiv]
  simp [sqrtRadFDeriv, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl

/-- Ambient covariant derivative `∇̄_{ξ₁} X = 0` in Example 3.2 (`main.tex` line 181). -/
theorem example32_covBar_ξ1_X (p : Example32Domain) :
    example32Rigging.covBar (example32Push example32X) p (example32Xi 0 p) =
      (0 : TangentSpace (𝓡 5) (example32Map p)) := by
  have h := covBar_pushX_apply p (example32Xi 0 p)
  refine tang5_ext (y := example32Map p) fun i ↦ ?_
  exact (congrArg (fun z : E5 ↦ z i) h).trans (by simp)

/-- Ambient covariant derivative `∇̄_{ξ₂} X = X` in Example 3.2 (`main.tex` line 181). -/
theorem example32_covBar_ξ2_X (p : Example32Domain) :
    example32Rigging.covBar (example32Push example32X) p (example32Xi 1 p) =
      mfderiv (𝓡 3) (𝓡 5) example32Map p (example32X p) := by
  have hx2 := example32X2_ne_zero p
  have hrad : p.1 1 / example32X2 p * p.1 1 + p.1 2 / example32X2 p * p.1 2 = example32X2 p := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← example32X2_sq,
      sq, mul_div_cancel_right₀ _ hx2]
  have h := covBar_pushX_apply p (example32Xi 1 p)
  refine tang5_ext (y := example32Map p) fun i ↦ ?_
  exact (congrArg (fun z : E5 ↦ z i) h).trans <| by
    rw [mfderiv_example32Map_example32X]; simp [hrad]

/-- Ambient covariant derivative `∇̄_{ξ₁} ξ₂ = 0` in Example 3.2 (`main.tex` line 181). -/
theorem example32_covBar_ξ1_ξ2 (p : Example32Domain) :
    example32Rigging.covBar (example32Push (example32Xi 1)) p (example32Xi 0 p) =
      (0 : TangentSpace (𝓡 5) (example32Map p)) := by
  have h := covBar_pushXi1_apply p (example32Xi 0 p)
  refine tang5_ext (y := example32Map p) fun i ↦ ?_
  exact (congrArg (fun z : E5 ↦ z i) h).trans (by simp)

/-- Ambient covariant derivative `∇̄_X X = x₂ ∂₂ + x₅ ∂₅` in Example 3.2 (`main.tex` line 181). -/
theorem example32_covBar_X_X (p : Example32Domain) :
    example32Rigging.covBar (example32Push example32X) p (example32X p) =
      (example32X2 p • r5Partial 1 + p.1 2 • r5Partial 4 :
        TangentSpace (𝓡 5) (example32Map p)) := by
  have hx2 := example32X2_ne_zero p
  have h := covBar_pushX_apply p (example32X p)
  refine tang5_ext (y := example32Map p) fun i ↦ ?_
  exact (congrArg (fun z : E5 ↦ z i) h).trans (by simp [div_mul_cancel₀ _ hx2])

/-- Identical vanishing `h^l_1 = 0` of the first null second fundamental form in Example 3.2
(`main.tex` line 181). -/
@[simp, grind =] theorem example32_nullSecondFundForm_zero (p : Example32Domain)
    (u v : TangentSpace (𝓡 3) p) :
    example32Rigging.nullSecondFundForm 0 p u v = 0 := by
  let w : TangentSpace (𝓡 5) (example32Map p) :=
    example32Rigging.covBar (example32Push (example32Xi 0)) p u
  have hw : w = 0 := covBar_pushXi0_apply p u
  rw [CoisotropicNullRigging.nullSecondFundForm_def]
  change -semiEuclideanR5_2 (example32Map p) (mfderiv (𝓡 3) (𝓡 5) example32Map p v) w = 0
  rw [hw, map_zero, neg_zero]

/-- Identical vanishing `h^*_1 = 0` of the first screen second fundamental form in Example 3.2
(`main.tex` lines 181–182). -/
@[simp, grind =] theorem example32_screenSecondFundForm_zero (p : Example32Domain)
    (u v : TangentSpace (𝓡 3) p) :
    example32Rigging.screenSecondFundForm 0 p u v = 0 := by
  let w : TangentSpace (𝓡 5) (example32Rigging.f p) :=
    example32Rigging.covBar (example32Rigging.N 0) p u
  have hw : w = 0 := by
    have h := example32_covBar_eq_fderiv (s := example32Rigging.N 0)
      (G := Function.const E3 ((1 / 2 : ℝ) • (-basis5 0 + basis5 3)))
      (differentiableAt_const _) (fun _ ↦ rfl) u
    rw [fderiv_const, Pi.zero_apply, zero_apply] at h
    exact tang5_ext fun i ↦ congrArg (fun z : E5 ↦ z i) h
  rw [CoisotropicNullRigging.screenSecondFundForm_def, CoisotropicNullRigging.nullShapeOp_def]
  change inducedMetricCLM semiEuclideanR5_2 example32Map p
    (-example32Rigging.tangentialProj p w) v = 0
  rw [hw, map_zero, neg_zero, map_zero, zero_apply]

/-- Complete formula `h^l_2(u, v) = -g(u, v)` for the second null second fundamental form in
Example 3.2. -/
theorem example32_nullSecondFundForm_one_eq (p : Example32Domain) (u v : TangentSpace (𝓡 3) p) :
    example32Rigging.nullSecondFundForm 1 p u v =
      -inducedMetricCLM semiEuclideanR5_2 example32Map p u v := by
  rw [CoisotropicNullRigging.nullSecondFundForm_def, inducedMetricCLM_apply]
  change -semiEuclideanR5_2CLM (ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map p v))
      (ofTang5 (example32Rigging.covBar (example32Push (example32Xi 1)) p u :
        TangentSpace (𝓡 5) (example32Map p))) =
    -semiEuclideanR5_2CLM (ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map p u))
      (ofTang5 (mfderiv (𝓡 3) (𝓡 5) example32Map p v))
  rw [covBar_pushXi1_apply, mfderiv_example32Map_eq p v, mfderiv_example32Map_eq p u,
    semiEuclideanR5_2CLM_apply, semiEuclideanR5_2CLM_apply]
  simp only [example32DFLinear, sqrtRadFDeriv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coord3_apply, PiLp.add_apply, PiLp.smul_apply,
    basis5_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  ring

/-- `h^l_2(ξ₁, X) = 0` in Example 3.2. -/
@[simp, grind =] theorem example32_nullSecondFundForm_one_ξ1_X (p : Example32Domain) :
    example32Rigging.nullSecondFundForm 1 p (example32Xi 0 p) (example32X p) = 0 := by
  rw [example32_nullSecondFundForm_one_eq,
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (example32Xi_mem_radical 0 p), neg_zero]

/-- `h^l_2(ξ₂, X) = 0` in Example 3.2 (`main.tex` line 181). -/
@[simp, grind =] theorem example32_nullSecondFundForm_one_ξ2_X (p : Example32Domain) :
    example32Rigging.nullSecondFundForm 1 p (example32Xi 1 p) (example32X p) = 0 := by
  rw [example32_nullSecondFundForm_one_eq,
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (example32Xi_mem_radical 1 p), neg_zero]

/-- `h^l_2(X, X) = -x₃²` (`-(p.1 1)²`) in Example 3.2 (`main.tex` line 181). -/
@[simp, grind =] theorem example32_nullSecondFundForm_one_X_X (p : Example32Domain) :
    example32Rigging.nullSecondFundForm 1 p (example32X p) (example32X p) = -(p.1 1) ^ 2 := by
  rw [example32_nullSecondFundForm_one_eq, inducedMetric_example32_X_X]

/-- Induced covariant derivative `∇_X X = (1 / 2) ξ₂` in Example 3.2 (`main.tex` line 181). -/
theorem example32_inducedConnection_X_X (p : Example32Domain) :
    example32Rigging.inducedConnection example32X p (example32X p) =
      (1 / 2 : ℝ) • example32Xi 1 p := by
  apply isImmersion_example32Map.mfderiv_injective (by simp) p
  have hg : (example32Rigging.covBar (example32Push example32X) p (example32X p) :
      TangentSpace (𝓡 5) (example32Map p)) =
      mfderiv (𝓡 3) (𝓡 5) example32Map p
        (example32Rigging.inducedConnection example32X p (example32X p)) +
      ∑ i : Fin 2, example32Rigging.nullSecondFundForm i p (example32X p) (example32X p) •
        example32N i p :=
    example32Rigging.gauss_eq ((contMDiff_example32X p).mdifferentiableAt (by simp)) (example32X p)
  rw [Fin.sum_univ_two, example32_nullSecondFundForm_zero, zero_smul, zero_add,
    example32_nullSecondFundForm_one_X_X, example32_covBar_X_X] at hg
  have hRHS : mfderiv (𝓡 3) (𝓡 5) example32Map p ((1 / 2 : ℝ) • example32Xi 1 p) +
      (-(p.1 1) ^ 2) • example32N 1 p =
      example32X2 p • r5Partial 1 + p.1 2 • r5Partial 4 := by
    have hx3 : p.1 1 ≠ 0 := (example32_x3_pos p).ne'
    rw [map_smul, mfderiv_example32Map_example32Xi_one]
    refine tang5_ext fun i ↦ ?_
    simp only [ofTang5_add, ofTang5_smul, ofTang5_r5Partial, ofTang5_example32N_one,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, basis5_apply, Fin.isValue, smul_eq_mul]
    field_simp [hx3]
    ring
  exact add_right_cancel (hg.symm.trans hRHS.symm)

private lemma example32_screenSecondFundForm_X_eq_metric (i : Fin 2) (p : Example32Domain)
    (u : TangentSpace (𝓡 3) p) {w : TangentSpace (𝓡 5) (example32Map p)}
    (hw : example32Rigging.covBar (example32Push example32X) p u = w) :
    example32Rigging.screenSecondFundForm i p u (example32X p) =
      semiEuclideanR5_2 (example32Map p) w (example32N i p) := by
  have hX : MDiffAt (T% example32X) p := (contMDiff_example32X p).mdifferentiableAt (by simp)
  rw [← example32Rigging.oneFormTheta_inducedConnection_of_mem_screen i hX
      (Filter.Eventually.of_forall fun q ↦ Submodule.mem_span_singleton_self (example32X q)) u,
    CoisotropicNullRigging.oneFormTheta_apply]
  have hg : w = mfderiv (𝓡 3) (𝓡 5) example32Rigging.f p
        (example32Rigging.inducedConnection example32X p u) +
      ∑ j : Fin 2, example32Rigging.nullSecondFundForm j p u (example32X p) •
        example32Rigging.N j p :=
    hw.symm.trans (example32Rigging.gauss_eq hX u)
  change semiEuclideanR5_2 (example32Rigging.f p) _ (example32Rigging.N i p) =
    semiEuclideanR5_2 (example32Rigging.f p) w (example32Rigging.N i p)
  rw [hg]
  simp only [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply,
    example32Rigging.metric_N_N, smul_zero, Finset.sum_const_zero, add_zero]

/-- `h^*_2(ξ₁, X) = 0` in Example 3.2 (`main.tex` line 181). -/
@[simp, grind =] theorem example32_screenSecondFundForm_one_ξ1_X (p : Example32Domain) :
    example32Rigging.screenSecondFundForm 1 p (example32Xi 0 p) (example32X p) = 0 := by
  rw [example32_screenSecondFundForm_X_eq_metric 1 p _ (example32_covBar_ξ1_X p),
    map_zero, zero_apply]

/-- `h^*_2(ξ₂, X) = 0` in Example 3.2 (`main.tex` line 181). -/
@[simp, grind =] theorem example32_screenSecondFundForm_one_ξ2_X (p : Example32Domain) :
    example32Rigging.screenSecondFundForm 1 p (example32Xi 1 p) (example32X p) = 0 := by
  rw [example32_screenSecondFundForm_X_eq_metric 1 p _ (example32_covBar_ξ2_X p)]
  exact example32Rigging.ortho_screen_N 1 p (example32X p)
    (Submodule.mem_span_singleton_self (example32X p))

/-- `h^*_2(X, X) = 1 / 2` in Example 3.2 (`main.tex` lines 181–182). -/
@[simp, grind =] theorem example32_screenSecondFundForm_one_X_X (p : Example32Domain) :
    example32Rigging.screenSecondFundForm 1 p (example32X p) (example32X p) = 1 / 2 := by
  have hx3 : p.1 1 ≠ 0 := (example32_x3_pos p).ne'
  have hsq := example32X2_sq p
  rw [example32_screenSecondFundForm_X_eq_metric 1 p _ (example32_covBar_X_X p),
    semiEuclideanR5_2_apply]
  change semiEuclideanR5_2CLM (ofTang5 (example32X2 p • r5Partial 1 + p.1 2 • r5Partial 4))
    (ofTang5 (example32N 1 p)) = 1 / 2
  rw [semiEuclideanR5_2CLM_apply]
  simp only [ofTang5_add, ofTang5_smul, ofTang5_r5Partial, ofTang5_example32N_one,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, basis5_apply,
    ↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add, sub_zero]
  field_simp [hx3]
  nlinarith

/-- **Example 3.2 main theorem** (`main.tex` line 182): for **every** smooth function
`φ₁ : Example32Domain → ℝ`, `example32Rigging` is screen locally conformal with conformal factors
`![φ₁, fun p ↦ -1 / (2 * (p.1 1) ^ 2)]`. -/
theorem isScreenLocallyConformalWith_example32 {φ₁ : Example32Domain → ℝ}
    (hφ₁ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ₁) :
    example32Rigging.IsScreenLocallyConformalWith
      ![φ₁, fun p ↦ -1 / (2 * (p.1 1) ^ 2)] := by
  refine ⟨fun i ↦ ?_, fun i p u v ↦ ?_⟩
  · fin_cases i
    · exact hφ₁
    · exact contMDiff_neg_inv_two_x3_sq
  · rw [example32Rigging.screenSecondFundForm_screenProj_right]
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hx3 : p.1 1 ≠ 0 := (example32_x3_pos p).ne'
      have hX_case (w : TangentSpace (𝓡 3) p) :
          example32Rigging.screenSecondFundForm 1 p w (example32X p) =
            -1 / (2 * (p.1 1) ^ 2) *
              example32Rigging.nullSecondFundForm 1 p w (example32X p) := by
        rw [example32_decomp p w]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          example32_screenSecondFundForm_one_ξ1_X, example32_screenSecondFundForm_one_ξ2_X,
          example32_screenSecondFundForm_one_X_X,
          example32_nullSecondFundForm_one_ξ1_X, example32_nullSecondFundForm_one_ξ2_X,
          example32_nullSecondFundForm_one_X_X]
        field_simp [hx3]
        ring
      have hξ_right (j : Fin 2) :
          example32Rigging.screenSecondFundForm 1 p u (example32Xi j p) = 0 ∧
            example32Rigging.nullSecondFundForm 1 p u (example32Xi j p) = 0 :=
        ⟨example32Rigging.screenSecondFundForm_ξ_right 1 j p u, by
          rw [example32_nullSecondFundForm_one_eq,
            inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right u (example32Xi_mem_radical j p),
            neg_zero]⟩
      rw [example32_decomp p v]
      simp only [map_add, map_smul, smul_eq_mul, (hξ_right 0).1, (hξ_right 0).2,
        (hξ_right 1).1, (hξ_right 1).2, hX_case u]
      ring

/-- `example32Rigging` is a screen locally conformal coisotropic `2`-null submanifold of
`ℝ⁵₂`. -/
theorem isScreenLocallyConformal_example32 :
    example32Rigging.IsScreenLocallyConformal :=
  (isScreenLocallyConformalWith_example32 (φ₁ := fun _ ↦ 0) contMDiff_const)
    |>.isScreenLocallyConformal

/-- By Duggal–Sahin's Theorem 5.2.3 (`IsScreenLocallyConformal.isInvolutiveDistribution_screen`),
the screen distribution `example32Screen` of Example 3.2 is involutive. -/
theorem isInvolutiveDistribution_example32Screen :
    TauCeti.IsInvolutiveDistribution (𝓡 3) example32Screen :=
  isScreenLocallyConformal_example32.isInvolutiveDistribution_screen

end SemiEuclideanR5_2

end Papers.arxiv_1911_02956

end
