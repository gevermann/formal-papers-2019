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

public import Papers.arxiv_1911_02956.GaussWeingarten
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Involutive
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Screen Integrability and Gauss–Codazzi Curvature of Coisotropic Null Submanifolds

Formalizes in Lean with standard axioms the Frobenius/Weingarten screen integrability criteria
(equivalence between involutivity of `S(TM)`, existence of local integral manifolds, symmetry of the
screen second fundamental forms `h^*_i`, and `g`-self-adjointness of the null shape operators
`A_{N_i}` on `S(TM)`) together with the ambient and screen Gauss–Codazzi curvature equations and
their Codazzi scalar contractions for any coisotropic `r`-null rigging `CoisotropicNullRigging`.

## Main declarations

- `CoisotropicNullRigging.oneFormTheta_mlieBracket_of_mem_screen`,
  `CoisotropicNullRigging.isInvolutiveDistribution_screen_iff_screenSecondFundForm_symm`,
  `CoisotropicNullRigging.isInvolutiveDistribution_screen_iff_nullShapeOp_symm`,
  `CoisotropicNullRigging.forall_exists_integralManifold_screen_iff`
- `Papers.arxiv_1911_02956.CoisotropicNullRigging.covDerivNullSecondFundForm`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.covDerivScreenSecondFundForm`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.gauss_codazzi_ambient_operator`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.gauss_codazzi_screen_operator`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.gauss_codazzi_ambient`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.curvatureTensor_inducedConnection_eq`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.gauss_codazzi_screen`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.metric_ambient_curvatureTensor_ξ_eq`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.metric_ambient_curvatureTensor_N_screenProj_eq`

## Source correspondence

- `main.tex`, Section 2, lines 104–113: screen integrability and Gauss–Codazzi curvature equations
  (2.8)–(2.9) and their Codazzi scalar contractions used in Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956.CoisotropicNullRigging

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

section IntegrabilityAndCurvature

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentMNC (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x
local instance instIsNormableSpaceTangentNNC (y : N) : IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y
local instance instIsManifoldOneMNC : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
local instance instIsManifoldOneAddOneMNC : IsManifold I (1 + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)
local instance instIsManifoldTwoMNC : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
local instance instIsManifoldTopAddOneMNC : IsManifold I (∞ + 1) M := by
  simpa using ‹IsManifold I ∞ M›
local instance instVBOneMNC : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle
local instance instVBTopMNC : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle

variable {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {r : ℕ}
  (R : CoisotropicNullRigging (I := I) (M := M) gBar r)

local instance instVBTopPullbackNC :
    ContMDiffVectorBundle ∞ EN (PullbackAmbientTangent (I := I) (J := J) R.f) I := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I R.f

local instance instVBOnePullbackNC :
    ContMDiffVectorBundle 1 EN (PullbackAmbientTangent (I := I) (J := J) R.f) I :=
  ContMDiffVectorBundle.of_le (n := ∞) (by simp)

/-! ### 1. Frobenius / Weingarten Integrability Criteria for `S(TM)` -/

/-- For vector fields `X, Y` differentiable at `x` and tangent to `S(TM)` near `x`,
`θ_i([X, Y]_x) = h^*_i(X_x, Y_x) - h^*_i(Y_x, X_x)`. -/
theorem oneFormTheta_mlieBracket_of_mem_screen (i : Fin r) {X Y : Π y : M, TangentSpace I y}
    {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hXS : ∀ᶠ y in 𝓝 x, X y ∈ R.screen y) (hYS : ∀ᶠ y in 𝓝 x, Y y ∈ R.screen y) :
    R.oneFormTheta i x (mlieBracket I X Y x) =
      R.screenSecondFundForm i x (X x) (Y x) - R.screenSecondFundForm i x (Y x) (X x) := by
  rw [← R.inducedConnection_sub_eq_mlieBracket hX hY, map_sub,
    R.oneFormTheta_inducedConnection_of_mem_screen i hY hYS (X x),
    R.oneFormTheta_inducedConnection_of_mem_screen i hX hXS (Y x)]

/-- **Screen integrability criterion via `h^*_i`**: the screen distribution `S(TM)` is involutive if
and only if every screen second fundamental form `h^*_i` is symmetric on `S(TM)`. -/
theorem isInvolutiveDistribution_screen_iff_screenSecondFundForm_symm :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    TauCeti.IsInvolutiveDistribution I R.screen ↔
      ∀ (i : Fin r) (x : M), ∀ u ∈ R.screen x, ∀ v ∈ R.screen x,
        R.screenSecondFundForm i x u v = R.screenSecondFundForm i x v u := by
  dsimp only
  rw [TauCeti.isInvolutiveDistribution_iff]
  constructor
  · intro hinv i x u hu v hv
    obtain ⟨U₁, hU₁, hx₁, X, hX, hXS, hXx⟩ :=
      R.isContMDiffDistribution_screen.exists_contMDiffOn_apply_eq (x := x) ⟨u, hu⟩
    obtain ⟨U₂, hU₂, hx₂, Y, hY, hYS, hYx⟩ :=
      R.isContMDiffDistribution_screen.exists_contMDiffOn_apply_eq (x := x) ⟨v, hv⟩
    let U := U₁ ∩ U₂
    have hU : IsOpen U := hU₁.inter hU₂
    have hxU : x ∈ U := ⟨hx₁, hx₂⟩
    have hbr := hinv hU ((hX.mono (t := U) inter_subset_left).mdifferentiableOn (by simp))
      ((hY.mono (t := U) inter_subset_right).mdifferentiableOn (by simp))
      (fun y hy ↦ hXS y hy.1) (fun y hy ↦ hYS y hy.2) x hxU
    have h0 := (R.mem_screen_iff_oneFormTheta_eq_zero x _).mp hbr i
    rw [R.oneFormTheta_mlieBracket_of_mem_screen i
      ((hX.contMDiffAt (hU₁.mem_nhds hx₁)).mdifferentiableAt (by simp))
      ((hY.contMDiffAt (hU₂.mem_nhds hx₂)).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem (hU₁.mem_nhds hx₁) fun y hy ↦ hXS y hy)
      (Filter.eventually_of_mem (hU₂.mem_nhds hx₂) fun y hy ↦ hYS y hy),
      hXx, hYx, sub_eq_zero] at h0
    exact h0
  · intro hsymm U hU X Y hX hY hXS hYS x hxU
    rw [R.mem_screen_iff_oneFormTheta_eq_zero]
    intro i
    rw [R.oneFormTheta_mlieBracket_of_mem_screen i
      ((hX x hxU).mdifferentiableAt (hU.mem_nhds hxU))
      ((hY x hxU).mdifferentiableAt (hU.mem_nhds hxU))
      (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ hXS y hy)
      (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ hYS y hy),
      hsymm i x (X x) (hXS x hxU) (Y x) (hYS x hxU), sub_self]

/-- **Screen integrability criterion via `A_{N_i}`**: the screen distribution `S(TM)` is involutive
if and only if every null shape operator `A_{N_i}` is symmetric with respect to `g` on `S(TM)`. -/
theorem isInvolutiveDistribution_screen_iff_nullShapeOp_symm :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    TauCeti.IsInvolutiveDistribution I R.screen ↔
      ∀ (i : Fin r) (x : M), ∀ u ∈ R.screen x, ∀ v ∈ R.screen x,
        inducedMetricCLM gBar R.f x (R.nullShapeOp i x u) v =
          inducedMetricCLM gBar R.f x u (R.nullShapeOp i x v) := by
  dsimp only
  have hiff : TauCeti.IsInvolutiveDistribution I R.screen ↔
      ∀ (i : Fin r) (x : M), ∀ u ∈ R.screen x, ∀ v ∈ R.screen x,
        R.screenSecondFundForm i x u v = R.screenSecondFundForm i x v u :=
    R.isInvolutiveDistribution_screen_iff_screenSecondFundForm_symm
  rw [hiff]
  refine forall_congr' fun i ↦ forall_congr' fun x ↦
    forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [screenSecondFundForm_apply, screenSecondFundForm_apply,
    inducedMetricCLM_comm gBar R.f x u (R.nullShapeOp i x v)]

omit [FiniteDimensional ℝ EN] in
/-- **Frobenius integral-manifold equivalence for `S(TM)`** on a boundaryless smooth manifold `M`:
every point of `M` lies on a smooth integral manifold of `S(TM)` if and only if `S(TM)` is
involutive. -/
theorem forall_exists_integralManifold_screen_iff [I.Boundaryless] :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    (∀ x : M, ∃ N : TauCeti.IntegralManifold.{_, 0} (I := I) ∞ R.screen
      (Module.finrank ℝ EM - r), x ∈ Set.range N.map) ↔
      TauCeti.IsInvolutiveDistribution I R.screen := by
  dsimp only
  constructor
  · exact
      R.isContMDiffDistribution_screen.isInvolutiveDistribution_of_forall_exists_integralManifold
        (by simp) (by simp)
  · intro hinv x
    let k := Module.finrank ℝ EM - r
    obtain ⟨W, _, U, u, f, hW, -, -, hfu, -, -, -, hf⟩ :=
      hinv.exists_isIntegralManifold (m := (⊤ : ℕ∞)) (r := ∞) (by simp) (by simp)
        (R.isContMDiffDistribution_screen.of_le (by simp)) x
    let eW₀ : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] W :=
      LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin k)) W (by simp [k, hW])
    let eW := eW₀.toContinuousLinearEquiv
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k)) :=
      ⟨eW ⁻¹' (U : Set W), U.isOpen.preimage eW.continuous⟩
    let v₀ : V := ⟨eW.symm u.1, by simp [V]⟩
    let _ : Nonempty V := ⟨v₀⟩
    let g : V → U := fun z ↦ ⟨eW z.1, z.2⟩
    let ginv : U → V := fun w ↦ ⟨eW.symm w.1, by simp [V]⟩
    have hg_smooth : ContMDiff (𝓡 k) 𝓘(ℝ, W) ∞ g :=
      (ContMDiff.subtypeVal_comp_iff U g).mp (eW.contDiff.contMDiff.comp contMDiff_subtype_val)
    have hg_inv : ContMDiff 𝓘(ℝ, W) (𝓡 k) ∞ ginv :=
      (ContMDiff.subtypeVal_comp_iff V ginv).mp
        (eW.symm.contDiff.contMDiff.comp contMDiff_subtype_val)
    have hginv_left (z : V) : ginv (g z) = z := Subtype.ext (eW.symm_apply_apply z.1)
    have hginv_right (w : U) : g (ginv w) = w := Subtype.ext (eW.apply_symm_apply w.1)
    have hmf_surj (w : U) : Function.Surjective (mfderiv (𝓡 k) 𝓘(ℝ, W) g (ginv w)) := fun b ↦ by
      have hcomp : (mfderiv (𝓡 k) 𝓘(ℝ, W) g (ginv w)).comp (mfderiv 𝓘(ℝ, W) (𝓡 k) ginv w) =
          ContinuousLinearMap.id ℝ _ := by
        rw [← mfderiv_comp w ((hg_smooth (ginv w)).mdifferentiableAt (by simp))
          ((hg_inv w).mdifferentiableAt (by simp)),
          show g ∘ ginv = id from funext hginv_right, mfderiv_id]
      exact ⟨mfderiv 𝓘(ℝ, W) (𝓡 k) ginv w b, congrArg (fun T ↦ T b) hcomp⟩
    have hmf_bij (z : V) : Function.Bijective (mfderiv (𝓡 k) 𝓘(ℝ, W) g z) := by
      refine ⟨fun a b hab ↦ ?_, ?_⟩
      · have hcomp : (mfderiv 𝓘(ℝ, W) (𝓡 k) ginv (g z)).comp (mfderiv (𝓡 k) 𝓘(ℝ, W) g z) =
            ContinuousLinearMap.id ℝ _ := by
          rw [← mfderiv_comp z ((hg_inv (g z)).mdifferentiableAt (by simp))
            ((hg_smooth z).mdifferentiableAt (by simp)),
            show ginv ∘ g = id from funext hginv_left, mfderiv_id]
        have h1 : mfderiv 𝓘(ℝ, W) (𝓡 k) ginv (g z) (mfderiv (𝓡 k) 𝓘(ℝ, W) g z a) = a :=
          congrArg (fun T ↦ T a) hcomp
        have h2 : mfderiv 𝓘(ℝ, W) (𝓡 k) ginv (g z) (mfderiv (𝓡 k) 𝓘(ℝ, W) g z b) = b :=
          congrArg (fun T ↦ T b) hcomp
        exact h1.symm.trans ((congrArg (mfderiv 𝓘(ℝ, W) (𝓡 k) ginv (g z)) hab).trans h2)
      · have hs := hmf_surj (g z)
        rwa [hginv_left z] at hs
    have hfg_imm : Manifold.IsImmersion (𝓡 k) I ∞ (f ∘ g) := by
      refine (hf.contMDiff.comp hg_smooth).isImmersion_of_injective_mfderiv (by simp) fun z a b h ↦
        (hmf_bij z).1 (hf.isImmersion.mfderiv_injective (by simp) (g z) ?_)
      rw [mfderiv_comp z ((hf.contMDiff (g z)).mdifferentiableAt (by simp))
        ((hg_smooth z).mdifferentiableAt (by simp))] at h
      simpa only [ContinuousLinearMap.comp_apply] using h
    refine ⟨{
      carrier := V
      map := f ∘ g
      isImmersion := hfg_imm
      range_mfderiv := fun z ↦ by
        rw [mfderiv_comp z ((hf.contMDiff (g z)).mdifferentiableAt (by simp))
          ((hg_smooth z).mdifferentiableAt (by simp)),
          ContinuousLinearMap.toLinearMap_comp,
          LinearMap.range_comp_of_range_eq_top _
            (LinearMap.range_eq_top.mpr (hmf_bij z).2)]
        exact hf.range_mfderiv (g z)
    }, v₀, ?_⟩
    change f (g v₀) = x
    have hv₀ : g v₀ = u := Subtype.ext (eW.apply_symm_apply u.1)
    rw [hv₀, hfu]

/-! ### 2. Gauss–Codazzi Curvature Equations and Codazzi Scalar Contractions -/

/-- Pointwise covariant derivative `(∇_u h^l_i)(v, w)` with respect to `R.inducedConnection`. -/
@[expose] def covDerivNullSecondFundForm (i : Fin r) (x : M) (u v w : TangentSpace I x) : ℝ :=
  R.inducedConnection.derivBilinearTensor (R.nullSecondFundForm i) x v w u

theorem covDerivNullSecondFundForm_def (i : Fin r) (x : M) (u v w : TangentSpace I x) :
    R.covDerivNullSecondFundForm i x u v w =
      R.inducedConnection.derivBilinearTensor (R.nullSecondFundForm i) x v w u := rfl

theorem covDerivNullSecondFundForm_apply (i : Fin r) {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    R.covDerivNullSecondFundForm i x u (Y x) (Z x) =
      mvfderiv I (fun y ↦ R.nullSecondFundForm i y (Y y) (Z y)) x u -
        R.nullSecondFundForm i x (R.inducedConnection Y x u) (Z x) -
        R.nullSecondFundForm i x (Y x) (R.inducedConnection Z x u) :=
  R.inducedConnection.derivBilinearTensor_apply
    (fun _ _ hσ hτ ↦ R.mdifferentiableAt_nullSecondFundForm_apply i hσ hτ) hY hZ u

/-- Pointwise covariant derivative `(∇_u h^*_i)(v, w)` with respect to `R.inducedConnection`
(equal on `w = P_x z` to the mixed `(∇, ∇^*)` derivative). -/
@[expose] def covDerivScreenSecondFundForm (i : Fin r) (x : M) (u v w : TangentSpace I x) : ℝ :=
  R.inducedConnection.derivBilinearTensor (R.screenSecondFundForm i) x v w u

theorem covDerivScreenSecondFundForm_def (i : Fin r) (x : M) (u v w : TangentSpace I x) :
    R.covDerivScreenSecondFundForm i x u v w =
      R.inducedConnection.derivBilinearTensor (R.screenSecondFundForm i) x v w u := rfl

theorem covDerivScreenSecondFundForm_apply (i : Fin r) {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    R.covDerivScreenSecondFundForm i x u (Y x) (Z x) =
      mvfderiv I (fun y ↦ R.screenSecondFundForm i y (Y y) (Z y)) x u -
        R.screenSecondFundForm i x (R.inducedConnection Y x u) (Z x) -
        R.screenSecondFundForm i x (Y x) (R.inducedConnection Z x u) :=
  R.inducedConnection.derivBilinearTensor_apply
    (fun _ _ hσ hτ ↦ R.mdifferentiableAt_screenSecondFundForm_apply i hσ hτ) hY hZ u

/-- Mixed `(∇, ∇^*)` evaluation formula for `(∇_u h^*_i)(Y_x, P_x(Z_x))`:
`u(h^*_i(Y, P Z)) - h^*_i(∇_u Y, P_x Z_x) - h^*_i(Y_x, ∇^*_u (P Z))`. -/
theorem covDerivScreenSecondFundForm_screenProj_apply (i : Fin r)
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    R.covDerivScreenSecondFundForm i x u (Y x) (R.screenProj x (Z x)) =
      mvfderiv I (fun y ↦ R.screenSecondFundForm i y (Y y) (R.screenProj y (Z y))) x u -
        R.screenSecondFundForm i x (R.inducedConnection Y x u) (R.screenProj x (Z x)) -
        R.screenSecondFundForm i x (Y x)
          (R.screenConnection (fun y ↦ R.screenProj y (Z y)) x u) := by
  rw [R.covDerivScreenSecondFundForm_apply i hY (R.mdifferentiableAt_screenProj_apply hZ) u,
    R.screen_gauss_eq hZ u, map_add, map_sum]
  simp only [map_smul, R.screenSecondFundForm_ξ_right, smul_zero, Finset.sum_const_zero, add_zero]

/-- **Ambient Gauss–Codazzi operator identity** for smooth vector fields `X, Y, Z` on `M`
(requiring no Hausdorff assumption). -/
theorem gauss_codazzi_ambient_operator {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    R.covBar.curvatureOperator X Y (fun y ↦ mfderiv I J R.f y (Z y)) x =
      mfderiv I J R.f x (R.inducedConnection.curvatureOperator X Y Z x) +
        ∑ i, (R.nullSecondFundForm i x (X x) (Z x) • mfderiv I J R.f x (R.nullShapeOp i x (Y x)) -
          R.nullSecondFundForm i x (Y x) (Z x) • mfderiv I J R.f x (R.nullShapeOp i x (X x))) +
        ∑ i, (R.covDerivNullSecondFundForm i x (X x) (Y x) (Z x) -
          R.covDerivNullSecondFundForm i x (Y x) (X x) (Z x) +
          ∑ j, (R.transversalForm j i x (X x) * R.nullSecondFundForm j x (Y x) (Z x) -
            R.transversalForm j i x (Y x) * R.nullSecondFundForm j x (X x) (Z x))) • R.N i x := by
  let sZ : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (Z y)
  let sN (j : Fin r) : Π y : M, PullbackAmbientTangent R.f y := R.N j
  have hXd (y : M) : MDiffAt (T% X) y := (hX y).mdifferentiableAt (by simp)
  have hYd (y : M) : MDiffAt (T% Y) y := (hY y).mdifferentiableAt (by simp)
  have hZd (y : M) : MDiffAt (T% Z) y := (hZ y).mdifferentiableAt (by simp)
  have hYZ : CMDiff ∞ (T% (fun y ↦ R.inducedConnection Z y (Y y))) :=
    R.inducedConnection.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% (fun y ↦ R.inducedConnection Z y (X y))) :=
    R.inducedConnection.contMDiff_apply hX hZ
  let sVZ (V : Π y : M, TangentSpace I y) : Π y : M, PullbackAmbientTangent R.f y :=
    fun y ↦ mfderiv I J R.f y (R.inducedConnection Z y (V y))
  let sTerm (V : Π y : M, TangentSpace I y) (j : Fin r) : Π y : M, PullbackAmbientTangent R.f y :=
    fun y ↦ R.nullSecondFundForm j y (V y) (Z y) • sN j y
  have hgV (V : Π y : M, TangentSpace I y) :
      (fun y ↦ R.covBar sZ y (V y)) = sVZ V + ∑ j, sTerm V j :=
    funext fun y ↦ by
      rw [Pi.add_apply, Finset.sum_apply]
      exact R.gauss_eq (hZd y) (V y)
  let cWV (W V : Π y : M, TangentSpace I y) : TangentSpace J (R.f x) :=
    R.covBar (fun y ↦ R.covBar sZ y (V y)) x (W x)
  have hterm (W V : Π y : M, TangentSpace I y) (hVd : MDiffAt (T% V) x)
      (hVZ : CMDiff ∞ (T% (fun y ↦ R.inducedConnection Z y (V y)))) :
      cWV W V =
        mfderiv I J R.f x (R.inducedConnection (fun y ↦ R.inducedConnection Z y (V y)) x (W x)) +
          ∑ i, R.nullSecondFundForm i x (W x) (R.inducedConnection Z x (V x)) • R.N i x +
          ∑ j, (mvfderiv I (fun y ↦ R.nullSecondFundForm j y (V y) (Z y)) x (W x) • R.N j x -
            R.nullSecondFundForm j x (V x) (Z x) • mfderiv I J R.f x (R.nullShapeOp j x (W x)) +
            ∑ i, (R.transversalForm j i x (W x) * R.nullSecondFundForm j x (V x) (Z x)) •
              R.N i x) := by
    have hd1 : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y (sVZ V y)) x :=
      (pushforward_coord_data R.f ((hVZ x).mdifferentiableAt (by simp))).2.2
    have hd2 (j : Fin r) : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y (sTerm V j y)) x :=
      (R.mdifferentiableAt_nullSecondFundForm_apply j hVd (hZd x)).smul_section (s := sN j)
        ((R.contMDiff_N j x).mdifferentiableAt (by simp))
    have hdsum : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y
          ((∑ j, sTerm V j) y)) x :=
      (MDifferentiableAt.sum_section (s := Finset.univ) (t := sTerm V)
        fun j _ ↦ hd2 j).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦
          congrArg (TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y)
            (Finset.sum_apply y Finset.univ (sTerm V)))
    have hadd : R.covBar (fun y ↦ R.covBar sZ y (V y)) x (W x) =
        R.covBar (sVZ V) x (W x) + ∑ j, R.covBar (sTerm V j) x (W x) := by
      rw [hgV V, R.covBar.isCovariantDerivativeOnUniv.add hd1 hdsum trivial, add_apply,
        TauCeti.Manifold.covariantDerivative_sum R.covBar.isCovariantDerivativeOnUniv trivial
          (fun j _ ↦ hd2 j), FunLike.coe_sum, Finset.sum_apply]
    have hsmul (j : Fin r) : R.covBar (sTerm V j) x (W x) =
        R.nullSecondFundForm j x (V x) (Z x) • R.covBar (sN j) x (W x) +
          mvfderiv I (fun y ↦ R.nullSecondFundForm j y (V y) (Z y)) x (W x) • sN j x :=
      R.covBar.covariantDerivative_smul_section_apply
        (f := fun y ↦ R.nullSecondFundForm j y (V y) (Z y)) (σ := sN j)
        (R.mdifferentiableAt_nullSecondFundForm_apply j hVd (hZd x))
        ((R.contMDiff_N j x).mdifferentiableAt (by simp)) (W x)
    let c1 : TangentSpace J (R.f x) := R.covBar (sVZ V) x (W x)
    let cTerm (j : Fin r) : TangentSpace J (R.f x) := R.covBar (sTerm V j) x (W x)
    let cN (j : Fin r) : TangentSpace J (R.f x) := R.covBar (sN j) x (W x)
    have h1 : c1 =
        mfderiv I J R.f x (R.inducedConnection (fun y ↦ R.inducedConnection Z y (V y)) x (W x)) +
          ∑ i, R.nullSecondFundForm i x (W x) (R.inducedConnection Z x (V x)) • R.N i x :=
      R.gauss_eq ((hVZ x).mdifferentiableAt (by simp)) (W x)
    have hadd' : cWV W V = c1 + ∑ j, cTerm j := hadd
    rw [hadd', h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul' : cTerm j =
        R.nullSecondFundForm j x (V x) (Z x) • cN j +
          mvfderiv I (fun y ↦ R.nullSecondFundForm j y (V y) (Z y)) x (W x) • R.N j x := hsmul j
    have hw : cN j =
        -mfderiv I J R.f x (R.nullShapeOp j x (W x)) +
          ∑ i, R.transversalForm j i x (W x) • R.N i x := R.weingarten_eq j x (W x)
    rw [hsmul', hw, smul_add, smul_neg]
    have hmul : R.nullSecondFundForm j x (V x) (Z x) •
        ∑ i, R.transversalForm j i x (W x) • R.N i x =
        ∑ i, (R.transversalForm j i x (W x) * R.nullSecondFundForm j x (V x) (Z x)) •
          R.N i x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
    rw [hmul]; abel
  let lhsCurv : TangentSpace J (R.f x) := R.covBar.curvatureOperator X Y sZ x
  let cBr : TangentSpace J (R.f x) := R.covBar sZ x (mlieBracket I X Y x)
  have hcurv_lhs : lhsCurv = cWV X Y - cWV Y X - cBr :=
    CovariantDerivative.curvatureOperator_apply ..
  have hbr_gauss : cBr =
      mfderiv I J R.f x (R.inducedConnection Z x (mlieBracket I X Y x)) +
        ∑ i, R.nullSecondFundForm i x (mlieBracket I X Y x) (Z x) • R.N i x :=
    R.gauss_eq (hZd x) (mlieBracket I X Y x)
  change lhsCurv = _
  rw [hcurv_lhs, CovariantDerivative.curvatureOperator_apply,
    hterm X Y (hYd x) hYZ, hterm Y X (hXd x) hXZ, hbr_gauss, map_sub, map_sub]
  have hbr_h (i : Fin r) : R.nullSecondFundForm i x (mlieBracket I X Y x) (Z x) =
      R.nullSecondFundForm i x (R.inducedConnection Y x (X x)) (Z x) -
        R.nullSecondFundForm i x (R.inducedConnection X x (Y x)) (Z x) := by
    rw [← R.inducedConnection_sub_eq_mlieBracket (hXd x) (hYd x), map_sub, sub_apply]
  simp only [R.covDerivNullSecondFundForm_apply _ (hYd x) (hZd x) (X x),
    R.covDerivNullSecondFundForm_apply _ (hXd x) (hZd x) (Y x), hbr_h]
  have hswap (W V : TangentSpace I x) :
      ∑ j, ∑ i, (R.transversalForm j i x W * R.nullSecondFundForm j x V (Z x)) • R.N i x =
        ∑ i, ∑ j, (R.transversalForm j i x W * R.nullSecondFundForm j x V (Z x)) • R.N i x :=
    Finset.sum_comm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hswap (X x) (Y x), hswap (Y x) (X x)]
  simp only [sub_smul, add_smul, Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- **Screen Gauss–Codazzi operator identity** for smooth vector fields `X, Y, Z` on `M`
(requiring no Hausdorff assumption). -/
theorem gauss_codazzi_screen_operator {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    R.inducedConnection.curvatureOperator X Y (fun y ↦ R.screenProj y (Z y)) x =
      R.screenConnection.curvatureOperator X Y (fun y ↦ R.screenProj y (Z y)) x +
        ∑ i, (R.screenSecondFundForm i x (X x) (R.screenProj x (Z x)) • R.screenShapeOp i x (Y x) -
          R.screenSecondFundForm i x (Y x) (R.screenProj x (Z x)) • R.screenShapeOp i x (X x)) +
        ∑ i, (R.covDerivScreenSecondFundForm i x (X x) (Y x) (R.screenProj x (Z x)) -
          R.covDerivScreenSecondFundForm i x (Y x) (X x) (R.screenProj x (Z x)) +
          ∑ j, (R.transversalForm i j x (Y x) *
              R.screenSecondFundForm j x (X x) (R.screenProj x (Z x)) -
            R.transversalForm i j x (X x) *
              R.screenSecondFundForm j x (Y x) (R.screenProj x (Z x)))) • R.ξ i x := by
  let PZ : Π y : M, TangentSpace I y := fun y ↦ R.screenProj y (Z y)
  have hPZ : CMDiff ∞ (T% PZ) := R.contMDiff_screenProj_apply le_rfl hZ
  have hXd (y : M) : MDiffAt (T% X) y := (hX y).mdifferentiableAt (by simp)
  have hYd (y : M) : MDiffAt (T% Y) y := (hY y).mdifferentiableAt (by simp)
  have hZd (y : M) : MDiffAt (T% Z) y := (hZ y).mdifferentiableAt (by simp)
  have hYPZ : CMDiff ∞ (T% (fun y ↦ R.screenConnection PZ y (Y y))) :=
    R.screenConnection.contMDiff_apply hY hPZ
  have hXPZ : CMDiff ∞ (T% (fun y ↦ R.screenConnection PZ y (X y))) :=
    R.screenConnection.contMDiff_apply hX hPZ
  have hgV (V : Π y : M, TangentSpace I y) :
      (fun y ↦ R.inducedConnection PZ y (V y)) =
        (fun y ↦ R.screenConnection PZ y (V y)) +
          ∑ j, fun y ↦ R.screenSecondFundForm j y (V y) (PZ y) • R.ξ j y :=
    funext fun y ↦ by
      rw [Pi.add_apply, Finset.sum_apply]
      exact R.screen_gauss_eq (hZd y) (V y)
  have hterm (W V : Π y : M, TangentSpace I y) (hVd : MDiffAt (T% V) x)
      (hVPZ : CMDiff ∞ (T% (fun y ↦ R.screenConnection PZ y (V y)))) :
      R.inducedConnection (fun y ↦ R.inducedConnection PZ y (V y)) x (W x) =
        R.screenConnection (fun y ↦ R.screenConnection PZ y (V y)) x (W x) +
          ∑ i, R.screenSecondFundForm i x (W x) (R.screenConnection PZ x (V x)) • R.ξ i x +
          ∑ j, (mvfderiv I (fun y ↦ R.screenSecondFundForm j y (V y) (PZ y)) x (W x) • R.ξ j x -
            R.screenSecondFundForm j x (V x) (PZ x) • R.screenShapeOp j x (W x) -
            ∑ i, (R.transversalForm i j x (W x) * R.screenSecondFundForm j x (V x) (PZ x)) •
              R.ξ i x) := by
    have hd1 : MDiffAt (T% (fun y ↦ R.screenConnection PZ y (V y))) x :=
      (hVPZ x).mdifferentiableAt (by simp)
    have hd2 (j : Fin r) :
        MDiffAt (T% (fun y ↦ R.screenSecondFundForm j y (V y) (PZ y) • R.ξ j y)) x :=
      (R.mdifferentiableAt_screenSecondFundForm_apply j hVd
        (R.mdifferentiableAt_screenProj_apply (hZd x))).smul_section
        ((R.contMDiff_ξ j x).mdifferentiableAt (by simp))
    have hdsum :
        MDiffAt (T% (∑ j, fun z ↦ R.screenSecondFundForm j z (V z) (PZ z) • R.ξ j z)) x := by
      simpa only [Finset.sum_apply] using MDifferentiableAt.sum_section fun j _ ↦ hd2 j
    rw [hgV V, R.inducedConnection.isCovariantDerivativeOnUniv.add hd1 hdsum trivial, add_apply,
      R.screen_gauss_eq_of_mem_screen hd1
        (Filter.Eventually.of_forall fun y ↦ R.screenConnection_screenProj_mem_screen Z y (V y))
        (W x),
      TauCeti.Manifold.covariantDerivative_sum R.inducedConnection.isCovariantDerivativeOnUniv
        trivial (fun j _ ↦ hd2 j), FunLike.coe_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change R.inducedConnection
      ((fun y ↦ R.screenSecondFundForm j y (V y) (R.screenProj y (Z y))) • R.ξ j) x (W x) = _
    rw [R.inducedConnection.covariantDerivative_smul_section_apply
      (R.mdifferentiableAt_screenSecondFundForm_apply j hVd
        (R.mdifferentiableAt_screenProj_apply (hZd x)))
      ((R.contMDiff_ξ j x).mdifferentiableAt (by simp)) (W x),
      R.radical_weingarten_eq j x (W x), smul_sub, smul_neg]
    change -(R.screenSecondFundForm j x (V x) (PZ x) • R.screenShapeOp j x (W x)) -
        R.screenSecondFundForm j x (V x) (PZ x) • ∑ i, R.transversalForm i j x (W x) • R.ξ i x +
        mvfderiv I (fun y ↦ R.screenSecondFundForm j y (V y) (PZ y)) x (W x) • R.ξ j x = _
    have hmul : R.screenSecondFundForm j x (V x) (PZ x) •
        ∑ i, R.transversalForm i j x (W x) • R.ξ i x =
        ∑ i, (R.transversalForm i j x (W x) * R.screenSecondFundForm j x (V x) (PZ x)) •
          R.ξ i x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
    rw [hmul]; abel
  change R.inducedConnection.curvatureOperator X Y PZ x =
    R.screenConnection.curvatureOperator X Y PZ x + _ + _
  rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    hterm X Y (hYd x) hYPZ, hterm Y X (hXd x) hXPZ,
    R.screen_gauss_eq (hZd x) (mlieBracket I X Y x)]
  simp only [PZ, R.covDerivScreenSecondFundForm_screenProj_apply _ (hYd x) (hZd x) (X x),
    R.covDerivScreenSecondFundForm_screenProj_apply _ (hXd x) (hZd x) (Y x)]
  have hbr_eq (i : Fin r) :
      R.screenSecondFundForm i x (mlieBracket I X Y x) (R.screenProj x (Z x)) =
        R.screenSecondFundForm i x (R.inducedConnection Y x (X x)) (R.screenProj x (Z x)) -
          R.screenSecondFundForm i x (R.inducedConnection X x (Y x)) (R.screenProj x (Z x)) := by
    rw [← R.inducedConnection_sub_eq_mlieBracket (hXd x) (hYd x), map_sub, sub_apply]
  have hswap (W V : TangentSpace I x) :
      ∑ j, ∑ i, (R.transversalForm i j x W *
          R.screenSecondFundForm j x V (R.screenProj x (Z x))) • R.ξ i x =
        ∑ i, ∑ j, (R.transversalForm i j x W *
          R.screenSecondFundForm j x V (R.screenProj x (Z x))) • R.ξ i x :=
    Finset.sum_comm
  simp_rw [hbr_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hswap (X x) (Y x), hswap (Y x) (X x)]
  simp only [sub_smul, add_smul, Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

section PointwiseCurvature

variable [T2Space M] [T2Space N]

local instance instIsManifoldTopAddOneNNC : IsManifold J (∞ + 1) N := by
  simpa using ‹IsManifold J ∞ N›
local instance instVBTopNNC : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
  TangentBundle.contMDiffVectorBundle
local instance instContMDiffCovariantDerivativeLeviCivitaNC :
    ContMDiffCovariantDerivative gBar.leviCivitaConnection ∞ :=
  gBar.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- **Pointwise ambient Gauss–Codazzi curvature equation**: decomposes
`R̄(df u, df v)(df w)` along `df_x(T_x M)` and `ltr(T_x M)`. -/
theorem gauss_codazzi_ambient (x : M) (u v w : TangentSpace I x) :
    gBar.leviCivitaConnection.curvatureTensor (R.f x)
        (mfderiv I J R.f x u) (mfderiv I J R.f x v) (mfderiv I J R.f x w) =
      mfderiv I J R.f x (R.inducedConnection.curvatureTensor x u v w) +
        ∑ i, (R.nullSecondFundForm i x u w • mfderiv I J R.f x (R.nullShapeOp i x v) -
          R.nullSecondFundForm i x v w • mfderiv I J R.f x (R.nullShapeOp i x u)) +
        ∑ i, (R.covDerivNullSecondFundForm i x u v w -
          R.covDerivNullSecondFundForm i x v u w +
          ∑ j, (R.transversalForm j i x u * R.nullSecondFundForm j x v w -
            R.transversalForm j i x v * R.nullSecondFundForm j x u w)) • R.N i x := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I EM ∞ w
  let sZ : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (Z y)
  have hpb1 : gBar.leviCivitaConnection.curvatureTensor (R.f x)
      (mfderiv I J R.f x (X x)) (mfderiv I J R.f x (Y x)) (mfderiv I J R.f x (Z x)) =
      (gBar.leviCivitaConnection.pullback I R.f).curvatureTensor x (X x) (Y x) (sZ x) :=
    (CovariantDerivative.curvatureTensor_pullback_apply gBar.leviCivitaConnection R.f x
      (X x) (Y x) (sZ x)).symm
  have hpb2 : (gBar.leviCivitaConnection.pullback I R.f).curvatureTensor x (X x) (Y x) (sZ x) =
      R.covBar.curvatureTensor x (X x) (Y x) (sZ x) := by
    have hfn : ∀ (c : CovariantDerivative I EN (PullbackAmbientTangent R.f))
        [ContMDiffCovariantDerivative c ∞],
        c = R.covBar →
          c.curvatureTensor x (X x) (Y x) (sZ x) =
            R.covBar.curvatureTensor x (X x) (Y x) (sZ x) := by
      rintro c hc_inst rfl
      congr
    exact hfn _ R.covBar_def.symm
  have hpb3 : R.covBar.curvatureTensor x (X x) (Y x) (sZ x) =
      R.covBar.curvatureOperator X Y sZ x :=
    R.covBar.curvatureTensor_apply x hX hY (contMDiff_pushforward_section le_rfl R.f hZ)
  refine (hpb1.trans (hpb2.trans hpb3)).trans ?_
  rw [R.inducedConnection.curvatureTensor_apply x hX hY hZ]
  exact R.gauss_codazzi_ambient_operator hX hY hZ x

/-- Tangential projection of the ambient Gauss–Codazzi equation:
`R(u, v) w = π_{TM}(R̄(df u, df v)(df w)) - ∑_i (h^l_i(u, w) A_{N_i} v - h^l_i(v, w) A_{N_i} u)`. -/
theorem curvatureTensor_inducedConnection_eq (x : M) (u v w : TangentSpace I x) :
    R.inducedConnection.curvatureTensor x u v w =
      R.tangentialProj x (gBar.leviCivitaConnection.curvatureTensor (R.f x)
        (mfderiv I J R.f x u) (mfderiv I J R.f x v) (mfderiv I J R.f x w)) -
        ∑ i, (R.nullSecondFundForm i x u w • R.nullShapeOp i x v -
          R.nullSecondFundForm i x v w • R.nullShapeOp i x u) := by
  have h := congrArg (R.tangentialProj x) (R.gauss_codazzi_ambient x u v w)
  simp only [map_add, map_sum, map_sub, map_smul, R.tangentialProj_mfderiv, R.tangentialProj_N,
    smul_zero, Finset.sum_const_zero, add_zero] at h
  rw [h]; abel

omit [T2Space N] in
/-- **Pointwise screen Gauss–Codazzi curvature equation**: decomposes `R(u, v)(P_x z)` along
`S(T_x M)` and `Rad T_x M`. -/
theorem gauss_codazzi_screen (x : M) (u v z : TangentSpace I x) :
    R.inducedConnection.curvatureTensor x u v (R.screenProj x z) =
      R.screenConnection.curvatureTensor x u v (R.screenProj x z) +
        ∑ i, (R.screenSecondFundForm i x u (R.screenProj x z) • R.screenShapeOp i x v -
          R.screenSecondFundForm i x v (R.screenProj x z) • R.screenShapeOp i x u) +
        ∑ i, (R.covDerivScreenSecondFundForm i x u v (R.screenProj x z) -
          R.covDerivScreenSecondFundForm i x v u (R.screenProj x z) +
          ∑ j, (R.transversalForm i j x v * R.screenSecondFundForm j x u (R.screenProj x z) -
            R.transversalForm i j x u * R.screenSecondFundForm j x v (R.screenProj x z))) •
          R.ξ i x := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I EM ∞ z
  have hPZ : CMDiff ∞ (T% (fun y ↦ R.screenProj y (Z y))) := R.contMDiff_screenProj_apply le_rfl hZ
  rw [R.inducedConnection.curvatureTensor_apply x hX hY hPZ,
    R.screenConnection.curvatureTensor_apply x hX hY hPZ]
  exact R.gauss_codazzi_screen_operator hX hY hZ x

omit [T2Space N] in
/-- Screen curvature endomorphism preserves `S(T_x M)`:
`R^*(u, v)(P_x z) ∈ S(T_x M)`. -/
theorem curvatureTensor_screenConnection_mem_screen (x : M) (u v z : TangentSpace I x) :
    R.screenConnection.curvatureTensor x u v (R.screenProj x z) ∈ R.screen x := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I EM ∞ z
  let PZ : Π y : M, TangentSpace I y := fun y ↦ R.screenProj y (Z y)
  have hPZ : CMDiff ∞ (T% PZ) := R.contMDiff_screenProj_apply le_rfl hZ
  have hYPZ : CMDiff ∞ (T% (fun y ↦ R.screenConnection PZ y (Y y))) :=
    R.screenConnection.contMDiff_apply hY hPZ
  have hXPZ : CMDiff ∞ (T% (fun y ↦ R.screenConnection PZ y (X y))) :=
    R.screenConnection.contMDiff_apply hX hPZ
  rw [R.screenConnection.curvatureTensor_apply x hX hY hPZ,
    CovariantDerivative.curvatureOperator_apply,
    R.screenConnection_apply_of_mem_screen ((hYPZ x).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y ↦ R.screenConnection_screenProj_mem_screen Z y (Y y)),
    R.screenConnection_apply_of_mem_screen ((hXPZ x).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y ↦ R.screenConnection_screenProj_mem_screen Z y (X y))]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (R.screenProj_mem_screen x _) (R.screenProj_mem_screen x _))
    (R.screenConnection_screenProj_mem_screen Z x (mlieBracket I X Y x))

/-- **Codazzi scalar contraction with `ξ_i`**:
`ḡ(R̄(df u, df v)(df w), df ξ_i) = (∇_u h^l_i)(v, w) - (∇_v h^l_i)(u, w) +
  ∑_j (τ_{ji}(u) h^l_j(v, w) - τ_{ji}(v) h^l_j(u, w))`. -/
theorem metric_ambient_curvatureTensor_ξ_eq (i : Fin r) (x : M) (u v w : TangentSpace I x) :
    gBar (R.f x)
        (gBar.leviCivitaConnection.curvatureTensor (R.f x)
          (mfderiv I J R.f x u) (mfderiv I J R.f x v) (mfderiv I J R.f x w))
        (mfderiv I J R.f x (R.ξ i x)) =
      R.covDerivNullSecondFundForm i x u v w - R.covDerivNullSecondFundForm i x v u w +
        ∑ j, (R.transversalForm j i x u * R.nullSecondFundForm j x v w -
          R.transversalForm j i x v * R.nullSecondFundForm j x u w) := by
  rw [R.gauss_codazzi_ambient x u v w]
  have h0 (q : TangentSpace I x) :
      gBar (R.f x) (mfderiv I J R.f x q) (mfderiv I J R.f x (R.ξ i x)) = 0 :=
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right q (R.ξ_mem_radicalSubspace i x)
  simp only [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_sub, sub_apply,
    map_smul, smul_apply, smul_eq_mul, h0, mul_zero, sub_zero, Finset.sum_const_zero, zero_add]
  simp_rw [R.metric_N_ξ]; simp

/-- **Codazzi scalar contraction with `N_i` on `P_x z`**:
`ḡ(R̄(df u, df v)(df (P_x z)), N_i) = (∇_u h^*_i)(v, P_x z) - (∇_v h^*_i)(u, P_x z) +
  ∑_j (τ_{ij}(v) h^*_j(u, P_x z) - τ_{ij}(u) h^*_j(v, P_x z)) +
  ∑_k (h^l_k(u, P_x z) θ_i(A_{N_k} v) - h^l_k(v, P_x z) θ_i(A_{N_k} u))`. -/
theorem metric_ambient_curvatureTensor_N_screenProj_eq (i : Fin r) (x : M)
    (u v z : TangentSpace I x) :
    gBar (R.f x)
        (gBar.leviCivitaConnection.curvatureTensor (R.f x)
          (mfderiv I J R.f x u) (mfderiv I J R.f x v) (mfderiv I J R.f x (R.screenProj x z)))
        (R.N i x) =
      R.covDerivScreenSecondFundForm i x u v (R.screenProj x z) -
        R.covDerivScreenSecondFundForm i x v u (R.screenProj x z) +
        ∑ j, (R.transversalForm i j x v * R.screenSecondFundForm j x u (R.screenProj x z) -
          R.transversalForm i j x u * R.screenSecondFundForm j x v (R.screenProj x z)) +
        ∑ k, (R.nullSecondFundForm k x u (R.screenProj x z) *
            R.oneFormTheta i x (R.nullShapeOp k x v) -
          R.nullSecondFundForm k x v (R.screenProj x z) *
            R.oneFormTheta i x (R.nullShapeOp k x u)) := by
  rw [R.gauss_codazzi_ambient x u v (R.screenProj x z)]
  simp only [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_sub, sub_apply,
    map_smul, smul_apply, smul_eq_mul, R.metric_N_N, mul_zero, Finset.sum_const_zero, add_zero,
    ← oneFormTheta_apply]
  congr 1
  rw [R.gauss_codazzi_screen x u v z, map_add, map_add,
    R.oneFormTheta_eq_zero_of_mem_screen i (R.curvatureTensor_screenConnection_mem_screen x u v z),
    zero_add, map_sum, map_sum]
  simp only [map_sub, map_smul, smul_eq_mul, R.oneFormTheta_screenShapeOp, mul_zero, sub_zero,
    Finset.sum_const_zero, zero_add]
  simp_rw [R.oneFormTheta_ξ]; simp

end PointwiseCurvature

end IntegrabilityAndCurvature

end Papers.arxiv_1911_02956.CoisotropicNullRigging

end
