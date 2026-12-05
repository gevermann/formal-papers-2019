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

public import Papers.arxiv_1911_02956.ContactSubmanifold

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Space-Form Classification of Contact Screen Conformal Coisotropic Null Submanifolds

Formalizes in Lean with standard axioms Theorem 3.6 and Corollary 3.7 of Ssekajja
(`arXiv:1911.02956v1`, Section 3, lines 234–314) for contact screen conformal coisotropic `r`-null
submanifolds, tangent to the characteristic vector field `ζ`, of an indefinite Sasakian space form
`M̄(c)`.

## Main declarations

- `Papers.arxiv_1911_02956.ContactCoisotropicRigging.covDerivNullSecondFundForm_screenProj_eq`,
  `covDerivScreenSecondFundForm_screenProj_eq_of_isContactScreenConformalWith`,
  `covDerivScreenSecondFundForm_sub_smul_eq`: covariant derivative expansions Eqs. (3.10), (3.11),
  and (3.12) on `D ⊕ D' = ker η`.
- `Papers.arxiv_1911_02956.ContactCoisotropicRigging.codazzi_sasakian_repaired`,
  `codazzi_spaceForm_ξ_repaired`, `spaceForm_pair_V_U_repaired`,
  `spaceForm_pair_V_U_diag_repaired`, `spaceForm_pair_U_V_diag_repaired`: Codazzi–Sasakian and
  indefinite Sasakian space-form contractions Eqs. (3.13)–(3.20) incorporating the radical
  shape-operator pairing for general `r ≥ 1`.
- `Papers.arxiv_1911_02956.ContactCoisotropicRigging.spaceForm_curvature_eq_neg_three`: any
  nonempty contact screen conformal coisotropic `r`-null submanifold, tangent to `ζ`, of an
  indefinite Sasakian space form `M̄(c)` satisfies `c = -3`.
- `Papers.arxiv_1911_02956.ContactCoisotropicRigging.conformalFactor_diffEq_repaired`,
  `conformalFactorDiffEqLHS_eq`, `conformalFactor_diffEq_of_oneFormTheta_nullShapeOp_eq_zero`,
  `conformalFactor_diffEq_rank_one`: sharp first-order differential equation for the conformal
  factors `φ_i` along `ξ_j` for arbitrary `r ≥ 1`, and unconditional specialization to Eq. (3.8)
  when `r = 1` (or when `θ_i(A_{N_k} ξ_j) = 0`); see `README.md` and `SpaceFormExamples.lean`.
- `ContactCoisotropicRigging.curvatureTensor_eq_of_isContactScreenConformal`,
  `ContactCoisotropicRigging.contactScreenConformal_spaceForm_classification`: induced curvature
  tensor formula Eq. (3.9) and combined Theorem 3.6 classification.
- `ContactCoisotropicRigging.not_isContactScreenConformal_of_ne_neg_three`,
  `Papers.arxiv_1911_02956.not_exists_isContactScreenConformal_of_ne_neg_three`: Corollary 3.7
  nonexistence of contact screen conformal coisotropic null submanifolds tangent to `ζ` in `M̄(c)`
  for `c ≠ -3`.

## Source correspondence

- `main.tex`, Section 3, lines 234–314:
  - Theorem 3.6 (lines 234–245): `spaceForm_curvature_eq_neg_three`,
    `conformalFactor_diffEq_repaired`, `conformalFactor_diffEq_rank_one`,
    `curvatureTensor_eq_of_isContactScreenConformal`,
    `contactScreenConformal_spaceForm_classification`.
  - Eqs. (3.10), (3.11), (3.12) (lines 248–262):
    `covDerivScreenSecondFundForm_screenProj_eq_of_isContactScreenConformalWith`,
    `covDerivNullSecondFundForm_screenProj_eq`, `covDerivScreenSecondFundForm_sub_smul_eq`.
  - Eqs. (3.13), (3.14), (3.18), (3.19), (3.20) (lines 264–305): `codazzi_sasakian_repaired`,
    `codazzi_spaceForm_ξ_repaired`, `spaceForm_pair_V_U_repaired`,
    `spaceForm_pair_V_U_diag_repaired`, `spaceForm_pair_U_V_diag_repaired`.
  - Corollary 3.7 (lines 312–314): `not_isContactScreenConformal_of_ne_neg_three`,
    `not_exists_isContactScreenConformal_of_ne_neg_three`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

section Helpers

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]

private lemma mvfderiv_mul_apply {f g : M → ℝ} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ f y * g y) x u =
      mvfderiv I f x u * g x + f x * mvfderiv I g x u := by
  have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
    (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv
  simp only [add_apply] at happ
  change mvfderiv I (fun y ↦ f y * g y) x u =
    f x * mvfderiv I g x u + g x * mvfderiv I f x u at happ
  linarith

end Helpers

namespace ContactCoisotropicRigging

section CovariantDerivatives

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsManifoldOneMSC : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
local instance instIsManifoldOneAddOneMSC : IsManifold I (1 + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)
local instance instVBOneMSC : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle

variable {S : IndefiniteAlmostContactMetricStructure J N} {r : ℕ}
  (C : ContactCoisotropicRigging (I := I) (M := M) S r)

/-! ### 1. Covariant Derivative Identities on `D ⊕ D'` -/

/-- Pairing `η` with `∇^*_u (P Z)` agrees with pairing `η` with `∇_u (P Z)` since `η(ξ_k) = 0`. -/
theorem η_screenConnection_screenProj {Z : Π y : M, TangentSpace I y} {x : M}
    (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    C.η x (C.screenConnection (fun y ↦ C.screenProj y (Z y)) x u) =
      C.η x (C.inducedConnection (fun y ↦ C.screenProj y (Z y)) x u) := by
  rw [C.screen_gauss_eq hZ u, map_add, map_sum]
  simp [C.η_ξ]

private lemma screenSecondFundForm_sub_smul_of_η_right (hSas : S.IsIndefiniteSasakian)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ) (i : Fin r) {x : M}
    (a : TangentSpace I x) {b : TangentSpace I x} (hb : C.η x b = 0) :
    C.screenSecondFundForm i x a b - φ i x * C.nullSecondFundForm i x a b =
      (φ i x * C.oneFormU i x b + C.screenSecondFundForm i x (C.ζ x) b) * C.η x a := by
  have hexp := ((C.isContactScreenConformalWith_iff_expanded hSas φ).mp hCSC).2 i x a b
  rw [C.screenSecondFundForm_screenProj_right, hb] at hexp
  linarith

private lemma screenSecondFundForm_sub_smul_of_η_left (hSas : S.IsIndefiniteSasakian)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ) (i : Fin r) {x : M}
    {a : TangentSpace I x} (ha : C.η x a = 0) (b : TangentSpace I x) :
    C.screenSecondFundForm i x a b - φ i x * C.nullSecondFundForm i x a b =
      (φ i x * C.oneFormU i x a - C.oneFormV i x a) * C.η x b := by
  have hexp := ((C.isContactScreenConformalWith_iff_expanded hSas φ).mp hCSC).2 i x a b
  rw [C.screenSecondFundForm_screenProj_right, ha] at hexp
  linarith

omit [FiniteDimensional ℝ EM] in
private lemma screenSecondFundForm_eq_smul_of_η_eq_zero
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ) (i : Fin r) {x : M}
    {a b : TangentSpace I x} (ha : C.η x a = 0) (hb : C.η x b = 0) :
    C.screenSecondFundForm i x a b = φ i x * C.nullSecondFundForm i x a b := by
  have hp_a : C.projPBar x a = a := by simp [C.projPBar_apply, ha]
  have hp_b : C.projPBar x b = b := by simp [C.projPBar_apply, hb]
  have hp_pb : C.projPBar x (C.screenProj x b) = C.screenProj x b := by
    simp [C.projPBar_apply, hb]
  have h := ((C.isContactScreenConformalWith_iff φ).mp hCSC).2 i x a b
  rwa [hp_a, hp_b, hp_pb, C.screenSecondFundForm_screenProj_right] at h

/-- Covariant derivative expansion for `h^l_i` on `D ⊕ D'`:
`(∇_u h^l_i)(Y_x, P_x Z_x) = u(h^l_i(Y, P Z)) - h^l_i(P̃(∇_u Y), P_x Z_x) -
  h^l_i(Y_x, P̃(∇_u (P Z))) + u_i(P_x Z_x) η(∇_u Y) + u_i(Y_x) η(∇_u (P Z))`. -/
theorem covDerivNullSecondFundForm_screenProj_eq (hSas : S.IsIndefiniteSasakian)
    {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (i : Fin r) (u : TangentSpace I x) :
    C.covDerivNullSecondFundForm i x u (Y x) (C.screenProj x (Z x)) =
      mvfderiv I (fun y ↦ C.nullSecondFundForm i y (Y y) (C.screenProj y (Z y))) x u -
        C.nullSecondFundForm i x (C.projPBar x (C.inducedConnection Y x u))
          (C.screenProj x (Z x)) -
        C.nullSecondFundForm i x (Y x)
          (C.projPBar x (C.inducedConnection (fun y ↦ C.screenProj y (Z y)) x u)) +
        C.oneFormU i x (C.screenProj x (Z x)) * C.η x (C.inducedConnection Y x u) +
        C.oneFormU i x (Y x) *
          C.η x (C.inducedConnection (fun y ↦ C.screenProj y (Z y)) x u) := by
  let PZ : Π y : M, TangentSpace I y := fun y ↦ C.screenProj y (Z y)
  rw [C.covDerivNullSecondFundForm_apply i hY (C.mdifferentiableAt_screenProj_apply hZ) u]
  have h1 : C.nullSecondFundForm i x (C.inducedConnection Y x u) (PZ x) =
      C.nullSecondFundForm i x (C.projPBar x (C.inducedConnection Y x u)) (PZ x) -
        C.oneFormU i x (PZ x) * C.η x (C.inducedConnection Y x u) := by
    conv_lhs => rw [C.eq_projPBar_add_η_smul_ζ x (C.inducedConnection Y x u)]
    rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, C.nullSecondFundForm_ζ_left hSas]
    ring
  have h2 : C.nullSecondFundForm i x (Y x) (C.inducedConnection PZ x u) =
      C.nullSecondFundForm i x (Y x) (C.projPBar x (C.inducedConnection PZ x u)) -
        C.oneFormU i x (Y x) * C.η x (C.inducedConnection PZ x u) := by
    conv_lhs => rw [C.eq_projPBar_add_η_smul_ζ x (C.inducedConnection PZ x u)]
    rw [map_add, map_smul, smul_eq_mul, C.nullSecondFundForm_ζ hSas]
    ring
  change _ = mvfderiv I (fun y ↦ C.nullSecondFundForm i y (Y y) (PZ y)) x u - _ - _ + _ + _
  rw [h1, h2]; ring

/-- Covariant derivative expansion for `h^*_i` on `D ⊕ D'`: for vector fields `Y, Z` in
`ker η = D ⊕ D'` near `x`,
`(∇_u h^*_i)(Y_x, P_x Z_x) = (u φ_i) h^l_i(Y_x, P_x Z_x) + φ_i (u(h^l_i(Y, P Z)) -
  h^l_i(P̃(∇_u Y), P_x Z_x) - h^l_i(Y_x, P̃(∇^*_u (P Z)))) -
  h^*_i(ζ, P_x Z_x) η(∇_u Y) + v_i(Y_x) η(∇^*_u (P Z))`. -/
theorem covDerivScreenSecondFundForm_screenProj_eq_of_isContactScreenConformalWith
    (hSas : S.IsIndefiniteSasakian) {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hYη : ∀ᶠ y in 𝓝 x, C.η y (Y y) = 0) (hZη : ∀ᶠ y in 𝓝 x, C.η y (Z y) = 0)
    (i : Fin r) (u : TangentSpace I x) :
    C.covDerivScreenSecondFundForm i x u (Y x) (C.screenProj x (Z x)) =
      mvfderiv I (φ i) x u * C.nullSecondFundForm i x (Y x) (C.screenProj x (Z x)) +
        φ i x * (mvfderiv I
            (fun y ↦ C.nullSecondFundForm i y (Y y) (C.screenProj y (Z y))) x u -
          C.nullSecondFundForm i x (C.projPBar x (C.inducedConnection Y x u))
            (C.screenProj x (Z x)) -
          C.nullSecondFundForm i x (Y x)
            (C.projPBar x (C.screenConnection (fun y ↦ C.screenProj y (Z y)) x u))) -
        C.screenSecondFundForm i x (C.ζ x) (C.screenProj x (Z x)) *
          C.η x (C.inducedConnection Y x u) +
        C.oneFormV i x (Y x) *
          C.η x (C.screenConnection (fun y ↦ C.screenProj y (Z y)) x u) := by
  let PZ : Π y : M, TangentSpace I y := fun y ↦ C.screenProj y (Z y)
  have hv : C.η x (Y x) = 0 := hYη.self_of_nhds
  have hpz : C.η x (PZ x) = 0 := by dsimp only [PZ]; rw [C.η_screenProj, hZη.self_of_nhds]
  have hev : (fun y ↦ C.screenSecondFundForm i y (Y y) (PZ y)) =ᶠ[𝓝 x]
      fun y ↦ φ i y * C.nullSecondFundForm i y (Y y) (PZ y) := by
    filter_upwards [hYη, hZη] with y hyY hyZ
    exact C.screenSecondFundForm_eq_smul_of_η_eq_zero hCSC i hyY
      (by dsimp only [PZ]; rw [C.η_screenProj, hyZ])
  have hφ_diff : MDiffAt (φ i) x :=
    (((C.isContactScreenConformalWith_iff φ).mp hCSC).1 i x).mdifferentiableAt (by simp)
  have hder : mvfderiv I (fun y ↦ C.screenSecondFundForm i y (Y y) (PZ y)) x u =
      mvfderiv I (φ i) x u * C.nullSecondFundForm i x (Y x) (PZ x) +
        φ i x * mvfderiv I (fun y ↦ C.nullSecondFundForm i y (Y y) (PZ y)) x u := by
    rw [hev.mvfderiv_eq]
    exact mvfderiv_mul_apply hφ_diff
      (C.mdifferentiableAt_nullSecondFundForm_apply i hY (C.mdifferentiableAt_screenProj_apply hZ))
      u
  have h1 : C.screenSecondFundForm i x (C.inducedConnection Y x u) (PZ x) =
      φ i x * C.nullSecondFundForm i x (C.projPBar x (C.inducedConnection Y x u)) (PZ x) +
        C.screenSecondFundForm i x (C.ζ x) (PZ x) * C.η x (C.inducedConnection Y x u) := by
    conv_lhs => rw [C.eq_projPBar_add_η_smul_ζ x (C.inducedConnection Y x u)]
    rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      C.screenSecondFundForm_eq_smul_of_η_eq_zero hCSC i (C.η_projPBar x _) hpz]
    ring
  have h2 : C.screenSecondFundForm i x (Y x) (C.screenConnection PZ x u) =
      φ i x * C.nullSecondFundForm i x (Y x) (C.projPBar x (C.screenConnection PZ x u)) -
        C.oneFormV i x (Y x) * C.η x (C.screenConnection PZ x u) := by
    conv_lhs => rw [C.eq_projPBar_add_η_smul_ζ x (C.screenConnection PZ x u)]
    rw [map_add, map_smul, smul_eq_mul, C.screenSecondFundForm_ζ hSas,
      C.screenSecondFundForm_eq_smul_of_η_eq_zero hCSC i hv (C.η_projPBar x _)]
    ring
  rw [C.covDerivScreenSecondFundForm_screenProj_apply i hY hZ u]
  change mvfderiv I (fun y ↦ C.screenSecondFundForm i y (Y y) (PZ y)) x u -
      C.screenSecondFundForm i x (C.inducedConnection Y x u) (PZ x) -
      C.screenSecondFundForm i x (Y x) (C.screenConnection PZ x u) = _
  rw [hder, h1, h2]; ring

/-- Pointwise covariant derivative relation on `D ⊕ D'`: for any `u, v, w ∈ T_x M` with
`η(v) = 0` and `η(w) = 0`,
`(∇_u h^*_i)(v, w) - φ_i (∇_u h^l_i)(v, w) = (u φ_i) h^l_i(v, w) +
  (φ_i u_i(v) - v_i(v)) ḡ(df u, φ̄(df w)) + (φ_i u_i(w) + h^*_i(ζ, w)) ḡ(df u, φ̄(df v))`. -/
theorem covDerivScreenSecondFundForm_sub_smul_eq (hSas : S.IsIndefiniteSasakian)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ) (i : Fin r) {x : M}
    (u : TangentSpace I x) {v w : TangentSpace I x} (hv : C.η x v = 0) (hw : C.η x w = 0) :
    C.covDerivScreenSecondFundForm i x u v w -
        φ i x * C.covDerivNullSecondFundForm i x u v w =
      mvfderiv I (φ i) x u * C.nullSecondFundForm i x v w +
        (φ i x * C.oneFormU i x v - C.oneFormV i x v) *
          S.metric (C.f x) (mfderiv I J C.f x u) (S.φ (C.f x) (mfderiv I J C.f x w)) +
        (φ i x * C.oneFormU i x w + C.screenSecondFundForm i x (C.ζ x) w) *
          S.metric (C.f x) (mfderiv I J C.f x u) (S.φ (C.f x) (mfderiv I J C.f x v)) := by
  let Y : Π y : M, TangentSpace I y := fun y ↦ C.projPBar y (FiberBundle.extend EM v y)
  let Z : Π y : M, TangentSpace I y := fun y ↦ C.projPBar y (FiberBundle.extend EM w y)
  have hY : MDiffAt (T% Y) x :=
    C.mdifferentiableAt_projPBar_apply (FiberBundle.mdifferentiableAt_extend I EM v)
  have hZ : MDiffAt (T% Z) x :=
    C.mdifferentiableAt_projPBar_apply (FiberBundle.mdifferentiableAt_extend I EM w)
  have hYx : Y x = v := by simp [Y, C.projPBar_apply, hv]
  have hZx : Z x = w := by simp [Z, C.projPBar_apply, hw]
  have heq : (fun y ↦ C.screenSecondFundForm i y (Y y) (Z y)) =
      fun y ↦ φ i y * C.nullSecondFundForm i y (Y y) (Z y) := funext fun y ↦
    C.screenSecondFundForm_eq_smul_of_η_eq_zero hCSC i (C.η_projPBar y _) (C.η_projPBar y _)
  have hφ_diff : MDiffAt (φ i) x :=
    (((C.isContactScreenConformalWith_iff φ).mp hCSC).1 i x).mdifferentiableAt (by simp)
  have hder : mvfderiv I (fun y ↦ C.screenSecondFundForm i y (Y y) (Z y)) x u =
      mvfderiv I (φ i) x u * C.nullSecondFundForm i x v w +
        φ i x * mvfderiv I (fun y ↦ C.nullSecondFundForm i y (Y y) (Z y)) x u := by
    rw [heq, mvfderiv_mul_apply hφ_diff
      (C.mdifferentiableAt_nullSecondFundForm_apply i hY hZ) u, hYx, hZx]
  have hηY : C.η x (C.inducedConnection Y x u) =
      -S.metric (C.f x) (mfderiv I J C.f x u) (S.φ (C.f x) (mfderiv I J C.f x v)) := by
    have hm := C.mvfderiv_η_sub_inducedConnection hSas hY u
    have h0 : (fun y ↦ C.η y (Y y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ C.η_projPBar y _
    rw [h0, mvfderiv_const, zero_apply, zero_sub, hYx] at hm
    linarith
  have hηZ : C.η x (C.inducedConnection Z x u) =
      -S.metric (C.f x) (mfderiv I J C.f x u) (S.φ (C.f x) (mfderiv I J C.f x w)) := by
    have hm := C.mvfderiv_η_sub_inducedConnection hSas hZ u
    have h0 : (fun y ↦ C.η y (Z y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ C.η_projPBar y _
    rw [h0, mvfderiv_const, zero_apply, zero_sub, hZx] at hm
    linarith
  have hsub1 := C.screenSecondFundForm_sub_smul_of_η_right hSas hCSC i
    (C.inducedConnection Y x u) hw
  have hsub2 := C.screenSecondFundForm_sub_smul_of_η_left hSas hCSC i hv
    (C.inducedConnection Z x u)
  rw [hηY] at hsub1
  rw [hηZ] at hsub2
  rw [← hYx, ← hZx, C.covDerivScreenSecondFundForm_apply i hY hZ u,
    C.covDerivNullSecondFundForm_apply i hY hZ u, hYx, hZx, hder]
  linarith [hsub1, hsub2]

/-! ### 2. Repaired Codazzi–Sasakian and Space-Form Contractions -/

section SpaceForm

variable [T2Space M] [T2Space N]

local instance instIsManifoldTopAddOneNSC : IsManifold J (∞ + 1) N := by
  simpa using ‹IsManifold J ∞ N›
local instance instVBTopNSC : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
  TangentBundle.contMDiffVectorBundle
local instance instContMDiffCovariantDerivativeLeviCivitaSC :
    ContMDiffCovariantDerivative S.metric.leviCivitaConnection ∞ :=
  S.metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

omit [FiniteDimensional ℝ EM] [T2Space M] in
private lemma cov_curvatureTensor_eq (x : M) (u v w : TangentSpace I x) :
    S.cov.curvatureTensor (C.f x)
        (mfderiv I J C.f x u) (mfderiv I J C.f x v) (mfderiv I J C.f x w) =
      S.metric.leviCivitaConnection.curvatureTensor (C.f x)
        (mfderiv I J C.f x u) (mfderiv I J C.f x v) (mfderiv I J C.f x w) := by
  have hfn : ∀ (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
      [ContMDiffCovariantDerivative cov ∞],
      cov = S.cov →
        cov.curvatureTensor (C.f x) (mfderiv I J C.f x u) (mfderiv I J C.f x v)
          (mfderiv I J C.f x w) =
          S.cov.curvatureTensor (C.f x) (mfderiv I J C.f x u) (mfderiv I J C.f x v)
            (mfderiv I J C.f x w) := by
    rintro cov _ rfl; congr
  exact (hfn _ S.cov_def.symm).symm

/-- Repaired Codazzi–Sasakian curvature identity on `D ⊕ D'`, including the radical shape-operator
contraction `∑_k (h^l_k(u, P z) θ_i(A_{N_k} v) - h^l_k(v, P z) θ_i(A_{N_k} u))`. -/
theorem codazzi_sasakian_repaired (hSas : S.IsIndefiniteSasakian)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ) (i : Fin r) {x : M}
    {u v z : TangentSpace I x} (hu : C.η x u = 0) (hv : C.η x v = 0) (hz : C.η x z = 0) :
    let w := C.screenProj x z
    S.metric (C.f x)
        (S.cov.curvatureTensor (C.f x)
          (mfderiv I J C.f x u) (mfderiv I J C.f x v) (mfderiv I J C.f x w))
        (C.N i x) -
      φ i x * S.metric (C.f x)
        (S.cov.curvatureTensor (C.f x)
          (mfderiv I J C.f x u) (mfderiv I J C.f x v) (mfderiv I J C.f x w))
        (mfderiv I J C.f x (C.ξ i x)) =
      mvfderiv I (φ i) x u * C.nullSecondFundForm i x v w -
        mvfderiv I (φ i) x v * C.nullSecondFundForm i x u w +
        (φ i x * C.oneFormU i x v - C.oneFormV i x v) *
          S.metric (C.f x) (mfderiv I J C.f x u) (S.φ (C.f x) (mfderiv I J C.f x w)) -
        (φ i x * C.oneFormU i x u - C.oneFormV i x u) *
          S.metric (C.f x) (mfderiv I J C.f x v) (S.φ (C.f x) (mfderiv I J C.f x w)) +
        2 * (φ i x * C.oneFormU i x w + C.screenSecondFundForm i x (C.ζ x) w) *
          S.metric (C.f x) (mfderiv I J C.f x u) (S.φ (C.f x) (mfderiv I J C.f x v)) +
        ∑ j, φ j x * (C.transversalForm i j x v * C.nullSecondFundForm j x u w -
          C.transversalForm i j x u * C.nullSecondFundForm j x v w) -
        ∑ j, φ i x * (C.transversalForm j i x u * C.nullSecondFundForm j x v w -
          C.transversalForm j i x v * C.nullSecondFundForm j x u w) +
        ∑ k, (C.nullSecondFundForm k x u w * C.oneFormTheta i x (C.nullShapeOp k x v) -
          C.nullSecondFundForm k x v w * C.oneFormTheta i x (C.nullShapeOp k x u)) := by
  intro w
  have hw : C.η x w = 0 := by dsimp only [w]; rw [C.η_screenProj, hz]
  rw [C.cov_curvatureTensor_eq x u v w, C.metric_ambient_curvatureTensor_N_screenProj_eq i x u v z,
    C.metric_ambient_curvatureTensor_ξ_eq i x u v w]
  have hd1 := C.covDerivScreenSecondFundForm_sub_smul_eq hSas hCSC i u hv hw
  have hd2 := C.covDerivScreenSecondFundForm_sub_smul_eq hSas hCSC i v hu hw
  have hskew : S.metric (C.f x) (mfderiv I J C.f x v) (S.φ (C.f x) (mfderiv I J C.f x u)) =
      -S.metric (C.f x) (mfderiv I J C.f x u) (S.φ (C.f x) (mfderiv I J C.f x v)) := by
    rw [S.metric.apply_comm, S.metric_φ_left]
  have hsum1 : ∑ j, (C.transversalForm i j x v * C.screenSecondFundForm j x u w -
        C.transversalForm i j x u * C.screenSecondFundForm j x v w) =
      ∑ j, φ j x * (C.transversalForm i j x v * C.nullSecondFundForm j x u w -
        C.transversalForm i j x u * C.nullSecondFundForm j x v w) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [C.screenSecondFundForm_eq_smul_of_η_eq_zero hCSC j hu hw,
      C.screenSecondFundForm_eq_smul_of_η_eq_zero hCSC j hv hw]
    ring
  have hsum2 : φ i x * ∑ j, (C.transversalForm j i x u * C.nullSecondFundForm j x v w -
        C.transversalForm j i x v * C.nullSecondFundForm j x u w) =
      ∑ j, φ i x * (C.transversalForm j i x u * C.nullSecondFundForm j x v w -
        C.transversalForm j i x v * C.nullSecondFundForm j x u w) := Finset.mul_sum ..
  rw [hskew] at hd2
  change (C.covDerivScreenSecondFundForm i x u v w -
        C.covDerivScreenSecondFundForm i x v u w + _ + _) -
      φ i x * (C.covDerivNullSecondFundForm i x u v w -
        C.covDerivNullSecondFundForm i x v u w + _) = _
  rw [hsum1, mul_add, hsum2]
  dsimp only [w] at hd1 hd2 ⊢
  linear_combination hd1 - hd2

omit [FiniteDimensional ℝ EM] [T2Space M] [T2Space N] in
private lemma metric_φ_pushforward_N (i : Fin r) (x : M) (a : TangentSpace I x) :
    S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x a)) (C.N i x) = C.oneFormV i x a := by
  rw [S.metric_φ_left, ← map_neg, ← C.mfderiv_U, ← inducedMetricCLM_apply, ← C.oneFormV_apply]

omit [FiniteDimensional ℝ EM] [T2Space M] [T2Space N] in
private lemma metric_φ_pushforward_ξ (i : Fin r) (x : M) (a : TangentSpace I x) :
    S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x a)) (mfderiv I J C.f x (C.ξ i x)) =
      C.oneFormU i x a := by
  rw [S.metric_φ_left, ← map_neg, ← C.mfderiv_V, ← inducedMetricCLM_apply, ← C.oneFormU_apply]

omit [FiniteDimensional ℝ EM] [T2Space M] [T2Space N] in
private lemma metric_ξ_φ_pushforward (j : Fin r) (x : M) (a : TangentSpace I x) :
    S.metric (C.f x) (mfderiv I J C.f x (C.ξ j x)) (S.φ (C.f x) (mfderiv I J C.f x a)) =
      C.oneFormU j x a := by
  rw [S.metric.apply_comm, C.metric_φ_pushforward_ξ]

omit [FiniteDimensional ℝ EM] [T2Space M] in
private lemma spaceForm_curvature_N_sub_φ_ξ_eq {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    (φ : Fin r → M → ℝ) (i j : Fin r) {x : M} {v z : TangentSpace I x}
    (hv : C.η x v = 0) (hz : C.η x z = 0) :
    let w := C.screenProj x z
    S.metric (C.f x)
        (S.cov.curvatureTensor (C.f x)
          (mfderiv I J C.f x (C.ξ j x)) (mfderiv I J C.f x v) (mfderiv I J C.f x w))
        (C.N i x) -
      φ i x * S.metric (C.f x)
        (S.cov.curvatureTensor (C.f x)
          (mfderiv I J C.f x (C.ξ j x)) (mfderiv I J C.f x v) (mfderiv I J C.f x w))
        (mfderiv I J C.f x (C.ξ i x)) =
      (c + 3) / 4 * inducedMetricCLM S.metric C.f x v w * (if j = i then 1 else 0) +
        (c - 1) / 4 * (C.oneFormU j x w * C.oneFormV i x v +
          2 * C.oneFormU j x v * C.oneFormV i x w) -
        (c - 1) / 4 * φ i x * (C.oneFormU j x w * C.oneFormU i x v +
          2 * C.oneFormU j x v * C.oneFormU i x w) := by
  intro w
  have hw : C.η x w = 0 := by dsimp only [w]; rw [C.η_screenProj, hz]
  have hηξ : S.η (C.f x) (mfderiv I J C.f x (C.ξ j x)) = 0 := C.η_mfderiv_ξ j x
  have hηv : S.η (C.f x) (mfderiv I J C.f x v) = 0 := by rw [← C.η_apply, hv]
  have hηw : S.η (C.f x) (mfderiv I J C.f x w) = 0 := by rw [← C.η_apply, hw]
  have hgξw : S.metric (C.f x) (mfderiv I J C.f x (C.ξ j x)) (mfderiv I J C.f x w) = 0 :=
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (C.ξ_mem_radicalSubspace j x) w
  have hφξ_w : S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x (C.ξ j x)))
      (mfderiv I J C.f x w) = -C.oneFormU j x w := by
    rw [S.metric_φ_left, C.metric_ξ_φ_pushforward]
  have hφξ_v : S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x (C.ξ j x)))
      (mfderiv I J C.f x v) = -C.oneFormU j x v := by
    rw [S.metric_φ_left, C.metric_ξ_φ_pushforward]
  have hφξ_N : S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x (C.ξ j x))) (C.N i x) = 0 := by
    rw [S.metric_φ_left, ← map_neg, ← C.mfderiv_U, S.metric.apply_comm]
    exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right (C.U i x)
      (C.ξ_mem_radicalSubspace j x)
  have hφξ_ξ : S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x (C.ξ j x)))
      (mfderiv I J C.f x (C.ξ i x)) = 0 := by
    rw [C.metric_φ_pushforward_ξ, C.oneFormU_ξ]
  have hg_ξi (a : TangentSpace I x) :
      S.metric (C.f x) (mfderiv I J C.f x a) (mfderiv I J C.f x (C.ξ i x)) = 0 :=
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right a (C.ξ_mem_radicalSubspace i x)
  rw [hSF.curvatureTensor_eq (C.f x) (mfderiv I J C.f x (C.ξ j x))
    (mfderiv I J C.f x v) (mfderiv I J C.f x w)]
  simp only [hηξ, hηv, hηw, hgξw, hφξ_w, hφξ_v, mul_zero, sub_zero, zero_sub, zero_smul,
    add_zero, zero_add, map_add, map_sub, map_smul, add_apply, sub_apply,
    smul_apply, smul_eq_mul, C.metric_ξ_N, hg_ξi, hφξ_N, hφξ_ξ, C.metric_φ_pushforward_N,
    C.metric_φ_pushforward_ξ, ← inducedMetricCLM_apply]
  ring

/-- Repaired indefinite Sasakian space-form Codazzi contraction along `ξ_j` in `M̄(c)`. -/
theorem codazzi_spaceForm_ξ_repaired {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ) (i j : Fin r) {x : M}
    {v z : TangentSpace I x} (hv : C.η x v = 0) (hz : C.η x z = 0) :
    let w := C.screenProj x z
    (c + 3) / 4 * inducedMetricCLM S.metric C.f x v w * (if j = i then 1 else 0) +
        (c - 1) / 4 * (C.oneFormU j x w * C.oneFormV i x v +
          2 * C.oneFormU j x v * C.oneFormV i x w) -
        (c - 1) / 4 * φ i x * (C.oneFormU j x w * C.oneFormU i x v +
          2 * C.oneFormU j x v * C.oneFormU i x w) =
      mvfderiv I (φ i) x (C.ξ j x) * C.nullSecondFundForm i x v w -
        mvfderiv I (φ i) x v * C.nullSecondFundForm i x (C.ξ j x) w +
        (φ i x * C.oneFormU i x v - C.oneFormV i x v) * C.oneFormU j x w +
        2 * (φ i x * C.oneFormU i x w + C.screenSecondFundForm i x (C.ζ x) w) *
          C.oneFormU j x v +
        ∑ k, φ k x * (C.transversalForm i k x v * C.nullSecondFundForm k x (C.ξ j x) w -
          C.transversalForm i k x (C.ξ j x) * C.nullSecondFundForm k x v w) -
        ∑ k, φ i x * (C.transversalForm k i x (C.ξ j x) * C.nullSecondFundForm k x v w -
          C.transversalForm k i x v * C.nullSecondFundForm k x (C.ξ j x) w) +
        ∑ k, (C.nullSecondFundForm k x (C.ξ j x) w * C.oneFormTheta i x (C.nullShapeOp k x v) -
          C.nullSecondFundForm k x v w * C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x))) := by
  intro w
  have h1 := C.spaceForm_curvature_N_sub_φ_ξ_eq hSF φ i j hv hz
  have h2 := C.codazzi_sasakian_repaired hSF.isIndefiniteSasakian hCSC i (C.η_ξ j x) hv hz
  dsimp only at h1 h2
  rw [← h1, h2, C.metric_ξ_φ_pushforward, C.metric_ξ_φ_pushforward, C.oneFormU_ξ, C.oneFormV_ξ]
  ring

private lemma ite_eq_comm (a b : Fin r) :
    (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 :=
  ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)

omit [FiniteDimensional ℝ EM] [T2Space M] [T2Space N] in
private lemma transversal_sum_combine (φ : Fin r → M → ℝ) (i j l : Fin r) (x : M) :
    ∑ k, φ k x * -(C.transversalForm i k x (C.ξ j x) *
        C.nullSecondFundForm k x (C.V l x) (C.U l x)) =
      ∑ k, φ i x * (C.transversalForm k i x (C.ξ j x) *
          C.nullSecondFundForm k x (C.V l x) (C.U l x)) -
        ∑ k, (φ k x * C.transversalForm i k x (C.ξ j x) +
            φ i x * C.transversalForm k i x (C.ξ j x)) *
          C.nullSecondFundForm k x (C.V l x) (C.U l x) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [FiniteDimensional ℝ EM] [T2Space M] [T2Space N] in
private lemma shapeOp_sum_comm (i j l : Fin r) (x : M) :
    ∑ k, C.nullSecondFundForm k x (C.V l x) (C.U l x) *
        C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) =
      ∑ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) *
        C.nullSecondFundForm k x (C.V l x) (C.U l x) :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

/-- Repaired `(V_l, U_l)` space-form contraction in `M̄(c)`:
`((c + 3) / 4) (δ_{ij} + δ_{li} δ_{lj}) = (ξ_j φ_i) h^l_i(V_l, U_l) -
  ∑_k (φ_k τ_{ik}(ξ_j) + φ_i τ_{ki}(ξ_j)) h^l_k(V_l, U_l) -
  ∑_k θ_i(A_{N_k} ξ_j) h^l_k(V_l, U_l)`. -/
theorem spaceForm_pair_V_U_repaired {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    (i j l : Fin r) (x : M) :
    (c + 3) / 4 * ((if i = j then 1 else 0) +
        (if l = i then 1 else 0) * (if l = j then 1 else 0)) =
      mvfderiv I (φ i) x (C.ξ j x) * C.nullSecondFundForm i x (C.V l x) (C.U l x) -
        ∑ k, (φ k x * C.transversalForm i k x (C.ξ j x) +
            φ i x * C.transversalForm k i x (C.ξ j x)) *
          C.nullSecondFundForm k x (C.V l x) (C.U l x) -
        ∑ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) *
          C.nullSecondFundForm k x (C.V l x) (C.U l x) := by
  have h := C.codazzi_spaceForm_ξ_repaired hSF hCSC i j (C.η_V l x) (C.η_U l x)
  dsimp only at h
  rw [C.screenProj_U] at h
  simp only [C.inducedMetric_V_U, ↓reduceIte, C.oneFormU_U, C.oneFormU_V, C.oneFormV_V,
    C.oneFormV_U, C.nullSecondFundForm_ξ_U_eq_zero hSF.isIndefiniteSasakian hCSC, mul_zero,
    zero_mul, add_zero, sub_zero, zero_sub, Finset.sum_neg_distrib] at h
  rw [ite_eq_comm j i, ite_eq_comm i l, ite_eq_comm j l,
    C.transversal_sum_combine φ i j l x, C.shapeOp_sum_comm i j l x] at h
  linear_combination h

/-- Repaired diagonal `(V_i, U_i)` space-form contraction yielding `((c + 3) / 2) δ_{ij}` on the
left-hand side. -/
theorem spaceForm_pair_V_U_diag_repaired {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    (i j : Fin r) (x : M) :
    (c + 3) / 2 * (if i = j then 1 else 0) =
      C.conformalFactorDiffEqLHS φ i j x -
        ∑ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) *
          C.nullSecondFundForm k x (C.V i x) (C.U i x) := by
  have h := C.spaceForm_pair_V_U_repaired hSF hCSC i j i x
  simp only [↓reduceIte, one_mul] at h
  rw [C.conformalFactorDiffEqLHS_def]
  linarith

/-- Repaired `(U_l, V_l)` space-form contraction yielding `((c + 3) / 4) (δ_{ij} + 2 δ_{li} δ_{lj})`
against the same right-hand side as `spaceForm_pair_V_U_repaired`. -/
theorem spaceForm_pair_U_V_repaired {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    (i j l : Fin r) (x : M) :
    (c + 3) / 4 * ((if i = j then 1 else 0) +
        2 * (if l = i then 1 else 0) * (if l = j then 1 else 0)) =
      mvfderiv I (φ i) x (C.ξ j x) * C.nullSecondFundForm i x (C.V l x) (C.U l x) -
        ∑ k, (φ k x * C.transversalForm i k x (C.ξ j x) +
            φ i x * C.transversalForm k i x (C.ξ j x)) *
          C.nullSecondFundForm k x (C.V l x) (C.U l x) -
        ∑ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) *
          C.nullSecondFundForm k x (C.V l x) (C.U l x) := by
  have h := C.codazzi_spaceForm_ξ_repaired hSF hCSC i j (C.η_U l x) (C.η_V l x)
  dsimp only at h
  rw [C.screenProj_V] at h
  simp only [C.inducedMetric_U_V, ↓reduceIte, C.oneFormU_V, C.oneFormU_U, C.oneFormV_U,
    C.oneFormV_V, C.screenSecondFundForm_ζ_V hSF.isIndefiniteSasakian,
    C.nullSecondFundForm_ξ_V_all_eq_zero hSF.isIndefiniteSasakian, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, zero_sub, Finset.sum_neg_distrib] at h
  have hcomm (k : Fin r) :
      C.nullSecondFundForm k x (C.U l x) (C.V l x) =
        C.nullSecondFundForm k x (C.V l x) (C.U l x) := C.nullSecondFundForm_comm k x ..
  simp_rw [hcomm] at h
  rw [ite_eq_comm j i, ite_eq_comm i l, ite_eq_comm j l,
    C.transversal_sum_combine φ i j l x, C.shapeOp_sum_comm i j l x] at h
  linear_combination h

/-- Repaired diagonal `(U_i, V_i)` space-form contraction yielding `(3 / 4) (c + 3) δ_{ij}` on the
left-hand side. -/
theorem spaceForm_pair_U_V_diag_repaired {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    (i j : Fin r) (x : M) :
    (3 / 4 : ℝ) * (c + 3) * (if i = j then 1 else 0) =
      C.conformalFactorDiffEqLHS φ i j x -
        ∑ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) *
          C.nullSecondFundForm k x (C.V i x) (C.U i x) := by
  have h := C.spaceForm_pair_U_V_repaired hSF hCSC i j i x
  simp only [↓reduceIte, mul_one] at h
  rw [C.conformalFactorDiffEqLHS_def]
  linarith

/-! ### 3. Space-Form Curvature, Differential System, Curvature Tensor, and Nonexistence -/

/-- If a nonempty contact coisotropic `r`-null submanifold, tangent to `ζ`, of an indefinite
Sasakian space form `M̄(c)` is contact screen conformal, then `c = -3`. -/
theorem spaceForm_curvature_eq_neg_three [Nonempty M]
    {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c) (hCSC : C.IsContactScreenConformal) :
    c = -3 := by
  obtain ⟨φ, hφ⟩ := C.isContactScreenConformal_iff.mp hCSC
  obtain ⟨x⟩ := ‹Nonempty M›
  let i₀ : Fin r := ⟨0, C.hr⟩
  have h73 := C.spaceForm_pair_V_U_diag_repaired hSF hφ i₀ i₀ x
  have h74 := C.spaceForm_pair_U_V_diag_repaired hSF hφ i₀ i₀ x
  simp only [↓reduceIte, mul_one] at h73 h74
  linarith

/-- Repaired conformal-factor differential equation for arbitrary radical rank `r ≥ 1`:
`(ξ_j φ_i) h^l_i(V_i, U_i) - ∑_k (φ_k τ_{ik}(ξ_j) + φ_i τ_{ki}(ξ_j)) h^l_k(V_i, U_i) -
  ∑_k θ_i(A_{N_k} ξ_j) h^l_k(V_i, U_i) = 0`. -/
theorem conformalFactor_diffEq_repaired {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    (i j : Fin r) (x : M) :
    C.conformalFactorDiffEqLHS φ i j x -
      ∑ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) *
        C.nullSecondFundForm k x (C.V i x) (C.U i x) = 0 := by
  have : Nonempty M := ⟨x⟩
  have hc : c = -3 :=
    C.spaceForm_curvature_eq_neg_three hSF (C.isContactScreenConformal_iff.mpr ⟨φ, hCSC⟩)
  have h73 := C.spaceForm_pair_V_U_diag_repaired hSF hCSC i j x
  rw [hc] at h73
  linarith

/-- Equivalent solved form of `conformalFactor_diffEq_repaired` for `conformalFactorDiffEqLHS`. -/
theorem conformalFactorDiffEqLHS_eq {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    (i j : Fin r) (x : M) :
    C.conformalFactorDiffEqLHS φ i j x =
      ∑ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) *
        C.nullSecondFundForm k x (C.V i x) (C.U i x) :=
  sub_eq_zero.mp (C.conformalFactor_diffEq_repaired hSF hCSC i j x)

/-- Whenever the radical shape-operator pairings `θ_i(A_{N_k} ξ_j)` vanish at `x`, the
differential equation `conformalFactorDiffEqLHS = 0` holds without extra terms. -/
theorem conformalFactor_diffEq_of_oneFormTheta_nullShapeOp_eq_zero
    {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    {i j : Fin r} {x : M}
    (hθ : ∀ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) = 0) :
    C.conformalFactorDiffEqLHS φ i j x = 0 := by
  rw [C.conformalFactorDiffEqLHS_eq hSF hCSC i j x]
  simp [hθ]

/-- Rank-one specialization (`r = 1`): skew-symmetry `θ_i(A_{N_i} ξ_j) = 0` forces
`conformalFactorDiffEqLHS = 0` unconditionally. -/
theorem conformalFactor_diffEq_rank_one {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ)
    (hr1 : r = 1) (i j : Fin r) (x : M) :
    C.conformalFactorDiffEqLHS φ i j x = 0 := by
  refine C.conformalFactor_diffEq_of_oneFormTheta_nullShapeOp_eq_zero hSF hCSC fun k ↦ ?_
  have hki : k = i := Fin.ext (by omega)
  rw [hki, C.oneFormTheta_nullShapeOp_self]

/-- Explicit induced curvature tensor formula for any contact screen conformal coisotropic `r`-null
submanifold, tangent to `ζ`, of an indefinite Sasakian space form `M̄(c)`. -/
theorem curvatureTensor_eq_of_isContactScreenConformal
    {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c) (hCSC : C.IsContactScreenConformal)
    (x : M) (u v w : TangentSpace I x) :
    C.inducedConnection.curvatureTensor x u v w =
      -∑ i, (C.nullSecondFundForm i x u w • C.nullShapeOp i x v -
          C.nullSecondFundForm i x v w • C.nullShapeOp i x u) -
        (C.η x u * C.η x w) • v + (C.η x v * C.η x w) • u -
        (inducedMetricCLM S.metric C.f x u w * C.η x v) • C.ζ x +
        (inducedMetricCLM S.metric C.f x v w * C.η x u) • C.ζ x -
        S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x v)) (mfderiv I J C.f x w) • C.φ x u +
        S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x u)) (mfderiv I J C.f x w) • C.φ x v +
        (2 * S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x u)) (mfderiv I J C.f x v)) •
          C.φ x w := by
  have : Nonempty M := ⟨x⟩
  have hc : c = -3 := C.spaceForm_curvature_eq_neg_three hSF hCSC
  have hSF3 : S.IsIndefiniteSasakianSpaceForm (-3) := hc ▸ hSF
  rw [C.curvatureTensor_inducedConnection_eq x u v w, ← C.cov_curvatureTensor_eq x u v w,
    hSF3.curvatureTensor_eq_of_neg_three (C.f x)
      (mfderiv I J C.f x u) (mfderiv I J C.f x v) (mfderiv I J C.f x w)]
  simp only [map_add, map_sub, map_smul, C.tangentialProj_mfderiv, ← C.ζ_def, ← C.φ_apply,
    ← C.η_apply, ← inducedMetricCLM_apply]
  module

/-- Full space-form classification: any nonempty contact screen conformal coisotropic `r`-null
submanifold, tangent to `ζ`, of an indefinite Sasakian space form `M̄(c)` forces `c = -3`, satisfies
the repaired differential system, and has the explicit induced curvature tensor formula. -/
theorem contactScreenConformal_spaceForm_classification [Nonempty M]
    {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c)
    {φ : Fin r → M → ℝ} (hCSC : C.IsContactScreenConformalWith φ) :
    c = -3 ∧
      (∀ (i j : Fin r) (x : M),
        C.conformalFactorDiffEqLHS φ i j x -
          ∑ k, C.oneFormTheta i x (C.nullShapeOp k x (C.ξ j x)) *
            C.nullSecondFundForm k x (C.V i x) (C.U i x) = 0) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        C.inducedConnection.curvatureTensor x u v w =
          -∑ i, (C.nullSecondFundForm i x u w • C.nullShapeOp i x v -
              C.nullSecondFundForm i x v w • C.nullShapeOp i x u) -
            (C.η x u * C.η x w) • v + (C.η x v * C.η x w) • u -
            (inducedMetricCLM S.metric C.f x u w * C.η x v) • C.ζ x +
            (inducedMetricCLM S.metric C.f x v w * C.η x u) • C.ζ x -
            S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x v)) (mfderiv I J C.f x w) • C.φ x u +
            S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x u)) (mfderiv I J C.f x w) • C.φ x v +
            (2 * S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x u)) (mfderiv I J C.f x v)) •
              C.φ x w) := by
  have hCSC' : C.IsContactScreenConformal := C.isContactScreenConformal_iff.mpr ⟨φ, hCSC⟩
  exact ⟨C.spaceForm_curvature_eq_neg_three hSF hCSC',
    C.conformalFactor_diffEq_repaired hSF hCSC,
    C.curvatureTensor_eq_of_isContactScreenConformal hSF hCSC'⟩

/-- Nonexistence in `M̄(c)` for `c ≠ -3`: a nonempty contact coisotropic `r`-null submanifold,
tangent to `ζ`, of an indefinite Sasakian space form `M̄(c)` with `c ≠ -3` cannot be contact screen
conformal. -/
theorem not_isContactScreenConformal_of_ne_neg_three [Nonempty M]
    {c : ℝ} (hSF : S.IsIndefiniteSasakianSpaceForm c) (hc : c ≠ -3) :
    ¬ C.IsContactScreenConformal :=
  fun hCSC ↦ hc (C.spaceForm_curvature_eq_neg_three hSF hCSC)

end SpaceForm

end CovariantDerivatives

end ContactCoisotropicRigging

section Nonexistence

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- Existential nonexistence: there does not exist any nonempty contact screen conformal coisotropic
`r`-null submanifold, tangent to `ζ`, of an indefinite Sasakian space form `M̄(c)` with `c ≠ -3`. -/
theorem not_exists_isContactScreenConformal_of_ne_neg_three
    [Nonempty M] [T2Space M] [T2Space N]
    {S : IndefiniteAlmostContactMetricStructure J N} {c : ℝ}
    (hSF : S.IsIndefiniteSasakianSpaceForm c) (hc : c ≠ -3) :
    ¬ ∃ (r : ℕ) (C : ContactCoisotropicRigging (I := I) (M := M) S r),
      C.IsContactScreenConformal := by
  rintro ⟨r, C, hCSC⟩
  exact C.not_isContactScreenConformal_of_ne_neg_three hSF hc hCSC

end Nonexistence

end Papers.arxiv_1911_02956

end
