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
public import Papers.arxiv_1911_02956.LocallyScreenConformal

import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Nonexistence of Screen Locally Conformal Contact Submanifolds and Screen Integrability

Formalizes in Lean with standard axioms **Theorem 3.3** and **Theorem 3.5** of Section 3
(lines 184–233) of Samuel Ssekajja, *On contact screen conformal null submanifolds*
(`arXiv:1911.02956v1`):

- **Theorem 3.3**: there does not exist any screen locally conformal coisotropic `r`-null
  submanifold `(M, g, S(TM))`, tangent to the characteristic vector field `ζ` (with
  `ζ ∈ Γ(S(TM))`, `φ̄(Rad TM) ⊆ S(TM)`, and `φ̄(ltr(TM)) ⊆ S(TM)`), of an indefinite Sasakian
  manifold `(N, φ̄, ζ, η, ḡ)`. Both contradiction routes in `main.tex` (evaluating Eq. (3.2) at
  `X = V_j` to obtain `-δ_{ij} = 0` unconditionally, and at `X = U_j` to force `φ_i = 0`) are
  established explicitly.
- **Contact locally screen conformal API**: projection and vector-field characterizations of
  Definition 3.4 (Eqs. (3.5)–(3.6)).
- **Theorem 3.5**: on a contact locally screen conformal coisotropic `r`-null submanifold of an
  indefinite Sasakian manifold, the skew-symmetric part of `h^*_i` on `S(TM)` satisfies Eq. (3.7)
  and the screen distribution `S(TM)` is involutive (and, when `M` is boundaryless, admits smooth
  integral manifolds through every point) if and only if `h^*_i(ζ, P X) = -v_i(X)` for all
  `i ∈ {1, …, r}` and `X ∈ Γ(TM)`.

## Main declarations

- `ContactCoisotropicRigging.oneFormV_eq_mul_oneFormU_of_isScreenLocallyConformalWith`,
  `ContactCoisotropicRigging.neg_kronecker_eq_zero_of_isScreenLocallyConformalWith`,
  `ContactCoisotropicRigging.conformalFactor_eq_zero_of_isScreenLocallyConformalWith`:
  Eq. (3.2) and its evaluations on `V_j` and `U_i`.
- `ContactCoisotropicRigging.not_isScreenLocallyConformal`,
  `Papers.arxiv_1911_02956.not_exists_isScreenLocallyConformal`: **Theorem 3.3**.
- `ContactCoisotropicRigging.isContactScreenConformalWith_iff_contMDiffOn_vectorField`:
  smooth vector-field characterization of Definition 3.4 (Eq. (3.5)).
- `ContactCoisotropicRigging.screenSecondFundForm_sub_comm_of_mem_screen`,
  `ContactCoisotropicRigging.screenSecondFundForm_sub_comm`: skew-symmetry formula Eq. (3.7).
- `ContactCoisotropicRigging.isInvolutiveDistribution_screen_iff_of_isContactScreenConformal`,
  `ContactCoisotropicRigging.nullShapeOp_symm_on_screen_iff_of_isContactScreenConformal`,
  `ContactCoisotropicRigging.forall_exists_integralManifold_screen_iff_of_isContactScreenConformal`:
  **Theorem 3.5** and its shape-operator and Frobenius integral-manifold equivalences.

## Source correspondence

- `main.tex`, Section 3, lines 184–233:
  - Theorem 3.3 (Eq. (3.2), lines 184–194):
    `oneFormV_eq_mul_oneFormU_of_isScreenLocallyConformalWith`,
    `conformalFactor_eq_zero_of_isScreenLocallyConformalWith`,
    `not_isScreenLocallyConformal`, `not_exists_isScreenLocallyConformal`.
  - Definition 3.4 vector-field API (Eqs. (3.5)–(3.6), lines 208–221):
    `IsContactScreenConformalWith.screenSecondFundForm_screenProj_eq`,
    `IsContactScreenConformalWith.screenSecondFundForm_eq`,
    `isContactScreenConformalWith_iff_contMDiffOn_vectorField`.
  - Theorem 3.5 (Eq. (3.7), lines 222–233):
    `screenSecondFundForm_sub_comm_of_mem_screen`,
    `isInvolutiveDistribution_screen_iff_of_isContactScreenConformal`,
    `nullShapeOp_symm_on_screen_iff_of_isContactScreenConformal`,
    `forall_exists_integralManifold_screen_iff_of_isContactScreenConformal`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Nonexistence of Screen Locally Conformal Contact Submanifolds -/

namespace ContactCoisotropicRigging

section Nonexistence

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentMSC (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x
local instance instIsNormableSpaceTangentNSC (y : N) : IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y

variable {S : IndefiniteAlmostContactMetricStructure J N} {r : ℕ}
  (C : ContactCoisotropicRigging (I := I) (M := M) S r)

/-- Full second-fundamental-form chain along `ζ` under `IsIndefiniteSasakian` and
`IsScreenLocallyConformalWith φ`: `-v_i(u) = h^*_i(u, ζ) = φ_i(x) h^l_i(u, ζ) = -φ_i(x) u_i(u)`
for every `u ∈ T_x M`. -/
theorem screenSecondFundForm_ζ_chain_of_isScreenLocallyConformalWith
    (hSas : S.IsIndefiniteSasakian) {φ : Fin r → M → ℝ}
    (hSLC : C.IsScreenLocallyConformalWith φ) (i : Fin r) (x : M) (u : TangentSpace I x) :
    -C.oneFormV i x u = C.screenSecondFundForm i x u (C.ζ x) ∧
      C.screenSecondFundForm i x u (C.ζ x) = φ i x * C.nullSecondFundForm i x u (C.ζ x) ∧
      φ i x * C.nullSecondFundForm i x u (C.ζ x) = -φ i x * C.oneFormU i x u := by
  refine ⟨(C.screenSecondFundForm_ζ hSas i x u).symm, ?_, ?_⟩
  · conv_lhs => rw [← C.screenProj_ζ x]
    exact hSLC.screenSecondFundForm_screenProj_eq i x u (C.ζ x)
  · rw [C.nullSecondFundForm_ζ hSas, mul_neg, neg_mul]

/-- Under `IsIndefiniteSasakian` and `IsScreenLocallyConformalWith φ`,
`-v_i(u) = -φ_i(x) u_i(u)` for all `i`, `x`, and `u ∈ T_x M`. -/
theorem oneFormV_eq_mul_oneFormU_of_isScreenLocallyConformalWith
    (hSas : S.IsIndefiniteSasakian) {φ : Fin r → M → ℝ}
    (hSLC : C.IsScreenLocallyConformalWith φ) (i : Fin r) (x : M) (u : TangentSpace I x) :
    -C.oneFormV i x u = -φ i x * C.oneFormU i x u := by
  obtain ⟨h1, h2, h3⟩ :=
    C.screenSecondFundForm_ζ_chain_of_isScreenLocallyConformalWith hSas hSLC i x u
  exact h1.trans (h2.trans h3)

/-- Sign-cancelled form `v_i(u) = φ_i(x) u_i(u)` under `IsIndefiniteSasakian` and
`IsScreenLocallyConformalWith φ`. -/
theorem oneFormV_eq_φ_mul_oneFormU_of_isScreenLocallyConformalWith
    (hSas : S.IsIndefiniteSasakian) {φ : Fin r → M → ℝ}
    (hSLC : C.IsScreenLocallyConformalWith φ) (i : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormV i x u = φ i x * C.oneFormU i x u := by
  have h := C.oneFormV_eq_mul_oneFormU_of_isScreenLocallyConformalWith hSas hSLC i x u
  linarith

/-- Setting `u = V_j(x)` in `-v_i(u) = -φ_i(x) u_i(u)` yields `-δ_{ij} = 0` for all
`i, j ∈ Fin r`. -/
theorem neg_kronecker_eq_zero_of_isScreenLocallyConformalWith
    (hSas : S.IsIndefiniteSasakian) {φ : Fin r → M → ℝ}
    (hSLC : C.IsScreenLocallyConformalWith φ) (i j : Fin r) (x : M) :
    -(if i = j then (1 : ℝ) else 0) = 0 := by
  have h := C.oneFormV_eq_mul_oneFormU_of_isScreenLocallyConformalWith hSas hSLC i x (C.V j x)
  rwa [C.oneFormV_V, C.oneFormU_V, mul_zero] at h

/-- Setting `u = U_i(x)` in `-v_i(u) = -φ_i(x) u_i(u)` forces `φ_i(x) = 0` at every point
`x : M` (contradicting any nonvanishing condition on `φ_i`). -/
theorem conformalFactor_eq_zero_of_isScreenLocallyConformalWith
    (hSas : S.IsIndefiniteSasakian) {φ : Fin r → M → ℝ}
    (hSLC : C.IsScreenLocallyConformalWith φ) (i : Fin r) (x : M) :
    φ i x = 0 := by
  have h := C.oneFormV_eq_mul_oneFormU_of_isScreenLocallyConformalWith hSas hSLC i x (C.U i x)
  simp only [C.oneFormV_U, C.oneFormU_U, ↓reduceIte, mul_one, neg_zero] at h
  linarith

/-- Pointwise impossibility of `IsScreenLocallyConformalWith φ` at any point `x : M` of a contact
coisotropic `r`-null submanifold in an indefinite Sasakian manifold. -/
theorem not_isScreenLocallyConformalWith_of_point
    (hSas : S.IsIndefiniteSasakian) (x : M) {φ : Fin r → M → ℝ} :
    ¬ C.IsScreenLocallyConformalWith φ := fun hSLC ↦ by
  let i₀ : Fin r := ⟨0, C.hr⟩
  have h := C.neg_kronecker_eq_zero_of_isScreenLocallyConformalWith hSas hSLC i₀ i₀ x
  simp only [↓reduceIte] at h
  norm_num at h

/-- On any nonempty contact coisotropic `r`-null submanifold `(M, g, S(TM))` tangent to `ζ` in an
indefinite Sasakian manifold `(N, S)`, `M` cannot be screen locally conformal
(`¬ C.IsScreenLocallyConformal`). -/
theorem not_isScreenLocallyConformal [Nonempty M] (hSas : S.IsIndefiniteSasakian) :
    ¬ C.IsScreenLocallyConformal := fun h ↦ by
  obtain ⟨φ, hSLC⟩ := C.isScreenLocallyConformal_iff.mp h
  obtain ⟨x⟩ := ‹Nonempty M›
  exact C.not_isScreenLocallyConformalWith_of_point hSas x hSLC

end Nonexistence

end ContactCoisotropicRigging

section QuantifiedNonexistence

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- Quantified nonexistence: there does not exist any nonempty screen locally conformal contact
coisotropic `r`-null submanifold tangent to `ζ` in an indefinite Sasakian manifold. -/
theorem not_exists_isScreenLocallyConformal [Nonempty M]
    {S : IndefiniteAlmostContactMetricStructure J N} (hSas : S.IsIndefiniteSasakian) {r : ℕ} :
    ¬ ∃ C : ContactCoisotropicRigging (I := I) (M := M) S r, C.IsScreenLocallyConformal := by
  rintro ⟨C, hC⟩
  exact C.not_isScreenLocallyConformal hSas hC

end QuantifiedNonexistence

/-! ### 2. Contact Screen Conformality API and Screen Integrability Criterion -/

namespace ContactCoisotropicRigging

section ScreenIntegrability

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentMSC2 (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x
local instance instIsNormableSpaceTangentNSC2 (y : N) : IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y

variable {S : IndefiniteAlmostContactMetricStructure J N} {r : ℕ}
  (C : ContactCoisotropicRigging (I := I) (M := M) S r)

omit [FiniteDimensional ℝ EM] in
/-- Smoothness of each conformal factor `φ_i` under `IsContactScreenConformalWith`. -/
theorem IsContactScreenConformalWith.contMDiff
    {C : ContactCoisotropicRigging (I := I) (M := M) S r} {φ : Fin r → M → ℝ}
    (h : C.IsContactScreenConformalWith φ) (i : Fin r) :
    ContMDiff I 𝓘(ℝ) ∞ (φ i) :=
  ((C.isContactScreenConformalWith_iff φ).mp h).1 i

omit [FiniteDimensional ℝ EM] in
/-- Pointwise projection equation `h^*_i(P̃ u, P̃(P v)) = φ_i(x) h^l_i(P̃ u, P̃ v)` extracted from
`IsContactScreenConformalWith`. -/
theorem IsContactScreenConformalWith.screenSecondFundForm_projPBar_eq
    {C : ContactCoisotropicRigging (I := I) (M := M) S r} {φ : Fin r → M → ℝ}
    (h : C.IsContactScreenConformalWith φ) (i : Fin r) (x : M) (u v : TangentSpace I x) :
    C.screenSecondFundForm i x (C.projPBar x u) (C.projPBar x (C.screenProj x v)) =
      φ i x * C.nullSecondFundForm i x (C.projPBar x u) (C.projPBar x v) :=
  ((C.isContactScreenConformalWith_iff φ).mp h).2 i x u v

omit [FiniteDimensional ℝ EM] in
/-- Packaging `φ` into `IsContactScreenConformal`. -/
theorem IsContactScreenConformalWith.isContactScreenConformal
    {C : ContactCoisotropicRigging (I := I) (M := M) S r} {φ : Fin r → M → ℝ}
    (h : C.IsContactScreenConformalWith φ) : C.IsContactScreenConformal :=
  C.isContactScreenConformal_iff.mpr ⟨φ, h⟩

/-- Expanded screen projection equation extracted from `IsContactScreenConformalWith φ` on an
indefinite Sasakian manifold. -/
theorem IsContactScreenConformalWith.screenSecondFundForm_screenProj_eq
    {C : ContactCoisotropicRigging (I := I) (M := M) S r} (hSas : S.IsIndefiniteSasakian)
    {φ : Fin r → M → ℝ} (h : C.IsContactScreenConformalWith φ)
    (i : Fin r) (x : M) (u v : TangentSpace I x) :
    C.screenSecondFundForm i x u (C.screenProj x v) =
      φ i x * (C.nullSecondFundForm i x u v + C.oneFormU i x u * C.η x v +
        C.oneFormU i x v * C.η x u) -
        C.oneFormV i x u * C.η x v + C.screenSecondFundForm i x (C.ζ x) v * C.η x u :=
  ((C.isContactScreenConformalWith_iff_expanded hSas φ).mp h).2 i x u v

/-- Unprojected screen second fundamental form formula on all `u, v ∈ T_x M`, obtained using
`h^*_i(u, P v) = h^*_i(u, v)`. -/
theorem IsContactScreenConformalWith.screenSecondFundForm_eq
    {C : ContactCoisotropicRigging (I := I) (M := M) S r} (hSas : S.IsIndefiniteSasakian)
    {φ : Fin r → M → ℝ} (h : C.IsContactScreenConformalWith φ)
    (i : Fin r) (x : M) (u v : TangentSpace I x) :
    C.screenSecondFundForm i x u v =
      φ i x * (C.nullSecondFundForm i x u v + C.oneFormU i x u * C.η x v +
        C.oneFormU i x v * C.η x u) -
        C.oneFormV i x u * C.η x v + C.screenSecondFundForm i x (C.ζ x) v * C.η x u := by
  rw [← C.screenSecondFundForm_screenProj_right i x u v]
  exact h.screenSecondFundForm_screenProj_eq hSas i x u v

omit [FiniteDimensional ℝ EM] in
/-- Equivalence between the pointwise definition of `IsContactScreenConformalWith` and the smooth
vector-field equation `h^*_i(P̃ X, P̃(P Y)) = φ_i h^l_i(P̃ X, P̃ Y)` on open subsets of `M`. -/
theorem isContactScreenConformalWith_iff_contMDiffOn_vectorField (φ : Fin r → M → ℝ) :
    C.IsContactScreenConformalWith φ ↔
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
        ∀ (U : Set M), IsOpen U → ∀ (X Y : Π y : M, TangentSpace I y),
          CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → ∀ (i : Fin r), ∀ x ∈ U,
            C.screenSecondFundForm i x (C.projPBar x (X x))
              (C.projPBar x (C.screenProj x (Y x))) =
              φ i x * C.nullSecondFundForm i x (C.projPBar x (X x)) (C.projPBar x (Y x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [C.isContactScreenConformalWith_iff]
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

/-- Skew-symmetry formula on `S(T_x M)` for a contact locally screen conformal submanifold of an
indefinite Sasakian manifold:
`h^*_i(u, v) - h^*_i(v, u) = v_i(v) η(u) - v_i(u) η(v) + h^*_i(ζ, v) η(u) - h^*_i(ζ, u) η(v)`. -/
theorem screenSecondFundForm_sub_comm_of_mem_screen
    (hSas : S.IsIndefiniteSasakian) (hCSC : C.IsContactScreenConformal)
    (i : Fin r) (x : M) {u v : TangentSpace I x} (hu : u ∈ C.screen x) (hv : v ∈ C.screen x) :
    C.screenSecondFundForm i x u v - C.screenSecondFundForm i x v u =
      C.oneFormV i x v * C.η x u - C.oneFormV i x u * C.η x v +
        C.screenSecondFundForm i x (C.ζ x) v * C.η x u -
        C.screenSecondFundForm i x (C.ζ x) u * C.η x v := by
  obtain ⟨φ, hφ⟩ := C.isContactScreenConformal_iff.mp hCSC
  have huv := hφ.screenSecondFundForm_screenProj_eq hSas i x u v
  have hvu := hφ.screenSecondFundForm_screenProj_eq hSas i x v u
  rw [(C.screenProj_eq_self_iff x v).mpr hv] at huv
  rw [(C.screenProj_eq_self_iff x u).mpr hu, C.nullSecondFundForm_comm i x v u] at hvu
  rw [huv, hvu]
  ring

/-- Skew-symmetry formula for `h^*_i` extended to arbitrary tangent vectors `u, v ∈ T_x M`. -/
theorem screenSecondFundForm_sub_comm
    (hSas : S.IsIndefiniteSasakian) (hCSC : C.IsContactScreenConformal)
    (i : Fin r) (x : M) (u v : TangentSpace I x) :
    C.screenSecondFundForm i x u v - C.screenSecondFundForm i x v u =
      C.oneFormV i x v * C.η x u - C.oneFormV i x u * C.η x v +
        C.screenSecondFundForm i x (C.ζ x) v * C.η x u -
        C.screenSecondFundForm i x (C.ζ x) u * C.η x v := by
  obtain ⟨φ, hφ⟩ := C.isContactScreenConformal_iff.mp hCSC
  rw [hφ.screenSecondFundForm_eq hSas i x u v, hφ.screenSecondFundForm_eq hSas i x v u,
    C.nullSecondFundForm_comm i x v u]
  ring

omit [FiniteDimensional ℝ EM] in
/-- Equivalence of `h^*_i(ζ, P u) = -v_i(u)` and the unprojected condition `h^*_i(ζ, u) = -v_i(u)`
on `T_x M`. -/
theorem screenSecondFundForm_ζ_screenProj_eq_iff :
    (∀ (i : Fin r) (x : M) (u : TangentSpace I x),
      C.screenSecondFundForm i x (C.ζ x) (C.screenProj x u) = -C.oneFormV i x u) ↔
    (∀ (i : Fin r) (x : M) (u : TangentSpace I x),
      C.screenSecondFundForm i x (C.ζ x) u = -C.oneFormV i x u) := by
  refine forall_congr' fun i ↦ forall_congr' fun x ↦ forall_congr' fun u ↦ ?_
  rw [C.screenSecondFundForm_screenProj_right]

/-- The screen distribution `S(TM)` of a contact locally screen conformal coisotropic `r`-null
submanifold of an indefinite Sasakian manifold is involutive if and only if
`h^*_i(ζ, P u) = -v_i(u)` for all `i : Fin r`, `x : M`, and `u ∈ T_x M`. -/
theorem isInvolutiveDistribution_screen_iff_of_isContactScreenConformal
    (hSas : S.IsIndefiniteSasakian) (hCSC : C.IsContactScreenConformal) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    TauCeti.IsInvolutiveDistribution I C.screen ↔
      ∀ (i : Fin r) (x : M) (u : TangentSpace I x),
        C.screenSecondFundForm i x (C.ζ x) (C.screenProj x u) = -C.oneFormV i x u := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  dsimp only
  have hiff : TauCeti.IsInvolutiveDistribution I C.screen ↔
      ∀ (i : Fin r) (x : M), ∀ u ∈ C.screen x, ∀ v ∈ C.screen x,
        C.screenSecondFundForm i x u v = C.screenSecondFundForm i x v u :=
    C.isInvolutiveDistribution_screen_iff_screenSecondFundForm_symm
  rw [hiff]
  constructor
  · intro hsymm i x u
    have hrel := C.screenSecondFundForm_sub_comm_of_mem_screen hSas hCSC i x
      (C.screenProj_mem_screen x u) (C.ζ_mem_screen x)
    rw [hsymm i x (C.screenProj x u) (C.screenProj_mem_screen x u) (C.ζ x) (C.ζ_mem_screen x),
      sub_self, C.oneFormV_ζ, zero_mul, C.oneFormV_screenProj, C.η_ζ, mul_one,
      C.screenSecondFundForm_ζ_ζ hSas, zero_mul] at hrel
    linarith
  · intro hcond i x u hu v hv
    have hrel := C.screenSecondFundForm_sub_comm_of_mem_screen hSas hCSC i x hu hv
    have hu_ζ : C.screenSecondFundForm i x (C.ζ x) u = -C.oneFormV i x u := by
      simpa [(C.screenProj_eq_self_iff x u).mpr hu] using hcond i x u
    have hv_ζ : C.screenSecondFundForm i x (C.ζ x) v = -C.oneFormV i x v := by
      simpa [(C.screenProj_eq_self_iff x v).mpr hv] using hcond i x v
    rw [hu_ζ, hv_ζ] at hrel
    linarith

/-- Null shape-operator symmetry form: on a contact locally screen conformal coisotropic `r`-null
submanifold of an indefinite Sasakian manifold, all null shape operators `A_{N_i}` are
`g`-self-adjoint on `S(TM)` if and only if `h^*_i(ζ, P u) = -v_i(u)` for all `i`, `x`, and
`u ∈ T_x M`. -/
theorem nullShapeOp_symm_on_screen_iff_of_isContactScreenConformal
    (hSas : S.IsIndefiniteSasakian) (hCSC : C.IsContactScreenConformal) :
    (∀ (i : Fin r) (x : M), ∀ u ∈ C.screen x, ∀ v ∈ C.screen x,
      inducedMetricCLM S.metric C.f x (C.nullShapeOp i x u) v =
        inducedMetricCLM S.metric C.f x u (C.nullShapeOp i x v)) ↔
      ∀ (i : Fin r) (x : M) (u : TangentSpace I x),
        C.screenSecondFundForm i x (C.ζ x) (C.screenProj x u) = -C.oneFormV i x u := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact C.isInvolutiveDistribution_screen_iff_nullShapeOp_symm.symm.trans
    (C.isInvolutiveDistribution_screen_iff_of_isContactScreenConformal hSas hCSC)

/-- Frobenius integral-manifold form: on a boundaryless manifold `M`, every point of a contact
locally screen conformal coisotropic `r`-null submanifold of an indefinite Sasakian manifold lies on
a smooth integral manifold of `S(TM)` if and only if `h^*_i(ζ, P u) = -v_i(u)` for all `i`, `x`,
and `u ∈ T_x M`. -/
theorem forall_exists_integralManifold_screen_iff_of_isContactScreenConformal [I.Boundaryless]
    (hSas : S.IsIndefiniteSasakian) (hCSC : C.IsContactScreenConformal) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    (∀ x : M, ∃ N : TauCeti.IntegralManifold.{_, 0} (I := I) ∞ C.screen
      (Module.finrank ℝ EM - r), x ∈ Set.range N.map) ↔
      ∀ (i : Fin r) (x : M) (u : TangentSpace I x),
        C.screenSecondFundForm i x (C.ζ x) (C.screenProj x u) = -C.oneFormV i x u := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact C.forall_exists_integralManifold_screen_iff.trans
    (C.isInvolutiveDistribution_screen_iff_of_isContactScreenConformal hSas hCSC)

/-- Under `IsContactScreenConformal` and involutivity of `S(TM)` in an indefinite Sasakian manifold,
`h^*_i(ζ, U_j) = 0` for all `i, j ∈ Fin r`. -/
theorem screenSecondFundForm_ζ_U_eq_zero_of_isInvolutiveDistribution_screen
    (hSas : S.IsIndefiniteSasakian) (hCSC : C.IsContactScreenConformal)
    (hInv : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      TauCeti.IsInvolutiveDistribution I C.screen)
    (i j : Fin r) (x : M) :
    C.screenSecondFundForm i x (C.ζ x) (C.U j x) = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h := (C.isInvolutiveDistribution_screen_iff_of_isContactScreenConformal hSas hCSC).mp
    hInv i x (C.U j x)
  rwa [C.screenProj_U, C.oneFormV_U, neg_zero] at h

end ScreenIntegrability

end ContactCoisotropicRigging

end Papers.arxiv_1911_02956

end
